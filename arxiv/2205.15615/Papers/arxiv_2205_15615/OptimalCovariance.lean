module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v1), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2205_15615.DualSubgradients

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Semi-Closed-Form Optimal Covariance and Orthogonal Subspace Decomposition

This module establishes strict positivity of the optimal dual multipliers `(λ₁⋆, λ₂⋆)` and full
rank positive definiteness of `A(λ₂⋆, μ⋆)` on the interior tradeoff regime `crbMin < Γbar < crbCom`,
derives the unique semi-closed-form optimal transmit covariance `Sx⋆ = √λ₁⋆ · A(λ₂⋆, μ⋆)⁻¹/²`, and
proves its orthogonal sensing/ISAC subspace and rank decomposition under standard Lean axioms.

## Main declarations

* `MulticastISACChannel.lam1Star_pos_of_lt_crbCom`,
  `MulticastISACChannel.dualMatrix_posDef_of_d11Optimal`,
  `MulticastISACChannel.dualMatrix_rank_eq_nt_of_d11Optimal`,
  `MulticastISACChannel.lam2Star_pos_of_dualMatrix_posDef`: strict positivity of `(λ₁⋆, λ₂⋆)` and
  full-rank positive definiteness of `A(λ₂⋆, μ⋆)`.
* `MulticastISACChannel.p11Optimal_eq_of_d11Optimal`,
  `MulticastISACChannel.p11Optimal_unique_of_lt_crbCom`,
  `MulticastISACChannel.exists_p11Optimal_semiClosedForm`,
  `MulticastISACChannel.proposition1_optimal_primal_of_dual`: semi-closed-form optimal covariance
  `Sx⋆` and threshold `t⋆`, uniqueness of primal optima, full rank `Sx⋆.rank = nt`, and active
  CRB/power constraints from dual-optimal multipliers.
* `MulticastISACChannel.negWeightedChannelCov`,
  `MulticastISACChannel.negWeightedChannelCov_isHermitian`,
  `MulticastISACChannel.neg_negWeightedChannelCov_posSemidef`,
  `MulticastISACChannel.eigenvalues_negWeightedChannelCov_nonpos`,
  `MulticastISACChannel.dualMatrix_eq_smul_one_add_negWeightedChannelCov`,
  `MulticastISACChannel.optimalCov_subspace_decomposition`,
  `MulticastISACChannel.remark1_optimalCov_subspace_decomposition_of_dual`: negative weighted
  channel matrix `B = -∑ μ_k h_k h_k^H ⪯ 0` and orthogonal subspace and rank decomposition
  `Sx⋆ = S_sen + S_com` with constant sensing eigenvalues and channel-gain-monotone ISAC
  eigenvalues.

## Source correspondence

Corresponds to Section III-B.3 (Proposition 1 and Remark 1) of Zixiang Ren, Xianxin Song, Yuan
Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with
ISAC* (`arXiv:2205.15615v1`):
* Positivity of `λ₁⋆`, full rank of `A(λ₂⋆, μ⋆)`, and Proposition 1 for `(P1.1)`
  and `(D1.1)`:
  `MulticastISACChannel.lam1Star_pos_of_lt_crbCom`,
  `MulticastISACChannel.dualMatrix_posDef_of_d11Optimal`,
  `MulticastISACChannel.dualMatrix_rank_eq_nt_of_d11Optimal`,
  `MulticastISACChannel.p11Optimal_eq_of_d11Optimal`,
  `MulticastISACChannel.p11Optimal_unique_of_lt_crbCom`,
  `MulticastISACChannel.exists_p11Optimal_semiClosedForm`,
  `MulticastISACChannel.proposition1_optimal_primal_of_dual`.
* Remark 1 subspace and rank decomposition `B = -∑ μ_k h_k h_k^H`:
  `MulticastISACChannel.negWeightedChannelCov`,
  `MulticastISACChannel.optimalCov_subspace_decomposition`, and
  `MulticastISACChannel.remark1_optimalCov_subspace_decomposition_of_dual`.

## Formalization Notes

* **Remark 1 sign on `B`**: `MulticastISACConfFullVersion2.tex` defines `B = -∑ μ_k⋆ h_k h_k^H`
  with the inequality `B ⪰ 0` while immediately stating that its nonzero eigenvalues satisfy
  `0 > δ_1 ≥ ... ≥ δ_{N_com}` and writing `A = λ₂⋆ I + B`. Since each `μ_k⋆ h_k h_k^H ⪰ 0`, `B`
  is negative semidefinite (`-B ⪰ 0`), proved in
  `MulticastISACChannel.neg_negWeightedChannelCov_posSemidef` and disproved as `B ⪰ 0` in
  `Simulations.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MulticastISACChannel

private theorem unitary_mul_star_opt {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U

private theorem unitary_star_mul_opt {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U

private theorem mul_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d₁ d₂ : n → ℂ) :
    ((U : Matrix n n ℂ) * diagonal d₁ * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * diagonal d₂ * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * diagonal (fun i ↦ d₁ i * d₂ i) * star (U : Matrix n n ℂ) := by
  calc
    ((U : Matrix n n ℂ) * diagonal d₁ * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * diagonal d₂ * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * diagonal d₁ * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          diagonal d₂ * star (U : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (diagonal d₁ * diagonal d₂) * star (U : Matrix n n ℂ) := by
        rw [unitary_star_mul_opt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * diagonal (fun i ↦ d₁ i * d₂ i) * star (U : Matrix n n ℂ) := by
        rw [diagonal_mul_diagonal]

private theorem posSemidef_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) * star (U : Matrix n n ℂ)).PosSemidef := by
  have hD : (diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    exact Complex.nonneg_iff.mpr ⟨hd i, rfl⟩
  exact hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

/-! ### 1. Positivity of Optimal Dual Multipliers and Full Rank of `A(λ₂⋆, μ⋆)` -/

/-- When `(Γbar : WithTop ℝ) < ch.crbCom hK`, any zero-gap optimal dual variable `λ₁⋆` must be
strictly positive. -/
theorem lam1Star_pos_of_lt_crbCom (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hCom : (Γbar : WithTop ℝ) < ch.crbCom hWell.numUsers_pos)
    {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {tStar lam1Star lam2Star : ℝ}
    {muStar : Fin ch.numUsers → ℝ}
    (hP11 : ch.IsP11Feasible Γbar SxStar tStar)
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hEq : ch.dualFun Γbar lam1Star lam2Star muStar = -tStar) :
    0 < lam1Star := by
  set hK := hWell.numUsers_pos
  rw [isP11Feasible_iff] at hP11
  rw [isDualFeasible_iff] at hD11
  refine lt_of_le_of_ne hD11.2.2.1 ?_
  intro hlam0
  have hlam : lam1Star = 0 := hlam0.symm
  subst hlam
  rw [ch.dualFun_eq_of_lam1_zero Γbar lam2Star hD11.1 hD11.2.1] at hEq
  have ht_eq : tStar = lam2Star * ch.power := by linarith
  have h_rate_max : ∀ Sx ∈ ch.feasibleCovs, ch.rate hK Sx ≤ ch.rate hK SxStar := by
    intro Sx hSx
    rw [mem_feasibleCovs_iff] at hSx
    have hnn := hD11.2.1.hermTraceInner_nonneg hSx.1
    rw [ch.hermTraceInner_dualMatrix] at hnn
    have hpow_le : lam2Star * ch.powerTrace Sx ≤ lam2Star * ch.power :=
      mul_le_mul_of_nonneg_left hSx.2 hD11.2.2.2.1
    have hsum_le : ∑ k : Fin ch.numUsers, muStar k * ch.channelQuad Sx k ≤ tStar := by
      linarith
    let q : ℝ :=
      Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
    have hq_le_sum : q ≤ ∑ k : Fin ch.numUsers, muStar k * ch.channelQuad Sx k := by
      have hterm (k : Fin ch.numUsers) : muStar k * q ≤ muStar k * ch.channelQuad Sx k :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) (hD11.2.2.2.2 k)
      calc
        q = (∑ k : Fin ch.numUsers, muStar k) * q := by rw [hD11.1, one_mul]
        _ = ∑ k : Fin ch.numUsers, muStar k * q := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin ch.numUsers, muStar k * ch.channelQuad Sx k :=
            Finset.sum_le_sum fun k _ ↦ hterm k
    have hq_le_t : q ≤ tStar := le_trans hq_le_sum hsum_le
    have ht_le_qStar :
        tStar ≤
          Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad SxStar k :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hP11.2.1 k
    have hq_le_qStar :
        q ≤ Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad SxStar k :=
      le_trans hq_le_t ht_le_qStar
    rw [ch.rate_eq_logb_one_add_inf' hK hSx.1 hWell.sigmaSq_pos,
      ch.rate_eq_logb_one_add_inf' hK hP11.1.posSemidef hWell.sigmaSq_pos]
    have hq_nn : 0 ≤ q :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ch.channelQuad_nonneg hSx.1 k
    have hpos : 0 < 1 + q / ch.sigmaSq := by
      have hdiv : 0 ≤ q / ch.sigmaSq := div_nonneg hq_nn hWell.sigmaSq_pos.le
      linarith
    have harg :
        1 + q / ch.sigmaSq ≤
          1 + (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
            ch.channelQuad SxStar k) / ch.sigmaSq :=
      add_le_add_right (div_le_div_of_nonneg_right hq_le_qStar hWell.sigmaSq_pos.le) 1
    exact (Real.logb_le_logb one_lt_two hpos (lt_of_lt_of_le hpos harg)).mpr harg
  have hFeasStar : SxStar ∈ ch.feasibleCovs := ⟨hP11.1.posSemidef, hP11.2.2.2⟩
  have hIsMax : ch.rate hK SxStar = ch.maxRate hK := by
    rw [maxRate_def]
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨ch.rate hK SxStar, ?_⟩ ⟨SxStar, hFeasStar, rfl⟩
      rintro _ ⟨Sx, hSx, rfl⟩
      exact h_rate_max Sx hSx
    · refine csSup_le ⟨ch.rate hK SxStar, ⟨SxStar, hFeasStar, rfl⟩⟩ ?_
      rintro _ ⟨Sx, hSx, rfl⟩
      exact h_rate_max Sx hSx
  have hcrb_le : ch.crbCom hK ≤ ch.crb SxStar :=
    ch.crbCom_le_of_isMaxRate hK hWell.radarSamples_pos hWell.sigmaRSq_pos.le hFeasStar hIsMax
  have hcrbStar_le : ch.crb SxStar ≤ ↑Γbar := by
    rw [ch.crb_eq_coe_of_posDef hP11.1, WithTop.coe_le_coe,
      ch.crbReal_le_iff_trace_inv_le hWell.nr_pos hWell.radarSamples_pos hWell.sigmaRSq_pos]
    exact hP11.2.2.1
  exact not_le_of_gt hCom (le_trans hcrb_le hcrbStar_le)

/-- For any dual-optimal point `(λ₁⋆, λ₂⋆, μ⋆)` with `λ₁⋆ > 0` and `P > 0`, the dual matrix
`A(λ₂⋆, μ⋆)` must be positive definite. -/
theorem dualMatrix_posDef_of_d11Optimal (ch : MulticastISACChannel) (hP : 0 < ch.power)
    {Γbar lam1Star lam2Star : ℝ} {muStar : Fin ch.numUsers → ℝ}
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hDOpt : ∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
      ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar)
    (hlam1 : 0 < lam1Star) :
    (ch.dualMatrix lam2Star muStar).PosDef := by
  rw [isDualFeasible_iff] at hD11
  have hA_psd := hD11.2.1
  have hA_herm := ch.dualMatrix_isHermitian lam2Star muStar
  by_contra hnotpd
  have h_ex_zero : ∃ i₀ : Fin ch.nt, hA_herm.eigenvalues i₀ = 0 := by
    by_contra! hall
    apply hnotpd
    rw [hA_herm.posDef_iff_eigenvalues_pos]
    exact fun i ↦ lt_of_le_of_ne (hA_psd.eigenvalues_nonneg i) (hall i).symm
  obtain ⟨i₀, hi₀⟩ := h_ex_zero
  let eps : ℝ := (Real.sqrt lam1Star / ch.power) ^ 2
  have heps_pos : 0 < eps := sq_pos_of_pos (div_pos (Real.sqrt_pos.mpr hlam1) hP)
  let U : Matrix.unitaryGroup (Fin ch.nt) ℂ := hA_herm.eigenvectorUnitary
  let d : Fin ch.nt → ℝ := fun i ↦ hA_herm.eigenvalues i + eps
  have hd_pos : ∀ i, 0 < d i := fun i ↦
    add_pos_of_nonneg_of_pos (hA_psd.eigenvalues_nonneg i) heps_pos
  have hA_spec : ch.dualMatrix lam2Star muStar =
      (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) *
        diagonal (fun i ↦ (hA_herm.eigenvalues i : ℂ)) *
        star (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA_herm.spectral_theorem
  have h1_spec : (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) =
      (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) * diagonal (fun _ ↦ (1 : ℂ)) *
        star (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
    rw [diagonal_one, Matrix.mul_one, unitary_mul_star_opt]
  have hA_new_spec : ch.dualMatrix (lam2Star + eps) muStar =
      (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        star (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
    have hadd : ch.dualMatrix (lam2Star + eps) muStar =
        ch.dualMatrix lam2Star muStar + eps • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
      rw [dualMatrix_def, dualMatrix_def, add_smul]
      abel
    rw [hadd]
    conv_lhs => rhs; rw [h1_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    conv_lhs => lhs; rw [hA_spec]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3; ext i
    simp [d, Complex.real_smul]
  have hA_new_pd : (ch.dualMatrix (lam2Star + eps) muStar).PosDef := by
    rw [hA_new_spec]
    exact posDef_unitary_conj_diagonal U hd_pos
  have hD_new : ch.IsDualFeasible lam1Star (lam2Star + eps) muStar :=
    ⟨hD11.1, hA_new_pd.posSemidef, hlam1.le, add_nonneg hD11.2.2.2.1 heps_pos.le, hD11.2.2.2.2⟩
  have h_new_lb :
      2 * Real.sqrt lam1Star * ∑ i : Fin ch.nt, Real.sqrt (d i) -
          lam1Star * ch.crbTraceBound Γbar - (lam2Star + eps) * ch.power ≤
        ch.dualFun Γbar lam1Star (lam2Star + eps) muStar := by
    rw [dualFun_def]
    refine le_csInf ⟨ch.lagrangian Γbar 1 0 lam1Star (lam2Star + eps) muStar,
      ⟨(1, 0), ⟨Matrix.PosDef.one, Set.mem_univ _⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    dsimp only
    rw [lagrangian_def, hD11.1, sub_self, mul_zero, zero_add]
    have hlb := (hermTraceInner_unitary_diag_trace_inv_lowerBound U (fun i ↦ (hd_pos i).le) hSx
      hlam1).1
    dsimp only at hlb
    rw [← hA_new_spec] at hlb
    linarith
  have h_old_eq := ch.dualFun_eq_of_lam1_pos Γbar hD11.1 hA_psd hlam1
  have h_sqrt_diff :
      Real.sqrt eps ≤ ∑ i : Fin ch.nt, (Real.sqrt (d i) - Real.sqrt (hA_herm.eigenvalues i)) := by
    have hterm_nn (i : Fin ch.nt) : 0 ≤ Real.sqrt (d i) - Real.sqrt (hA_herm.eigenvalues i) := by
      refine sub_nonneg.mpr (Real.sqrt_le_sqrt ?_)
      dsimp only [d]; linarith
    have hi₀_term : Real.sqrt eps = Real.sqrt (d i₀) - Real.sqrt (hA_herm.eigenvalues i₀) := by
      simp [d, hi₀]
    rw [hi₀_term]
    exact Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
  have h_sum_rewrite :
      ∑ i : Fin ch.nt, Real.sqrt (d i) - ∑ i : Fin ch.nt, Real.sqrt (hA_herm.eigenvalues i) =
        ∑ i : Fin ch.nt, (Real.sqrt (d i) - Real.sqrt (hA_herm.eigenvalues i)) :=
    (Finset.sum_sub_distrib _ _).symm
  have h_sqrt_eps : Real.sqrt eps = Real.sqrt lam1Star / ch.power :=
    Real.sqrt_sq (div_pos (Real.sqrt_pos.mpr hlam1) hP).le
  have h_gap :
      lam1Star / ch.power ≤
        2 * Real.sqrt lam1Star *
            (∑ i : Fin ch.nt, Real.sqrt (d i) -
              ∑ i : Fin ch.nt, Real.sqrt (hA_herm.eigenvalues i)) -
          eps * ch.power := by
    rw [h_sum_rewrite]
    have h1 : 2 * Real.sqrt lam1Star * Real.sqrt eps ≤
        2 * Real.sqrt lam1Star *
          ∑ i : Fin ch.nt, (Real.sqrt (d i) - Real.sqrt (hA_herm.eigenvalues i)) :=
      mul_le_mul_of_nonneg_left h_sqrt_diff (by positivity)
    have h2 : 2 * Real.sqrt lam1Star * Real.sqrt eps - eps * ch.power = lam1Star / ch.power := by
      rw [h_sqrt_eps]
      dsimp only [eps]
      have hsq : Real.sqrt lam1Star * Real.sqrt lam1Star = lam1Star := Real.mul_self_sqrt hlam1.le
      field_simp [hP.ne']
      linarith
    linarith
  have h_opt := hDOpt lam1Star (lam2Star + eps) muStar hD_new
  have h_pos_gap : 0 < lam1Star / ch.power := div_pos hlam1 hP
  linarith

/-- For any dual-optimal point `(λ₁⋆, λ₂⋆, μ⋆)` with `λ₁⋆ > 0` and `P > 0`, the dual matrix
`A(λ₂⋆, μ⋆)` has full rank `nt`. -/
theorem dualMatrix_rank_eq_nt_of_d11Optimal (ch : MulticastISACChannel) (hP : 0 < ch.power)
    {Γbar lam1Star lam2Star : ℝ} {muStar : Fin ch.numUsers → ℝ}
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hDOpt : ∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
      ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar)
    (hlam1 : 0 < lam1Star) :
    (ch.dualMatrix lam2Star muStar).rank = ch.nt := by
  have hA := ch.dualMatrix_posDef_of_d11Optimal hP hD11 hDOpt hlam1
  simpa using Matrix.rank_of_isUnit (ch.dualMatrix lam2Star muStar) hA.isUnit

/-- Whenever `μ_k ≥ 0` for all `k` and `A(λ₂, μ) ≻ 0`, we must have `λ₂ > 0`. -/
theorem lam2Star_pos_of_dualMatrix_posDef (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    {lam2 : ℝ} {mu : Fin ch.numUsers → ℝ} (hmu : ∀ k : Fin ch.numUsers, 0 ≤ mu k)
    (hA : (ch.dualMatrix lam2 mu).PosDef) :
    0 < lam2 := by
  let v : Fin ch.nt → ℂ := Pi.single ⟨0, hNt⟩ 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hv0 := congrFun h0 ⟨0, hNt⟩
    simp [v] at hv0
  have hv_norm : (star v ⬝ᵥ v).re = 1 := by
    have hv1 : star v ⬝ᵥ v = 1 := by
      simp only [v, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hNt⟩]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hv1, Complex.one_re]
  have hpos : 0 < (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re :=
    (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hv_ne)).1
  rw [ch.re_dotProduct_dualMatrix lam2 mu v, hv_norm, mul_one] at hpos
  have hsum_nn : 0 ≤ ∑ k : Fin ch.numUsers, mu k * Complex.normSq (star (ch.h k) ⬝ᵥ v) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmu k) (Complex.normSq_nonneg _)
  linarith

/-! ### 2. Semi-Closed-Form Optimal Transmit Covariance -/

/-- Given a zero-duality-gap primal-dual pair where `λ₁⋆ > 0` and `A(λ₂⋆, μ⋆) ≻ 0`, the
primal-optimal transmit covariance and auxiliary threshold take the semi-closed form
`Sx⋆ = √λ₁⋆ · A(λ₂⋆, μ⋆)⁻¹/²` and `t⋆ = min_k h_k^H Sx⋆ h_k`. -/
theorem p11Optimal_eq_of_d11Optimal (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Γbar : ℝ} {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {tStar lam1Star lam2Star : ℝ}
    {muStar : Fin ch.numUsers → ℝ}
    (hP11 : ch.IsP11Feasible Γbar SxStar tStar)
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hEq : ch.dualFun Γbar lam1Star lam2Star muStar = -tStar)
    (hlam1 : 0 < lam1Star) (hA : (ch.dualMatrix lam2Star muStar).PosDef) :
    SxStar = Real.sqrt lam1Star • (ch.dualMatrix_isHermitian lam2Star muStar).invSqrt ∧
      tStar = Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        ch.channelQuad SxStar k := by
  have hCS := ch.complementary_slackness_p11_d11 hP11 hD11 hEq
  rw [isP11Feasible_iff] at hP11
  rw [isDualFeasible_iff] at hD11
  have hLag_eq : ch.lagrangian Γbar SxStar tStar lam1Star lam2Star muStar =
      ch.dualFun Γbar lam1Star lam2Star muStar := hCS.1.trans hEq.symm
  have hSx_eq : SxStar = Real.sqrt lam1Star • (ch.dualMatrix_isHermitian lam2Star muStar).invSqrt :=
    (ch.dualFun_attained_iff_of_posDef Γbar hD11.1 hA hlam1 hP11.1 tStar).mp hLag_eq
  let qStar : ℝ :=
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad SxStar k
  have ht_le : tStar ≤ qStar :=
    Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ hP11.2.1 k
  have hq_Feas : ch.IsP11Feasible Γbar SxStar qStar :=
    ⟨hP11.1, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), hP11.2.2.1, hP11.2.2.2⟩
  have hwd :=
    ch.weak_duality_p11_d11 hq_Feas ((ch.isDualFeasible_iff lam1Star lam2Star muStar).mpr hD11)
  have hq_le : qStar ≤ tStar := by linarith
  exact ⟨hSx_eq, le_antisymm ht_le hq_le⟩

/-- Uniqueness of the primal-optimal transmit covariance and epigraph threshold on
`crbMin < Γbar < crbCom`. -/
theorem p11Optimal_unique_of_lt_crbCom (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin < Γbar)
    (hCom : (Γbar : WithTop ℝ) < ch.crbCom hWell.numUsers_pos)
    {Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t₁ t₂ : ℝ}
    (hFeas₁ : ch.IsP11Feasible Γbar Sx₁ t₁)
    (hOpt₁ : ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -t₁ ≤ -t)
    (hFeas₂ : ch.IsP11Feasible Γbar Sx₂ t₂)
    (hOpt₂ : ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -t₂ ≤ -t) :
    Sx₁ = Sx₂ ∧ t₁ = t₂ := by
  obtain ⟨lam1Star, lam2Star, muStar, hD11, hEq₁, hDOpt⟩ :=
    ch.exists_d11Optimal hWell hΓ hFeas₁ hOpt₁
  have ht_eq : t₁ = t₂ := by
    have h1 := hOpt₁ Sx₂ t₂ hFeas₂
    have h2 := hOpt₂ Sx₁ t₁ hFeas₁
    linarith
  have hEq₂ : ch.dualFun Γbar lam1Star lam2Star muStar = -t₂ := by linarith
  have hlam1 := ch.lam1Star_pos_of_lt_crbCom hWell hCom hFeas₁ hD11 hEq₁
  have hA := ch.dualMatrix_posDef_of_d11Optimal hWell.power_pos hD11 hDOpt hlam1
  have h1 := ch.p11Optimal_eq_of_d11Optimal hWell.numUsers_pos hFeas₁ hD11 hEq₁ hlam1 hA
  have h2 := ch.p11Optimal_eq_of_d11Optimal hWell.numUsers_pos hFeas₂ hD11 hEq₂ hlam1 hA
  exact ⟨h1.1.trans h2.1.symm, ht_eq⟩

/-- Existence of a semi-closed-form primal-dual optimum on `crbMin < Γbar < crbCom` with strictly
positive dual multipliers `(λ₁⋆, λ₂⋆)`, positive eigenvalues of `A(λ₂⋆, μ⋆)`, active CRB and power
constraints, and attainment of `ch.p1OptRate`. -/
theorem exists_p11Optimal_semiClosedForm (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin < Γbar)
    (hCom : (Γbar : WithTop ℝ) < ch.crbCom hWell.numUsers_pos) :
    ∃ (SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (tStar lam1Star lam2Star : ℝ)
      (muStar : Fin ch.numUsers → ℝ),
      ch.IsP11Feasible Γbar SxStar tStar ∧
      (∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t) ∧
      ch.IsDualFeasible lam1Star lam2Star muStar ∧
      (∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
        ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar) ∧
      0 < lam1Star ∧ 0 < lam2Star ∧
      (ch.dualMatrix lam2Star muStar).PosDef ∧
      (∀ i : Fin ch.nt, 0 < (ch.dualMatrix_isHermitian lam2Star muStar).eigenvalues i) ∧
      (let hA := ch.dualMatrix_isHermitian lam2Star muStar
       let UStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hA.eigenvectorUnitary
       let SigmaStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
         diagonal fun i ↦ ((Real.sqrt (hA.eigenvalues i))⁻¹ : ℂ)
       SxStar = Real.sqrt lam1Star • (UStar * SigmaStar * star UStar)) ∧
      tStar = (Finset.inf' Finset.univ ⟨⟨0, hWell.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
        ch.channelQuad SxStar k) ∧
      ch.p1OptRate hWell.numUsers_pos Γbar = Real.logb 2 (1 + tStar / ch.sigmaSq) ∧
      ch.crbReal SxStar = Γbar ∧ ch.powerTrace SxStar = ch.power := by
  obtain ⟨SxStar, tStar, hP11, hOpt⟩ := ch.exists_p11Optimal hWell hΓ.le
  obtain ⟨lam1Star, lam2Star, muStar, hD11, hEq, hDOpt⟩ :=
    ch.exists_d11Optimal hWell hΓ hP11 hOpt
  have hlam1 := ch.lam1Star_pos_of_lt_crbCom hWell hCom hP11 hD11 hEq
  have hA_pd := ch.dualMatrix_posDef_of_d11Optimal hWell.power_pos hD11 hDOpt hlam1
  have hlam2 := ch.lam2Star_pos_of_dualMatrix_posDef hWell.nt_pos hD11.2.2.2.2 hA_pd
  have hProp1 := ch.p11Optimal_eq_of_d11Optimal hWell.numUsers_pos hP11 hD11 hEq hlam1 hA_pd
  have hCS := ch.complementary_slackness_p11_d11 hP11 hD11 hEq
  have hcrb_real : ch.crbReal SxStar = Γbar := by
    have htr_inv : (SxStar⁻¹).trace.re = ch.crbTraceBound Γbar := by
      have hz := (mul_eq_zero.mp hCS.2.2.1).resolve_left hlam1.ne'
      linarith
    have hNr : (ch.nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWell.nr_pos.ne'
    have hL : (ch.radarSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWell.radarSamples_pos.ne'
    rw [crbReal_def, htr_inv, crbTraceBound_def]
    field_simp [hNr, hL, hWell.sigmaRSq_pos.ne']
  have hpow : ch.powerTrace SxStar = ch.power := by
    have hz := (mul_eq_zero.mp hCS.2.2.2).resolve_left hlam2.ne'
    linarith
  have hrate := ch.p1_equiv_p11 hWell hP11 hOpt
  have hSx_evd :
      SxStar =
        Real.sqrt lam1Star •
          (((ch.dualMatrix_isHermitian lam2Star muStar).eigenvectorUnitary :
              Matrix (Fin ch.nt) (Fin ch.nt) ℂ) *
            diagonal (fun i ↦
              ((Real.sqrt ((ch.dualMatrix_isHermitian lam2Star muStar).eigenvalues i))⁻¹ : ℂ)) *
            star ((ch.dualMatrix_isHermitian lam2Star muStar).eigenvectorUnitary :
              Matrix (Fin ch.nt) (Fin ch.nt) ℂ)) := by
    rw [hProp1.1, Matrix.IsHermitian.invSqrt_def]
    convert rfl
  exact ⟨SxStar, tStar, lam1Star, lam2Star, muStar, hP11, hOpt, hD11, hDOpt, hlam1, hlam2,
    hA_pd, hA_pd.eigenvalues_pos, hSx_evd, hProp1.2, hrate, hcrb_real, hpow⟩

/-- Starting directly from any dual-optimal multiplier tuple `(λ₁⋆, λ₂⋆, μ⋆)` on the tradeoff
interior `crbMin < Γbar < crbCom`, `λ₁⋆ > 0`, `λ₂⋆ > 0`, `A(λ₂⋆, μ⋆)` is positive definite of full
rank `nt`, and `Sx⋆ = √λ₁⋆ · A(λ₂⋆, μ⋆)⁻¹/²` with `t⋆ = min_k h_k^H Sx⋆ h_k` is the unique
primal-optimal solution, has full rank `nt`, activates both CRB and power constraints, and attains
`ch.p1OptRate`. -/
theorem proposition1_optimal_primal_of_dual (ch : MulticastISACChannel)
    (hWell : ch.IsWellPosed) {Γbar : ℝ} (hΓ : ch.crbMin < Γbar)
    (hCom : (Γbar : WithTop ℝ) < ch.crbCom hWell.numUsers_pos)
    {lam1Star lam2Star : ℝ} {muStar : Fin ch.numUsers → ℝ}
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hDOpt : ∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
      ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar) :
    let SxStar := Real.sqrt lam1Star • (ch.dualMatrix_isHermitian lam2Star muStar).invSqrt
    let tStar :=
      Finset.inf' Finset.univ ⟨⟨0, hWell.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
        ch.channelQuad SxStar k
    0 < lam1Star ∧ 0 < lam2Star ∧
      (ch.dualMatrix lam2Star muStar).PosDef ∧
      (ch.dualMatrix lam2Star muStar).rank = ch.nt ∧
      ch.IsP11Feasible Γbar SxStar tStar ∧
      (∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t) ∧
      (∀ Sx t, ch.IsP11Feasible Γbar Sx t →
        (∀ Sx' t', ch.IsP11Feasible Γbar Sx' t' → -t ≤ -t') → Sx = SxStar ∧ t = tStar) ∧
      SxStar.rank = ch.nt ∧
      ch.crbReal SxStar = Γbar ∧
      ch.powerTrace SxStar = ch.power ∧
      ch.p1OptRate hWell.numUsers_pos Γbar = Real.logb 2 (1 + tStar / ch.sigmaSq) := by
  intro SxStar tStar
  obtain ⟨Sx₀, t₀, hP11₀, hOpt₀⟩ := ch.exists_p11Optimal hWell hΓ.le
  obtain ⟨lam1₀, lam2₀, mu₀, hD11₀, hEq₀, _⟩ := ch.exists_d11Optimal hWell hΓ hP11₀ hOpt₀
  have hEq : ch.dualFun Γbar lam1Star lam2Star muStar = -t₀ := by
    have hle := ch.weak_duality_p11_d11 hP11₀ hD11
    have hge := hDOpt lam1₀ lam2₀ mu₀ hD11₀
    linarith
  have hlam1 : 0 < lam1Star := ch.lam1Star_pos_of_lt_crbCom hWell hCom hP11₀ hD11 hEq
  have hA : (ch.dualMatrix lam2Star muStar).PosDef :=
    ch.dualMatrix_posDef_of_d11Optimal hWell.power_pos hD11 hDOpt hlam1
  have hA_rank : (ch.dualMatrix lam2Star muStar).rank = ch.nt :=
    ch.dualMatrix_rank_eq_nt_of_d11Optimal hWell.power_pos hD11 hDOpt hlam1
  have hlam2 : 0 < lam2Star :=
    ch.lam2Star_pos_of_dualMatrix_posDef hWell.nt_pos
      ((ch.isDualFeasible_iff lam1Star lam2Star muStar).mp hD11).2.2.2.2 hA
  have hProp1 := ch.p11Optimal_eq_of_d11Optimal hWell.numUsers_pos hP11₀ hD11 hEq hlam1 hA
  have hSx₀ : Sx₀ = SxStar := hProp1.1
  have ht₀ : t₀ = tStar := by rw [hProp1.2, hSx₀]
  have hP11 : ch.IsP11Feasible Γbar SxStar tStar := by rwa [← hSx₀, ← ht₀]
  have hOpt : ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t := by
    simpa only [← ht₀] using hOpt₀
  have hEqStar : ch.dualFun Γbar lam1Star lam2Star muStar = -tStar := by
    simpa only [← ht₀] using hEq
  have hUniq : ∀ Sx t, ch.IsP11Feasible Γbar Sx t →
      (∀ Sx' t', ch.IsP11Feasible Γbar Sx' t' → -t ≤ -t') → Sx = SxStar ∧ t = tStar :=
    fun _ _ hF hO ↦ ch.p11Optimal_unique_of_lt_crbCom hWell hΓ hCom hF hO hP11 hOpt
  have hSx_pd : SxStar.PosDef := ((ch.isP11Feasible_iff Γbar SxStar tStar).mp hP11).1
  have hSx_rank : SxStar.rank = ch.nt := by
    simpa using Matrix.rank_of_isUnit SxStar hSx_pd.isUnit
  have hCS := ch.complementary_slackness_p11_d11 hP11 hD11 hEqStar
  have hcrb_real : ch.crbReal SxStar = Γbar := by
    have htr_inv : (SxStar⁻¹).trace.re = ch.crbTraceBound Γbar := by
      have hz := (mul_eq_zero.mp hCS.2.2.1).resolve_left hlam1.ne'
      linarith
    have hNr : (ch.nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWell.nr_pos.ne'
    have hL : (ch.radarSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWell.radarSamples_pos.ne'
    rw [crbReal_def, htr_inv, crbTraceBound_def]
    field_simp [hNr, hL, hWell.sigmaRSq_pos.ne']
  have hpow : ch.powerTrace SxStar = ch.power := by
    have hz := (mul_eq_zero.mp hCS.2.2.2).resolve_left hlam2.ne'
    linarith
  have hrate := ch.p1_equiv_p11 hWell hP11 hOpt
  exact ⟨hlam1, hlam2, hA, hA_rank, hP11, hOpt, hUniq, hSx_rank, hcrb_real, hpow, hrate⟩

/-! ### 3. Weighted Channel Subspace and Rank Decomposition -/

/-- Negative weighted communication channel matrix `B(μ) = -∑ k, μ_k h_k h_k^H`. -/
noncomputable def negWeightedChannelCov (ch : MulticastISACChannel)
    (mu : Fin ch.numUsers → ℝ) : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
  -∑ k : Fin ch.numUsers, mu k • Matrix.vecMulVec (ch.h k) (star (ch.h k))

theorem negWeightedChannelCov_def (ch : MulticastISACChannel) (mu : Fin ch.numUsers → ℝ) :
    ch.negWeightedChannelCov mu =
      -∑ k : Fin ch.numUsers, mu k • Matrix.vecMulVec (ch.h k) (star (ch.h k)) :=
  rfl

private theorem vecMulVec_self_isHermitian {n : Type*} (v : n → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_mul', star_star, mul_comm]

private theorem real_smul_isHermitian {n : Type*} (c : ℝ) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : (c • M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, hM.apply i j]

theorem negWeightedChannelCov_isHermitian (ch : MulticastISACChannel)
    (mu : Fin ch.numUsers → ℝ) : (ch.negWeightedChannelCov mu).IsHermitian := by
  rw [negWeightedChannelCov_def]
  refine Matrix.IsHermitian.neg ?_
  refine Finset.sum_induction _ (fun M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ M.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun k _ ↦ ?_
  exact real_smul_isHermitian (mu k) (vecMulVec_self_isHermitian (ch.h k))

/-- When all user weights satisfy `0 ≤ μ k`, `-negWeightedChannelCov` is positive semidefinite. -/
theorem neg_negWeightedChannelCov_posSemidef (ch : MulticastISACChannel)
    {mu : Fin ch.numUsers → ℝ} (hmu : ∀ k : Fin ch.numUsers, 0 ≤ mu k) :
    (-ch.negWeightedChannelCov mu).PosSemidef := by
  rw [negWeightedChannelCov_def, neg_neg]
  exact Finset.sum_induction _ (fun M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ M.PosSemidef)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun k _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (ch.h k)).smul (hmu k)

theorem eigenvalues_negWeightedChannelCov_nonpos (ch : MulticastISACChannel)
    {mu : Fin ch.numUsers → ℝ} (hmu : ∀ k : Fin ch.numUsers, 0 ≤ mu k) (i : Fin ch.nt) :
    (ch.negWeightedChannelCov_isHermitian mu).eigenvalues i ≤ 0 := by
  have hB := ch.negWeightedChannelCov_isHermitian mu
  have hneg := ch.neg_negWeightedChannelCov_posSemidef hmu
  let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hB.eigenvectorUnitary
  let e : Fin ch.nt → ℂ := Pi.single i 1
  let v : Fin ch.nt → ℂ := U *ᵥ e
  have hspec : ch.negWeightedChannelCov mu =
      U * diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have hv_quad : star v ⬝ᵥ (ch.negWeightedChannelCov mu *ᵥ v) = (hB.eigenvalues i : ℂ) := by
    have hmul : ch.negWeightedChannelCov mu *ᵥ v = (hB.eigenvalues i : ℂ) • v := by
      calc
        ch.negWeightedChannelCov mu *ᵥ v
          = (U * diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * star U) *ᵥ (U *ᵥ e) := by
            conv_lhs => lhs; rw [hspec]
        _ = U *ᵥ (diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) *ᵥ ((star U * U) *ᵥ e)) := by
            simp only [← mulVec_mulVec]
        _ = U *ᵥ (diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) *ᵥ e) := by
            dsimp only [U]
            rw [unitary_star_mul_opt, one_mulVec]
        _ = U *ᵥ ((hB.eigenvalues i : ℂ) • e) := by
            congr 1; ext j
            by_cases hj : j = i
            · subst hj; simp [e]
            · simp [e, hj]
        _ = (hB.eigenvalues i : ℂ) • v := by rw [mulVec_smul]
    have hv_norm : star v ⬝ᵥ v = 1 := by
      calc
        star (U *ᵥ e) ⬝ᵥ (U *ᵥ e) = (star e ᵥ* star U) ⬝ᵥ (U *ᵥ e) := by
            rw [star_mulVec, ← star_eq_conjTranspose]
        _ = (star e ᵥ* (star U * U)) ⬝ᵥ e := by rw [dotProduct_mulVec, vecMul_vecMul]
        _ = star e ⬝ᵥ e := by
            dsimp only [U]; rw [unitary_star_mul_opt, vecMul_one]
        _ = 1 := by
            simp only [e, dotProduct]
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hmul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have hnonneg : 0 ≤ (star v ⬝ᵥ ((-ch.negWeightedChannelCov mu) *ᵥ v)).re :=
    hneg.re_dotProduct_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, hv_quad, Complex.ofReal_re] at hnonneg
  linarith

theorem dualMatrix_eq_smul_one_add_negWeightedChannelCov (ch : MulticastISACChannel)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) :
    ch.dualMatrix lam2 mu =
      lam2 • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) + ch.negWeightedChannelCov mu := by
  rw [dualMatrix_def, negWeightedChannelCov_def, sub_eq_add_neg]

/-- Orthogonal ISAC and dedicated-sensing subspace decomposition:
Writing `B = -∑ μ_k⋆ h_k h_k^H ⪯ 0` with eigenbasis `U` and nonpositive eigenvalues `δ_i ≤ 0`,
`A(λ₂⋆, μ⋆) = λ₂⋆ I + B ≻ 0` shares the eigenbasis `U` with positive eigenvalues `λ₂⋆ + δ_i > 0`,
and `Sx⋆ = √λ₁⋆ · A(λ₂⋆, μ⋆)⁻¹/²` splits orthogonally as `Sx⋆ = S_sen + S_com` where:
* `S_sen` acts on `ker(B)` (`δ_i = 0`) with equal power allocation `√(λ₁⋆ / λ₂⋆)` (`B * S_sen = 0`);
* `S_com` acts on `range(B)` (`δ_i < 0`) with strictly larger, channel-gain-monotone allocation
  `√(λ₁⋆ / (λ₂⋆ + δ_i))`;
* `S_sen * S_com = 0`, `S_com * S_sen = 0`, and `Sx⋆` is full-rank positive definite. -/
theorem optimalCov_subspace_decomposition (ch : MulticastISACChannel)
    {lam1Star lam2Star : ℝ} {muStar : Fin ch.numUsers → ℝ}
    (hmu : ∀ k : Fin ch.numUsers, 0 ≤ muStar k)
    (hlam1 : 0 < lam1Star) (hlam2 : 0 < lam2Star)
    (hA : (ch.dualMatrix lam2Star muStar).PosDef) :
    let B : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := ch.negWeightedChannelCov muStar
    let hB := ch.negWeightedChannelCov_isHermitian muStar
    let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hB.eigenvectorUnitary
    let δ : Fin ch.nt → ℝ := hB.eigenvalues
    let SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      Real.sqrt lam1Star • (ch.dualMatrix_isHermitian lam2Star muStar).invSqrt
    let S_sen : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      U * diagonal (fun i ↦
        ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) * star U
    let S_com : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      U * diagonal (fun i ↦
        ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) * star U
    (∀ i : Fin ch.nt, δ i ≤ 0 ∧ 0 < lam2Star + δ i) ∧
      SxStar = S_sen + S_com ∧
      S_sen.PosSemidef ∧ S_com.PosSemidef ∧
      S_sen * S_com = 0 ∧ S_com * S_sen = 0 ∧
      B * S_sen = 0 ∧ SxStar.PosDef ∧
      (∀ i : Fin ch.nt, δ i < 0 →
        Real.sqrt (lam1Star / lam2Star) < Real.sqrt (lam1Star / (lam2Star + δ i))) ∧
      (∀ i j : Fin ch.nt, δ i ≤ δ j → δ j < 0 →
        Real.sqrt (lam1Star / (lam2Star + δ j)) ≤ Real.sqrt (lam1Star / (lam2Star + δ i))) := by
  intro B hB U δ SxStar S_sen S_com
  have hB_spec : B = U * diagonal (fun i ↦ (δ i : ℂ)) * star U := by
    simpa [B, U, δ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have h1_spec : (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) =
      U * diagonal (fun _ ↦ (1 : ℂ)) * star U := by
    rw [diagonal_one, Matrix.mul_one, unitary_mul_star_opt]
  have hA_spec : ch.dualMatrix lam2Star muStar =
      U * diagonal (fun i ↦ ((lam2Star + δ i : ℝ) : ℂ)) * star U := by
    rw [ch.dualMatrix_eq_smul_one_add_negWeightedChannelCov]
    change lam2Star • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) + B = _
    conv_lhs =>
      lhs
      rw [h1_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    conv_lhs => rhs; rw [hB_spec]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3; ext i
    simp [Complex.real_smul]
  have hδ_pos : ∀ i : Fin ch.nt, δ i ≤ 0 ∧ 0 < lam2Star + δ i := fun i ↦ by
    refine ⟨ch.eigenvalues_negWeightedChannelCov_nonpos hmu i, ?_⟩
    have hU : IsUnit U := Unitary.isUnit_coe
    have hDiag_pd : (diagonal (fun j : Fin ch.nt ↦ ((lam2Star + δ j : ℝ) : ℂ))).PosDef := by
      have h' : (U * diagonal (fun j : Fin ch.nt ↦ ((lam2Star + δ j : ℝ) : ℂ)) * star U).PosDef :=
        hA_spec ▸ hA
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mp h'
    exact RCLike.ofReal_pos.mp (posDef_diagonal_iff.mp hDiag_pd i)
  have hinvSqrt_eq := hA.invSqrt_eq_unitary_conj_diagonal hB.eigenvectorUnitary
    (fun i ↦ lam2Star + δ i) (fun i ↦ (hδ_pos i).2) hA_spec
  have hSx_diag : SxStar =
      U * diagonal (fun i ↦
        ((Real.sqrt (lam1Star / (lam2Star + δ i)) : ℝ) : ℂ)) * star U := by
    dsimp only [SxStar]
    rw [hinvSqrt_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3; ext i
    dsimp only [Pi.smul_apply]
    rw [Complex.real_smul]
    change (Real.sqrt lam1Star : ℂ) * ((Real.sqrt (lam2Star + δ i) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (lam1Star / (lam2Star + δ i)) : ℝ) : ℂ)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sqrt_div hlam1.le, div_eq_mul_inv]
  have hdecomp : SxStar = S_sen + S_com := by
    rw [hSx_diag]
    dsimp only [S_sen, S_com]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3; ext i
    rw [← Complex.ofReal_add]
    congr 1
    rcases lt_or_eq_of_le (hδ_pos i).1 with hi_neg | hi_zero
    · have hne : δ i ≠ 0 := hi_neg.ne
      simp [hne, hi_neg]
    · simp [hi_zero]
  have hS_sen_psd : S_sen.PosSemidef := by
    refine posSemidef_unitary_conj_diagonal hB.eigenvectorUnitary fun i ↦ ?_
    split_ifs <;> positivity
  have hS_com_psd : S_com.PosSemidef := by
    refine posSemidef_unitary_conj_diagonal hB.eigenvectorUnitary fun i ↦ ?_
    split_ifs <;> positivity
  have hmul_sc : S_sen * S_com = 0 := by
    dsimp only [S_sen, S_com]
    rw [mul_unitary_conj_diagonal]
    have hdiag0 : diagonal (fun i : Fin ch.nt ↦
        (((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ) *
          ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ))) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.zero_apply, ← Complex.ofReal_mul]
        split_ifs with h0 hlt
        · exact absurd (h0 ▸ hlt) (lt_irrefl _)
        · simp
        · simp
        · simp
      · simp [hij]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hmul_cs : S_com * S_sen = 0 := by
    dsimp only [S_sen, S_com]
    rw [mul_unitary_conj_diagonal]
    have hdiag0 : diagonal (fun i : Fin ch.nt ↦
        (((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ) *
          ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ))) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.zero_apply, ← Complex.ofReal_mul]
        split_ifs with hlt h0
        · exact absurd (h0 ▸ hlt) (lt_irrefl _)
        · simp
        · simp
        · simp
      · simp [hij]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hB_sen : B * S_sen = 0 := by
    dsimp only [S_sen]
    rw [hB_spec, mul_unitary_conj_diagonal]
    have hdiag0 : diagonal (fun i : Fin ch.nt ↦
        (δ i : ℂ) *
          ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.zero_apply, ← Complex.ofReal_mul]
        split_ifs with h0
        · simp [h0]
        · simp
      · simp [hij]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hSx_pd : SxStar.PosDef := hA.invSqrt_posDef.smul (Real.sqrt_pos.mpr hlam1)
  have hgt : ∀ i : Fin ch.nt, δ i < 0 →
      Real.sqrt (lam1Star / lam2Star) < Real.sqrt (lam1Star / (lam2Star + δ i)) := by
    intro i hi
    refine Real.sqrt_lt_sqrt (div_nonneg hlam1.le hlam2.le) ?_
    exact div_lt_div_of_pos_left hlam1 (hδ_pos i).2 (by linarith)
  have hmono : ∀ i j : Fin ch.nt, δ i ≤ δ j → δ j < 0 →
      Real.sqrt (lam1Star / (lam2Star + δ j)) ≤ Real.sqrt (lam1Star / (lam2Star + δ i)) := by
    intro i j hij _
    refine Real.sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left hlam1.le (hδ_pos i).2 (by linarith)
  exact ⟨hδ_pos, hdecomp, hS_sen_psd, hS_com_psd, hmul_sc, hmul_cs, hB_sen, hSx_pd, hgt, hmono⟩

/-- Starting directly from any dual-optimal multiplier tuple `(λ₁⋆, λ₂⋆, μ⋆)` on the tradeoff
interior `crbMin < Γbar < crbCom`, the optimal transmit covariance splits orthogonally into the
dedicated-sensing covariance `S_sen` on `ker(B)` and the ISAC covariance `S_com` on `range(B)` with
`S_com.rank = B.rank`, `S_sen.rank = nt - B.rank`, `S_sen.rank + S_com.rank = nt`, and
`Sx⋆.rank = nt`. -/
theorem remark1_optimalCov_subspace_decomposition_of_dual (ch : MulticastISACChannel)
    (hWell : ch.IsWellPosed) {Γbar : ℝ} (hΓ : ch.crbMin < Γbar)
    (hCom : (Γbar : WithTop ℝ) < ch.crbCom hWell.numUsers_pos)
    {lam1Star lam2Star : ℝ} {muStar : Fin ch.numUsers → ℝ}
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hDOpt : ∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
      ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar) :
    let B : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := ch.negWeightedChannelCov muStar
    let hB := ch.negWeightedChannelCov_isHermitian muStar
    let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hB.eigenvectorUnitary
    let δ : Fin ch.nt → ℝ := hB.eigenvalues
    let SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      Real.sqrt lam1Star • (ch.dualMatrix_isHermitian lam2Star muStar).invSqrt
    let S_sen : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      U * diagonal (fun i ↦
        ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) * star U
    let S_com : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      U * diagonal (fun i ↦
        ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) * star U
    (∀ i : Fin ch.nt, δ i ≤ 0 ∧ 0 < lam2Star + δ i) ∧
      SxStar = S_sen + S_com ∧
      S_sen.PosSemidef ∧ S_com.PosSemidef ∧
      S_sen * S_com = 0 ∧ S_com * S_sen = 0 ∧
      B * S_sen = 0 ∧ SxStar.PosDef ∧
      (∀ i : Fin ch.nt, δ i < 0 →
        Real.sqrt (lam1Star / lam2Star) < Real.sqrt (lam1Star / (lam2Star + δ i))) ∧
      (∀ i j : Fin ch.nt, δ i ≤ δ j → δ j < 0 →
        Real.sqrt (lam1Star / (lam2Star + δ j)) ≤ Real.sqrt (lam1Star / (lam2Star + δ i))) ∧
      S_com.rank = B.rank ∧
      S_sen.rank = ch.nt - B.rank ∧
      S_sen.rank + S_com.rank = ch.nt ∧
      SxStar.rank = ch.nt := by
  intro B hB U δ SxStar S_sen S_com
  have hProp1 := ch.proposition1_optimal_primal_of_dual hWell hΓ hCom hD11 hDOpt
  dsimp only at hProp1
  obtain ⟨hlam1, hlam2, hA, _, _, _, _, hSx_rank, _, _, _⟩ := hProp1
  have hmu := ((ch.isDualFeasible_iff lam1Star lam2Star muStar).mp hD11).2.2.2.2
  have hSub := ch.optimalCov_subspace_decomposition hmu hlam1 hlam2 hA
  dsimp only at hSub
  obtain ⟨hδ, hdecomp, hS_sen_psd, hS_com_psd, hmul_sc, hmul_cs, hB_sen, hSx_pd, hgt, hmono⟩ :=
    hSub
  classical
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hU_star_unit : IsUnit (star U) :=
    ⟨⟨star U, U, unitary_star_mul_opt hB.eigenvectorUnitary,
      unitary_mul_star_opt hB.eigenvectorUnitary⟩, rfl⟩
  have hU_star_det : IsUnit (star U).det :=
    (Matrix.isUnit_iff_isUnit_det (star U)).mp hU_star_unit
  have hconj_rank : ∀ w : Fin ch.nt → ℂ,
      (U * diagonal w * star U).rank = Fintype.card {i : Fin ch.nt // w i ≠ 0} := fun w ↦ by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (star U) (U * diagonal w) hU_star_det,
      Matrix.rank_mul_eq_right_of_isUnit_det U (diagonal w) hU_det, Matrix.rank_diagonal]
  have hB_spec : B = U * diagonal (fun i ↦ (δ i : ℂ)) * star U := by
    simpa [B, U, δ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have hB_rank : B.rank = Fintype.card {i : Fin ch.nt // δ i ≠ 0} := by
    rw [hB_spec, hconj_rank]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Complex.ofReal_ne_zero)
  have hS_com_rank_eq : S_com.rank = B.rank := by
    dsimp only [S_com]
    rw [hconj_rank, hB_rank]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    rw [Complex.ofReal_ne_zero]
    split_ifs with hi
    · exact ⟨fun _ ↦ hi.ne, fun _ ↦ (Real.sqrt_pos.mpr (div_pos hlam1 (hδ i).2)).ne'⟩
    · have hi0 : δ i = 0 := le_antisymm (hδ i).1 (not_lt.mp hi)
      exact ⟨fun h0 ↦ absurd rfl h0, fun hne ↦ absurd hi0 hne⟩
  have hS_sen_rank_eq : S_sen.rank = ch.nt - B.rank := by
    dsimp only [S_sen]
    rw [hconj_rank, hB_rank]
    have hcard :
        Fintype.card {i : Fin ch.nt //
            ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ) ≠ 0} =
          Fintype.card {i : Fin ch.nt // ¬ δ i ≠ 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      rw [Complex.ofReal_ne_zero, not_not]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ (Real.sqrt_pos.mpr (div_pos hlam1 hlam2)).ne'⟩
      · exact ⟨fun h0 ↦ absurd rfl h0, fun h0 ↦ absurd h0 hi⟩
    rw [hcard, Fintype.card_subtype_compl, Fintype.card_fin]
  have hB_rank_le : B.rank ≤ ch.nt := by
    calc
      B.rank = Fintype.card {i : Fin ch.nt // δ i ≠ 0} := hB_rank
      _ ≤ Fintype.card (Fin ch.nt) := Fintype.card_subtype_le _
      _ = ch.nt := Fintype.card_fin ch.nt
  have hsum_rank : S_sen.rank + S_com.rank = ch.nt := by
    rw [hS_sen_rank_eq, hS_com_rank_eq]
    exact Nat.sub_add_cancel hB_rank_le
  exact ⟨hδ, hdecomp, hS_sen_psd, hS_com_psd, hmul_sc, hmul_cs, hB_sen, hSx_pd, hgt, hmono,
    hS_com_rank_eq, hS_sen_rank_eq, hsum_rank, hSx_rank⟩

end MulticastISACChannel

end Papers.arxiv_2205_15615
