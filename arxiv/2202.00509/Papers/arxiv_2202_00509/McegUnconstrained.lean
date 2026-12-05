module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v1,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.McegDefs

import Mathlib.Algebra.Order.Star.Real

/-!
# Unconstrained Convergence Analysis of Multi-Consensus Extragradient (`MC-EG`)

Section 5.1 unconstrained strongly-convex-strongly-concave convergence theory (`lem:eg-relation`,
`lem:errorb`, `lem:deg-unconstrained`, `thm:eg-unconstrained`) and erratum counterexample for Luo
and Ye, "Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`).

## Main declarations

* `lem_eg_relation`, `lem_eg_relation_errVecSq`,
  `erratum_lem_eg_relation_unsquared_counterexample`, `lem_errorb`, `mcegDeltaTilde`,
  `mcegDeltaTilde_pos`, `mcegUnconstrainedK`, `fastMixBound_mcegUnconstrainedK_le`,
  `lem_deg_unconstrained`, `mcegUnconstrainedK₀`, `mcegUnconstrainedT`, `thm_eg_unconstrained`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### Unconstrained Convergence Analysis and Erratum Witness (`sec:MC-EG`, Section 5.1) -/

section UnconstrainedConvergence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Repaired unconstrained extragradient one-step inequality (`lem:eg-relation`): for `η = (6L)⁻¹`
and any global saddle point `zStar`, `‖bz_{t+1} - zStar‖ ^ 2` contracts up to negative squared
step-increment terms and consensus errors at `vz_{t+1/2}` and `vz_t`. -/
theorem lem_eg_relation {L μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ)
    {z₀ zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) (t : ℕ) :
    ‖mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 ≤
      (1 - μ * η / 2) * ‖mcegMeanZ id gx gy W η K₀ K z₀ t - zStar‖ ^ 2 -
        (5 / 6 - 5 * μ * η / 2) *
          ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ t‖ ^ 2 -
        (1 / 2) *
          ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ (t + 1)‖ ^ 2 +
        2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) *
          ‖mcegZHalf id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanZHalf id gx gy W η K₀ K z₀ t)‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          ‖mcegZ id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ ^ 2 := by
  set bz := mcegMeanZ id gx gy W η K₀ K z₀ t
  set bz_half := mcegMeanZHalf id gx gy W η K₀ K z₀ t
  set bz_next := mcegMeanZ id gx gy W η K₀ K z₀ (t + 1)
  set bs := mcegMeanS id gx gy W η K₀ K z₀ t
  set bs_half := mcegMeanSHalf id gx gy W η K₀ K z₀ t
  set vz := mcegZ id gx gy W η K₀ K z₀ t
  set vz_half := mcegZHalf id gx gy W η K₀ K z₀ t
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hLη : L * η = 1 / 6 := by rw [hη]; field_simp [hL.ne']
  have h6Lη : 6 * L ^ 2 * η ^ 2 = 1 / 6 := by
    rw [show 6 * L ^ 2 * η ^ 2 = 6 * (L * η) ^ 2 by ring, hLη]; norm_num
  have hbz_half : bz_half = bz - η • bs := mcegMeanZHalf_id gx gy W η K₀ K z₀ t
  have hbz_next : bz_next = bz - η • bs_half := mcegMeanZ_id gx gy W η K₀ K z₀ t
  have hηs : η • bs = bz - bz_half := by rw [hbz_half]; abel
  have hηs_half : η • bs_half = bz - bz_next := by rw [hbz_next]; abel
  have hid1 : 2 * ⟪bz - bz_next, bz_next - zStar⟫_ℝ =
      ‖bz - zStar‖ ^ 2 - ‖bz_next - zStar‖ ^ 2 - ‖bz_next - bz‖ ^ 2 := by
    have h := two_inner_sub_eq_norm_sq bz_next bz zStar
    rw [← inner_neg_neg, neg_sub, neg_sub] at h
    exact h
  have hid2 : 2 * ⟪bz - bz_half, bz_half - bz_next⟫_ℝ =
      ‖bz_next - bz‖ ^ 2 - ‖bz_half - bz_next‖ ^ 2 - ‖bz_half - bz‖ ^ 2 := by
    have h := two_inner_sub_eq_norm_sq bz_half bz bz_next
    rw [← inner_neg_neg, neg_sub, neg_sub] at h
    simpa [norm_sub_rev] using h
  have hsplit_lhs : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
      ‖bz - zStar‖ ^ 2 - ‖bz_next - zStar‖ ^ 2 - ‖bz_half - bz‖ ^ 2 - ‖bz_half - bz_next‖ ^ 2 +
        2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
    have h1 : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
        2 * ⟪η • bs_half, bz_next - zStar⟫_ℝ + 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ := by
      have hz : bz_half - zStar = (bz_next - zStar) + (bz_half - bz_next) := by abel
      rw [hz, inner_add_right, real_inner_smul_left, real_inner_smul_left]; ring
    have h2 : 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ =
        2 * ⟪bz - bz_half, bz_half - bz_next⟫_ℝ +
          2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
      have hs : η • bs_half = (bz - bz_half) + η • (bs_half - bs) := by
        rw [← hηs, smul_sub]; abel
      rw [hs, inner_add_left]; ring
    rw [h1, h2, hηs_half, hid1, hid2]; ring
  have hy1 : 2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ ≤
      2 * (η ^ 2 * ‖bs_half - bs‖ ^ 2) + (1 / 2) * ‖bz_half - bz_next‖ ^ 2 := by
    have hy := two_inner_le_young (by norm_num : (0 : ℝ) < 2) (η • (bs_half - bs))
      (bz_half - bz_next)
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hy; linarith
  have hgrad_half : ‖bs_half - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
    have hms := mcegMeanSHalf_eq_agentMean_aggSaddleGrad id gx gy W η K₀ K z₀ t
    have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth vz_half
    simpa only [bs_half, bz_half, vz_half, mcegMeanZHalf_def, hms] using hbase
  have hgrad_curr : ‖bs - globalSaddleGrad gx gy bz‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖vz - replicateLp bz‖ ^ 2 := by
    have hms := mcegMeanS_eq_agentMean_aggSaddleGrad id gx gy W η K₀ K z₀ t
    have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth vz
    simpa only [bs, bz, vz, mcegMeanZ_def, hms] using hbase
  have hbs_diff : ‖bs_half - bs‖ ^ 2 ≤
      3 * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
        L ^ 2 * ‖bz_half - bz‖ ^ 2 +
        L ^ 2 / (m : ℝ) * ‖vz - replicateLp bz‖ ^ 2) := by
    have hsplit : bs_half - bs = (bs_half - globalSaddleGrad gx gy bz_half) +
        (globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz) +
        (globalSaddleGrad gx gy bz - bs) := by abel
    have h3 := hsplit ▸ norm_add_three_sq_le (bs_half - globalSaddleGrad gx gy bz_half)
      (globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz)
      (globalSaddleGrad gx gy bz - bs)
    have hlip : ‖globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz‖ ^ 2 ≤
        L ^ 2 * ‖bz_half - bz‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hsmooth.globalSaddleGrad_lipschitz bz_half bz) 2
    rw [norm_sub_rev (globalSaddleGrad gx gy bz) bs] at h3; linarith
  have h_upper : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ ≤
      ‖bz - zStar‖ ^ 2 - ‖bz_next - zStar‖ ^ 2 - (1 / 2) * ‖bz_half - bz_next‖ ^ 2 -
        (1 - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bz‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖vz - replicateLp bz‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbs_diff (by positivity : 0 ≤ 2 * η ^ 2)
    have hexp : 2 * η ^ 2 * (3 * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
        L ^ 2 * ‖bz_half - bz‖ ^ 2 + L ^ 2 / (m : ℝ) * ‖vz - replicateLp bz‖ ^ 2)) =
        6 * L ^ 2 * η ^ 2 * ‖bz_half - bz‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖vz - replicateLp bz‖ ^ 2) := by ring
    linarith
  have hopt : 0 ≤ ⟪globalSaddleGrad gx gy zStar, bz_half - zStar⟫_ℝ :=
    lem_optimal convex_univ convex_univ ⟨Set.mem_univ _, Set.mem_univ _⟩ hzStar hsmooth
      ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hsm := lem_mm_strongly_monotone hsc hsmooth bz_half zStar
  have hmono : μ * ‖bz_half - zStar‖ ^ 2 ≤ ⟪globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ := by
    rw [inner_sub_left] at hsm; linarith
  have hy2 := two_inner_le_young (by positivity : 0 < 4 / μ)
    (globalSaddleGrad gx gy bz_half - bs_half) (bz_half - zStar)
  have hrev_in : ⟪globalSaddleGrad gx gy bz_half - bs_half, bz_half - zStar⟫_ℝ =
      -⟪bs_half - globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have hy2' : -(4 / μ * ‖bs_half - globalSaddleGrad gx gy bz_half‖ ^ 2 +
        μ / 4 * ‖bz_half - zStar‖ ^ 2) ≤
      2 * ⟪bs_half - globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ := by
    rw [hrev_in, norm_sub_rev (globalSaddleGrad gx gy bz_half) bs_half,
      show (4 / μ)⁻¹ = μ / 4 by field_simp [hμ.ne']] at hy2
    linarith
  have hinner_split : ⟪bs_half, bz_half - zStar⟫_ℝ =
      ⟪globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ +
        ⟪bs_half - globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have htri1 : μ * ‖bz - zStar‖ ^ 2 ≤
      2 * μ * ‖bz_half - bz‖ ^ 2 + 2 * μ * ‖bz_half - zStar‖ ^ 2 := by
    have hsp : bz - zStar = (bz - bz_half) + (bz_half - zStar) := by abel
    have h2 := hsp ▸ norm_add_two_sq_le (bz - bz_half) (bz_half - zStar)
    rw [norm_sub_rev bz bz_half] at h2
    linarith [mul_le_mul_of_nonneg_left h2 hμ.le]
  have htri2 : μ / 4 * ‖bz_half - zStar‖ ^ 2 ≤
      μ / 2 * ‖bz_half - bz‖ ^ 2 + μ / 2 * ‖bz - zStar‖ ^ 2 := by
    have hsp : bz_half - zStar = (bz_half - bz) + (bz - zStar) := by abel
    have h2 := hsp ▸ norm_add_two_sq_le (bz_half - bz) (bz - zStar)
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ μ / 4)]
  have h_lower_raw : μ * ‖bz - zStar‖ ^ 2 - 2 * μ * ‖bz_half - bz‖ ^ 2 -
      4 / μ * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) -
      (μ / 2 * ‖bz_half - bz‖ ^ 2 + μ / 2 * ‖bz - zStar‖ ^ 2) ≤
      2 * ⟪bs_half, bz_half - zStar⟫_ℝ := by
    linarith [mul_le_mul_of_nonneg_left hgrad_half (by positivity : 0 ≤ 4 / μ)]
  have h_lower := mul_le_mul_of_nonneg_left h_lower_raw hη_pos.le
  have h_lower_exp : η * (μ * ‖bz - zStar‖ ^ 2 - 2 * μ * ‖bz_half - bz‖ ^ 2 -
      4 / μ * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) -
      (μ / 2 * ‖bz_half - bz‖ ^ 2 + μ / 2 * ‖bz - zStar‖ ^ 2)) =
      (μ * η / 2) * ‖bz - zStar‖ ^ 2 - (5 * μ * η / 2) * ‖bz_half - bz‖ ^ 2 -
      4 * η / μ * (L ^ 2 / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by ring
  have h_rhs_eq : η * (2 * ⟪bs_half, bz_half - zStar⟫_ℝ) =
      2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ := by ring
  rw [h_lower_exp, h_rhs_eq] at h_lower
  have hcomb : ‖bz_next - zStar‖ ^ 2 ≤ (1 - μ * η / 2) * ‖bz - zStar‖ ^ 2 -
      (1 - 5 * μ * η / 2 - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bz‖ ^ 2 -
      (1 / 2) * ‖bz_half - bz_next‖ ^ 2 +
      (6 * L ^ 2 * η ^ 2 / (m : ℝ) + 4 * η / μ * (L ^ 2 / (m : ℝ))) *
        ‖vz_half - replicateLp bz_half‖ ^ 2 +
      6 * L ^ 2 * η ^ 2 / (m : ℝ) * ‖vz - replicateLp bz‖ ^ 2 := by linarith
  have hcoef : 6 * L ^ 2 * η ^ 2 / (m : ℝ) + 4 * η / μ * (L ^ 2 / (m : ℝ)) =
      2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by
    field_simp [hm_pos.ne', hμ.ne']; ring
  have hstep : 1 - 5 * μ * η / 2 - 6 * L ^ 2 * η ^ 2 = 5 / 6 - 5 * μ * η / 2 := by
    linarith [h6Lη]
  rw [hcoef, hstep] at hcomb
  exact hcomb

/-- Consensus-error corollary of `lem_eg_relation` via `mcegErrVecSq` and any effective
`FastMix` contraction factor `ρ ≥ fastMixBound W K`. -/
theorem lem_eg_relation_errVecSq {L μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) {z₀ zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) (t : ℕ) :
    ‖mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 ≤
      (1 - μ * η / 2) * ‖mcegMeanZ id gx gy W η K₀ K z₀ t - zStar‖ ^ 2 -
        (5 / 6 - 5 * μ * η / 2) *
          ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ t‖ ^ 2 -
        (1 / 2) *
          ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ (t + 1)‖ ^ 2 +
        (4 * L * η * (3 * L * η + 2 * (L / μ)) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2) / (m : ℝ) *
          mcegErrVecSq id gx gy W η K₀ K z₀ t := by
  have hrel := lem_eg_relation hsmooth hsc W hm hη K₀ K (z₀ := z₀) hzStar t
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hdiff := lem_diff_z12b gx gy W hη_pos.le K₀ K hρ z₀ t
  set ez := ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖
  set es := ‖mcegS id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t)‖
  set ez_half :=
    ‖mcegZHalf id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZHalf id gx gy W η K₀ K z₀ t)‖
  have hhalf_sq : ez_half ^ 2 ≤ 2 * ρ ^ 2 * mcegErrVecSq id gx gy W η K₀ K z₀ t := by
    have h1 : ez_half ^ 2 ≤ (ρ * (ez + η * es)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have h2 : (ez + η * es) ^ 2 ≤ 2 * (ez ^ 2 + (η * es) ^ 2) := by
      nlinarith [sq_nonneg (ez - η * es)]
    have h4 : mcegErrVecSq id gx gy W η K₀ K z₀ t = ez ^ 2 + η ^ 2 * es ^ 2 :=
      mcegErrVecSq_def _ _ _ _ _ _ _ _ _
    nlinarith [sq_nonneg ρ]
  have hz_le : ez ^ 2 ≤ mcegErrVecSq id gx gy W η K₀ K z₀ t := by
    have h4 : mcegErrVecSq id gx gy W η K₀ K z₀ t = ez ^ 2 + η ^ 2 * es ^ 2 :=
      mcegErrVecSq_def _ _ _ _ _ _ _ _ _
    linarith [mul_nonneg (sq_nonneg η) (sq_nonneg es)]
  have hc1 : 0 ≤ 2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by positivity
  have hc2 : 0 ≤ 6 * L ^ 2 * η ^ 2 / (m : ℝ) := by positivity
  have ht1 := mul_le_mul_of_nonneg_left hhalf_sq hc1
  have ht2 := mul_le_mul_of_nonneg_left hz_le hc2
  have hcomb : 2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) *
        (2 * ρ ^ 2 * mcegErrVecSq id gx gy W η K₀ K z₀ t) +
      6 * L ^ 2 * η ^ 2 / (m : ℝ) * mcegErrVecSq id gx gy W η K₀ K z₀ t =
      (4 * L * η * (3 * L * η + 2 * (L / μ)) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2) / (m : ℝ) *
        mcegErrVecSq id gx gy W η K₀ K z₀ t := by ring
  linarith

/-- Counterexample to the literal unsquared `- (1 / 2) * ‖bz_{t+1/2} - bz_{t+1}‖` inequality
in Lemma 5.1 (`lem:eg-relation`, `main.tex:585-586`) on `quadSaddle` with `m = 1, n = 1`. -/
theorem erratum_lem_eg_relation_unsquared_counterexample :
    let f : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ x y ↦ quadSaddle x y
    let gx : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ x _ ↦ x
    let gy : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -y
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z₀ : ZPoint ℝ ℝ := WithLp.toLp 2 ((1 / 100 : ℝ), (0 : ℝ))
    let zStar : ZPoint ℝ ℝ := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
    let η : ℝ := (6 * (1 : ℝ))⁻¹
    IsComponentSmooth 1 f gx gy ∧ IsGlobalStronglyConvexConcave 1 f ∧
      Matrix.IsGossipMixing W ∧
      IsSaddlePointOn Set.univ Set.univ (globalObjective f)
        (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 ∧
      ∀ ρ : ℝ, ¬ (‖mcegMeanZ id gx gy W η 1 1 z₀ 1 - zStar‖ ^ 2 ≤
        (1 - 1 * η / 2) * ‖mcegMeanZ id gx gy W η 1 1 z₀ 0 - zStar‖ ^ 2 -
          (5 / 6 - 5 * 1 * η / 2) *
            ‖mcegMeanZHalf id gx gy W η 1 1 z₀ 0 - mcegMeanZ id gx gy W η 1 1 z₀ 0‖ ^ 2 -
          (1 / 2) *
            ‖mcegMeanZHalf id gx gy W η 1 1 z₀ 0 - mcegMeanZ id gx gy W η 1 1 z₀ 1‖ +
          (4 * 1 * η * (3 * 1 * η + 2 * (1 / 1)) * ρ / 1) *
            mcegErrVecSq id gx gy W η 1 1 z₀ 0) := by
  intro f gx gy W z₀ zStar η
  have herr_mm := erratum_lem_mm_unsquared_counterexample
  have hsmooth : IsComponentSmooth 1 f gx gy := herr_mm.1
  have hsc : IsGlobalStronglyConvexConcave 1 f := herr_mm.2.1
  have hglob_f : globalObjective f = quadSaddle := by
    ext x y; simp [globalObjective_apply, localObjective_apply, f]
  have hW : Matrix.IsGossipMixing W := by
    refine ⟨Matrix.PosSemidef.one, ?_, ?_, ?_⟩
    · rw [show (1 - W : Matrix (Fin 1) (Fin 1) ℝ) = 0 by simp [W]]
      exact Matrix.PosSemidef.zero
    · ext i; simp [W]
    · intro v _ i j; rw [Subsingleton.elim i j]
  let _ : Matrix.IsGossipMixing W := hW
  have hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 := by
    rw [hglob_f]; exact isSaddlePointOn_quadSaddle
  refine ⟨hsmooth, hsc, hW, hzStar, fun ρ hle ↦ ?_⟩
  have hagg : ∀ vz : PiLp 2 fun _ : Fin 1 ↦ ZPoint ℝ ℝ, aggSaddleGrad gx gy vz = vz := fun vz ↦ by
    ext i; apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp [gx, gy, aggSaddleGrad_apply, localSaddleGrad_apply, localPartialGradX_apply,
      localPartialGradY_apply, Optimization.saddleGradOp_def]
  have hl2 : gossipLambda2 W = 0 := by
    rw [gossipLambda2_eq_secondLargestEigenvalue (Matrix.IsGossipMixing.isHermitian W),
      Matrix.secondLargestEigenvalue_def]
    simp
  have hfm : ∀ (k : ℕ) (u : PiLp 2 fun _ : Fin 1 ↦ ZPoint ℝ ℝ), fastMix W k u = u := by
    intro k u
    rw [fastMix_def, hl2, Matrix.chebyshevGossipParam_zero]
    have hk : ∀ k' : ℕ, (Matrix.accGossipState W 0 u k').1 = u ∧
        (Matrix.accGossipState W 0 u k').2 = u := fun k' ↦ by
      induction k' with
      | zero => exact ⟨rfl, rfl⟩
      | succ k' ihk =>
        rw [Matrix.accGossipState_succ, ihk.1, ihk.2, add_zero, one_smul, zero_smul, sub_zero]
        refine ⟨rfl, ?_⟩
        ext i; simp [W]
    exact (hk k).2
  have hmean_fin1 : ∀ u : PiLp 2 fun _ : Fin 1 ↦ ZPoint ℝ ℝ, Matrix.agentMean u = u 0 := fun u ↦ by
    simp
  have hz0_val : mcegZ id gx gy W η 1 1 z₀ 0 = replicateLp z₀ := mcegZ_zero _ _ _ _ _ _ _ _
  have hs0_val : mcegS id gx gy W η 1 1 z₀ 0 = replicateLp z₀ := by
    rw [mcegS_zero, hagg, hfm]
  have hzh_val : mcegZHalf id gx gy W η 1 1 z₀ 0 = replicateLp ((5 / 6 : ℝ) • z₀) := by
    rw [mcegZHalf_def, hz0_val, hs0_val, hfm]
    ext i; apply (WithLp.equiv 2 (ℝ × ℝ)).injective; ext <;> simp [η, replicateLp_apply] <;> ring
  have hsh_val : mcegSHalf id gx gy W η 1 1 z₀ 0 = replicateLp ((5 / 6 : ℝ) • z₀) := by
    rw [mcegSHalf_def, hz0_val, hs0_val, hzh_val, hagg, hagg, hfm]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, replicateLp_apply]; abel
  have hz1_val : mcegZ id gx gy W η 1 1 z₀ 1 = replicateLp ((31 / 36 : ℝ) • z₀) := by
    rw [mcegZ_succ, hz0_val, hsh_val, hfm]
    ext i; apply (WithLp.equiv 2 (ℝ × ℝ)).injective; ext <;> simp [η, replicateLp_apply] <;> ring
  have hbz0 : mcegMeanZ id gx gy W η 1 1 z₀ 0 = z₀ := by
    rw [mcegMeanZ_def, hz0_val, hmean_fin1, replicateLp_apply]
  have hbz_half : mcegMeanZHalf id gx gy W η 1 1 z₀ 0 = (5 / 6 : ℝ) • z₀ := by
    rw [mcegMeanZHalf_def, hzh_val, hmean_fin1, replicateLp_apply]
  have hbz1 : mcegMeanZ id gx gy W η 1 1 z₀ 1 = (31 / 36 : ℝ) • z₀ := by
    rw [mcegMeanZ_def, hz1_val, hmean_fin1, replicateLp_apply]
  have herr0 : mcegErrVecSq id gx gy W η 1 1 z₀ 0 = 0 := by
    rw [mcegErrVecSq_def, mcegMeanZ_def, mcegMeanS_def, hz0_val, hs0_val]
    let _ : Nonempty (Fin 1) := ⟨0⟩
    simp
  have hzStar0 : zStar = 0 := by rfl
  have hz0_norm : ‖z₀‖ = 1 / 100 := by
    have hsq : ‖z₀‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z₀]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hn1 : ‖mcegMeanZ id gx gy W η 1 1 z₀ 1 - zStar‖ = 31 / 3600 := by
    rw [hbz1, hzStar0, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hz0_norm]; norm_num
  have hn0 : ‖mcegMeanZ id gx gy W η 1 1 z₀ 0 - zStar‖ = 1 / 100 := by
    rw [hbz0, hzStar0, sub_zero, hz0_norm]
  have hnh0 : ‖mcegMeanZHalf id gx gy W η 1 1 z₀ 0 - mcegMeanZ id gx gy W η 1 1 z₀ 0‖ =
      1 / 600 := by
    rw [hbz_half, hbz0, show (5 / 6 : ℝ) • z₀ - z₀ = (-1 / 6 : ℝ) • z₀ by module, norm_smul,
      show ‖(-1 / 6 : ℝ)‖ = 1 / 6 by norm_num, hz0_norm]; norm_num
  have hnh1 : ‖mcegMeanZHalf id gx gy W η 1 1 z₀ 0 - mcegMeanZ id gx gy W η 1 1 z₀ 1‖ =
      1 / 3600 := by
    rw [hbz_half, hbz1, show (5 / 6 : ℝ) • z₀ - (31 / 36 : ℝ) • z₀ = (-1 / 36 : ℝ) • z₀ by module,
      norm_smul, show ‖(-1 / 36 : ℝ)‖ = 1 / 36 by norm_num, hz0_norm]; norm_num
  rw [hn1, hn0, hnh0, hnh1, herr0] at hle
  norm_num [η] at hle

private lemma sq_three_sum_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma sq_two_sum_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma lem_errorb_scalar {ez s ez_half s_half ez_next s_next d1 d2 rm m ρ : ℝ}
    (hez : 0 ≤ ez) (hs : 0 ≤ s) (hd1 : 0 ≤ d1) (hrm : 0 ≤ rm)
    (hez_next : 0 ≤ ez_next) (hs_next : 0 ≤ s_next)
    (hrm2 : rm ^ 2 = m) (hm0 : 0 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h1 : ez_half ≤ ρ * (ez + s))
    (h2 : s_half ≤ ρ * (1 / 6 * ez + 1 / 6 * ez_half + s + 1 / 6 * (rm * d1)))
    (h3 : ez_next ≤ ρ * (ez + s_half))
    (h4 : s_next ≤ ρ * (s + 1 / 6 * (ez_next + 2 * ez_half + ez) + 1 / 6 * (rm * d2 + rm * d1))) :
    ez_next ^ 2 + s_next ^ 2 ≤
      52 * ρ ^ 2 * (ez ^ 2 + s ^ 2) + 2 * ρ ^ 2 * m * (d2 ^ 2 + d1 ^ 2) := by
  have hez_half1 : ez_half ≤ ez + s := h1.trans (mul_le_of_le_one_left (by positivity) hρ1)
  have hs_half_b : s_half ≤ ρ * (1 / 3 * ez + 7 / 6 * s + 1 / 6 * (rm * d1)) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hρ0)
  have hs_half1 : s_half ≤ 1 / 3 * ez + 7 / 6 * s + 1 / 6 * (rm * d1) :=
    hs_half_b.trans (mul_le_of_le_one_left (by positivity) hρ1)
  have hez_next_b : ez_next ≤ ρ * (4 / 3 * ez + 7 / 6 * s + 1 / 6 * (rm * d1)) :=
    h3.trans (mul_le_mul_of_nonneg_left (by linarith) hρ0)
  have hez_next1 : ez_next ≤ 4 / 3 * ez + 7 / 6 * s + 1 / 6 * (rm * d1) :=
    hez_next_b.trans (mul_le_of_le_one_left (by positivity) hρ1)
  have hez_next_sq : ez_next ^ 2 ≤
      ρ ^ 2 * (16 / 3 * ez ^ 2 + 49 / 12 * s ^ 2 + 1 / 12 * m * d1 ^ 2) := by
    have hsq := pow_le_pow_left₀ hez_next hez_next_b 2
    rw [mul_pow] at hsq
    have h3t := sq_three_sum_le (4 / 3 * ez) (7 / 6 * s) (1 / 6 * (rm * d1))
    refine (hsq.trans (mul_le_mul_of_nonneg_left h3t (sq_nonneg ρ))).trans_eq ?_
    calc ρ ^ 2 * (3 * ((4 / 3 * ez) ^ 2 + (7 / 6 * s) ^ 2 + (1 / 6 * (rm * d1)) ^ 2))
        = ρ ^ 2 * (16 / 3 * ez ^ 2 + 49 / 12 * s ^ 2 + 1 / 12 * (rm ^ 2) * d1 ^ 2) := by ring
      _ = ρ ^ 2 * (16 / 3 * ez ^ 2 + 49 / 12 * s ^ 2 + 1 / 12 * m * d1 ^ 2) := by rw [hrm2]
  have hs_next_b : s_next ≤
      ρ * (13 / 18 * ez + 55 / 36 * s + (7 / 36 * (rm * d1) + 1 / 6 * (rm * d2))) :=
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) hρ0)
  have hs_next_sq : s_next ^ 2 ≤
      ρ ^ 2 * (169 / 108 * ez ^ 2 + 3025 / 432 * s ^ 2 +
        49 / 216 * m * d1 ^ 2 + 1 / 6 * m * d2 ^ 2) := by
    have hsq := pow_le_pow_left₀ hs_next hs_next_b 2
    rw [mul_pow] at hsq
    have h3t := sq_three_sum_le (13 / 18 * ez) (55 / 36 * s)
      (7 / 36 * (rm * d1) + 1 / 6 * (rm * d2))
    have h2t := sq_two_sum_le (7 / 36 * (rm * d1)) (1 / 6 * (rm * d2))
    have hcomb : (13 / 18 * ez + 55 / 36 * s + (7 / 36 * (rm * d1) + 1 / 6 * (rm * d2))) ^ 2 ≤
        3 * ((13 / 18 * ez) ^ 2 + (55 / 36 * s) ^ 2 +
          2 * ((7 / 36 * (rm * d1)) ^ 2 + (1 / 6 * (rm * d2)) ^ 2)) := by linarith
    refine (hsq.trans (mul_le_mul_of_nonneg_left hcomb (sq_nonneg ρ))).trans_eq ?_
    calc ρ ^ 2 * (3 * ((13 / 18 * ez) ^ 2 + (55 / 36 * s) ^ 2 +
            2 * ((7 / 36 * (rm * d1)) ^ 2 + (1 / 6 * (rm * d2)) ^ 2)))
        = ρ ^ 2 * (169 / 108 * ez ^ 2 + 3025 / 432 * s ^ 2 +
            49 / 216 * (rm ^ 2) * d1 ^ 2 + 1 / 6 * (rm ^ 2) * d2 ^ 2) := by ring
      _ = ρ ^ 2 * (169 / 108 * ez ^ 2 + 3025 / 432 * s ^ 2 +
            49 / 216 * m * d1 ^ 2 + 1 / 6 * m * d2 ^ 2) := by rw [hrm2]
  have hsum : 16 / 3 * ez ^ 2 + 49 / 12 * s ^ 2 + 1 / 12 * m * d1 ^ 2 +
      (169 / 108 * ez ^ 2 + 3025 / 432 * s ^ 2 + 49 / 216 * m * d1 ^ 2 + 1 / 6 * m * d2 ^ 2) ≤
      52 * (ez ^ 2 + s ^ 2) + 2 * m * (d2 ^ 2 + d1 ^ 2) := by
    have hmd1 : 0 ≤ m * d1 ^ 2 := mul_nonneg hm0 (sq_nonneg d1)
    have hmd2 : 0 ≤ m * d2 ^ 2 := mul_nonneg hm0 (sq_nonneg d2)
    linarith [sq_nonneg ez, sq_nonneg s]
  linarith [hez_next_sq, hs_next_sq, mul_le_mul_of_nonneg_left hsum (sq_nonneg ρ)]

/-- Unconstrained consensus error recursion (`lem:errorb`): for `η = (6L)⁻¹` and effective
`FastMix` contraction `ρ ≤ 1`,
`vone^T hr_{t+1}^2 ≤ 52 * ρ^2 * vone^T hr_t^2 + 2 * ρ^2 * m * hdelta_t`. -/
theorem lem_errorb {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {η : ℝ} (hη : η = (6 * L)⁻¹)
    (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ) (hρ1 : ρ ≤ 1)
    (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegErrVecSq id gx gy W η K₀ K z₀ (t + 1) ≤
      52 * ρ ^ 2 * mcegErrVecSq id gx gy W η K₀ K z₀ t +
        2 * ρ ^ 2 * (m : ℝ) * mcegDeltaHat id gx gy W η K₀ K z₀ t := by
  have hL : 0 < L := hsmooth.pos
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hLη : η * L = 1 / 6 := by rw [hη]; field_simp [hL.ne']
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set ez := ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖
  set es := ‖mcegS id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t)‖
  set ez_half :=
    ‖mcegZHalf id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZHalf id gx gy W η K₀ K z₀ t)‖
  set es_half :=
    ‖mcegSHalf id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t)‖
  set ez_next := ‖mcegZ id gx gy W η K₀ K z₀ (t + 1) -
    replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ (t + 1))‖
  set es_next := ‖mcegS id gx gy W η K₀ K z₀ (t + 1) -
    replicateLp (mcegMeanS id gx gy W η K₀ K z₀ (t + 1))‖
  set d1 := ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ t‖
  set d2 := ‖mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) - mcegMeanZHalf id gx gy W η K₀ K z₀ t‖
  set rm := Real.sqrt m
  have h1 : ez_half ≤ ρ * (ez + η * es) := lem_diff_z12b gx gy W hη_pos.le K₀ K hρ z₀ t
  have h2_raw : η * es_half ≤ η * (ρ * (L * ez + L * ez_half + es + L * rm * d1)) :=
    mul_le_mul_of_nonneg_left (lem_errs12b id hsmooth W η K₀ K hρ z₀ t) hη_pos.le
  have h3 : ez_next ≤ ρ * (ez + η * es_half) := lem_diff_z11b gx gy W hη_pos.le K₀ K hρ z₀ t
  have h4_raw : η * es_next ≤ η * (ρ * es + ρ * L * (ez_next + 2 * ez_half + ez) +
      ρ * L * (rm * d2 + rm * d1)) :=
    mul_le_mul_of_nonneg_left (lem_err_sb id hsmooth W η K₀ K hρ z₀ t) hη_pos.le
  have h2' : η * es_half ≤ ρ * (1 / 6 * ez + 1 / 6 * ez_half + η * es + 1 / 6 * (rm * d1)) := by
    refine h2_raw.trans_eq ?_
    calc η * (ρ * (L * ez + L * ez_half + es + L * rm * d1))
        = ρ * ((η * L) * ez + (η * L) * ez_half + η * es + (η * L) * (rm * d1)) := by ring
      _ = ρ * (1 / 6 * ez + 1 / 6 * ez_half + η * es + 1 / 6 * (rm * d1)) := by rw [hLη]
  have h4' : η * es_next ≤ ρ * (η * es + 1 / 6 * (ez_next + 2 * ez_half + ez) +
      1 / 6 * (rm * d2 + rm * d1)) := by
    refine h4_raw.trans_eq ?_
    calc η * (ρ * es + ρ * L * (ez_next + 2 * ez_half + ez) + ρ * L * (rm * d2 + rm * d1))
        = ρ * (η * es + (η * L) * (ez_next + 2 * ez_half + ez) +
            (η * L) * (rm * d2 + rm * d1)) := by ring
      _ = ρ * (η * es + 1 / 6 * (ez_next + 2 * ez_half + ez) + 1 / 6 * (rm * d2 + rm * d1)) := by
          rw [hLη]
  have hsc := lem_errorb_scalar (norm_nonneg _) (mul_nonneg hη_pos.le (norm_nonneg _))
    (norm_nonneg _) (Real.sqrt_nonneg m) (norm_nonneg _) (mul_nonneg hη_pos.le (norm_nonneg _))
    (Real.sq_sqrt hm0) hm0 hρ0 hρ1 h1 h2' h3 h4'
  have herr_next : mcegErrVecSq id gx gy W η K₀ K z₀ (t + 1) = ez_next ^ 2 + (η * es_next) ^ 2 := by
    rw [mcegErrVecSq_def]; ring
  have herr_curr : mcegErrVecSq id gx gy W η K₀ K z₀ t = ez ^ 2 + (η * es) ^ 2 := by
    rw [mcegErrVecSq_def]; ring
  have hdelta : mcegDeltaHat id gx gy W η K₀ K z₀ t = d2 ^ 2 + d1 ^ 2 :=
    mcegDeltaHat_def _ _ _ _ _ _ _ _ _
  rw [herr_next, herr_curr, hdelta]
  exact hsc

/-- Target `FastMix` contraction threshold `\tilde\delta` for unconstrained `MC-EG`
(`main.tex:607-610`). -/
noncomputable def mcegDeltaTilde (L μ : ℝ) : ℝ :=
  min (1 / 2) (min (Real.sqrt ((5 / 6 - 5 * μ * (6 * L)⁻¹ / 2) / 2))
    (3 * (2 - μ * (6 * L)⁻¹) / (2 * (4 * (L / μ) + 157))))

theorem mcegDeltaTilde_def (L μ : ℝ) :
    mcegDeltaTilde L μ =
      min (1 / 2) (min (Real.sqrt ((5 / 6 - 5 * μ * (6 * L)⁻¹ / 2) / 2))
        (3 * (2 - μ * (6 * L)⁻¹) / (2 * (4 * (L / μ) + 157)))) := by rfl

theorem mcegDeltaTilde_pos {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 < mcegDeltaTilde L μ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hμη : μ * (6 * L)⁻¹ ≤ 1 / 6 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hκ : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  rw [mcegDeltaTilde_def]
  exact lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr (by linarith))
    (div_pos (by linarith) (by linarith)))

/-- Explicit inner `FastMix` round count `K = ⌈4 √χ log(√14 / mcegDeltaTilde L μ)⌉` for
unconstrained `MC-EG`, achieving `O(√χ log κ)` rounds per step. -/
noncomputable def mcegUnconstrainedK (W : Matrix (Fin m) (Fin m) ℝ) (L μ : ℝ) : ℕ :=
  Nat.ceil (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / mcegDeltaTilde L μ))

theorem mcegUnconstrainedK_def (W : Matrix (Fin m) (Fin m) ℝ) (L μ : ℝ) :
    mcegUnconstrainedK W L μ =
      Nat.ceil (4 * Real.sqrt (gossipChi W) *
        Real.log (Real.sqrt 14 / mcegDeltaTilde L μ)) := by rfl

theorem fastMixBound_mcegUnconstrainedK_le (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    fastMixBound W (mcegUnconstrainedK W L μ) ≤ mcegDeltaTilde L μ :=
  fastMixBound_le_of_ceil W (mcegDeltaTilde_pos hμ hμL) (by rw [mcegUnconstrainedK_def])

/-- Unconstrained Lyapunov contraction (`lem:deg-unconstrained`): whenever `K` achieves
`fastMixBound W K ≤ mcegDeltaTilde L μ` (in particular for `K = mcegUnconstrainedK W L μ`),
`‖bz_{t+1} - zStar‖ ^ 2 + m⁻¹ * mcegErrVecSq (t + 1) ≤
(1 - (12 κ)⁻¹) * (‖bz_t - zStar‖ ^ 2 + m⁻¹ * mcegErrVecSq t)`. -/
theorem lem_deg_unconstrained [Nontrivial (ZPoint E₁ E₂)] {L μ : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (hsc : IsGlobalStronglyConvexConcave μ f) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n) {η : ℝ} (hη : η = (6 * L)⁻¹)
    (K₀ K : ℕ) (hK : fastMixBound W K ≤ mcegDeltaTilde L μ) {z₀ zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) (t : ℕ) :
    ‖mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 +
        (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ (t + 1) ≤
      (1 - (12 * (L / μ))⁻¹) *
        (‖mcegMeanZ id gx gy W η K₀ K z₀ t - zStar‖ ^ 2 +
          (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ t) := by
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set ρ := mcegDeltaTilde L μ
  have hρ0 : 0 < ρ := mcegDeltaTilde_pos hμ hμL
  have hρ_half : ρ ≤ 1 / 2 := by
    rw [show ρ = mcegDeltaTilde L μ from rfl, mcegDeltaTilde_def]
    exact min_le_left _ _
  have hρ1 : ρ ≤ 1 := hρ_half.trans (by norm_num)
  have hLη : L * η = 1 / 6 := by rw [hη]; field_simp [hL.ne']
  have hμη_eq : μ * η = (6 * (L / μ))⁻¹ := by rw [hη]; field_simp [hL.ne', hμ.ne']
  have hμη_le : μ * η ≤ 1 / 6 := by
    rw [hη, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρ_mid : 2 * ρ ^ 2 ≤ 5 / 6 - 5 * μ * η / 2 := by
    have hle : ρ ≤ Real.sqrt ((5 / 6 - 5 * μ * (6 * L)⁻¹ / 2) / 2) := by
      rw [show ρ = mcegDeltaTilde L μ from rfl, mcegDeltaTilde_def]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [← hη] at hle
    have hsq := pow_le_pow_left₀ hρ0.le hle 2
    rw [Real.sq_sqrt (by linarith)] at hsq; linarith
  have hρ_step : 2 * ρ ^ 2 ≤ 1 / 2 := by nlinarith [hρ_half, hρ0]
  have hρ_err : (4 * L * η * (3 * L * η + 2 * (L / μ)) + 52) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2 ≤
      1 - μ * η / 2 := by
    have hle : ρ ≤ 3 * (2 - μ * (6 * L)⁻¹) / (2 * (4 * (L / μ) + 157)) := by
      rw [show ρ = mcegDeltaTilde L μ from rfl, mcegDeltaTilde_def]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [← hη] at hle
    have hκ : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    have h_alg1 : (4 * L * η * (3 * L * η + 2 * (L / μ)) + 52) * ρ ^ 2 =
        ((4 * (L / μ) + 157) / 3) * ρ ^ 2 := by
      calc (4 * L * η * (3 * L * η + 2 * (L / μ)) + 52) * ρ ^ 2
          = (4 * (L * η) * (3 * (L * η) + 2 * (L / μ)) + 52) * ρ ^ 2 := by ring
        _ = ((4 * (L / μ) + 157) / 3) * ρ ^ 2 := by rw [hLη]; ring
    have h_alg2 : 6 * L ^ 2 * η ^ 2 = 1 / 6 := by
      rw [show 6 * L ^ 2 * η ^ 2 = 6 * (L * η) ^ 2 by ring, hLη]; norm_num
    have hρ2_le : ρ ^ 2 ≤ ρ / 2 := by nlinarith [hρ_half, hρ0]
    have h_lin : ((4 * (L / μ) + 157) / 3) * (ρ / 2) ≤ (2 - μ * η) / 4 := by
      have hpos : 0 < 4 * (L / μ) + 157 := by linarith
      have hm := mul_le_mul_of_nonneg_left hle hpos.le
      have hcancel : (4 * (L / μ) + 157) * (3 * (2 - μ * η) / (2 * (4 * (L / μ) + 157))) =
          3 * (2 - μ * η) / 2 := by field_simp [hpos.ne']
      rw [hcancel] at hm; linarith
    have h_quad : ((4 * (L / μ) + 157) / 3) * ρ ^ 2 ≤ (2 - μ * η) / 4 :=
      (mul_le_mul_of_nonneg_left hρ2_le (by linarith)).trans h_lin
    linarith [h_alg1, h_alg2, h_quad, hμη_le]
  have hrel := lem_eg_relation_errVecSq hsmooth hsc W hm hη K₀ K hK (z₀ := z₀) hzStar t
  have herr := mul_le_mul_of_nonneg_left (lem_errorb hsmooth W hη K₀ K hK hρ1 z₀ t)
    (inv_nonneg.mpr hm_pos.le)
  set d1 := ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ t‖
  set d2 := ‖mcegMeanZHalf id gx gy W η K₀ K z₀ t - mcegMeanZ id gx gy W η K₀ K z₀ (t + 1)‖
  set e_curr := mcegErrVecSq id gx gy W η K₀ K z₀ t
  have herr' : (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ (t + 1) ≤
      52 * ρ ^ 2 / (m : ℝ) * e_curr + 2 * ρ ^ 2 * (d2 ^ 2 + d1 ^ 2) := by
    refine herr.trans_eq ?_
    rw [mcegDeltaHat_def, norm_sub_rev (mcegMeanZ id gx gy W η K₀ K z₀ (t + 1))]
    change (m : ℝ)⁻¹ * (52 * ρ ^ 2 * e_curr + 2 * ρ ^ 2 * (m : ℝ) * (d2 ^ 2 + d1 ^ 2)) = _
    field_simp [hm_pos.ne']
  have he_nn : 0 ≤ e_curr := by
    change 0 ≤ mcegErrVecSq id gx gy W η K₀ K z₀ t
    rw [mcegErrVecSq_def]; positivity
  have herr_bound : ((4 * L * η * (3 * L * η + 2 * (L / μ)) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2) /
        (m : ℝ) + 52 * ρ ^ 2 / (m : ℝ)) * e_curr ≤
      (1 - μ * η / 2) * ((m : ℝ)⁻¹ * e_curr) := by
    have hid : (4 * L * η * (3 * L * η + 2 * (L / μ)) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2) / (m : ℝ) +
        52 * ρ ^ 2 / (m : ℝ) =
        ((4 * L * η * (3 * L * η + 2 * (L / μ)) + 52) * ρ ^ 2 + 6 * L ^ 2 * η ^ 2) *
          (m : ℝ)⁻¹ := by ring
    rw [hid, mul_assoc]
    exact mul_le_mul_of_nonneg_right hρ_err (mul_nonneg (inv_nonneg.mpr hm_pos.le) he_nn)
  have hrate : 1 - μ * η / 2 = 1 - (12 * (L / μ))⁻¹ := by rw [hμη_eq]; ring
  have hd1_nn : 0 ≤ (5 / 6 - 5 * μ * η / 2 - 2 * ρ ^ 2) * d1 ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg d1)
  have hd2_nn : 0 ≤ (1 / 2 - 2 * ρ ^ 2) * d2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg d2)
  rw [← hrate]; linarith

/-- Initial `FastMix` round count `K₀` ensuring `m⁻¹ * mcegErrVecSq 0 ≤ ε` for unconstrained
`MC-EG`. -/
noncomputable def mcegUnconstrainedK₀ (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (z₀ : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
      (6 * L * Real.sqrt ((m : ℝ) * ε))))

theorem mcegUnconstrainedK₀_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (z₀ : ZPoint E₁ E₂) (ε : ℝ) :
    mcegUnconstrainedK₀ gx gy W L z₀ ε =
      (let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
       Nat.ceil (4 * Real.sqrt (gossipChi W) *
         Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
           (6 * L * Real.sqrt ((m : ℝ) * ε))))) := by rfl

end UnconstrainedConvergence

section UnconstrainedOuterIter

/-- Outer iteration count `T = ⌈12 κ log(‖z₀ - zStar‖ ^ 2 / ε + 1)⌉` for unconstrained `MC-EG`. -/
noncomputable def mcegUnconstrainedT {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  Nat.ceil (12 * (L / μ) * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1))

theorem mcegUnconstrainedT_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcegUnconstrainedT L μ z₀ zStar ε =
      Nat.ceil (12 * (L / μ) * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1)) := by rfl

end UnconstrainedOuterIter

section UnconstrainedMainTheorem

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Main unconstrained convergence and complexity theorem for Algorithm 3 (`MC-EG`,
`thm:eg-unconstrained`): achieves `‖bz_T - zStar‖ ^ 2 ≤ ε` with `O(κ n log(1/ε))` SFO calls per
agent and `O(κ √χ log κ log(1/ε))` communication rounds. -/
theorem thm_eg_unconstrained [Nontrivial (ZPoint E₁ E₂)] {L μ ε : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (hsc : IsGlobalStronglyConvexConcave μ f) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n) (hε : 0 < ε)
    {z₀ zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let η := (6 * L)⁻¹
    let K := mcegUnconstrainedK W L μ
    let K₀ := mcegUnconstrainedK₀ gx gy W L z₀ ε
    let T := mcegUnconstrainedT L μ z₀ zStar ε
    let κ := L / μ
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    ‖mcegMeanZ id gx gy W η K₀ K z₀ T - zStar‖ ^ 2 ≤ ε ∧
      (mcegSfoCallsPerAgent n T : ℝ) ≤
        24 * κ * (n : ℝ) * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 * (n : ℝ) ∧
      (mcegCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) *
          max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
            (6 * L * Real.sqrt ((m : ℝ) * ε)))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) *
          Real.log (Real.sqrt 14 / mcegDeltaTilde L μ) + 1) *
          (12 * κ * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) := by
  intro η K K₀ T κ g₀
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hκ1 : 1 ≤ κ := (one_le_div hμ).mpr hμL
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hK_bound : fastMixBound W K ≤ mcegDeltaTilde L μ :=
    fastMixBound_mcegUnconstrainedK_le W hμ hμL
  have herr0_le : (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0 ≤ ε := by
    have hz_err0 : ‖mcegZ id gx gy W η K₀ K z₀ 0 -
        replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ 0)‖ = 0 := by
      rw [mcegMeanZ_zero hm, mcegZ_zero, sub_self, norm_zero]
    have hs_mean0 : mcegMeanS id gx gy W η K₀ K z₀ 0 = Matrix.agentMean g₀ := by
      rw [mcegMeanS_def, mcegS_zero, agentMean_fastMix]
    have hs_norm0 : ‖mcegS id gx gy W η K₀ K z₀ 0 -
        replicateLp (mcegMeanS id gx gy W η K₀ K z₀ 0)‖ ≤
        6 * L * Real.sqrt ((m : ℝ) * ε) := by
      rw [mcegS_zero, hs_mean0]
      by_cases hg0 : ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0
      · have hle := (lem_fm W K₀ g₀).2
        rw [hg0, mul_zero] at hle
        exact hle.trans (by positivity)
      · have hg_pos : 0 < ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
        set ρ₀ := 6 * L * Real.sqrt ((m : ℝ) * ε) / ‖g₀ - replicateLp (Matrix.agentMean g₀)‖
        have hρ₀_pos : 0 < ρ₀ := by positivity
        have hK₀_ge : Nat.ceil (4 * Real.sqrt (gossipChi W) *
            Real.log (Real.sqrt 14 / ρ₀)) ≤ K₀ := by
          have hdiv : Real.sqrt 14 / ρ₀ =
              Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
                (6 * L * Real.sqrt ((m : ℝ) * ε)) := by
            simp only [ρ₀]; field_simp [hg_pos.ne', hL.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
          rw [hdiv]; exact le_of_eq (mcegUnconstrainedK₀_def gx gy W L z₀ ε).symm
        have hfm := norm_fastMix_sub_replicateLp_le W K₀
          (fastMixBound_le_of_ceil W hρ₀_pos hK₀_ge) g₀
        have hcancel : ρ₀ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ =
            6 * L * Real.sqrt ((m : ℝ) * ε) := div_mul_cancel₀ _ hg_pos.ne'
        rwa [hcancel] at hfm
    have hsq : ‖mcegS id gx gy W η K₀ K z₀ 0 -
        replicateLp (mcegMeanS id gx gy W η K₀ K z₀ 0)‖ ^ 2 ≤
        36 * L ^ 2 * ((m : ℝ) * ε) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hs_norm0 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [mcegErrVecSq_def, hz_err0]
    calc (m : ℝ)⁻¹ * (0 ^ 2 + η ^ 2 * ‖mcegS id gx gy W η K₀ K z₀ 0 -
            replicateLp (mcegMeanS id gx gy W η K₀ K z₀ 0)‖ ^ 2)
        ≤ (m : ℝ)⁻¹ * (0 ^ 2 + η ^ 2 * (36 * L ^ 2 * ((m : ℝ) * ε))) := by gcongr
      _ = ε := by simp only [η]; field_simp [hm_pos.ne', hL.ne']; ring
  have hrate0 : 0 ≤ 1 - (12 * κ)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 12 * κ)]
  have hlyap : ∀ t : ℕ,
      ‖mcegMeanZ id gx gy W η K₀ K z₀ t - zStar‖ ^ 2 +
        (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ t ≤
      (1 - (12 * κ)⁻¹) ^ t *
        (‖mcegMeanZ id gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 +
          (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep := lem_deg_unconstrained hsmooth hsc W hm hn (rfl : η = (6 * L)⁻¹)
        K₀ K hK_bound (z₀ := z₀) hzStar t
      have hmul := mul_le_mul_of_nonneg_left iht hrate0
      linarith [show (1 - (12 * κ)⁻¹) ^ (t + 1) *
          (‖mcegMeanZ id gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 +
            (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0) =
          (1 - (12 * κ)⁻¹) * ((1 - (12 * κ)⁻¹) ^ t *
            (‖mcegMeanZ id gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 +
              (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0)) by ring]
  have hconv : ‖mcegMeanZ id gx gy W η K₀ K z₀ T - zStar‖ ^ 2 ≤ ε := by
    have hT_real : 12 * κ * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) ≤ (T : ℝ) := by
      rw [show T = mcegUnconstrainedT L μ z₀ zStar ε from rfl, mcegUnconstrainedT_def]
      exact Nat.le_ceil _
    have hlog_le : Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) ≤ (T : ℝ) * (12 * κ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 12 * κ)]; linarith
    have hpow_exp : (1 - (12 * κ)⁻¹) ^ T ≤ (‖z₀ - zStar‖ ^ 2 / ε + 1)⁻¹ := by
      have hexp1 : 1 - (12 * κ)⁻¹ ≤ Real.exp (-(12 * κ)⁻¹) := by
        linarith [Real.add_one_le_exp (-(12 * κ)⁻¹)]
      calc (1 - (12 * κ)⁻¹) ^ T ≤ (Real.exp (-(12 * κ)⁻¹)) ^ T := pow_le_pow_left₀ hrate0 hexp1 T
        _ = Real.exp (-(T : ℝ) * (12 * κ)⁻¹) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = (‖z₀ - zStar‖ ^ 2 / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hinit : ‖mcegMeanZ id gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 +
        (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0 ≤ ‖z₀ - zStar‖ ^ 2 + ε := by
      rw [mcegMeanZ_zero hm]; linarith
    have herrT_nn : 0 ≤ (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ T := by
      rw [mcegErrVecSq_def]; positivity
    have hinit_nn : 0 ≤ ‖mcegMeanZ id gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 +
        (m : ℝ)⁻¹ * mcegErrVecSq id gx gy W η K₀ K z₀ 0 := by
      rw [mcegErrVecSq_def]; positivity
    have hstep1 := (le_add_of_nonneg_right herrT_nn).trans (hlyap T)
    have hstep2 := hstep1.trans (mul_le_mul hpow_exp hinit hinit_nn (by positivity))
    have hcancel : (‖z₀ - zStar‖ ^ 2 / ε + 1)⁻¹ * (‖z₀ - zStar‖ ^ 2 + ε) = ε := by
      field_simp [hε.ne']
    rwa [hcancel] at hstep2
  have hlogT_nn : 0 ≤ Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hT_lt : (T : ℝ) ≤ 12 * κ * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 1 := by
    rw [show T = mcegUnconstrainedT L μ z₀ zStar ε from rfl, mcegUnconstrainedT_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : (mcegSfoCallsPerAgent n T : ℝ) ≤
      24 * κ * (n : ℝ) * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 * (n : ℝ) := by
    rw [mcegSfoCallsPerAgent_def]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n, hT_lt]
  have hcomm : (mcegCommRounds K₀ K T : ℝ) ≤
      (4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
          (6 * L * Real.sqrt ((m : ℝ) * ε)))) + 1) +
      4 * (4 * Real.sqrt (gossipChi W) *
        Real.log (Real.sqrt 14 / mcegDeltaTilde L μ) + 1) *
        (12 * κ * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) := by
    have hδ_le : mcegDeltaTilde L μ ≤ 1 / 2 := by rw [mcegDeltaTilde_def]; exact min_le_left _ _
    have hδ_pos : 0 < mcegDeltaTilde L μ := mcegDeltaTilde_pos hμ hμL
    have hs14_ge : (1 : ℝ) ≤ Real.sqrt 14 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hlogK_nn : 0 ≤ Real.log (Real.sqrt 14 / mcegDeltaTilde L μ) := by
      refine Real.log_nonneg ?_; rw [one_le_div hδ_pos]; linarith
    have hK_lt : (K : ℝ) ≤
        4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / mcegDeltaTilde L μ) + 1 := by
      rw [show K = mcegUnconstrainedK W L μ from rfl, mcegUnconstrainedK_def]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hK₀_le_max : K₀ ≤ Nat.ceil (4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
          (6 * L * Real.sqrt ((m : ℝ) * ε))))) := by
      rw [show K₀ = mcegUnconstrainedK₀ gx gy W L z₀ ε from rfl, mcegUnconstrainedK₀_def]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hK₀_lt : (K₀ : ℝ) ≤ 4 * Real.sqrt (gossipChi W) *
        max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
          (6 * L * Real.sqrt ((m : ℝ) * ε)))) + 1 :=
      (Nat.cast_le.mpr hK₀_le_max).trans
        (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (le_max_left _ _))).le
    rw [mcegCommRounds_def]; push_cast
    have hKT : (K : ℝ) * (T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / mcegDeltaTilde L μ) + 1) *
        (12 * κ * Real.log (‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) :=
      mul_le_mul hK_lt hT_lt (Nat.cast_nonneg T) (by positivity)
    linarith
  exact ⟨hconv, hsfo, hcomm⟩

end UnconstrainedMainTheorem

end Papers.arxiv_2202_00509
