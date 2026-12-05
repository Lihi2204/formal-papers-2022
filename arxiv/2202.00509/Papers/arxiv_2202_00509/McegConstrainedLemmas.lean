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

/-!
# Constrained Convergence Analysis of Multi-Consensus Extragradient (`MC-EG`)

Section 5.2 and Appendix D.5–D.6 constrained strongly-convex-strongly-concave and convex-concave
convergence theory for Algorithm 3 (`MC-EG`, `\label{alg:deg}`) of Luo and Ye, "Decentralized
Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`), including:

* Projection-perturbation decomposition (`mcegProjDeltaHalf`, `mcegProjDeltaFull`, `mcegZetaHat`,
  `mcegC1Hat`) and constrained one-step descent (`lem_rel_constrainedb`,
  `\label{lem:rel-constrainedb}`).
* Counterexample to the unscaled initialization condition in `\label{lem:eg-err}`
  (`erratum_lem_eg_err_init_counterexample`) and repaired uniform consensus invariant
  (`lem_eg_err`).
* Uniform perturbation upper bound (`lem_hzeta`, `\label{lem:hzeta}`).
* Main constrained strongly-convex-strongly-concave complexity theorem
  (`thm_eg_scsc_constrained`, `\label{thm:eg-scsc-constarined}`).
* Main constrained convex-concave ergodic saddle-gap complexity theorem
  (`thm_eg_cc_constrained`, `\label{thm:eg-cc-constrained}`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

section ConstrainedDefs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Midpoint projection-averaging discrepancy
`\hat\Delta_t = bz_{t+1/2} - P_Z(bz_t - η • bs_t)` (`appendix.tex:1499`). -/
noncomputable def mcegProjDeltaHalf (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ :=
  let P := projZ Z hZne hZcomp hZconv
  mcegMeanZHalf P gx gy W η K₀ K z₀ t -
    P (mcegMeanZ P gx gy W η K₀ K z₀ t - η • mcegMeanS P gx gy W η K₀ K z₀ t)

theorem mcegProjDeltaHalf_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegProjDeltaHalf Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t =
      (let P := projZ Z hZne hZcomp hZconv
       mcegMeanZHalf P gx gy W η K₀ K z₀ t -
         P (mcegMeanZ P gx gy W η K₀ K z₀ t - η • mcegMeanS P gx gy W η K₀ K z₀ t)) := by rfl

/-- Full-step projection-averaging discrepancy
`\hat\Delta_{t+1/2} = bz_{t+1} - P_Z(bz_t - η • bs_{t+1/2})` (`appendix.tex:1507`). -/
noncomputable def mcegProjDeltaFull (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ :=
  let P := projZ Z hZne hZcomp hZconv
  mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) -
    P (mcegMeanZ P gx gy W η K₀ K z₀ t - η • mcegMeanSHalf P gx gy W η K₀ K z₀ t)

theorem mcegProjDeltaFull_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegProjDeltaFull Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t =
      (let P := projZ Z hZne hZcomp hZconv
       mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) -
         P (mcegMeanZ P gx gy W η K₀ K z₀ t - η • mcegMeanSHalf P gx gy W η K₀ K z₀ t)) := by rfl

/-- Per-step constrained perturbation residual `\hat\zeta_t` (`appendix.tex:1488,1555`). -/
noncomputable def mcegZetaHat (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (L μ η : ℝ) (K₀ K : ℕ)
    (z₀ zStar : ZPoint E₁ E₂) (t : ℕ) : ℝ :=
  let P := projZ Z hZne hZcomp hZconv
  let bz := mcegMeanZ P gx gy W η K₀ K z₀ t
  let bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
  let bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
  let bs := mcegMeanS P gx gy W η K₀ K z₀ t
  let bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
  4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) *
      (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
        ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) +
    2 * ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖ *
      ‖mcegProjDeltaFull Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖ +
    2 * ‖bz_half - bz + η • bs + (bz_half - bz_next)‖ *
      ‖mcegProjDeltaHalf Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖

theorem mcegZetaHat_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (L μ η : ℝ) (K₀ K : ℕ)
    (z₀ zStar : ZPoint E₁ E₂) (t : ℕ) :
    mcegZetaHat Z hZne hZcomp hZconv gx gy W L μ η K₀ K z₀ zStar t =
      (let P := projZ Z hZne hZcomp hZconv
       let bz := mcegMeanZ P gx gy W η K₀ K z₀ t
       let bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
       let bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
       let bs := mcegMeanS P gx gy W η K₀ K z₀ t
       let bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
       4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) *
           (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
             ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) +
         2 * ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖ *
           ‖mcegProjDeltaFull Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖ +
         2 * ‖bz_half - bz + η • bs + (bz_half - bz_next)‖ *
           ‖mcegProjDeltaHalf Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖) := by rfl

/-- Domain-and-gradient constant `\hat C_1` (`main.tex:660`, `appendix.tex:1657-1658`). -/
noncomputable def mcegC1Hat (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (L D : ℝ) (zStar : ZPoint E₁ E₂) : ℝ :=
  2 * D + (6 * L)⁻¹ *
    Real.sqrt (2 * L ^ 2 * D ^ 2 +
      2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2)

theorem mcegC1Hat_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (L D : ℝ) (zStar : ZPoint E₁ E₂) :
    mcegC1Hat gx gy L D zStar =
      2 * D + (6 * L)⁻¹ *
        Real.sqrt (2 * L ^ 2 * D ^ 2 +
          2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by rfl

theorem mcegC1Hat_nonneg (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (zStar : ZPoint E₁ E₂) :
    0 ≤ mcegC1Hat gx gy L D zStar := by
  rw [mcegC1Hat_def]; positivity

end ConstrainedDefs

/-! ### 1. Constrained Projection Split and Lemma D.5 (`lem:rel-constrainedb`) -/

section RelConstrainedB

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Perturbed projection variational inequality: if `Δ = z_out - P_Z(z_base - η • g)` and `v ∈ Z`,
then `⟪η • g, z_out - v⟫ ≤ ⟪z_base - z_out, z_out - v⟫ +
‖(z_out - z_base + η • g) + (z_out - v)‖ * ‖Δ‖`. -/
theorem proj_perturbation_inner_le {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (z_base g z_out : ZPoint E₁ E₂) (η : ℝ) {v : ZPoint E₁ E₂} (hv : v ∈ Z) :
    let P := projZ Z hZne hZcomp hZconv
    let Δ := z_out - P (z_base - η • g)
    ⟪η • g, z_out - v⟫_ℝ ≤
      ⟪z_base - z_out, z_out - v⟫_ℝ +
        ‖(z_out - z_base + η • g) + (z_out - v)‖ * ‖Δ‖ := by
  intro P Δ
  have hp := lem_proj hZne hZcomp hZconv (z_base - η • g) hv
  change ⟪P (z_base - η • g) - (z_base - η • g), P (z_base - η • g) - v⟫_ℝ ≤ 0 at hp
  have h1 : P (z_base - η • g) - (z_base - η • g) = (z_out - z_base + η • g) - Δ := by
    simp only [Δ]; abel
  have h2 : P (z_base - η • g) - v = (z_out - v) - Δ := by
    simp only [Δ]; abel
  rw [h1, h2] at hp
  have hexp : ⟪(z_out - z_base + η • g) - Δ, (z_out - v) - Δ⟫_ℝ =
      ⟪z_out - z_base, z_out - v⟫_ℝ + ⟪η • g, z_out - v⟫_ℝ -
        ⟪(z_out - z_base + η • g) + (z_out - v), Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm Δ z_out, real_inner_comm Δ v]
    ring
  have hrev : ⟪z_out - z_base, z_out - v⟫_ℝ = -⟪z_base - z_out, z_out - v⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have hcs := real_inner_le_norm ((z_out - z_base + η • g) + (z_out - v)) Δ
  linarith [sq_nonneg ‖Δ‖]

/-- Core constrained extragradient inner-product upper bound (`ieq:eg-1c`,
`appendix.tex:1538-1557`), valid under `IsComponentSmooth` without convexity assumptions. -/
theorem mceg_constrained_inner_upper {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m)
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    {η : ℝ} (hη : 0 < η) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) {zStar : ZPoint E₁ E₂}
    (hzStar : zStar ∈ Z) (t : ℕ) :
    let P := projZ Z hZne hZcomp hZconv
    let bz := mcegMeanZ P gx gy W η K₀ K z₀ t
    let bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
    let bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
    let bs := mcegMeanS P gx gy W η K₀ K z₀ t
    let bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
    2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ ≤
      ‖bz - zStar‖ ^ 2 - ‖bz_next - zStar‖ ^ 2 - (1 / 2) * ‖bz_half - bz_next‖ ^ 2 -
        (1 - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bz‖ ^ 2 +
        6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
            ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) +
        2 * ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖ *
          ‖mcegProjDeltaFull Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖ +
        2 * ‖bz_half - bz + η • bs + (bz_half - bz_next)‖ *
          ‖mcegProjDeltaHalf Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t‖ := by
  intro P bz bz_half bz_next bs bs_half
  have hbz_next_mem : bz_next ∈ Z := by
    rw [show bz_next = mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) from rfl, mcegMeanZ_def,
      mcegZ_succ_projZ_eq, agentMean_fastMix]
    exact agentMean_projAgg_mem hm Z hZne hZcomp hZconv _
  have hp_full := proj_perturbation_inner_le hZne hZcomp hZconv bz bs_half bz_next η hzStar
  have hp_half := proj_perturbation_inner_le hZne hZcomp hZconv bz bs bz_half η hbz_next_mem
  have hsplit : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
      2 * ⟪η • bs_half, bz_next - zStar⟫_ℝ +
        2 * ⟪η • bs, bz_half - bz_next⟫_ℝ +
        2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
    have hz : bz_half - zStar = (bz_next - zStar) + (bz_half - bz_next) := by abel
    have hs : η • bs_half = η • bs + η • (bs_half - bs) := by rw [smul_sub]; abel
    have h1 : 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ =
        2 * ⟪η • bs_half, bz_next - zStar⟫_ℝ + 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ := by
      rw [hz, inner_add_right, real_inner_smul_left, real_inner_smul_left]; ring
    have h2 : 2 * ⟪η • bs_half, bz_half - bz_next⟫_ℝ =
        2 * ⟪η • bs, bz_half - bz_next⟫_ℝ + 2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
      rw [hs, inner_add_left]; ring
    linarith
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
  have hy1 : 2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ ≤
      2 * (η ^ 2 * ‖bs_half - bs‖ ^ 2) + (1 / 2) * ‖bz_half - bz_next‖ ^ 2 := by
    have hy := two_inner_le_young (by norm_num : (0 : ℝ) < 2) (η • (bs_half - bs))
      (bz_half - bz_next)
    rw [norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hy; linarith
  have hgrad_half : ‖bs_half - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 := by
    have hms := mcegMeanSHalf_eq_agentMean_aggSaddleGrad P gx gy W η K₀ K z₀ t
    have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth
      (mcegZHalf P gx gy W η K₀ K z₀ t)
    simpa only [bs_half, bz_half, mcegMeanZHalf_def, hms] using hbase
  have hgrad_curr : ‖bs - globalSaddleGrad gx gy bz‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2 := by
    have hms := mcegMeanS_eq_agentMean_aggSaddleGrad P gx gy W η K₀ K z₀ t
    have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth
      (mcegZ P gx gy W η K₀ K z₀ t)
    simpa only [bs, bz, mcegMeanZ_def, hms] using hbase
  have hbs_diff : ‖bs_half - bs‖ ^ 2 ≤
      3 * (L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
        L ^ 2 * ‖bz_half - bz‖ ^ 2 +
        L ^ 2 / (m : ℝ) * ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) := by
    have hsp : bs_half - bs = (bs_half - globalSaddleGrad gx gy bz_half) +
        (globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz) +
        (globalSaddleGrad gx gy bz - bs) := by abel
    have h3 := hsp ▸ norm_add_three_sq_le (bs_half - globalSaddleGrad gx gy bz_half)
      (globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz)
      (globalSaddleGrad gx gy bz - bs)
    have hlip : ‖globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz‖ ^ 2 ≤
        L ^ 2 * ‖bz_half - bz‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hsmooth.globalSaddleGrad_lipschitz bz_half bz) 2
    rw [norm_sub_rev (globalSaddleGrad gx gy bz) bs] at h3; linarith
  have hmul := mul_le_mul_of_nonneg_left hbs_diff (by positivity : 0 ≤ 2 * η ^ 2)
  have hexp : 2 * η ^ 2 * (3 * (L ^ 2 / (m : ℝ) *
        ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
        L ^ 2 * ‖bz_half - bz‖ ^ 2 +
        L ^ 2 / (m : ℝ) * ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2)) =
      6 * L ^ 2 * η ^ 2 * ‖bz_half - bz‖ ^ 2 +
      6 * L ^ 2 * η ^ 2 / (m : ℝ) *
        (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
          ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) := by ring
  have hd_full : bz_next - P (bz - η • bs_half) =
      mcegProjDeltaFull Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t := by
    rw [mcegProjDeltaFull_def]
  have hd_half : bz_half - P (bz - η • bs) =
      mcegProjDeltaHalf Z hZne hZcomp hZconv gx gy W η K₀ K z₀ t := by
    rw [mcegProjDeltaHalf_def]
  dsimp only at hp_full hp_half
  rw [hd_full] at hp_full
  rw [hd_half] at hp_half
  linarith

/-- Constrained extragradient one-step contraction (`lem:rel-constrainedb`,
`appendix.tex:1481`). -/
theorem lem_rel_constrainedb {L μ D : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ)
    {z₀ zStar : ZPoint E₁ E₂}
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hzStar : IsSaddlePointOn X Y (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) (t : ℕ) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 ≤
      (1 - μ * η / 2) * ‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2 +
        mcegZetaHat Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
          gx gy W L μ η K₀ K z₀ zStar t := by
  intro Z P
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hLη : L * η = 1 / 6 := by rw [hη]; field_simp [hL.ne']
  have h6Lη : 6 * L ^ 2 * η ^ 2 = 1 / 6 := by
    rw [show 6 * L ^ 2 * η ^ 2 = 6 * (L * η) ^ 2 by ring, hLη]; norm_num
  set bz := mcegMeanZ P gx gy W η K₀ K z₀ t
  set bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
  set bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
  set bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
  have h_up := mceg_constrained_inner_upper hsmooth W hm hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp hη_pos K₀ K z₀ hzStar_mem t
  have hbz_half_mem : bz_half ∈ Z :=
    mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp η K₀ K z₀ t
  have hopt : 0 ≤ ⟪globalSaddleGrad gx gy zStar, bz_half - zStar⟫_ℝ :=
    lem_optimal hdom.convex_fst hdom.convex_snd hzStar_mem hzStar hsmooth hbz_half_mem
  have hsm := lem_mm_strongly_monotone hsc hsmooth bz_half zStar
  have hmono : μ * ‖bz_half - zStar‖ ^ 2 ≤ ⟪globalSaddleGrad gx gy bz_half, bz_half - zStar⟫_ℝ := by
    rw [inner_sub_left] at hsm; linarith
  have hgrad_half : ‖bs_half - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 := by
    have hms := mcegMeanSHalf_eq_agentMean_aggSaddleGrad P gx gy W η K₀ K z₀ t
    have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth
      (mcegZHalf P gx gy W η K₀ K z₀ t)
    simpa only [bs_half, bz_half, mcegMeanZHalf_def, hms] using hbase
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
  have h_lower_raw : (μ / 2) * ‖bz - zStar‖ ^ 2 - (5 * μ / 2) * ‖bz_half - bz‖ ^ 2 -
      4 / μ * (L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2) ≤
      2 * ⟪bs_half, bz_half - zStar⟫_ℝ := by
    linarith [mul_le_mul_of_nonneg_left hgrad_half (by positivity : 0 ≤ 4 / μ)]
  have h_lower := mul_le_mul_of_nonneg_left h_lower_raw hη_pos.le
  have hdrop_mid : 0 ≤ (1 - 5 * μ * η / 2 - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bz‖ ^ 2 := by
    rcases eq_or_ne bz_half bz with heq | hne
    · rw [heq, sub_self, norm_zero]; simp
    · have hpos : 0 < ‖bz_half - bz‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hμL : μ ≤ L := by
        have hm1 := lem_mm_strongly_monotone hsc hsmooth bz_half bz
        have hlip1 := hsmooth.globalSaddleGrad_lipschitz bz_half bz
        have hcs1 :=
          (real_inner_le_norm (globalSaddleGrad gx gy bz_half - globalSaddleGrad gx gy bz)
            (bz_half - bz)).trans
            (mul_le_mul_of_nonneg_right hlip1 (norm_nonneg (bz_half - bz)))
        nlinarith
      have hμη : μ * η ≤ 1 / 6 := by
        rw [hη, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact mul_nonneg (by linarith) hpos.le
  have hcoef1 : 6 * L ^ 2 * η ^ 2 / (m : ℝ) + 4 * η / μ * (L ^ 2 / (m : ℝ)) ≤
      4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by
    have heq : 6 * L ^ 2 * η ^ 2 / (m : ℝ) + 4 * η / μ * (L ^ 2 / (m : ℝ)) =
        2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by
      field_simp [hm_pos.ne', hμ.ne']; ring
    rw [heq]
    have hnn : 0 ≤ 2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by positivity
    linarith [show 4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) =
      2 * (2 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ)) by ring]
  have hcoef2 : 6 * L ^ 2 * η ^ 2 / (m : ℝ) ≤
      4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by
    have hle1 : 6 * L ^ 2 * η ^ 2 ≤ 4 * L * η * (3 * L * η + 2 * (L / μ)) := by
      have hpos : 0 ≤ 8 * L * η * (L / μ) := by positivity
      linarith
    exact div_le_div_of_nonneg_right hle1 hm_pos.le
  have hexp_low : η * ((μ / 2) * ‖bz - zStar‖ ^ 2 - (5 * μ / 2) * ‖bz_half - bz‖ ^ 2 -
      4 / μ * (L ^ 2 / (m : ℝ) *
        ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2)) =
      (μ * η / 2) * ‖bz - zStar‖ ^ 2 - (5 * μ * η / 2) * ‖bz_half - bz‖ ^ 2 -
      4 * η / μ * (L ^ 2 / (m : ℝ)) *
        ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 := by ring
  rw [hexp_low, show η * (2 * ⟪bs_half, bz_half - zStar⟫_ℝ) =
      2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ by ring] at h_lower
  rw [mcegZetaHat_def]
  dsimp only at h_up ⊢
  have hzh_nn := sq_nonneg ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖
  have hz_nn := sq_nonneg ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖
  have hc1_mul := mul_le_mul_of_nonneg_right hcoef1 hzh_nn
  have hc2_mul := mul_le_mul_of_nonneg_right hcoef2 hz_nn
  have hstep_nn := sq_nonneg ‖bz_half - bz_next‖
  linarith

end RelConstrainedB

/-! ### 2. Erratum Witness and Repaired Consensus Bound (`lem:eg-err`) and `lem:hzeta` -/

section ConsensusAndZetaHat

/-- Counterexample to the literal unscaled initialization condition `‖vs_0 - 1 bs_0‖ ≤ \hat\delta'`
in Lemma D.6 (`lem:eg-err`, `appendix.tex:1572-1578`): with `m = 2, n = 1, L = 1 / 12` so
`η = (6 * L)⁻¹ = 2 > 1`, `f 0 0 x y = (1/12) * quadSaddle x y + x`, and
`f 1 0 x y = (1/12) * quadSaddle x y - x` on `[-1, 1] × [-1, 1]`, at `z₀ = 0` and `K₀ = 0` we have
`‖vs_0 - replicateLp bs_0‖ = √2`, so `‖vs_0 - replicateLp bs_0‖ ≤ \hat\delta'` holds for
`\hat\delta' = √2 > 0`, whereas `‖vs_0 - replicateLp bs_0‖ ≤ \hat\delta' / η = √2 / 2` fails at
`t = 0` for every inner round count `K : ℕ`. -/
theorem erratum_lem_eg_err_init_counterexample :
    let f : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x y ↦
      (1 / 12 : ℝ) * quadSaddle x y + (if i = 0 then x else -x)
    let gx : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun i _ x _ ↦
      (1 / 12 : ℝ) * x + (if i = 0 then 1 else -1)
    let gy : Fin 2 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -(1 / 12 : ℝ) * y
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let X : Set ℝ := Set.Icc (-1) 1
    let Y : Set ℝ := Set.Icc (-1) 1
    let L : ℝ := 1 / 12
    let η : ℝ := (6 * L)⁻¹
    let δ' : ℝ := Real.sqrt 2
    IsComponentSmooth L f gx gy ∧
      ∃ hdom : IsCompactConvexDomain (Real.sqrt 8) X Y,
        Matrix.IsGossipMixing W ∧
        0 < δ' ∧
        (let P := projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
            hdom.isComplete_prodSetLp hdom.convex_prodSetLp
         ∀ K : ℕ,
           ‖mcegS P gx gy W η 0 K 0 0 - replicateLp (mcegMeanS P gx gy W η 0 K 0 0)‖ ≤ δ' ∧
           ¬ (‖mcegS P gx gy W η 0 K 0 0 -
                replicateLp (mcegMeanS P gx gy W η 0 K 0 0)‖ ≤ δ' / η)) := by
  intro f gx gy W X Y L η δ'
  have hw := witness_scsc_constrained
  have hdom : IsCompactConvexDomain (Real.sqrt 8) X Y := hw.2.2.1
  have hgm : Matrix.IsGossipMixing W := hw.2.2.2.2.1
  have hsmooth : IsComponentSmooth L f gx gy := by
    rw [isComponentSmooth_iff]
    refine ⟨by norm_num [L], fun i _ ↦ ⟨by norm_num [L], fun z ↦ ?_, fun z z' ↦ ?_⟩⟩
    · set c : ℝ := if i = 0 then 1 else -1
      have hq := (hasLipschitzGrad_quadSaddle.hasFDerivAt z).const_smul (1 / 12 : ℝ)
      have hlin : HasFDerivAt (fun w : ZPoint ℝ ℝ ↦ c * (WithLp.ofLp w).1)
          (c • (WithLp.fstL 2 ℝ ℝ ℝ)) z :=
        (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.const_smul c
      have hf_eq : (fun w : ZPoint ℝ ℝ ↦ f i 0 (WithLp.ofLp w).1 (WithLp.ofLp w).2) =
          fun w : ZPoint ℝ ℝ ↦
            (1 / 12 : ℝ) * quadSaddle (WithLp.ofLp w).1 (WithLp.ofLp w).2 +
              c * (WithLp.ofLp w).1 := by
        funext w; fin_cases i <;> simp [f, c]
      rw [hf_eq]
      refine (hq.add hlin).congr_fderiv ?_
      ext v
      fin_cases i <;> simp [gx, gy, c, WithLp.prod_inner_apply] <;> ring
    · have hsq : ‖WithLp.toLp 2 (gx i 0 (WithLp.ofLp z).1 (WithLp.ofLp z).2,
            gy i 0 (WithLp.ofLp z).1 (WithLp.ofLp z).2) -
          WithLp.toLp 2 (gx i 0 (WithLp.ofLp z').1 (WithLp.ofLp z').2,
            gy i 0 (WithLp.ofLp z').1 (WithLp.ofLp z').2)‖ ^ 2 =
          (L * ‖z - z'‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        fin_cases i <;> simp [gx, gy, L, Real.norm_eq_abs, sq_abs] <;> ring
      exact le_of_sq_le_sq hsq.le (mul_nonneg (by norm_num [L]) (norm_nonneg _))
  refine ⟨hsmooth, hdom, hgm, Real.sqrt_pos.mpr (by norm_num), fun K ↦ ?_⟩
  let P := projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp
  have hs0 : mcegS P gx gy W η 0 K 0 0 = aggSaddleGrad gx gy (replicateLp 0) := by
    rw [mcegS_zero, fastMix_zero]
  have hg0 : aggSaddleGrad gx gy (replicateLp (ι := Fin 2) (0 : ZPoint ℝ ℝ)) 0 =
      WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp [aggSaddleGrad_apply, localSaddleGrad_apply, Optimization.saddleGradOp_def,
      localPartialGradX_apply, localPartialGradY_apply, gx, gy]
  have hg1 : aggSaddleGrad gx gy (replicateLp (ι := Fin 2) (0 : ZPoint ℝ ℝ)) 1 =
      WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp [aggSaddleGrad_apply, localSaddleGrad_apply, Optimization.saddleGradOp_def,
      localPartialGradX_apply, localPartialGradY_apply, gx, gy]
  have hmean0 : mcegMeanS P gx gy W η 0 K 0 0 = 0 := by
    rw [mcegMeanS_def, hs0, Matrix.agentMean_def, Fin.sum_univ_two, hg0, hg1]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> simp
  have hnorm : ‖mcegS P gx gy W η 0 K 0 0 - replicateLp (mcegMeanS P gx gy W η 0 K 0 0)‖ =
      Real.sqrt 2 := by
    rw [hmean0, replicateLp_zero, sub_zero, hs0]
    have hsq : ‖aggSaddleGrad gx gy (replicateLp (ι := Fin 2) (0 : ZPoint ℝ ℝ))‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hg0, hg1, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      norm_num
    refine le_antisymm (le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2))
      (le_of_sq_le_sq ?_ (norm_nonneg _)) <;> rw [hsq, Real.sq_sqrt (by norm_num)]
  rw [hnorm]
  refine ⟨le_rfl, ?_⟩
  have heta : η = 2 := by norm_num [η, L]
  rw [heta]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  dsimp only [δ']
  linarith

section ConstrainedLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Constrained single-step projected `FastMix` consensus bound: for any `u`,
`‖fastMix W K (projAgg Z ... u) - replicateLp (agentMean (projAgg Z ... u))‖` is bounded both by
`2 * ρ * ‖u - replicateLp (agentMean u)‖` and (under `IsCompactConvexDomain D X Y`) by
`ρ * √m * D`. -/
theorem norm_fastMix_projAgg_sub_le (hm : 0 < m) {D : ℝ} {X : Set E₁} {Y : Set E₂}
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (u : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    let Z := Optimization.prodSetLp X Y
    let pv := projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp u
    ‖fastMix W K pv - replicateLp (Matrix.agentMean pv)‖ ≤
        2 * ρ * ‖u - replicateLp (Matrix.agentMean u)‖ ∧
      ‖fastMix W K pv - replicateLp (Matrix.agentMean pv)‖ ≤ ρ * (Real.sqrt m * D) := by
  intro Z pv
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hfm := norm_fastMix_sub_replicateLp_le W K hρ pv
  refine ⟨?_, hfm.trans (mul_le_mul_of_nonneg_left
    (norm_sub_replicateLp_agentMean_le_sqrt_mul_diam hm hdom
      (projAgg_mem Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp u))
    hρ0)⟩
  set P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
  have hp1 : ‖pv - replicateLp (ι := Fin m) (P (Matrix.agentMean u))‖ ≤
      ‖u - replicateLp (Matrix.agentMean u)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [pv, projAgg_apply, PiLp.sub_apply, replicateLp_apply]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_projZ_sub_le Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
        (u i) (Matrix.agentMean u)) 2
  have hp2 := lem_proj_dc hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp u
  have htri : ‖pv - replicateLp (Matrix.agentMean pv)‖ ≤
      2 * ‖u - replicateLp (Matrix.agentMean u)‖ := by
    have hsp : pv - replicateLp (Matrix.agentMean pv) =
        (pv - replicateLp (P (Matrix.agentMean u))) +
          (replicateLp (P (Matrix.agentMean u)) - replicateLp (Matrix.agentMean pv)) := by abel
    have h := hsp ▸ norm_add_le (pv - replicateLp (P (Matrix.agentMean u)))
      (replicateLp (P (Matrix.agentMean u)) - replicateLp (Matrix.agentMean pv))
    linarith
  exact hfm.trans ((mul_le_mul_of_nonneg_left htri hρ0).trans_eq (by ring))

/-- Repaired uniform consensus invariant for constrained `MC-EG` (`lem:eg-err`,
`appendix.tex:1572-1620`): under `η * ‖vs_0 - replicateLp bs_0‖ ≤ δ'` and
`fastMixBound W K ≤ ρ ≤ δ' / (8 * (√m * D + δ'))`, every iterate satisfies
`‖vz_t - 1 bz_t‖ ≤ δ' / 2`, `‖vz_{t+1/2} - 1 bz_{t+1/2}‖ ≤ δ' / 2`,
`‖vz_t - 1 bz_t‖ + η * ‖vs_t - 1 bs_t‖ ≤ δ'`, `η * ‖vs_{t+1/2} - 1 bs_{t+1/2}‖ ≤ δ' / 2`,
and `‖vz_t - 1 bz_t‖ ≤ √m * D`, `‖vz_{t+1/2} - 1 bz_{t+1/2}‖ ≤ √m * D`. -/
theorem lem_eg_err {L D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hdom : IsCompactConvexDomain D X Y)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (hm : 0 < m)
    {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (hδ' : 0 < δ') (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖mcegS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0 -
      replicateLp (mcegMeanS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0)‖ ≤ δ')
    (t : ℕ) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ ≤ δ' / 2 ∧
      ‖mcegZHalf P gx gy W η K₀ K z₀ t -
          replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ t)‖ ≤ δ' / 2 ∧
      ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ +
          η * ‖mcegS P gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)‖ ≤ δ' ∧
      η * ‖mcegSHalf P gx gy W η K₀ K z₀ t -
          replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ t)‖ ≤ δ' / 2 ∧
      ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ ≤
          Real.sqrt m * D ∧
      ‖mcegZHalf P gx gy W η K₀ K z₀ t -
          replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ t)‖ ≤ Real.sqrt m * D := by
  intro Z P
  have hL : 0 < L := hsmooth.pos
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hLη : η * L = 1 / 6 := by rw [hη]; field_simp [hL.ne']
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hden_pos : 0 < 8 * (Real.sqrt m * D + δ') := by
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
    linarith
  have hρ_eighth : ρ ≤ 1 / 8 := by
    refine hρ_small.trans ?_
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
    linarith
  have hρ1 : ρ ≤ 1 := hρ_eighth.trans (by norm_num)
  -- Reusable midpoint consensus derivation from `(ez_k ≤ δ' / 2, ez_k + η * es_k ≤ δ')`
  have hmid : ∀ k : ℕ,
      ‖mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 →
      ‖mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ +
        η * ‖mcegS P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ ≤ δ' →
      ‖mcegZHalf P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 ∧
        η * ‖mcegSHalf P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 ∧
        ‖mcegZHalf P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ ≤ Real.sqrt m * D := by
    intro k hez hsum
    let u_half := mcegZ P gx gy W η K₀ K z₀ k - η • mcegS P gx gy W η K₀ K z₀ k
    have hu_half_err : ‖u_half - replicateLp (Matrix.agentMean u_half)‖ ≤ δ' := by
      have hsp : u_half - replicateLp (Matrix.agentMean u_half) =
          (mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)) -
            η • (mcegS P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)) := by
        simp only [u_half, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul,
          mcegMeanZ_def, mcegMeanS_def]; module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; exact hsum
    have hb_half := norm_fastMix_projAgg_sub_le hm hdom W K hρ u_half
    have hzh_eq : mcegZHalf P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k) =
        fastMix W K (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u_half) -
        replicateLp (Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp
          hdom.isComplete_prodSetLp hdom.convex_prodSetLp u_half)) := by
      rw [mcegMeanZHalf_def, mcegZHalf_projZ_eq, agentMean_fastMix]
    have hez_half : ‖mcegZHalf P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 := by
      rw [hzh_eq]
      calc _ ≤ 2 * ρ * ‖u_half - replicateLp (Matrix.agentMean u_half)‖ := hb_half.1
        _ ≤ 2 * (1 / 8) * δ' := by
            nlinarith [norm_nonneg (u_half - replicateLp (Matrix.agentMean u_half))]
        _ ≤ δ' / 2 := by linarith
    have hez_half_d : ‖mcegZHalf P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ ≤ Real.sqrt m * D := by
      rw [hzh_eq]
      exact hb_half.2.trans
        (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg) hρ1)
    have hbz_mem := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ k
    have hbz_half_mem := mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K z₀ k
    have hd1_le : ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖ ≤ D :=
      hdom.prod_diam_le hbz_half_mem hbz_mem
    have hes_le : η * ‖mcegS P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ ≤ δ' := by
      linarith [norm_nonneg (mcegZ P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k))]
    have hsh_raw := mul_le_mul_of_nonneg_left (lem_errs12b P hsmooth W η K₀ K hρ z₀ k) hη_pos.le
    have hes_half : η * ‖mcegSHalf P gx gy W η K₀ K z₀ k -
        replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 := by
      have hlin : η * (ρ * (L * ‖mcegZ P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ +
            L * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
            ‖mcegS P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
            L * Real.sqrt m *
              ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖)) =
          ρ * ((η * L) * ‖mcegZ P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ +
            (η * L) * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
            η * ‖mcegS P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
            (η * L) * (Real.sqrt m *
              ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖)) := by ring
      rw [hlin, hLη] at hsh_raw
      have hrm_d : Real.sqrt m *
          ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖ ≤
          Real.sqrt m * D :=
        mul_le_mul_of_nonneg_left hd1_le (Real.sqrt_nonneg _)
      have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
      have hinner_le : 1 / 6 * ‖mcegZ P gx gy W η K₀ K z₀ k -
            replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ +
          1 / 6 * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
            replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
          η * ‖mcegS P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
          1 / 6 * (Real.sqrt m *
            ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖) ≤
          4 * (Real.sqrt m * D + δ') := by
        linarith
      have hm_rho := (mul_le_mul_of_nonneg_left hinner_le hρ0).trans
        (mul_le_mul_of_nonneg_right hρ_small (by linarith))
      have hcancel : δ' / (8 * (Real.sqrt m * D + δ')) * (4 * (Real.sqrt m * D + δ')) = δ' / 2 := by
        field_simp [hden_pos.ne']; ring
      linarith
    exact ⟨hez_half, hes_half, hez_half_d⟩
  -- Prove the outer state invariant by induction on `k`
  have hstate : ∀ k : ℕ,
      ‖mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ ≤ δ' / 2 ∧
      ‖mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ +
        η * ‖mcegS P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ ≤ δ' ∧
      ‖mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖ ≤
        Real.sqrt m * D := by
    intro k
    induction k with
    | zero =>
      have hz0_err : ‖mcegZ P gx gy W η K₀ K z₀ 0 -
          replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ 0)‖ = 0 := by
        rw [mcegMeanZ_zero hm, mcegZ_zero, sub_self, norm_zero]
      rw [hz0_err, zero_add]
      exact ⟨by linarith, hs₀, mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg⟩
    | succ k ih =>
      obtain ⟨hez, hsum, _⟩ := ih
      obtain ⟨hez_half, hes_half, _⟩ := hmid k hez hsum
      have hbz_mem := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ k
      have hbz_half_mem := mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K z₀ k
      have hd1_le : ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k - mcegMeanZ P gx gy W η K₀ K z₀ k‖ ≤ D :=
        hdom.prod_diam_le hbz_half_mem hbz_mem
      have hes_le : η * ‖mcegS P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ ≤ δ' := by
        linarith [norm_nonneg (mcegZ P gx gy W η K₀ K z₀ k -
          replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k))]
      let u_full := mcegZ P gx gy W η K₀ K z₀ k - η • mcegSHalf P gx gy W η K₀ K z₀ k
      have hu_full_err : ‖u_full - replicateLp (Matrix.agentMean u_full)‖ ≤ δ' := by
        have hsp : u_full - replicateLp (Matrix.agentMean u_full) =
            (mcegZ P gx gy W η K₀ K z₀ k - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)) -
              η • (mcegSHalf P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ k)) := by
          simp only [u_full, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul,
            mcegMeanZ_def, mcegMeanSHalf_def]; module
        rw [hsp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; linarith
      have hb_full := norm_fastMix_projAgg_sub_le hm hdom W K hρ u_full
      have hzn_eq : mcegZ P gx gy W η K₀ K z₀ (k + 1) -
          replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1)) =
          fastMix W K (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
            hdom.convex_prodSetLp u_full) -
          replicateLp (Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp
            hdom.isComplete_prodSetLp hdom.convex_prodSetLp u_full)) := by
        rw [mcegMeanZ_def, mcegZ_succ_projZ_eq, agentMean_fastMix]
      have hez_next : ‖mcegZ P gx gy W η K₀ K z₀ (k + 1) -
          replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1))‖ ≤ δ' / 2 := by
        rw [hzn_eq]
        calc _ ≤ 2 * ρ * ‖u_full - replicateLp (Matrix.agentMean u_full)‖ := hb_full.1
          _ ≤ 2 * (1 / 8) * δ' := by
              nlinarith [norm_nonneg (u_full - replicateLp (Matrix.agentMean u_full))]
          _ ≤ δ' / 2 := by linarith
      have hez_next_d : ‖mcegZ P gx gy W η K₀ K z₀ (k + 1) -
          replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1))‖ ≤ Real.sqrt m * D := by
        rw [hzn_eq]
        exact hb_full.2.trans
          (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg) hρ1)
      have hbz_next_mem := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ (k + 1)
      have hd2_le : ‖mcegMeanZ P gx gy W η K₀ K z₀ (k + 1) -
          mcegMeanZHalf P gx gy W η K₀ K z₀ k‖ ≤ D :=
        hdom.prod_diam_le hbz_next_mem hbz_half_mem
      have hsn_raw := mul_le_mul_of_nonneg_left (lem_err_sb P hsmooth W η K₀ K hρ z₀ k) hη_pos.le
      have hes_next : η * ‖mcegS P gx gy W η K₀ K z₀ (k + 1) -
          replicateLp (mcegMeanS P gx gy W η K₀ K z₀ (k + 1))‖ ≤ δ' / 2 := by
        have hlin : η * (ρ * ‖mcegS P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
            ρ * L * (‖mcegZ P gx gy W η K₀ K z₀ (k + 1) -
                replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1))‖ +
              2 * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
              ‖mcegZ P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖) +
            ρ * L * (Real.sqrt m * ‖mcegMeanZ P gx gy W η K₀ K z₀ (k + 1) -
                mcegMeanZHalf P gx gy W η K₀ K z₀ k‖ +
              Real.sqrt m * ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k -
                mcegMeanZ P gx gy W η K₀ K z₀ k‖)) =
            ρ * (η * ‖mcegS P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
              (η * L) * (‖mcegZ P gx gy W η K₀ K z₀ (k + 1) -
                  replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1))‖ +
                2 * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
                  replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
                ‖mcegZ P gx gy W η K₀ K z₀ k -
                  replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖) +
              (η * L) * (Real.sqrt m * ‖mcegMeanZ P gx gy W η K₀ K z₀ (k + 1) -
                  mcegMeanZHalf P gx gy W η K₀ K z₀ k‖ +
                Real.sqrt m * ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k -
                  mcegMeanZ P gx gy W η K₀ K z₀ k‖)) := by ring
        rw [hlin, hLη] at hsn_raw
        have hd_sum : Real.sqrt m * ‖mcegMeanZ P gx gy W η K₀ K z₀ (k + 1) -
              mcegMeanZHalf P gx gy W η K₀ K z₀ k‖ +
            Real.sqrt m * ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k -
              mcegMeanZ P gx gy W η K₀ K z₀ k‖ ≤ 2 * (Real.sqrt m * D) := by
          linarith [mul_le_mul_of_nonneg_left hd1_le (Real.sqrt_nonneg m),
            mul_le_mul_of_nonneg_left hd2_le (Real.sqrt_nonneg m)]
        have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
        have hinner_le : η * ‖mcegS P gx gy W η K₀ K z₀ k -
              replicateLp (mcegMeanS P gx gy W η K₀ K z₀ k)‖ +
            1 / 6 * (‖mcegZ P gx gy W η K₀ K z₀ (k + 1) -
                replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (k + 1))‖ +
              2 * ‖mcegZHalf P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ k)‖ +
              ‖mcegZ P gx gy W η K₀ K z₀ k -
                replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ k)‖) +
            1 / 6 * (Real.sqrt m * ‖mcegMeanZ P gx gy W η K₀ K z₀ (k + 1) -
                mcegMeanZHalf P gx gy W η K₀ K z₀ k‖ +
              Real.sqrt m * ‖mcegMeanZHalf P gx gy W η K₀ K z₀ k -
                mcegMeanZ P gx gy W η K₀ K z₀ k‖) ≤
            4 * (Real.sqrt m * D + δ') := by
          linarith
        have hm_rho := (mul_le_mul_of_nonneg_left hinner_le hρ0).trans
          (mul_le_mul_of_nonneg_right hρ_small (by linarith))
        have hcancel : δ' / (8 * (Real.sqrt m * D + δ')) * (4 * (Real.sqrt m * D + δ')) =
            δ' / 2 := by field_simp [hden_pos.ne']; ring
        linarith
      exact ⟨hez_next, by linarith, hez_next_d⟩
  obtain ⟨hez_t, hsum_t, hez_d⟩ := hstate t
  obtain ⟨hez_half, hes_half, hez_half_d⟩ := hmid t hez_t hsum_t
  exact ⟨hez_t, hez_half, hsum_t, hes_half, hez_d, hez_half_d⟩

/-- Helper bound on `‖agentMean (aggSaddleGrad gx gy vz)‖` when `agentMean vz ∈ Z` and
`‖vz - replicateLp (agentMean vz)‖ ≤ √m * D`: gives `2 * D + (6 * L)⁻¹ * ‖agentMean ...‖ ≤
2 * mcegC1Hat`. -/
theorem two_diam_add_eta_norm_aggSaddleGrad_le (hm : 0 < m) {L D : ℝ}
    {X : Set E₁} {Y : Set E₂} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hdom : IsCompactConvexDomain D X Y)
    {zStar : ZPoint E₁ E₂} (hzStar : zStar ∈ Optimization.prodSetLp X Y)
    {vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂}
    (hmean_mem : Matrix.agentMean vz ∈ Optimization.prodSetLp X Y)
    (herr_d : ‖vz - replicateLp (Matrix.agentMean vz)‖ ≤ Real.sqrt m * D) :
    2 * D + (6 * L)⁻¹ * ‖Matrix.agentMean (aggSaddleGrad gx gy vz)‖ ≤
      2 * mcegC1Hat gx gy L D zStar := by
  have hL : 0 < L := hsmooth.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmean_d : ‖Matrix.agentMean vz - zStar‖ ≤ D := hdom.prod_diam_le hmean_mem hzStar
  have hvz_star_sq : ‖vz - replicateLp zStar‖ ^ 2 ≤ 2 * (m : ℝ) * D ^ 2 := by
    rw [norm_sub_replicateLp_sq_eq, Fintype.card_fin]
    have h1 : ‖vz - replicateLp (Matrix.agentMean vz)‖ ^ 2 ≤ (m : ℝ) * D ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) herr_d 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
    have h2 : ‖Matrix.agentMean vz - zStar‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmean_d 2
    nlinarith
  have hg_sq : ‖Matrix.agentMean (aggSaddleGrad gx gy vz)‖ ^ 2 ≤
      4 * (2 * L ^ 2 * D ^ 2 +
        2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
    rw [Matrix.agentMean_def, Fintype.card_fin]
    refine (lem_norm _).trans ?_
    have hterm : ∀ i : Fin m, ‖aggSaddleGrad gx gy vz i‖ ^ 2 ≤
        2 * (L ^ 2 * ‖vz i - zStar‖ ^ 2 + ‖localSaddleGrad gx gy i zStar‖ ^ 2) := fun i ↦ by
      rw [aggSaddleGrad_apply]
      have hlip := pow_le_pow_left₀ (norm_nonneg _)
        (hsmooth.localSaddleGrad_lipschitz i (vz i) zStar) 2
      rw [mul_pow] at hlip
      calc ‖localSaddleGrad gx gy i (vz i)‖ ^ 2
          = ‖(localSaddleGrad gx gy i (vz i) - localSaddleGrad gx gy i zStar) +
              localSaddleGrad gx gy i zStar‖ ^ 2 := by congr 2; abel
        _ ≤ 2 * (‖localSaddleGrad gx gy i (vz i) - localSaddleGrad gx gy i zStar‖ ^ 2 +
              ‖localSaddleGrad gx gy i zStar‖ ^ 2) := norm_add_two_sq_le _ _
        _ ≤ 2 * (L ^ 2 * ‖vz i - zStar‖ ^ 2 + ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by linarith
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i)
      (inv_nonneg.mpr hm_pos.le)
    have hsum_eq : (m : ℝ)⁻¹ * ∑ i : Fin m,
          (2 * (L ^ 2 * ‖vz i - zStar‖ ^ 2 + ‖localSaddleGrad gx gy i zStar‖ ^ 2)) =
        2 * L ^ 2 * ((m : ℝ)⁻¹ * ‖vz - replicateLp zStar‖ ^ 2) +
          2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [PiLp.sub_apply, replicateLp_apply, mul_add, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    rw [hsum_eq] at hsum
    have hvz_div : (m : ℝ)⁻¹ * ‖vz - replicateLp zStar‖ ^ 2 ≤ 2 * D ^ 2 := by
      have hm_le := mul_le_mul_of_nonneg_left hvz_star_sq (inv_nonneg.mpr hm_pos.le)
      have hc : (m : ℝ)⁻¹ * (2 * (m : ℝ) * D ^ 2) = 2 * D ^ 2 := by
        field_simp [hm_pos.ne']
      linarith
    have hmul_L := mul_le_mul_of_nonneg_left hvz_div (by positivity : 0 ≤ 2 * L ^ 2)
    have hgs_nn : 0 ≤ 2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [sq_nonneg (L * D)]
  have hg_norm : ‖Matrix.agentMean (aggSaddleGrad gx gy vz)‖ ≤
      2 * Real.sqrt (2 * L ^ 2 * D ^ 2 +
        2 / (m : ℝ) * ∑ i : Fin m, ‖localSaddleGrad gx gy i zStar‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  rw [mcegC1Hat_def]
  have hm_eta := mul_le_mul_of_nonneg_left hg_norm (by positivity : 0 ≤ (6 * L)⁻¹)
  linarith [hdom.nonneg]

/-- Shared projection-perturbation bound (`8 * mcegC1Hat * δ' / √m`), independent of convexity,
used by both `lem_hzeta` (SCSC) and `thm_eg_cc_constrained` (CC). -/
theorem mceg_proj_perturbation_bound {L D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hdom : IsCompactConvexDomain D X Y)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (hm : 0 < m)
    {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (hδ' : 0 < δ') (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖mcegS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0 -
      replicateLp (mcegMeanS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0)‖ ≤ δ')
    (t : ℕ) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let bz := mcegMeanZ P gx gy W η K₀ K z₀ t
    let bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
    let bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
    let bs := mcegMeanS P gx gy W η K₀ K z₀ t
    let bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
    2 * ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖ *
        ‖mcegProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp gx gy W η K₀ K z₀ t‖ +
      2 * ‖bz_half - bz + η • bs + (bz_half - bz_next)‖ *
        ‖mcegProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp gx gy W η K₀ K z₀ t‖ ≤
      8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m := by
  intro Z P bz bz_half bz_next bs bs_half
  have hL : 0 < L := hsmooth.pos
  have hη_pos : 0 < η := by rw [hη]; positivity
  obtain ⟨hez, _, hsum, hes_half, hez_d, hez_half_d⟩ :=
    lem_eg_err hsmooth hdom W hm hη K₀ K hρ hδ' hρ_small hz₀ hs₀ t
  have hΔ_half : ‖mcegProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp gx gy W η K₀ K z₀ t‖ ≤ δ' / Real.sqrt m := by
    let u := mcegZ P gx gy W η K₀ K z₀ t - η • mcegS P gx gy W η K₀ K z₀ t
    have hmean_u : Matrix.agentMean u = bz - η • bs := by
      simp only [u, bz, bs, agentMean_sub, agentMean_smul, mcegMeanZ_def, mcegMeanS_def]
    have hmean_zh : bz_half =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) := by
      rw [show bz_half = mcegMeanZHalf P gx gy W η K₀ K z₀ t from rfl, mcegMeanZHalf_def,
        mcegZHalf_projZ_eq, agentMean_fastMix]
    have heq : mcegProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp gx gy W η K₀ K z₀ t =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) - P (Matrix.agentMean u) := by
      rw [mcegProjDeltaHalf_def, ← hmean_zh, hmean_u]
    rw [heq, norm_sub_rev]
    have hp := lem_proj_dc_mean hm hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp u
    have hu_le : ‖u - replicateLp (Matrix.agentMean u)‖ ≤ δ' := by
      have hsp : u - replicateLp (Matrix.agentMean u) =
          (mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)) -
            η • (mcegS P gx gy W η K₀ K z₀ t -
              replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)) := by
        simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul,
          mcegMeanZ_def, mcegMeanS_def]; module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; exact hsum
    exact hp.trans ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
      (div_eq_inv_mul _ _).symm)
  have hΔ_full : ‖mcegProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp gx gy W η K₀ K z₀ t‖ ≤ δ' / Real.sqrt m := by
    let u := mcegZ P gx gy W η K₀ K z₀ t - η • mcegSHalf P gx gy W η K₀ K z₀ t
    have hmean_u : Matrix.agentMean u = bz - η • bs_half := by
      simp only [u, bz, bs_half, agentMean_sub, agentMean_smul, mcegMeanZ_def, mcegMeanSHalf_def]
    have hmean_zn : bz_next =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) := by
      rw [show bz_next = mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) from rfl, mcegMeanZ_def,
        mcegZ_succ_projZ_eq, agentMean_fastMix]
    have heq : mcegProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
        hdom.convex_prodSetLp gx gy W η K₀ K z₀ t =
        Matrix.agentMean (projAgg Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
          hdom.convex_prodSetLp u) - P (Matrix.agentMean u) := by
      rw [mcegProjDeltaFull_def, ← hmean_zn, hmean_u]
    rw [heq, norm_sub_rev]
    have hp := lem_proj_dc_mean hm hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp u
    have hu_le : ‖u - replicateLp (Matrix.agentMean u)‖ ≤ δ' := by
      have hsp : u - replicateLp (Matrix.agentMean u) =
          (mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)) -
            η • (mcegSHalf P gx gy W η K₀ K z₀ t -
              replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ t)) := by
        simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul,
          mcegMeanZ_def, mcegMeanSHalf_def]; module
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; linarith
    exact hp.trans ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
      (div_eq_inv_mul _ _).symm)
  have hbz_mem := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ t
  have hbz_half_mem := mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K z₀ t
  have hbz_next_mem := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ (t + 1)
  have hterm_half : ‖bz_half - bz + η • bs + (bz_half - bz_next)‖ ≤
      2 * mcegC1Hat gx gy L D zStar := by
    calc ‖bz_half - bz + η • bs + (bz_half - bz_next)‖
        ≤ ‖bz_half - bz + η • bs‖ + ‖bz_half - bz_next‖ := norm_add_le _ _
      _ ≤ (‖bz_half - bz‖ + ‖η • bs‖) + ‖bz_half - bz_next‖ := by
          linarith [norm_add_le (bz_half - bz) (η • bs)]
      _ = ‖bz_half - bz‖ + ‖bz_half - bz_next‖ +
            η * ‖Matrix.agentMean (aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le,
            show bs = mcegMeanS P gx gy W η K₀ K z₀ t from rfl,
            mcegMeanS_eq_agentMean_aggSaddleGrad]
          ring
      _ ≤ 2 * D +
            (6 * L)⁻¹ * ‖Matrix.agentMean (aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t))‖ := by
          have hd1 : ‖bz_half - bz‖ ≤ D := hdom.prod_diam_le hbz_half_mem hbz_mem
          have hd2 : ‖bz_half - bz_next‖ ≤ D := hdom.prod_diam_le hbz_half_mem hbz_next_mem
          rw [hη]; linarith
      _ ≤ 2 * mcegC1Hat gx gy L D zStar :=
          two_diam_add_eta_norm_aggSaddleGrad_le hm hsmooth hdom hzStar_mem
            (by rw [← mcegMeanZ_def]; exact hbz_mem) (by rw [← mcegMeanZ_def]; exact hez_d)
  have hterm_full : ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖ ≤
      2 * mcegC1Hat gx gy L D zStar := by
    calc ‖bz_next - bz + η • bs_half + (bz_next - zStar)‖
        ≤ ‖bz_next - bz + η • bs_half‖ + ‖bz_next - zStar‖ := norm_add_le _ _
      _ ≤ (‖bz_next - bz‖ + ‖η • bs_half‖) + ‖bz_next - zStar‖ := by
          linarith [norm_add_le (bz_next - bz) (η • bs_half)]
      _ = ‖bz_next - bz‖ + ‖bz_next - zStar‖ +
            η * ‖Matrix.agentMean (aggSaddleGrad gx gy (mcegZHalf P gx gy W η K₀ K z₀ t))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le,
            show bs_half = mcegMeanSHalf P gx gy W η K₀ K z₀ t from rfl,
            mcegMeanSHalf_eq_agentMean_aggSaddleGrad]
          ring
      _ ≤ 2 * D + (6 * L)⁻¹ *
            ‖Matrix.agentMean (aggSaddleGrad gx gy (mcegZHalf P gx gy W η K₀ K z₀ t))‖ := by
          have hd1 : ‖bz_next - bz‖ ≤ D := hdom.prod_diam_le hbz_next_mem hbz_mem
          have hd2 : ‖bz_next - zStar‖ ≤ D := hdom.prod_diam_le hbz_next_mem hzStar_mem
          rw [hη]; linarith
      _ ≤ 2 * mcegC1Hat gx gy L D zStar :=
          two_diam_add_eta_norm_aggSaddleGrad_le hm hsmooth hdom hzStar_mem
            (by rw [← mcegMeanZHalf_def]; exact hbz_half_mem)
            (by rw [← mcegMeanZHalf_def]; exact hez_half_d)
  have hc1_nn : 0 ≤ mcegC1Hat gx gy L D zStar := mcegC1Hat_nonneg gx gy hL hdom.nonneg zStar
  have hp1 := mul_le_mul hterm_full hΔ_full (norm_nonneg _) (by positivity)
  have hp2 := mul_le_mul hterm_half hΔ_half (norm_nonneg _) (by positivity)
  have hring : 2 * (2 * mcegC1Hat gx gy L D zStar * (δ' / Real.sqrt m)) +
      2 * (2 * mcegC1Hat gx gy L D zStar * (δ' / Real.sqrt m)) =
      8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m := by ring
  linarith

/-- Uniform upper bound on `\hat\zeta_t` (`lem:hzeta`, `main.tex:639`, `appendix.tex:1625`):
`\hat\zeta_t ≤ 4 * L * η * (2 * κ + 3 * L * η) * δ'^2 / m + 8 * \hat C_1 * δ' / √m`. -/
theorem lem_hzeta {L μ D δ' : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) {η : ℝ} (hη : η = (6 * L)⁻¹) (K₀ K : ℕ)
    {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ) (hδ' : 0 < δ')
    (hρ_small : ρ ≤ δ' / (8 * (Real.sqrt m * D + δ')))
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hs₀ : η * ‖mcegS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0 -
      replicateLp (mcegMeanS (projZ (Optimization.prodSetLp X Y) hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp) gx gy W η K₀ K z₀ 0)‖ ≤ δ')
    (t : ℕ) :
    let Z := Optimization.prodSetLp X Y
    mcegZetaHat Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
        gx gy W L μ η K₀ K z₀ zStar t ≤
      4 * L * η * (2 * (L / μ) + 3 * L * η) * δ' ^ 2 / (m : ℝ) +
        8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m := by
  intro Z
  let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_pos : 0 < η := by rw [hη]; positivity
  obtain ⟨hez, hez_half, _, _, _, _⟩ :=
    lem_eg_err hsmooth hdom W hm hη K₀ K hρ hδ' hρ_small hz₀ hs₀ t
  have hproj := mceg_proj_perturbation_bound hsmooth hdom W hm hη K₀ K hρ hδ' hρ_small
    hz₀ hzStar_mem hs₀ t
  have hcons_sq : ‖mcegZHalf P gx gy W η K₀ K z₀ t -
        replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ t)‖ ^ 2 +
      ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ ^ 2 ≤
      δ' ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hez_half 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hez 2
    nlinarith [sq_nonneg δ']
  have hc_pos : 0 ≤ 4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) := by positivity
  have hp0 := mul_le_mul_of_nonneg_left hcons_sq hc_pos
  rw [mcegZetaHat_def]
  dsimp only at hproj ⊢
  have hring1 : 4 * L * η * (3 * L * η + 2 * (L / μ)) / (m : ℝ) * δ' ^ 2 =
      4 * L * η * (2 * (L / μ) + 3 * L * η) * δ' ^ 2 / (m : ℝ) := by ring
  linarith

end ConstrainedLemmas

/-- Geometric unrolling of an affine scalar recursion `u (t + 1) ≤ α * u t + c` with `α = 1 - γ`:
`u T ≤ α ^ T * u 0 + c / γ`. -/
theorem linear_rec_geom_bound {u : ℕ → ℝ} {α c : ℝ} (hα0 : 0 ≤ α) {γ : ℝ} (hγ : 0 < γ)
    (hα : α = 1 - γ) (hrec : ∀ t, u (t + 1) ≤ α * u t + c) (hc : 0 ≤ c) (T : ℕ) :
    u T ≤ α ^ T * u 0 + c / γ := by
  induction T with
  | zero => simp [div_nonneg hc hγ.le]
  | succ t ih =>
    calc u (t + 1) ≤ α * u t + c := hrec t
      _ ≤ α * (α ^ t * u 0 + c / γ) + c := by gcongr
      _ = α ^ (t + 1) * u 0 + (α * (c / γ) + c) := by ring
      _ = α ^ (t + 1) * u 0 + c / γ := by
          congr 1; rw [hα]; field_simp [hγ.ne']; ring

end ConsensusAndZetaHat


end Papers.arxiv_2202_00509
