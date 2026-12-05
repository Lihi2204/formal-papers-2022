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

public import Papers.arxiv_2202_00509.McsvreDefs

/-!
# Unconstrained Consensus and Descent Lemmas for Multi-Consensus SVRE (`MC-SVRE`)

Section 4.1 and Appendix B stepwise consensus-error lemmas (`\label{lem:diff-z12}`,
`\label{lem:errs12}`, `\label{lem:errz1}`, `\label{lem:err-s}`), mean-iterate descent inequality
(Lemma 4.2, `\label{lem:zw}`), and consensus-error contraction inequality (Lemma 4.3,
`\label{lem:error}`) for Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`) of Luo and Ye,
"Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### 1. Stepwise Consensus Error Lemmas (Appendix B.3) -/

section ConsensusErrorLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Weighted midpoint consensus bound (`lem:diff-z12`, sharp form keeping `1 - p` and `p`). -/
theorem lem_diff_z12_weighted (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {p η ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) {K : ℕ}
    (hρ : fastMixBound W K ≤ ρ) (st : McsvreState E₁ E₂ m) :
    ‖mcsvreZHalf id W p η K st -
        replicateLp (Matrix.agentMean (mcsvreZHalf id W p η K st))‖ ≤
      ρ * ((1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
        p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
        η * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖) := by
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hid : (WithLp.toLp 2 fun i ↦ id (mcsvreZPrime p st i - η • st.vs i)) =
      mcsvreZPrime p st - η • st.vs := by rfl
  let u := mcsvreZPrime p st - η • st.vs
  have hzh : mcsvreZHalf id W p η K st -
      replicateLp (Matrix.agentMean (mcsvreZHalf id W p η K st)) =
      fastMix W K u - replicateLp (Matrix.agentMean u) := by
    rw [mcsvreZHalf_def, hid, agentMean_fastMix]
  rw [hzh]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  have hsp : u - replicateLp (Matrix.agentMean u) =
      (mcsvreZPrime p st - replicateLp (Matrix.agentMean (mcsvreZPrime p st))) -
        η • (st.vs - replicateLp (Matrix.agentMean st.vs)) := by
    simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
    module
  rw [hsp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hη]
  linarith [lem_zpzw hp0 hp1 st]

/-- Midpoint consensus bound (`lem:diff-z12`, `appendix.tex:299-305`). -/
theorem lem_diff_z12 (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {p η ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) {K : ℕ}
    (hρ : fastMixBound W K ≤ ρ) (st : McsvreState E₁ E₂ m) :
    ‖mcsvreZHalf id W p η K st -
        replicateLp (Matrix.agentMean (mcsvreZHalf id W p η K st))‖ ≤
      ρ * (‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
        ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
        η * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖) := by
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  refine (lem_diff_z12_weighted W hp0 hp1 hη hρ st).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  nlinarith [norm_nonneg (st.vz - replicateLp (Matrix.agentMean st.vz)),
    norm_nonneg (st.vw - replicateLp (Matrix.agentMean st.vw))]

/-- Midpoint gradient-tracker consensus bound (`lem:errs12`, `appendix.tex:321-327`), valid for any
projection map `P` (used in both unconstrained and constrained regimes). -/
theorem lem_errs12 (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (p η : ℝ) {K : ℕ} {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) (j : Fin m → Fin n) :
    let vz_half := mcsvreZHalf P W p η K st
    ‖mcsvreSHalf P gx gy W p η K st j -
        replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j))‖ ≤
      ρ * (‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
        L * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
        L * Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ +
        L * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖) := by
  intro vz_half
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  let u := st.vs + mcsvreVHalf P gx gy W p η K st j - st.vv
  have hsh : mcsvreSHalf P gx gy W p η K st j -
      replicateLp (Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j)) =
      fastMix W K u - replicateLp (Matrix.agentMean u) := by
    rw [mcsvreSHalf_def, agentMean_fastMix]
  rw [hsh]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  have hsp : u - replicateLp (Matrix.agentMean u) =
      (st.vs - replicateLp (Matrix.agentMean st.vs)) +
        ((mcsvreVHalf P gx gy W p η K st j - st.vv) -
          replicateLp (Matrix.agentMean (mcsvreVHalf P gx gy W p η K st j - st.vv))) := by
    simp only [u, agentMean_sub, agentMean_add, replicateLp_sub, replicateLp_add]
    abel
  have hu_le : ‖u - replicateLp (Matrix.agentMean u)‖ ≤
      ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
        ‖mcsvreVHalf P gx gy W p η K st j - st.vv‖ := by
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add_right (lem_avg_norm _) _)
  have hvv_diff : ‖mcsvreVHalf P gx gy W p η K st j - st.vv‖ ≤ L * ‖vz_half - st.vw‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hsmooth.nonneg (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (mcsvreVHalf P gx gy W p η K st j - st.vv) i =
        compSaddleGrad gx gy i (j i) (vz_half i) - compSaddleGrad gx gy i (j i) (st.vw i) := by
      simp only [PiLp.sub_apply, mcsvreVHalf_apply, hvv, aggSaddleGrad_apply]; abel
    rw [hi, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hsmooth.compSaddleGrad_lipschitz i (j i) (vz_half i) (st.vw i)) 2
  have hvz_split : vz_half - st.vw =
      (vz_half - replicateLp (Matrix.agentMean vz_half)) +
        replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
        (replicateLp (Matrix.agentMean st.vw) - st.vw) := by
    rw [replicateLp_sub]; abel
  have hvz_tri : ‖vz_half - st.vw‖ ≤
      ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
        Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ +
        ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ := by
    rw [hvz_split]
    have h1 := norm_add_le
      ((vz_half - replicateLp (Matrix.agentMean vz_half)) +
        replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw))
      (replicateLp (Matrix.agentMean st.vw) - st.vw)
    have h2 := norm_add_le (vz_half - replicateLp (Matrix.agentMean vz_half))
      (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw))
    rw [norm_replicateLp, Fintype.card_fin] at h2
    rw [norm_sub_rev (replicateLp (Matrix.agentMean st.vw)) st.vw] at h1
    linarith
  linarith [mul_le_mul_of_nonneg_left hvz_tri hsmooth.nonneg]

/-- Weighted full-step consensus bound (`lem:errz1`, sharp form keeping `1 - p` and `p`). -/
theorem lem_errz1_weighted (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {p η ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) {K : ℕ}
    (hρ : fastMixBound W K ≤ ρ) (st : McsvreState E₁ E₂ m) (j : Fin m → Fin n) :
    ‖mcsvreZNext id gx gy W p η K st j -
        replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ≤
      ρ * ((1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
        p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
        η * ‖mcsvreSHalf id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreSHalf id gx gy W p η K st j))‖) := by
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  let sh := mcsvreSHalf id gx gy W p η K st j
  have hid : (WithLp.toLp 2 fun i ↦ id (mcsvreZPrime p st i - η • sh i)) =
      mcsvreZPrime p st - η • sh := by rfl
  let u := mcsvreZPrime p st - η • sh
  have hzn : mcsvreZNext id gx gy W p η K st j -
      replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j)) =
      fastMix W K u - replicateLp (Matrix.agentMean u) := by
    rw [mcsvreZNext_def, hid, agentMean_fastMix]
  rw [hzn]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  have hsp : u - replicateLp (Matrix.agentMean u) =
      (mcsvreZPrime p st - replicateLp (Matrix.agentMean (mcsvreZPrime p st))) -
        η • (sh - replicateLp (Matrix.agentMean sh)) := by
    simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul]
    module
  rw [hsp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hη]
  linarith [lem_zpzw hp0 hp1 st]

/-- Full-step consensus bound (`lem:errz1`, `appendix.tex:368-375`). -/
theorem lem_errz1 (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {p η ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) {K : ℕ}
    (hρ : fastMixBound W K ≤ ρ) (st : McsvreState E₁ E₂ m) (j : Fin m → Fin n) :
    ‖mcsvreZNext id gx gy W p η K st j -
        replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ≤
      ρ * (‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
        ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ +
        η * ‖mcsvreSHalf id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreSHalf id gx gy W p η K st j))‖) := by
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  refine (lem_errz1_weighted gx gy W hp0 hp1 hη hρ st j).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  nlinarith [norm_nonneg (st.vz - replicateLp (Matrix.agentMean st.vz)),
    norm_nonneg (st.vw - replicateLp (Matrix.agentMean st.vw))]

/-- Tracker consensus bound on a non-refresh step (`ξ.2 = false`), valid for any `P`. -/
theorem mcsvre_step_vs_err_false (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (p η : ℝ) {K : ℕ} {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) (j : Fin m → Fin n) :
    ‖(mcsvreStep P gx gy W p η K st (j, false)).vs -
        replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st (j, false)).vs)‖ ≤
      ρ * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ := by
  have hvs_eq : (mcsvreStep P gx gy W p η K st (j, false)).vs = fastMix W K st.vs := by
    rw [mcsvreStep_vs, mcsvreStep_vw]
    simp only [Bool.false_eq_true, ↓reduceIte, hvv, add_sub_cancel_right]
  rw [hvs_eq, agentMean_fastMix]
  exact norm_fastMix_sub_replicateLp_le W K hρ st.vs

/-- Tracker consensus bound on a refresh step (`ξ.2 = true`), valid for any `P`. -/
theorem mcsvre_step_vs_err_true (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (p η : ℝ) {K : ℕ} {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) (j : Fin m → Fin n) :
    ‖(mcsvreStep P gx gy W p η K st (j, true)).vs -
        replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st (j, true)).vs)‖ ≤
      ρ * (‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
        L * ‖mcsvreZNext P gx gy W p η K st j - st.vw‖) := by
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  let vz_next := mcsvreZNext P gx gy W p η K st j
  let u := st.vs + aggSaddleGrad gx gy vz_next - st.vv
  have hvs_eq : (mcsvreStep P gx gy W p η K st (j, true)).vs = fastMix W K u := by
    rw [mcsvreStep_vs, mcsvreStep_vw]
    simp only [↓reduceIte]; rfl
  rw [hvs_eq, agentMean_fastMix]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans (mul_le_mul_of_nonneg_left ?_ hρ0)
  have hsp : u - replicateLp (Matrix.agentMean u) =
      (st.vs - replicateLp (Matrix.agentMean st.vs)) +
        ((aggSaddleGrad gx gy vz_next - aggSaddleGrad gx gy st.vw) -
          replicateLp (Matrix.agentMean
            (aggSaddleGrad gx gy vz_next - aggSaddleGrad gx gy st.vw))) := by
    simp only [u, hvv, agentMean_sub, agentMean_add, replicateLp_sub, replicateLp_add]
    abel
  rw [hsp]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((lem_avg_norm _).trans (hsmooth.aggSaddleGrad_lipschitz vz_next st.vw)) _)

/-- Expected full-step gradient-tracker consensus bound (`lem:err-s`, `appendix.tex:417-424`),
valid for any projection map `P`. -/
theorem lem_err_s (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) (hn : 0 < n) {L p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (η : ℝ) {K : ℕ} {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) :
    let vz_half := mcsvreZHalf P W p η K st
    ∫ ξ, ‖(mcsvreStep P gx gy W p η K st ξ).vs -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vs)‖
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) ≤
      ρ * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
        ρ * L * (∫ ξ,
          (‖mcsvreZNext P gx gy W p η K st ξ.1 -
              replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ +
            2 * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖)
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
        ρ * L * Real.sqrt m * (∫ ξ,
          (‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) -
              Matrix.agentMean vz_half‖ +
            ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖)
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) := by
  intro vz_half
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hpt : ∀ ξ : StepSample m n,
      ‖(mcsvreStep P gx gy W p η K st ξ).vs -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vs)‖ ≤
        ρ * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
          ρ * L * (‖mcsvreZNext P gx gy W p η K st ξ.1 -
              replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ +
            2 * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖) +
          ρ * L * Real.sqrt m *
            (‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) -
                Matrix.agentMean vz_half‖ +
              ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖) := fun ⟨j, b⟩ ↦ by
    have hextra_nn : 0 ≤ ρ * L * (‖mcsvreZNext P gx gy W p η K st j -
            replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K st j))‖ +
          2 * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
          ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖) +
        ρ * L * Real.sqrt m *
          (‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st j) - Matrix.agentMean vz_half‖ +
            ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖) := by
      have hL0 := hsmooth.nonneg
      positivity
    cases b with
    | false =>
      linarith [mcsvre_step_vs_err_false P gx gy W p η hρ hvv j]
    | true =>
      have ht := mcsvre_step_vs_err_true P hsmooth W p η hρ hvv j
      let vz_next := mcsvreZNext P gx gy W p η K st j
      have hsp1 : vz_next - st.vw =
          (vz_next - replicateLp (Matrix.agentMean vz_next)) +
            replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half) +
            ((replicateLp (Matrix.agentMean vz_half) - vz_half) +
              (vz_half - replicateLp (Matrix.agentMean vz_half)) +
              (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
                (replicateLp (Matrix.agentMean st.vw) - st.vw))) := by
        rw [replicateLp_sub, replicateLp_sub]; abel
      have htri : ‖vz_next - st.vw‖ ≤
          (‖vz_next - replicateLp (Matrix.agentMean vz_next)‖ +
            2 * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖) +
          Real.sqrt m * (‖Matrix.agentMean vz_next - Matrix.agentMean vz_half‖ +
            ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖) := by
        rw [hsp1]
        have h1 := norm_add_le
          ((vz_next - replicateLp (Matrix.agentMean vz_next)) +
            replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half))
          ((replicateLp (Matrix.agentMean vz_half) - vz_half) +
            (vz_half - replicateLp (Matrix.agentMean vz_half)) +
            (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
              (replicateLp (Matrix.agentMean st.vw) - st.vw)))
        have h2 := norm_add_le (vz_next - replicateLp (Matrix.agentMean vz_next))
          (replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half))
        have h3 := norm_add_le
          ((replicateLp (Matrix.agentMean vz_half) - vz_half) +
            (vz_half - replicateLp (Matrix.agentMean vz_half)))
          (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
            (replicateLp (Matrix.agentMean st.vw) - st.vw))
        have h4 := norm_add_le (replicateLp (Matrix.agentMean vz_half) - vz_half)
          (vz_half - replicateLp (Matrix.agentMean vz_half))
        have h5 := norm_add_le (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw))
          (replicateLp (Matrix.agentMean st.vw) - st.vw)
        rw [norm_replicateLp, Fintype.card_fin] at h2 h5
        rw [norm_sub_rev (replicateLp (Matrix.agentMean vz_half)) vz_half] at h4
        rw [norm_sub_rev (replicateLp (Matrix.agentMean st.vw)) st.vw] at h5
        linarith
      have hm_tri := mul_le_mul_of_nonneg_left htri (mul_nonneg hρ0 hsmooth.nonneg)
      linarith
  refine (integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt).trans_eq ?_
  rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_mcsvreStepMeasure_const, integral_const_mul, integral_const_mul]

end ConsensusErrorLemmas

/-! ### 2. Lemma 4.2 (`\label{lem:zw}`) and Lemma 4.3 (`\label{lem:error}`) -/

section ZwAndErrorLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Shared positivity and `≥ 1` bounds on `(n : ℝ)` and `√n` for `0 < n`. -/
theorem nat_cast_pos_and_sqrt (hn : 0 < n) :
    (0 : ℝ) < n ∧ (1 : ℝ) ≤ n ∧ (0 : ℝ) < Real.sqrt n ∧ (1 : ℝ) ≤ Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact ⟨hn_pos, hn_ge1, Real.sqrt_pos.mpr hn_pos,
    Real.sqrt_one ▸ Real.sqrt_le_sqrt hn_ge1⟩

/-- Expected squared mean-step increment `\delta_t = E_t[mcsvreDeltaStep]` (`main.tex:351`). -/
noncomputable def mcsvreExpectedDelta (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) : ℝ :=
  ∫ ξ, mcsvreDeltaStep P gx gy W p η K st ξ.1 ∂(mcsvreStepMeasure m n hn p hp0 hp1)

theorem mcsvreExpectedDelta_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    mcsvreExpectedDelta P gx gy W hn p hp0 hp1 η K st =
      ∫ ξ, mcsvreDeltaStep P gx gy W p η K st ξ.1
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) := by rfl

theorem mcsvreExpectedDelta_nonneg (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    0 ≤ mcsvreExpectedDelta P gx gy W hn p hp0 hp1 η K st := by
  rw [mcsvreExpectedDelta_def]
  exact integral_nonneg fun ξ ↦ mcsvreDeltaStep_nonneg P gx gy W p η K st ξ.1

/-- Commute finite-support `mcsvreStepMeasure` expectation inside `⟪·, v⟫_ℝ`. -/
theorem integral_inner_mcsvreStepMeasure_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (m n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : StepSample m n → H) (v : H) :
    ∫ ξ, ⟪G ξ, v⟫_ℝ ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      ⟪∫ ξ, G ξ ∂(mcsvreStepMeasure m n hn p hp0 hp1), v⟫_ℝ := by
  rw [integral_fintype (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _),
    integral_fintype (integrable_mcsvreStepMeasure m n hn p hp0 hp1 G), sum_inner]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [real_inner_smul_left, smul_eq_mul]

private lemma real_add_three_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma real_add_four_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma mcsvre_unconstrained_int_upper {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hn : 0 < n) {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hη_pos : 0 < η) (K : ℕ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) (zStar : ZPoint E₁ E₂) :
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    let bz := Matrix.agentMean st.vz
    let bw := Matrix.agentMean st.vw
    let vz_half := mcsvreZHalf id W p η K st
    let bz_half := Matrix.agentMean vz_half
    (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) ≤
      (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 +
        (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1),
            zStar - bz_half⟫_ℝ ∂μ_step) -
        (3 / 4 : ℝ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) -
        (p - (21 / 4 : ℝ) * η ^ 2 * L ^ 2) * ‖bz_half - bw‖ ^ 2 +
        (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := by
  intro μ_step bz bw vz_half bz_half
  set bs := Matrix.agentMean st.vs
  have hpt_id : ∀ ξ : StepSample m n,
      let bz_next := Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)
      let bs_half := Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1)
      ‖bz_next - zStar‖ ^ 2 ≤
        (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 +
          2 * η * ⟪bs_half, zStar - bz_half⟫_ℝ -
          (3 / 4 : ℝ) * ‖bz_half - bz_next‖ ^ 2 -
          (p - (21 / 4 : ℝ) * η ^ 2 * L ^ 2) * ‖bz_half - bw‖ ^ 2 +
          (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := fun ξ ↦ by
    intro bz_next bs_half
    have hzp_mean : Matrix.agentMean (mcsvreZPrime p st) = (1 - p) • bz + p • bw :=
      agentMean_mcsvreZPrime p st
    have hzh_mean : bz_half = ((1 - p) • bz + p • bw) - η • bs := by
      rw [show bz_half = Matrix.agentMean (mcsvreZHalf id W p η K st) from rfl,
        mcsvreMeanZHalf_id W p η K st, hzp_mean]
    have hzn_mean : bz_next = ((1 - p) • bz + p • bw) - η • bs_half := by
      rw [show bz_next = Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) from rfl,
        mcsvreMeanZNext_id gx gy W p η K st ξ.1, hzp_mean]
    have hstep_diff : bz_half - bz_next = η • (bs_half - bs) := by
      rw [hzh_mean, hzn_mean]; module
    have heq0 : 2 * ⟪bz_next - ((1 - p) • bz + (1 - (1 - p)) • bw), zStar - bz_next⟫_ℝ +
        2 * ⟪bz_half - ((1 - p) • bz + (1 - (1 - p)) • bw), bz_next - bz_half⟫_ℝ +
        2 * η * ⟪bs_half, zStar - bz_half⟫_ℝ +
        2 * η * ⟪bs_half - bs, bz_half - bz_next⟫_ℝ = 0 := by
      have d1 : bz_next - ((1 - p) • bz + (1 - (1 - p)) • bw) = -(η • bs_half) := by
        rw [sub_sub_cancel, hzn_mean]; abel
      have d2 : bz_half - ((1 - p) • bz + (1 - (1 - p)) • bw) = -(η • bs) := by
        rw [sub_sub_cancel, hzh_mean]; abel
      have d3 : zStar - bz_next = (zStar - bz_half) + (bz_half - bz_next) := by abel
      have d4 : bz_next - bz_half = -(bz_half - bz_next) := by abel
      rw [d1, d2, d3, d4, inner_neg_left, inner_neg_left, inner_neg_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
      ring
    have hc1 := convex_combo_norm_sq_split (1 - p) bz bw bz_next zStar
    have hc2 := convex_combo_norm_sq_split (1 - p) bz bw bz_half bz_next
    rw [hc1, hc2, sub_sub_cancel] at heq0
    rw [norm_sub_rev bz bz_next, norm_sub_rev bw bz_next] at heq0
    have hsh_inner : 2 * η * ⟪bs_half - bs, bz_half - bz_next⟫_ℝ =
        -(3 / 4 : ℝ) * ‖bz_half - bz_next‖ ^ 2 +
          (7 / 4 : ℝ) * ‖bz_half - bz_next‖ ^ 2 +
          ‖bz_half - bz_next‖ ^ 2 := by
      have hid_sq : 2 * η * ⟪bs_half - bs, bz_half - bz_next⟫_ℝ =
          2 * ‖bz_half - bz_next‖ ^ 2 := by
        calc 2 * η * ⟪bs_half - bs, bz_half - bz_next⟫_ℝ
            = 2 * ⟪η • (bs_half - bs), bz_half - bz_next⟫_ℝ := by
                rw [real_inner_smul_left]; ring
          _ = 2 * ‖bz_half - bz_next‖ ^ 2 := by
                rw [← hstep_diff, real_inner_self_eq_norm_sq]
      rw [hid_sq]; ring
    have hnorm_step_sq : ‖bz_half - bz_next‖ ^ 2 = η ^ 2 * ‖bs_half - bs‖ ^ 2 := by
      rw [hstep_diff, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
    have hbs_le : (7 / 4 : ℝ) * ‖bz_half - bz_next‖ ^ 2 ≤
        (21 / 4 : ℝ) * η ^ 2 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
          (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) := by
      have hraw : ‖bs_half - bs‖ ^ 2 ≤
          3 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
            3 * L ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) :=
        mcsvre_step_sHalf_sub_s_sq_le id hsmooth W p η K hvv ξ.1
      have hm_bs := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (7 / 4 : ℝ) * η ^ 2)
      rw [hnorm_step_sq]
      linarith [show (7 / 4 : ℝ) * η ^ 2 *
          (3 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
            3 * L ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2)) =
        (21 / 4 : ℝ) * η ^ 2 * L ^ 2 * ‖bz_half - bw‖ ^ 2 +
          (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) by ring]
    have hdrop_z : 0 ≤ (1 - p) * ‖bz_half - bz‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)
    linarith
  refine (integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt_id).trans_eq ?_
  rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_sub (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
    integral_mcsvreStepMeasure_const, integral_mcsvreStepMeasure_const,
    integral_mcsvreStepMeasure_const, integral_const_mul (3 / 4 : ℝ)]

private lemma mcsvre_unconstrained_exp_inner_le [CompleteSpace E₁] [CompleteSpace E₂]
    {L μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη_pos : 0 < η) (K : ℕ)
    {st : McsvreState E₁ E₂ m} (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv)
    {zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    let vz_half := mcsvreZHalf id W p η K st
    let bz_half := Matrix.agentMean vz_half
    ∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1), zStar - bz_half⟫_ℝ
        ∂μ_step ≤
      -(η * μ / 2) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
        (η * μ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) +
        (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
  intro μ_step vz_half bz_half
  have hμ : 0 < μ := hsc.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [integral_const_mul, integral_inner_mcsvreStepMeasure_left]
  set es_mean := ∫ ξ, Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1) ∂μ_step
  have hopt : 0 ≤ ⟪globalSaddleGrad gx gy zStar, bz_half - zStar⟫_ℝ :=
    lem_optimal convex_univ convex_univ ⟨Set.mem_univ _, Set.mem_univ _⟩ hzStar hsmooth
      ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hsm := lem_mm_strongly_monotone hsc hsmooth bz_half zStar
  have hmono : ⟪globalSaddleGrad gx gy bz_half, zStar - bz_half⟫_ℝ ≤
      -μ * ‖bz_half - zStar‖ ^ 2 := by
    have hrev : zStar - bz_half = -(bz_half - zStar) := by abel
    rw [hrev, inner_neg_right]
    rw [inner_sub_left] at hsm; linarith
  have hy := two_inner_le_young (by positivity : 0 < 4 / μ)
    (es_mean - globalSaddleGrad gx gy bz_half) (zStar - bz_half)
  rw [show (4 / μ)⁻¹ = μ / 4 by field_simp [hμ.ne'], norm_sub_rev zStar bz_half] at hy
  have hgrad_sq : ‖es_mean - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (lem_grad_avg_sHalf id hm hn hsmooth W hp0 hp1 η K hvs) 2
    refine h1.trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
  have hdet : 2 * η * ⟪es_mean, zStar - bz_half⟫_ℝ ≤
      -(η * μ) * ‖bz_half - zStar‖ ^ 2 +
        (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
    have hsp_in : ⟪es_mean, zStar - bz_half⟫_ℝ =
        ⟪globalSaddleGrad gx gy bz_half, zStar - bz_half⟫_ℝ +
          ⟪es_mean - globalSaddleGrad gx gy bz_half, zStar - bz_half⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hm_grad := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 4 / μ)
    have hraw : 2 * ⟪es_mean, zStar - bz_half⟫_ℝ ≤
        -μ * ‖bz_half - zStar‖ ^ 2 +
          (4 / μ) * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) := by
      linarith [mul_nonneg hμ.le (sq_nonneg ‖bz_half - zStar‖)]
    have hm_eta := mul_le_mul_of_nonneg_left hraw hη_pos.le
    have halg : η * ((4 / μ) * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2)) =
        (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
      ring
    linarith
  have htri_int : -(η * μ) * ‖bz_half - zStar‖ ^ 2 ≤
      -(η * μ / 2) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
      (η * μ) *
        (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2
          ∂μ_step) := by
    have hpt_tri : ∀ ξ : StepSample m n,
        -(η * μ) * ‖bz_half - zStar‖ ^ 2 ≤
          -(η * μ / 2) *
            ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 +
          (η * μ) *
            ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 := fun ξ ↦ by
      set zn := Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)
      have h2 : ‖zn - zStar‖ ^ 2 ≤
          2 * (‖bz_half - zStar‖ ^ 2 + ‖bz_half - zn‖ ^ 2) := by
        calc ‖zn - zStar‖ ^ 2
            = ‖(bz_half - zStar) + -(bz_half - zn)‖ ^ 2 := by congr 2; abel
          _ ≤ 2 * (‖bz_half - zStar‖ ^ 2 + ‖-(bz_half - zn)‖ ^ 2) :=
              norm_add_two_sq_le _ _
          _ = 2 * (‖bz_half - zStar‖ ^ 2 + ‖bz_half - zn‖ ^ 2) := by rw [norm_neg]
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * μ / 2)]
    have hint_tri := integral_mcsvreStepMeasure_mono m n hn p hp0 hp1 hpt_tri
    rw [integral_mcsvreStepMeasure_const,
      integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
        (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
      integral_const_mul, integral_const_mul] at hint_tri
    exact hint_tri
  linarith

/-- Unconstrained `MC-SVRE` mean-iterate descent inequality (`lem:zw`, `main.tex:341-352`), valid
for all `0 < n` and `c₁ : ℝ`. -/
theorem lem_zw [CompleteSpace E₁] [CompleteSpace E₂] [Nontrivial (ZPoint E₁ E₂)]
    {L μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hm : 0 < m) (hn : 0 < n) {p η : ℝ} (hp : p = (2 * (n : ℝ))⁻¹)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : η = (6 * Real.sqrt n * L)⁻¹)
    (c₁ : ℝ) {K : ℕ} (hK1 : fastMixBound W K ≤ 1)
    {st : McsvreState E₁ E₂ m} (hvv : st.vv = aggSaddleGrad gx gy st.vw)
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv)
    {zStar : ZPoint E₁ E₂}
    (hzStar : IsSaddlePointOn Set.univ Set.univ (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    (1 + η * μ / 2 - c₁ * p) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2 ∂μ_step) +
      c₁ * (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2 ∂μ_step) ≤
      (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
        (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 -
        mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st / (3 * (n : ℝ)) +
        8 * L * η * (2 * (L / μ) + 3 * L * η) * mcsvreErrVecSq η st / (m : ℝ) := by
  intro μ_step
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hn_pos, hn_ge1, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hηL : η * L = (6 * Real.sqrt n)⁻¹ := by rw [hη]; field_simp [hL.ne', hsn_pos.ne']
  have hηL_sq : η ^ 2 * L ^ 2 = (36 * (n : ℝ))⁻¹ := by
    have h1 : (η * L) ^ 2 = ((6 * Real.sqrt n)⁻¹) ^ 2 := congrArg (· ^ 2) hηL
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1
    linarith [show (6 : ℝ) ^ 2 = 36 by norm_num]
  have hημ_le : η * μ ≤ 1 / 6 := by
    have h1 : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη_pos.le
    rw [hηL] at h1
    have h6 : (6 : ℝ) ≤ 6 * Real.sqrt n := by linarith
    exact (h1.trans ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h6)).trans_eq (by norm_num)
  set bz := Matrix.agentMean st.vz
  set bw := Matrix.agentMean st.vw
  set bs := Matrix.agentMean st.vs
  set vz_half := mcsvreZHalf id W p η K st
  set bz_half := Matrix.agentMean vz_half
  have hint_id : (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2
        ∂μ_step) ≤
      (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 +
        (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1),
            zStar - bz_half⟫_ℝ ∂μ_step) -
        (3 / 4 : ℝ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) -
        (p - (21 / 4 : ℝ) * η ^ 2 * L ^ 2) * ‖bz_half - bw‖ ^ 2 +
        (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) :=
    mcsvre_unconstrained_int_upper hsmooth W hn hp0 hp1 hη_pos K hvv zStar
  have hexp_inner : (∫ ξ,
        2 * η * ⟪Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1), zStar - bz_half⟫_ℝ
        ∂μ_step) ≤
      -(η * μ / 2) *
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
        (η * μ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) +
        (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 :=
    mcsvre_unconstrained_exp_inner_le hsmooth hsc W hm hn hp0 hp1 hη_pos K hvs hzStar
  -- Bound consensus error `‖vz_half - 1 bz_half‖^2 + ‖st.vw - 1 bw‖^2 ≤ 4 * mcsvreErrVecSq`
  have herr4 : ‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2 ≤
      4 * mcsvreErrVecSq η st := by
    have hzh_le := lem_diff_z12 W hp0 hp1 hη_pos.le hK1 st
    have h1 : ‖vz_half - replicateLp bz_half‖ ≤
        ‖st.vz - replicateLp bz‖ + ‖st.vw - replicateLp bw‖ +
          η * ‖st.vs - replicateLp bs‖ :=
      hzh_le.trans (mul_le_of_le_one_left (by positivity) (le_refl 1))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (real_add_three_sq_le ‖st.vz - replicateLp bz‖ ‖st.vw - replicateLp bw‖
        (η * ‖st.vs - replicateLp bs‖))
    rw [mcsvreErrVecSq_def]
    have hbz_eq : bz = Matrix.agentMean st.vz := rfl
    have hbw_eq : bw = Matrix.agentMean st.vw := rfl
    have hbs_eq : bs = Matrix.agentMean st.vs := rfl
    rw [← hbz_eq, ← hbw_eq, ← hbs_eq]
    linarith [sq_nonneg ‖st.vz - replicateLp bz‖, sq_nonneg (η * ‖st.vs - replicateLp bs‖)]
  have hdelta_split : mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st =
      (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) +
        ‖bz_half - bw‖ ^ 2 := by
    rw [mcsvreExpectedDelta_def]
    simp_rw [mcsvreDeltaStep_def]
    rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _), integral_mcsvreStepMeasure_const]
  have hc_step1 : (3 * (n : ℝ))⁻¹ ≤ 3 / 4 - η * μ := by
    have h1 : (3 * (n : ℝ))⁻¹ ≤ 1 / 3 := by
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hc_step2 : (3 * (n : ℝ))⁻¹ ≤ p - (21 / 4 : ℝ) * η ^ 2 * L ^ 2 := by
    rw [hp, mul_assoc (21 / 4 : ℝ), hηL_sq]
    have hdiff : (2 * (n : ℝ))⁻¹ - (21 / 4 : ℝ) * (36 * (n : ℝ))⁻¹ - (3 * (n : ℝ))⁻¹ =
        (48 * (n : ℝ))⁻¹ := by
      field_simp [hn_pos.ne']; ring
    have hpos : 0 ≤ (48 * (n : ℝ))⁻¹ := by positivity
    linarith
  have hm_d1 : (3 * (n : ℝ))⁻¹ *
        (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) ≤
      (3 / 4 - η * μ) *
        (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) :=
    mul_le_mul_of_nonneg_right hc_step1
      (integral_nonneg fun ξ ↦
        sq_nonneg ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖)
  have hm_d2 := mul_le_mul_of_nonneg_right hc_step2 (sq_nonneg ‖bz_half - bw‖)
  have herr_comb : (4 * L * η * (L / μ) / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
        (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) ≤
      8 * L * η * (2 * (L / μ) + 3 * L * η) * mcsvreErrVecSq η st / (m : ℝ) := by
    have hc_le1 : 4 * L * η * (L / μ) / (m : ℝ) + (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) ≤
        2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      have hsq : 0 ≤ L ^ 2 * η ^ 2 := by positivity
      linarith
    have hc_le2 : (21 / 4 : ℝ) * L ^ 2 * η ^ 2 / (m : ℝ) ≤
        2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      have hpos : 0 ≤ 4 * L * η * (L / μ) := by positivity
      have hsq : 0 ≤ L ^ 2 * η ^ 2 := by positivity
      linarith
    have hm1 := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg ‖vz_half - replicateLp bz_half‖)
    have hm2 := mul_le_mul_of_nonneg_right hc_le2 (sq_nonneg ‖st.vw - replicateLp bw‖)
    have hm4 := mul_le_mul_of_nonneg_left herr4
      (by positivity : 0 ≤ 2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ))
    linarith [show (2 * L * η * (2 * (L / μ) + 3 * L * η) / (m : ℝ)) * (4 * mcsvreErrVecSq η st) =
      8 * L * η * (2 * (L / μ) + 3 * L * η) * mcsvreErrVecSq η st / (m : ℝ) by ring]
  have hw_rec : (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vw - zStar‖ ^ 2
        ∂μ_step) =
      p * (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
        (1 - p) * ‖bw - zStar‖ ^ 2 :=
    mcsvre_step_w_dist_sq id gx gy W hn hp0 hp1 η K st zStar
  have hvz_step : (∫ ξ, ‖Matrix.agentMean (mcsvreStep id gx gy W p η K st ξ).vz - zStar‖ ^ 2
        ∂μ_step) =
      ∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step := by
    simp_rw [mcsvreStep_vz]
  rw [hvz_step, hw_rec]
  have hd_div : mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st / (3 * (n : ℝ)) =
      (3 * (n : ℝ))⁻¹ *
        ((∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) +
          ‖bz_half - bw‖ ^ 2) := by
    rw [hdelta_split, div_eq_inv_mul]
  rw [hd_div]
  generalize
    (∫ ξ, ‖Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) = I_zn
    at hint_id hexp_inner ⊢
  generalize
    (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf id gx gy W p η K st ξ.1),
        zStar - bz_half⟫_ℝ ∂μ_step) = I_in at hint_id hexp_inner
  generalize
    (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext id gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) =
      I_step at hint_id hexp_inner hm_d1 ⊢
  linarith [show (1 + η * μ / 2 - c₁ * p) * I_zn + c₁ * (p * I_zn + (1 - p) * ‖bw - zStar‖ ^ 2) =
      (1 + η * μ / 2) * I_zn + c₁ * (1 - p) * ‖bw - zStar‖ ^ 2 by ring,
    show ‖Matrix.agentMean st.vz - zStar‖ ^ 2 = ‖bz - zStar‖ ^ 2 from rfl,
    show ‖Matrix.agentMean st.vw - zStar‖ ^ 2 = ‖bw - zStar‖ ^ 2 from rfl]

/-- Unconstrained `MC-SVRE` consensus error contraction (`lem:error`, `main.tex:355-362`), valid
for all `0 < n` and `ρ ≤ 1 / √291`. -/
theorem lem_error {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hn : 0 < n) {p η ρ : ℝ} (hp : p = (2 * (n : ℝ))⁻¹)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : η = (6 * Real.sqrt n * L)⁻¹)
    {K : ℕ} (hρ : fastMixBound W K ≤ ρ) (hρ_top : ρ ≤ 1 / Real.sqrt 291)
    {st : McsvreState E₁ E₂ m} (hvv : st.vv = aggSaddleGrad gx gy st.vw) :
    let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
    ∫ ξ, mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st ξ) ∂μ_step ≤
      (1 - (3 * (n : ℝ))⁻¹) * mcsvreErrVecSq η st +
        4 * ρ ^ 2 * (m : ℝ) * mcsvreExpectedDelta id gx gy W hn p hp0 hp1 η K st := by
  intro μ_step
  have hL : 0 < L := hsmooth.pos
  obtain ⟨hn_pos, hn_ge1, hsn_pos, hsn_ge1⟩ := nat_cast_pos_and_sqrt hn
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  have hρ2 : ρ ^ 2 ≤ 1 / 291 := by
    refine (pow_le_pow_left₀ hρ0 hρ_top 2).trans_eq ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hρ1 : ρ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one; linarith
  have hp_half : p ≤ 1 / 2 := by
    rw [hp, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hηL : η * L = (6 * Real.sqrt n)⁻¹ := by rw [hη]; field_simp [hL.ne', hsn_pos.ne']
  have hηL_le : η * L ≤ 1 / 6 := by
    rw [hηL, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hηL_sq : (η * L) ^ 2 = (36 * (n : ℝ))⁻¹ := by
    rw [hηL, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
  set R₁ := ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖
  set R₂ := ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖
  set R₃ := η * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖
  have hR₁ : 0 ≤ R₁ := norm_nonneg _
  have hR₂ : 0 ≤ R₂ := norm_nonneg _
  have hR₃ : 0 ≤ R₃ := mul_nonneg hη_pos.le (norm_nonneg _)
  set vz_half := mcsvreZHalf id W p η K st
  set d_hw := Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖
  have hd_hw0 : 0 ≤ d_hw := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  -- 1) `ez_half ≤ R₁ + R₂ + R₃`
  have hez_half1 : ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ≤ R₁ + R₂ + R₃ :=
    (lem_diff_z12 W hp0 hp1 hη_pos.le hρ st).trans
      (mul_le_of_le_one_left (by positivity) hρ1)
  -- 2) Pointwise `ez_next(j)^2 ≤ ρ^2 * (16 R₁^2 + (4 / n) R₂^2 + 16 R₃^2 + (1/9) d_hw^2)`
  have hez_next_sq : ∀ j : Fin m → Fin n,
      ‖mcsvreZNext id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ^ 2 ≤
        ρ ^ 2 * (16 * R₁ ^ 2 + (4 / (n : ℝ)) * R₂ ^ 2 + 16 * R₃ ^ 2 + (1 / 9 : ℝ) * d_hw ^ 2) ∧
      ‖mcsvreZNext id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ≤
        2 * R₁ + 2 * R₂ + 2 * R₃ + d_hw := fun j ↦ by
    have hsh := mul_le_mul_of_nonneg_left (lem_errs12 id hsmooth W p η hρ hvv j) hη_pos.le
    have hsh_lin : η * ‖mcsvreSHalf id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreSHalf id gx gy W p η K st j))‖ ≤
        (η * L) * R₁ + 2 * (η * L) * R₂ + 2 * R₃ + (η * L) * d_hw := by
      have h1 : η * (ρ * (‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
            L * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            L * Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ +
            L * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖)) =
          ρ * (R₃ + (η * L) * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            (η * L) * d_hw + (η * L) * R₂) := by
        simp only [R₃, R₂, d_hw]; ring
      rw [h1] at hsh
      have h2 := hsh.trans (mul_le_of_le_one_left (by positivity) hρ1)
      have hm_zh := mul_le_mul_of_nonneg_left hez_half1 (by positivity : 0 ≤ η * L)
      rw [mul_add, mul_add] at hm_zh
      have hm_r3 : (η * L) * R₃ ≤ R₃ := mul_le_of_le_one_left hR₃ (hηL_le.trans (by norm_num))
      linarith
    have hzn := lem_errz1_weighted gx gy W hp0 hp1 hη_pos.le hρ st j
    have hzn_lin : ‖mcsvreZNext id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ≤
        ρ * (2 * R₁ + (p + 2 * (η * L)) * R₂ + 2 * R₃ + (1 / 6 : ℝ) * d_hw) := by
      refine hzn.trans (mul_le_mul_of_nonneg_left ?_ hρ0)
      have hm1 : (1 - p) * R₁ ≤ R₁ := mul_le_of_le_one_left hR₁ (sub_le_self 1 hp0)
      have hm2 : (η * L) * R₁ ≤ R₁ := mul_le_of_le_one_left hR₁ (hηL_le.trans (by norm_num))
      have hm3 : (η * L) * d_hw ≤ (1 / 6 : ℝ) * d_hw := mul_le_mul_of_nonneg_right hηL_le hd_hw0
      change (1 - p) * R₁ + p * R₂ +
          η * ‖mcsvreSHalf id gx gy W p η K st j -
            replicateLp (Matrix.agentMean (mcsvreSHalf id gx gy W p η K st j))‖ ≤
        2 * R₁ + (p + 2 * (η * L)) * R₂ + 2 * R₃ + (1 / 6 : ℝ) * d_hw
      linarith
    have hzn_coarse : ‖mcsvreZNext id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ≤
        2 * R₁ + 2 * R₂ + 2 * R₃ + d_hw := by
      refine hzn_lin.trans ((mul_le_of_le_one_left (by positivity) hρ1).trans ?_)
      have hm1 : (p + 2 * (η * L)) * R₂ ≤ 2 * R₂ :=
        mul_le_mul_of_nonneg_right (by linarith) hR₂
      linarith
    have hp_eta_sq : (p + 2 * (η * L)) ^ 2 ≤ (1 / (n : ℝ)) := by
      have hcs : (p + 2 * (η * L)) ^ 2 ≤ 2 * p ^ 2 + 8 * (η * L) ^ 2 := by
        linarith [sq_nonneg (p - 2 * (η * L)),
          show (p + 2 * (η * L)) ^ 2 + (p - 2 * (η * L)) ^ 2 =
            2 * p ^ 2 + 8 * (η * L) ^ 2 by ring]
      have hp2_le : p ^ 2 ≤ (4 * (n : ℝ))⁻¹ := by
        rw [hp, inv_pow, mul_pow]
        have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn_ge1 two_ne_zero
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      rw [hηL_sq] at hcs
      have hsum : 2 * (4 * (n : ℝ))⁻¹ + 8 * (36 * (n : ℝ))⁻¹ ≤ 1 / (n : ℝ) := by
        have hdiff : 1 / (n : ℝ) - (2 * (4 * (n : ℝ))⁻¹ + 8 * (36 * (n : ℝ))⁻¹) =
            (5 / 18 : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        have hpos : 0 ≤ (5 / 18 : ℝ) / (n : ℝ) := by positivity
        linarith
      linarith
    have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hzn_lin 2
    rw [mul_pow] at hsq0
    have hsq := hsq0.trans (mul_le_mul_of_nonneg_left
      (real_add_four_sq_le (2 * R₁) ((p + 2 * (η * L)) * R₂) (2 * R₃) ((1 / 6 : ℝ) * d_hw))
      (sq_nonneg ρ))
    refine ⟨hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ)), hzn_coarse⟩
    have hm_r2 := mul_le_mul_of_nonneg_right hp_eta_sq (sq_nonneg R₂)
    linarith [sq_nonneg d_hw,
      show 4 * ((2 * R₁) ^ 2 + ((p + 2 * (η * L)) * R₂) ^ 2 + (2 * R₃) ^ 2 +
          ((1 / 6 : ℝ) * d_hw) ^ 2) =
        16 * R₁ ^ 2 + 4 * ((p + 2 * (η * L)) ^ 2 * R₂ ^ 2) + 16 * R₃ ^ 2 +
          (1 / 9 : ℝ) * d_hw ^ 2 by ring,
      show 4 * (1 / (n : ℝ) * R₂ ^ 2) = (4 / (n : ℝ)) * R₂ ^ 2 by ring]
  -- 3) Coin-averaged tracker bound `E_b[(η * es_next(j, b))^2]` for each `j`
  have hes_coin : ∀ j : Fin m → Fin n,
      p * (η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, true)).vs -
            replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, true)).vs)‖ ^ 2) +
        (1 - p) * (η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, false)).vs -
            replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, false)).vs)‖ ^ 2) ≤
      ρ ^ 2 * (2 * R₁ ^ 2 + (2 / (n : ℝ)) * R₂ ^ 2 + 9 * R₃ ^ 2 +
        (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j) := fun j ↦ by
    have hf0 := mul_le_mul_of_nonneg_left
      (mcsvre_step_vs_err_false id gx gy W p η hρ hvv j) hη_pos.le
    have hf_sq : η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, false)).vs -
          replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, false)).vs)‖ ^ 2 ≤
        ρ ^ 2 * R₃ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hf0 2
      simpa only [R₃, mul_pow, mul_left_comm] using h1.trans_eq (by ring)
    let vz_next := mcsvreZNext id gx gy W p η K st j
    set d_nh := Real.sqrt m * ‖Matrix.agentMean vz_next - Matrix.agentMean vz_half‖
    have hd_nh0 : 0 ≤ d_nh := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have ht0 := mul_le_mul_of_nonneg_left
      (mcsvre_step_vs_err_true id hsmooth W p η hρ hvv j) hη_pos.le
    have hvz_tri : ‖vz_next - st.vw‖ ≤
        ‖vz_next - replicateLp (Matrix.agentMean vz_next)‖ + d_nh + d_hw + R₂ := by
      have hsp : vz_next - st.vw =
          ((vz_next - replicateLp (Matrix.agentMean vz_next)) +
            replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half)) +
          (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
            (replicateLp (Matrix.agentMean st.vw) - st.vw)) := by
        rw [replicateLp_sub, replicateLp_sub]; abel
      rw [hsp]
      have h1 := norm_add_le
        ((vz_next - replicateLp (Matrix.agentMean vz_next)) +
          replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half))
        (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
          (replicateLp (Matrix.agentMean st.vw) - st.vw))
      have h2 := norm_add_le (vz_next - replicateLp (Matrix.agentMean vz_next))
        (replicateLp (Matrix.agentMean vz_next - Matrix.agentMean vz_half))
      have h3 := norm_add_le (replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw))
        (replicateLp (Matrix.agentMean st.vw) - st.vw)
      rw [norm_replicateLp, Fintype.card_fin] at h2 h3
      rw [norm_sub_rev (replicateLp (Matrix.agentMean st.vw)) st.vw] at h3
      linarith
    have ht_lin : η * ‖(mcsvreStep id gx gy W p η K st (j, true)).vs -
          replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, true)).vs)‖ ≤
        ρ * (R₁ + R₂ + 2 * R₃ + (1 / 3 : ℝ) * (d_nh + d_hw)) := by
      have h1 : η * (ρ * (‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ +
            L * ‖vz_next - st.vw‖)) = ρ * (R₃ + (η * L) * ‖vz_next - st.vw‖) := by
        simp only [R₃]; ring
      rw [h1] at ht0
      refine ht0.trans (mul_le_mul_of_nonneg_left ?_ hρ0)
      have hc := (hez_next_sq j).2
      have hm_vt : (η * L) * ‖vz_next - st.vw‖ ≤
          (1 / 6 : ℝ) * (2 * R₁ + 3 * R₂ + 2 * R₃ + d_nh + 2 * d_hw) :=
        mul_le_mul hηL_le (hvz_tri.trans (by linarith)) (norm_nonneg _) (by norm_num)
      linarith
    have ht_sq : η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, true)).vs -
          replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, true)).vs)‖ ^ 2 ≤
        ρ ^ 2 * (4 * R₁ ^ 2 + 4 * R₂ ^ 2 + 16 * R₃ ^ 2 + (8 / 9 : ℝ) * (d_nh ^ 2 + d_hw ^ 2)) := by
      have h10 := pow_le_pow_left₀ (by positivity) ht_lin 2
      rw [mul_pow, mul_pow] at h10
      have h1 := h10.trans (mul_le_mul_of_nonneg_left
        (real_add_four_sq_le R₁ R₂ (2 * R₃) ((1 / 3 : ℝ) * (d_nh + d_hw)))
        (sq_nonneg ρ))
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ))
      have hdh : (d_nh + d_hw) ^ 2 ≤ 2 * (d_nh ^ 2 + d_hw ^ 2) := by
        linarith [sq_nonneg (d_nh - d_hw),
          show (d_nh + d_hw) ^ 2 + (d_nh - d_hw) ^ 2 = 2 * (d_nh ^ 2 + d_hw ^ 2) by ring]
      linarith [show 4 * (R₁ ^ 2 + R₂ ^ 2 + (2 * R₃) ^ 2 + ((1 / 3 : ℝ) * (d_nh + d_hw)) ^ 2) =
        4 * R₁ ^ 2 + 4 * R₂ ^ 2 + 16 * R₃ ^ 2 + (4 / 9 : ℝ) * (d_nh + d_hw) ^ 2 by ring]
    have hd_sum_eq : d_nh ^ 2 + d_hw ^ 2 = (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j := by
      simp only [d_nh, d_hw, mcsvreDeltaStep_def, vz_next, vz_half]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        norm_sub_rev (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))]
      ring
    rw [hd_sum_eq] at ht_sq
    have hm_t := mul_le_mul_of_nonneg_left ht_sq hp0
    have hm_f := mul_le_mul_of_nonneg_left hf_sq (sub_nonneg.mpr hp1)
    have hp_r2 : p * 4 = 2 / (n : ℝ) := by rw [hp]; field_simp [hn_pos.ne']; ring
    have hdel_nn : 0 ≤ (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j :=
      mul_nonneg (Nat.cast_nonneg m) (mcsvreDeltaStep_nonneg id gx gy W p η K st j)
    have hm_t_half : p * (ρ ^ 2 * (4 * R₁ ^ 2 + 4 * R₂ ^ 2 + 16 * R₃ ^ 2 +
          (8 / 9 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j))) ≤
        ρ ^ 2 * (2 * R₁ ^ 2 + (2 / (n : ℝ)) * R₂ ^ 2 + 8 * R₃ ^ 2 +
          (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j) := by
      have hm_p1 := mul_le_mul_of_nonneg_right hp_half
        (mul_nonneg (sq_nonneg ρ) (sq_nonneg R₁))
      have hm_p3 := mul_le_mul_of_nonneg_right hp_half
        (mul_nonneg (sq_nonneg ρ) (sq_nonneg R₃))
      have hm_pd := mul_le_mul_of_nonneg_right (hp_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
        (mul_nonneg (sq_nonneg ρ) hdel_nn)
      have heq_p2 : p * (ρ ^ 2 * (4 * R₂ ^ 2)) = ρ ^ 2 * ((2 / (n : ℝ)) * R₂ ^ 2) := by
        calc p * (ρ ^ 2 * (4 * R₂ ^ 2)) = ρ ^ 2 * ((p * 4) * R₂ ^ 2) := by ring
          _ = ρ ^ 2 * ((2 / (n : ℝ)) * R₂ ^ 2) := by rw [hp_r2]
      linarith [mul_nonneg (sq_nonneg ρ) hdel_nn]
    have hm_f_one : (1 - p) * (ρ ^ 2 * R₃ ^ 2) ≤ ρ ^ 2 * R₃ ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg (sq_nonneg ρ) (sq_nonneg R₃)) (sub_le_self 1 hp0)
    linarith
  -- 4) Combine all three components of `E_t[mcsvreErrVecSq]` via `integral_mcsvreStepMeasure`
  rw [integral_mcsvreStepMeasure, mcsvreExpectedDelta_def, integral_mcsvreStepMeasure_of_fst]
  simp only [smul_eq_mul]
  have hnm_pos : 0 < (n : ℝ) ^ m := pow_pos hn_pos m
  have hper_j : ∀ j : Fin m → Fin n,
      p * mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st (j, true)) +
        (1 - p) * mcsvreErrVecSq η (mcsvreStep id gx gy W p η K st (j, false)) ≤
      (1 - (3 * (n : ℝ))⁻¹) * mcsvreErrVecSq η st +
        4 * ρ ^ 2 * (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j := fun j ↦ by
    simp only [mcsvreErrVecSq_def, mcsvreStep_vz, mcsvreStep_vw, ite_true,
      Bool.false_eq_true, ite_false]
    have hzn_j := (hez_next_sq j).1
    have hes_j := hes_coin j
    have hd_hw_le : d_hw ^ 2 ≤ (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j := by
      simp only [d_hw, mcsvreDeltaStep_def, vz_half]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (Nat.cast_nonneg m)
    have hzn_j' : ‖mcsvreZNext id gx gy W p η K st j -
          replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ^ 2 ≤
        ρ ^ 2 * (16 * R₁ ^ 2 + (4 / (n : ℝ)) * R₂ ^ 2 + 16 * R₃ ^ 2 +
          (1 / 9 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) :=
      hzn_j.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ρ))
    have hp_zn := mul_le_mul_of_nonneg_left hzn_j' hp0
    have hc_rate : 2 / 3 ≤ 1 - (3 * (n : ℝ))⁻¹ := by
      have h1 : (3 * (n : ℝ))⁻¹ ≤ 1 / 3 := by
        rw [← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hc1 : 26 * ρ ^ 2 ≤ 1 - (3 * (n : ℝ))⁻¹ := by linarith
    have hc2 : (1 - p) + (8 * ρ ^ 2) / (n : ℝ) ≤ 1 - (3 * (n : ℝ))⁻¹ := by
      rw [hp]
      have h8 : (8 * ρ ^ 2) / (n : ℝ) ≤ (8 / 291 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hgap : (1 - (3 * (n : ℝ))⁻¹) - ((1 - (2 * (n : ℝ))⁻¹) + (8 / 291 : ℝ) / (n : ℝ)) =
          (243 / 1746 : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have hpos : 0 ≤ (243 / 1746 : ℝ) / (n : ℝ) := by positivity
      linarith
    have hc3 : 33 * ρ ^ 2 ≤ 1 - (3 * (n : ℝ))⁻¹ := by linarith
    have hm_c1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg R₁)
    have hm_c2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg R₂)
    have hm_c3 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg R₃)
    have hR1_sq : ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ ^ 2 = R₁ ^ 2 := rfl
    have hR2_sq : ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 = R₂ ^ 2 := rfl
    have hR3_sq : η ^ 2 * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ^ 2 = R₃ ^ 2 := by
      simp only [R₃]; ring
    rw [hR1_sq, hR2_sq, hR3_sq]
    have hdel_nn : 0 ≤ (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j :=
      mul_nonneg (Nat.cast_nonneg m) (mcsvreDeltaStep_nonneg id gx gy W p η K st j)
    have hp_r2_bound : p * (ρ ^ 2 * (16 * R₁ ^ 2 + (4 / (n : ℝ)) * R₂ ^ 2 + 16 * R₃ ^ 2 +
          (1 / 9 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j))) ≤
        ρ ^ 2 * (8 * R₁ ^ 2 + (2 / (n : ℝ)) * R₂ ^ 2 + 8 * R₃ ^ 2 +
          (1 / 18 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) := by
      have hnonneg : 0 ≤ 16 * R₁ ^ 2 + (4 / (n : ℝ)) * R₂ ^ 2 + 16 * R₃ ^ 2 +
          (1 / 9 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j) := by positivity
      exact (mul_le_mul_of_nonneg_right hp_half (mul_nonneg (sq_nonneg ρ) hnonneg)).trans_eq
        (by ring)
    set E_zn := ‖mcsvreZNext id gx gy W p η K st j -
      replicateLp (Matrix.agentMean (mcsvreZNext id gx gy W p η K st j))‖ ^ 2
    set E_vt := η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, true)).vs -
      replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, true)).vs)‖ ^ 2
    set E_vf := η ^ 2 * ‖(mcsvreStep id gx gy W p η K st (j, false)).vs -
      replicateLp (Matrix.agentMean (mcsvreStep id gx gy W p η K st (j, false)).vs)‖ ^ 2
    have hlhs : p * (E_zn + E_zn + E_vt) + (1 - p) * (E_zn + R₂ ^ 2 + E_vf) =
        E_zn + p * E_zn + (1 - p) * R₂ ^ 2 + (p * E_vt + (1 - p) * E_vf) := by ring
    rw [hlhs]
    have hid_sum : ρ ^ 2 * (16 * R₁ ^ 2 + (4 / (n : ℝ)) * R₂ ^ 2 + 16 * R₃ ^ 2 +
          (1 / 9 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) +
        ρ ^ 2 * (8 * R₁ ^ 2 + (2 / (n : ℝ)) * R₂ ^ 2 + 8 * R₃ ^ 2 +
          (1 / 18 : ℝ) * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) +
        (1 - p) * R₂ ^ 2 +
        ρ ^ 2 * (2 * R₁ ^ 2 + (2 / (n : ℝ)) * R₂ ^ 2 + 9 * R₃ ^ 2 +
          (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j) =
        26 * ρ ^ 2 * R₁ ^ 2 + ((1 - p) + (8 * ρ ^ 2) / (n : ℝ)) * R₂ ^ 2 +
          33 * ρ ^ 2 * R₃ ^ 2 +
          (7 / 6 : ℝ) * (ρ ^ 2 * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) := by ring
    have hid_rhs : (1 - (3 * (n : ℝ))⁻¹) * (R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2) =
        (1 - (3 * (n : ℝ))⁻¹) * R₁ ^ 2 + (1 - (3 * (n : ℝ))⁻¹) * R₂ ^ 2 +
          (1 - (3 * (n : ℝ))⁻¹) * R₃ ^ 2 := by ring
    rw [hid_rhs]
    linarith [mul_nonneg (sq_nonneg ρ) hdel_nn,
      show 4 * ρ ^ 2 * (m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j =
        4 * (ρ ^ 2 * ((m : ℝ) * mcsvreDeltaStep id gx gy W p η K st j)) by ring]
  have hsum_le := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hper_j j) (inv_nonneg.mpr hnm_pos.le)
  refine hsum_le.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum,
    mul_add, inv_mul_cancel_left₀ hnm_pos.ne']
  ring

end ZwAndErrorLemmas

end Papers.arxiv_2202_00509
