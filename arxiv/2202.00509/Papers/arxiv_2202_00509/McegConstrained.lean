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

public import Papers.arxiv_2202_00509.McegConstrainedLemmas

/-!
# Main Constrained Convergence Theorems for Multi-Consensus Extragradient (`MC-EG`)

Main constrained convergence and SFO/communication complexity theorems (Theorem 5.2,
`thm:eg-scsc-constarined`, and Theorem 5.3, `thm:eg-cc-constrained`) for
Algorithm 3 (`MC-EG`, `\label{alg:deg}`) of Luo and Ye, "Decentralized Stochastic Variance Reduced
Extragradient Method" (`arXiv:2202.00509`).

## Main declarations

* `mcegConstrainedK`, `mcegConstrainedK₀`, `mcegScscConstrainedDelta`, `mcegScscConstrainedT`,
  `thm_eg_scsc_constrained` (`\label{thm:eg-scsc-constarined}`).
* `mcegCcConstrainedDelta`, `mcegCcConstrainedT`, `mcegErgodicZHalf`,
  `thm_eg_cc_constrained` (`\label{thm:eg-cc-constrained}`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

section ConstrainedMainTheorems

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Inner `FastMix` round count `K = ⌈4 √χ log(8 √14 (√m D + δ') / δ')⌉` for constrained `MC-EG`.
-/
noncomputable def mcegConstrainedK (W : Matrix (Fin m) (Fin m) ℝ) (D δ' : ℝ) : ℕ :=
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ'))

theorem mcegConstrainedK_def (W : Matrix (Fin m) (Fin m) ℝ) (D δ' : ℝ) :
    mcegConstrainedK W D δ' =
      Nat.ceil (4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ')) := by rfl

/-- Initial `FastMix` round count `K₀` ensuring `η * ‖vs_0 - replicateLp bs_0‖ ≤ δ'` for
constrained `MC-EG`. -/
noncomputable def mcegConstrainedK₀ (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (z₀ : ZPoint E₁ E₂) (δ' : ℝ) : ℕ :=
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ')))

theorem mcegConstrainedK₀_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (z₀ : ZPoint E₁ E₂) (δ' : ℝ) :
    mcegConstrainedK₀ gx gy W L z₀ δ' =
      (let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
       Nat.ceil (4 * Real.sqrt (gossipChi W) *
         Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ')))) := by
  rfl

/-- Target consensus tolerance `\hat\delta'` for constrained SCSC `MC-EG` (`main.tex:644`). -/
noncomputable def mcegScscConstrainedDelta (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m : ℕ) (L μ D : ℝ) (zStar : ZPoint E₁ E₂) (ε : ℝ) : ℝ :=
  let κ := L / μ
  min (Real.sqrt ((m : ℝ) * ε / (16 * κ * (4 * κ + 1))))
    (Real.sqrt m * ε / (384 * κ * max (mcegC1Hat gx gy L D zStar) 1))

theorem mcegScscConstrainedDelta_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m : ℕ) (L μ D : ℝ) (zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcegScscConstrainedDelta gx gy m L μ D zStar ε =
      (let κ := L / μ
       min (Real.sqrt ((m : ℝ) * ε / (16 * κ * (4 * κ + 1))))
         (Real.sqrt m * ε / (384 * κ * max (mcegC1Hat gx gy L D zStar) 1))) := by rfl

/-- Outer iteration count `T = ⌈12 κ log(2 ‖z₀ - zStar‖ ^ 2 / ε + 1)⌉` for constrained SCSC
`MC-EG`. -/
noncomputable def mcegScscConstrainedT (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  Nat.ceil (12 * (L / μ) * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1))

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
theorem mcegScscConstrainedT_def (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcegScscConstrainedT L μ z₀ zStar ε =
      Nat.ceil (12 * (L / μ) * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1)) := by rfl

private lemma init_tracker_err_le_of_K₀ (hm : 0 < m) {L δ' : ℝ} (hL : 0 < L) (hδ' : 0 < δ')
    (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (K : ℕ) (z₀ : ZPoint E₁ E₂) :
    let η := (6 * L)⁻¹
    let K₀ := mcegConstrainedK₀ gx gy W L z₀ δ'
    η * ‖mcegS P gx gy W η K₀ K z₀ 0 - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ 0)‖ ≤ δ' := by
  intro η K₀
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  have hs_mean : mcegMeanS P gx gy W η K₀ K z₀ 0 = Matrix.agentMean g₀ := by
    rw [mcegMeanS_def, mcegS_zero, agentMean_fastMix]
  rw [mcegS_zero, hs_mean]
  by_cases hg0 : ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0
  · have hle := (lem_fm W K₀ g₀).2
    rw [hg0, mul_zero] at hle
    have h0 : ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero]; exact hδ'.le
  · have hg_pos : 0 < ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    set ρ₀ := 6 * L * δ' / ‖g₀ - replicateLp (Matrix.agentMean g₀)‖
    have hρ₀_pos : 0 < ρ₀ := by positivity
    have hK₀_ge : Nat.ceil (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / ρ₀)) ≤ K₀ := by
      have hdiv : Real.sqrt 14 / ρ₀ =
          Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ') := by
        simp only [ρ₀]; field_simp [hg_pos.ne', hL.ne', hδ'.ne']
      rw [hdiv]; exact le_of_eq (mcegConstrainedK₀_def gx gy W L z₀ δ').symm
    have hfm := norm_fastMix_sub_replicateLp_le W K₀ (fastMixBound_le_of_ceil W hρ₀_pos hK₀_ge) g₀
    have hcancel : ρ₀ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 6 * L * δ' :=
      div_mul_cancel₀ _ hg_pos.ne'
    rw [hcancel] at hfm
    have hm_eta := mul_le_mul_of_nonneg_left hfm (by positivity : 0 ≤ η)
    have hcancel2 : η * (6 * L * δ') = δ' := by simp only [η]; field_simp [hL.ne']
    rwa [hcancel2] at hm_eta

private lemma mcegCommRounds_constrained_le {L D δ' T_bound : ℝ}
    (hD : 0 ≤ D) (hδ' : 0 < δ')
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : ZPoint E₁ E₂) {T : ℕ} (hT_lt : (T : ℝ) ≤ T_bound) :
    let K := mcegConstrainedK W D δ'
    let K₀ := mcegConstrainedK₀ gx gy W L z₀ δ'
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    (mcegCommRounds K₀ K T : ℝ) ≤
      (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
        ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ'))) + 1) +
      4 * (4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') + 1) * T_bound := by
  intro K K₀ g₀
  have hs14_ge : (1 : ℝ) ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hlogK_nn : 0 ≤ Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') := by
    refine Real.log_nonneg ?_; rw [one_le_div hδ']
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hD
    nlinarith
  have hK_lt : (K : ℝ) ≤
      4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') + 1 := by
    rw [show K = mcegConstrainedK W D δ' from rfl, mcegConstrainedK_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hK₀_le_max : K₀ ≤ Nat.ceil (4 * Real.sqrt (gossipChi W) *
      max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
        (6 * L * δ')))) := by
    rw [show K₀ = mcegConstrainedK₀ gx gy W L z₀ δ' from rfl, mcegConstrainedK₀_def]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hK₀_lt : (K₀ : ℝ) ≤ 4 * Real.sqrt (gossipChi W) *
      max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
        (6 * L * δ'))) + 1 :=
    (Nat.cast_le.mpr hK₀_le_max).trans
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (le_max_left _ _))).le
  rw [mcegCommRounds_def]; push_cast
  have hKT := mul_le_mul hK_lt hT_lt (Nat.cast_nonneg T) (by positivity)
  linarith

/-- Main constrained strongly-convex-strongly-concave convergence and complexity theorem for
Algorithm 3 (`MC-EG`, `thm:eg-scsc-constarined`, `main.tex:639-650`): achieves
`‖bz_T - zStar‖ ^ 2 ≤ ε` with `O(κ n log(1/ε))` SFO calls per agent and
`O(κ √χ log(κ / ε) log(1/ε))` communication rounds. -/
theorem thm_eg_scsc_constrained [Nontrivial (ZPoint E₁ E₂)] {L μ D ε : ℝ}
    {X : Set E₁} {Y : Set E₂} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n) (hε : 0 < ε)
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hzStar : IsSaddlePointOn X Y (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let η := (6 * L)⁻¹
    let δ' := mcegScscConstrainedDelta gx gy m L μ D zStar ε
    let K := mcegConstrainedK W D δ'
    let K₀ := mcegConstrainedK₀ gx gy W L z₀ δ'
    let T := mcegScscConstrainedT L μ z₀ zStar ε
    let κ := L / μ
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    mcegMeanZ P gx gy W η K₀ K z₀ T ∈ Z ∧
      ‖mcegMeanZ P gx gy W η K₀ K z₀ T - zStar‖ ^ 2 ≤ ε ∧
      (mcegSfoCallsPerAgent n T : ℝ) ≤
        24 * κ * (n : ℝ) * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 * (n : ℝ) ∧
      (mcegCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
          ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ'))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) * Real.log (8 * Real.sqrt 14 *
          (Real.sqrt m * D + δ') / δ') + 1) *
          (12 * κ * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) := by
  intro Z P η δ' K K₀ T κ g₀
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hκ1 : 1 ≤ κ := (one_le_div hμ).mpr hμL
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hδ'_pos : 0 < δ' := by
    rw [show δ' = mcegScscConstrainedDelta gx gy m L μ D zStar ε from rfl,
      mcegScscConstrainedDelta_def]
    exact lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos (by positivity) (by positivity))
  set ρ := δ' / (8 * (Real.sqrt m * D + δ'))
  have hden_pos : 0 < 8 * (Real.sqrt m * D + δ') := by
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
    linarith
  have hρ_pos : 0 < ρ := div_pos hδ'_pos hden_pos
  have hK_bound : fastMixBound W K ≤ ρ := by
    refine fastMixBound_le_of_ceil W hρ_pos ?_
    have hdiv : Real.sqrt 14 / ρ = 8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ' := by
      simp only [ρ]; field_simp [hδ'_pos.ne', hden_pos.ne']
    rw [hdiv]; exact le_of_eq (mcegConstrainedK_def W D δ').symm
  have hs₀ := init_tracker_err_le_of_K₀ hm hL hδ'_pos P gx gy W K z₀
  set c_err := 4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ) +
    8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m
  have hc_nn : 0 ≤ c_err := by
    have hc1 := mcegC1Hat_nonneg gx gy hL hdom.nonneg zStar
    positivity
  have hLη : L * η = 1 / 6 := by simp only [η]; field_simp [hL.ne']
  have hrate_eq : 1 - μ * η / 2 = 1 - (12 * κ)⁻¹ := by
    simp only [η, κ]; field_simp [hL.ne', hμ.ne']; ring
  have hrate0 : 0 ≤ 1 - (12 * κ)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 12 * κ)]
  have hrec : ∀ t, ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 ≤
      (1 - (12 * κ)⁻¹) * ‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2 + c_err := fun t ↦ by
    have hr := lem_rel_constrainedb hsmooth hsc hdom W hm (rfl : η = (6 * L)⁻¹)
      K₀ K (z₀ := z₀) hzStar_mem hzStar t
    have hz := lem_hzeta hsmooth hsc hdom W hm (rfl : η = (6 * L)⁻¹) K₀ K hK_bound hδ'_pos le_rfl
      hz₀ hzStar_mem hs₀ t
    rw [hrate_eq] at hr
    linarith
  have hgeom := linear_rec_geom_bound (u := fun t ↦ ‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2)
    hrate0 (by positivity : 0 < (12 * κ)⁻¹) rfl hrec hc_nn T
  have hpart1 : (1 - (12 * κ)⁻¹) ^ T * ‖mcegMeanZ P gx gy W η K₀ K z₀ 0 - zStar‖ ^ 2 ≤ ε / 2 := by
    rw [mcegMeanZ_zero hm]
    set A := ‖z₀ - zStar‖ ^ 2
    have hA0 : 0 ≤ A := sq_nonneg _
    have hT_real : 12 * κ * Real.log (2 * A / ε + 1) ≤ (T : ℝ) := by
      rw [show T = mcegScscConstrainedT L μ z₀ zStar ε from rfl, mcegScscConstrainedT_def]
      exact Nat.le_ceil _
    have hlog_le : Real.log (2 * A / ε + 1) ≤ (T : ℝ) * (12 * κ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 12 * κ)]; linarith
    have hpow : (1 - (12 * κ)⁻¹) ^ T ≤ (2 * A / ε + 1)⁻¹ := by
      have hexp1 : 1 - (12 * κ)⁻¹ ≤ Real.exp (-(12 * κ)⁻¹) := by
        linarith [Real.add_one_le_exp (-(12 * κ)⁻¹)]
      calc (1 - (12 * κ)⁻¹) ^ T ≤ (Real.exp (-(12 * κ)⁻¹)) ^ T := pow_le_pow_left₀ hrate0 hexp1 T
        _ = Real.exp (-(T : ℝ) * (12 * κ)⁻¹) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (2 * A / ε + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 * A / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    calc (1 - (12 * κ)⁻¹) ^ T * A ≤ (2 * A / ε + 1)⁻¹ * A :=
          mul_le_mul_of_nonneg_right hpow hA0
      _ ≤ ε / 2 := by
          have hd : 0 < 2 * A + ε := by positivity
          have heq : (2 * A / ε + 1)⁻¹ * A = ε * A / (2 * A + ε) := by
            field_simp [hε.ne', hd.ne']
          rw [heq, div_le_div_iff₀ hd (by norm_num)]
          linarith [sq_nonneg ε]
  have hpart2 : c_err / (12 * κ)⁻¹ ≤ ε / 2 := by
    rw [div_inv_eq_mul]
    have hδ1 : δ' ≤ Real.sqrt ((m : ℝ) * ε / (16 * κ * (4 * κ + 1))) := by
      rw [show δ' = mcegScscConstrainedDelta gx gy m L μ D zStar ε from rfl,
        mcegScscConstrainedDelta_def]
      exact min_le_left _ _
    have hδ2 : δ' ≤ Real.sqrt m * ε / (384 * κ * max (mcegC1Hat gx gy L D zStar) 1) := by
      rw [show δ' = mcegScscConstrainedDelta gx gy m L μ D zStar ε from rfl,
        mcegScscConstrainedDelta_def]
      exact min_le_right _ _
    have hsq1 : δ' ^ 2 ≤ (m : ℝ) * ε / (16 * κ * (4 * κ + 1)) :=
      (pow_le_pow_left₀ hδ'_pos.le hδ1 2).trans_eq (Real.sq_sqrt (by positivity))
    have ht1 : 12 * κ * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ)) ≤ ε / 4 := by
      have halg : 12 * κ * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ)) =
          4 * κ * (4 * κ + 1) / (m : ℝ) * δ' ^ 2 := by
        calc 12 * κ * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ))
            = 12 * κ * (4 * (L * η) * (2 * κ + 3 * (L * η)) * δ' ^ 2 / (m : ℝ)) := by ring
          _ = 4 * κ * (4 * κ + 1) / (m : ℝ) * δ' ^ 2 := by rw [hLη]; ring
      rw [halg]
      have hm1 := mul_le_mul_of_nonneg_left hsq1
        (by positivity : 0 ≤ 4 * κ * (4 * κ + 1) / (m : ℝ))
      have hpos : 0 < 4 * κ + 1 := by positivity
      have hc : 4 * κ * (4 * κ + 1) / (m : ℝ) * ((m : ℝ) * ε / (16 * κ * (4 * κ + 1))) =
          ε / 4 := by field_simp [hm_pos.ne', hκ1, hpos.ne']; ring
      linarith
    have ht2 : 12 * κ * (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m) ≤ ε / 4 := by
      set M := max (mcegC1Hat gx gy L D zStar) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hm1 : mcegC1Hat gx gy L D zStar * δ' ≤ M * (Real.sqrt m * ε / (384 * κ * M)) :=
        mul_le_mul (le_max_left _ _) hδ2 hδ'_pos.le hM_pos.le
      have hc : M * (Real.sqrt m * ε / (384 * κ * M)) = Real.sqrt m * ε / (384 * κ) := by
        field_simp [hM_pos.ne']
      rw [hc] at hm1
      calc 12 * κ * (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m)
          = 96 * κ / Real.sqrt m * (mcegC1Hat gx gy L D zStar * δ') := by ring
        _ ≤ 96 * κ / Real.sqrt m * (Real.sqrt m * ε / (384 * κ)) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = ε / 4 := by field_simp [hrm_pos.ne', (by positivity : (0 : ℝ) < κ).ne']; ring
    have hexp : c_err * (12 * κ) =
        12 * κ * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ)) +
          12 * κ * (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m) := by
      simp only [c_err]; ring
    linarith
  have hmem_T := mcegMeanZ_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
    hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K hz₀ T
  have hlogT_nn : 0 ≤ Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hT_lt : (T : ℝ) ≤ 12 * κ * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 1 := by
    rw [show T = mcegScscConstrainedT L μ z₀ zStar ε from rfl, mcegScscConstrainedT_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : (mcegSfoCallsPerAgent n T : ℝ) ≤
      24 * κ * (n : ℝ) * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 * (n : ℝ) := by
    rw [mcegSfoCallsPerAgent_def]; push_cast
    have hm_n := mul_le_mul_of_nonneg_left hT_lt (by positivity : 0 ≤ 2 * (n : ℝ))
    linarith [show 2 * (n : ℝ) * (12 * κ * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) =
      24 * κ * (n : ℝ) * Real.log (2 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 2 * (n : ℝ) by ring,
      Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hmem_T, by linarith, hsfo,
    mcegCommRounds_constrained_le hdom.nonneg hδ'_pos gx gy W z₀ hT_lt⟩

/-- Target consensus tolerance `\hat\delta'` for constrained convex-concave `MC-EG`
(`main.tex:658`). -/
noncomputable def mcegCcConstrainedDelta (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) (ε : ℝ) : ℝ :=
  let η := (6 * L)⁻¹
  let β := 2 * (max D 1) ^ 2 / ε
  min (Real.sqrt ((m : ℝ) * η * ε / (48 * (η ^ 2 + β * η) * L ^ 2)))
    (Real.sqrt m * η * ε / (32 * max (mcegC1Hat gx gy L D zStar) 1))

theorem mcegCcConstrainedDelta_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m : ℕ) (L D : ℝ) (zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcegCcConstrainedDelta gx gy m L D zStar ε =
      (let η := (6 * L)⁻¹
       let β := 2 * (max D 1) ^ 2 / ε
       min (Real.sqrt ((m : ℝ) * η * ε / (48 * (η ^ 2 + β * η) * L ^ 2)))
         (Real.sqrt m * η * ε / (32 * max (mcegC1Hat gx gy L D zStar) 1))) := by rfl

/-- Outer iteration count `T = max 1 ⌈12 L ‖z₀ - zStar‖ ^ 2 / ε⌉` for constrained CC `MC-EG`. -/
noncomputable def mcegCcConstrainedT (L : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (12 * L * ‖z₀ - zStar‖ ^ 2 / ε))

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
theorem mcegCcConstrainedT_def (L : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcegCcConstrainedT L z₀ zStar ε = max 1 (Nat.ceil (12 * L * ‖z₀ - zStar‖ ^ 2 / ε)) := by rfl

/-- Ergodic midpoint output `(\hat x, \hat y) = T⁻¹ • ∑_{t=0}^{T-1} bz_{t+1/2}` of `MC-EG`
(`main.tex:665-666`). -/
noncomputable def mcegErgodicZHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (T : ℕ) :
    ZPoint E₁ E₂ :=
  Optimization.ergodicAvg (fun t ↦ mcegMeanZHalf P gx gy W η K₀ K z₀ t) T

theorem mcegErgodicZHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (T : ℕ) :
    mcegErgodicZHalf P gx gy W η K₀ K z₀ T =
      Optimization.ergodicAvg (fun t ↦ mcegMeanZHalf P gx gy W η K₀ K z₀ t) T := by rfl

/-- Main constrained convex-concave convergence and complexity theorem for Algorithm 3 (`MC-EG`,
`thm:eg-cc-constrained`, `main.tex:653-667`): for any comparator `(xStar, yStar) ∈ X × Y` (in
particular any saddle point), the ergodic midpoint output `(\hat x, \hat y)` lies in `X × Y` and
satisfies `f(\hat x, yStar) - f(xStar, \hat y) ≤ ε` with `O(n L / ε)` SFO calls per agent and
`O((L √χ / ε) log(L / ε))` communication rounds. -/
theorem thm_eg_cc_constrained {L D ε : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hcc : IsGlobalConvexConcave f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hε : 0 < ε)
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let η := (6 * L)⁻¹
    let δ' := mcegCcConstrainedDelta gx gy m L D zStar ε
    let K := mcegConstrainedK W D δ'
    let K₀ := mcegConstrainedK₀ gx gy W L z₀ δ'
    let T := mcegCcConstrainedT L z₀ zStar ε
    let zHat := mcegErgodicZHalf P gx gy W η K₀ K z₀ T
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    zHat ∈ Z ∧
      globalObjective f zHat.fst zStar.snd - globalObjective f zStar.fst zHat.snd ≤ ε ∧
      (mcegSfoCallsPerAgent n T : ℝ) ≤
        24 * (n : ℝ) * L * ‖z₀ - zStar‖ ^ 2 / ε + 3 * (n : ℝ) ∧
      (mcegCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
          ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * L * δ'))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) * Real.log (8 * Real.sqrt 14 *
          (Real.sqrt m * D + δ') / δ') + 1) *
          (12 * L * ‖z₀ - zStar‖ ^ 2 / ε + 1) := by
  intro Z P η δ' K K₀ T zHat g₀
  have hL : 0 < L := hsmooth.pos
  have hη_pos : 0 < η := by simp only [η]; positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  set β := 2 * (max D 1) ^ 2 / ε
  have hβ_pos : 0 < β := by simp only [β]; positivity
  have hδ'_pos : 0 < δ' := by
    rw [show δ' = mcegCcConstrainedDelta gx gy m L D zStar ε from rfl, mcegCcConstrainedDelta_def]
    exact lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos (by positivity) (by positivity))
  set ρ := δ' / (8 * (Real.sqrt m * D + δ'))
  have hden_pos : 0 < 8 * (Real.sqrt m * D + δ') := by
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg
    linarith
  have hρ_pos : 0 < ρ := div_pos hδ'_pos hden_pos
  have hK_bound : fastMixBound W K ≤ ρ := by
    refine fastMixBound_le_of_ceil W hρ_pos ?_
    have hdiv : Real.sqrt 14 / ρ = 8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ' := by
      simp only [ρ]; field_simp [hδ'_pos.ne', hden_pos.ne']
    rw [hdiv]; exact le_of_eq (mcegConstrainedK_def W D δ').symm
  have hs₀ := init_tracker_err_le_of_K₀ hm hL hδ'_pos P gx gy W K z₀
  have hT_ge1 : 1 ≤ T := by
    rw [show T = mcegCcConstrainedT L z₀ zStar ε from rfl, mcegCcConstrainedT_def]
    exact le_max_left _ _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  have hmem_seq : ∀ t < T, mcegMeanZHalf P gx gy W η K₀ K z₀ t ∈ Z := fun t _ ↦
    mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp η K₀ K z₀ t
  have hzHat_mem : zHat ∈ Z := by
    rw [show zHat = mcegErgodicZHalf P gx gy W η K₀ K z₀ T from rfl, mcegErgodicZHalf_def]
    exact Optimization.ergodicAvg_mem_convex hdom.convex_prodSetLp hT_ge1 hmem_seq
  set ζ'_const := η * D ^ 2 / β + 12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) +
    8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m
  have hstep_gap : ∀ t : ℕ,
      2 * η * ⟪mcegMeanZHalf P gx gy W η K₀ K z₀ t - zStar,
          globalSaddleGrad gx gy (mcegMeanZHalf P gx gy W η K₀ K z₀ t)⟫_ℝ ≤
        ‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2 -
          ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 + ζ'_const := fun t ↦ by
    set bz := mcegMeanZ P gx gy W η K₀ K z₀ t
    set bz_half := mcegMeanZHalf P gx gy W η K₀ K z₀ t
    set bz_next := mcegMeanZ P gx gy W η K₀ K z₀ (t + 1)
    set bs_half := mcegMeanSHalf P gx gy W η K₀ K z₀ t
    have h_up := mceg_constrained_inner_upper hsmooth W hm hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp hη_pos K₀ K z₀ hzStar_mem t
    obtain ⟨hez, hez_half, _, _, _, _⟩ :=
      lem_eg_err hsmooth hdom W hm (rfl : η = (6 * L)⁻¹) K₀ K hK_bound hδ'_pos le_rfl hz₀ hs₀ t
    have hy := two_inner_le_young hβ_pos (globalSaddleGrad gx gy bz_half - bs_half)
      (bz_half - zStar)
    have hsp_in : ⟪bs_half, bz_half - zStar⟫_ℝ =
        ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
          ⟪globalSaddleGrad gx gy bz_half - bs_half, bz_half - zStar⟫_ℝ := by
      rw [real_inner_comm (globalSaddleGrad gx gy bz_half) (bz_half - zStar), inner_sub_left]
      ring
    have hgrad_half : ‖bs_half - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
        L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 := by
      have hms := mcegMeanSHalf_eq_agentMean_aggSaddleGrad P gx gy W η K₀ K z₀ t
      have hbase := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth
        (mcegZHalf P gx gy W η K₀ K z₀ t)
      simpa only [bs_half, bz_half, mcegMeanZHalf_def, hms] using hbase
    have hbz_half_mem := mcegMeanZHalf_mem_projZ hm gx gy W hdom.nonempty_prodSetLp
      hdom.isComplete_prodSetLp hdom.convex_prodSetLp η K₀ K z₀ t
    have hd_star : ‖bz_half - zStar‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdom.prod_diam_le hbz_half_mem hzStar_mem) 2
    have h_low_raw : 2 * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
        β * (L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2) -
        β⁻¹ * D ^ 2 ≤ 2 * ⟪bs_half, bz_half - zStar⟫_ℝ := by
      rw [norm_sub_rev (globalSaddleGrad gx gy bz_half) bs_half] at hy
      linarith [mul_le_mul_of_nonneg_left hgrad_half hβ_pos.le,
        mul_le_mul_of_nonneg_left hd_star (inv_nonneg.mpr hβ_pos.le)]
    have h_low := mul_le_mul_of_nonneg_left h_low_raw hη_pos.le
    have hLη : L * η = 1 / 6 := by simp only [η]; field_simp [hL.ne']
    have hdrop1 : 0 ≤ (1 - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bz‖ ^ 2 := by
      have h6 : 6 * L ^ 2 * η ^ 2 = 1 / 6 := by
        rw [show 6 * L ^ 2 * η ^ 2 = 6 * (L * η) ^ 2 by ring, hLη]; norm_num
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hproj := mceg_proj_perturbation_bound hsmooth hdom W hm (rfl : η = (6 * L)⁻¹)
      K₀ K hK_bound hδ'_pos le_rfl hz₀ hzStar_mem hs₀ t
    have hez_sq1 : ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 ≤ δ' ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hez_half 2
      rw [div_pow] at h1
      linarith [sq_nonneg δ']
    have hez_sq2 : ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2 ≤ δ' ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hez 2
      rw [div_pow] at h2
      linarith [sq_nonneg δ']
    have hexp_low : η * (2 * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
        β * (L ^ 2 / (m : ℝ) * ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2) -
        β⁻¹ * D ^ 2) =
        2 * η * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
          (β * η * L ^ 2 / (m : ℝ)) *
            ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 -
          η * D ^ 2 / β := by ring
    rw [hexp_low, show η * (2 * ⟪bs_half, bz_half - zStar⟫_ℝ) =
        2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ by ring] at h_low
    have hcons_comb : 6 * L ^ 2 * η ^ 2 / (m : ℝ) *
          (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
            ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) +
        (β * η * L ^ 2 / (m : ℝ)) *
          ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 ≤
        12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hez_sq1
        (by positivity : 0 ≤ (6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hez_sq2
        (by positivity : 0 ≤ 6 * η ^ 2 * L ^ 2 / (m : ℝ))
      have h_id : 6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
              ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2) +
          (β * η * L ^ 2 / (m : ℝ)) *
            ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 =
          ((6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ)) *
            ‖mcegZHalf P gx gy W η K₀ K z₀ t - replicateLp bz_half‖ ^ 2 +
          (6 * η ^ 2 * L ^ 2 / (m : ℝ)) *
            ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp bz‖ ^ 2 := by ring
      have h_le_12 : ((6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ)) * δ' ^ 2 +
          (6 * η ^ 2 * L ^ 2 / (m : ℝ)) * δ' ^ 2 ≤
          12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) := by
        have hextra : 0 ≤ 11 * β * η * L ^ 2 * δ' ^ 2 / (m : ℝ) := by positivity
        linarith [show ((6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ)) * δ' ^ 2 +
            (6 * η ^ 2 * L ^ 2 / (m : ℝ)) * δ' ^ 2 +
            11 * β * η * L ^ 2 * δ' ^ 2 / (m : ℝ) =
          12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) by ring]
      linarith
    dsimp only at h_up hproj
    linarith [sq_nonneg ‖bz_half - bz_next‖]
  have hsum_gap : 2 * η * ∑ t ∈ Finset.range T,
        ⟪mcegMeanZHalf P gx gy W η K₀ K z₀ t - zStar,
          globalSaddleGrad gx gy (mcegMeanZHalf P gx gy W η K₀ K z₀ t)⟫_ℝ ≤
      ‖z₀ - zStar‖ ^ 2 + (T : ℝ) * ζ'_const := by
    rw [Finset.mul_sum]
    have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_gap t
    have htele : ∑ t ∈ Finset.range T,
        (‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2 -
          ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - zStar‖ ^ 2 + ζ'_const) =
        ‖z₀ - zStar‖ ^ 2 - ‖mcegMeanZ P gx gy W η K₀ K z₀ T - zStar‖ ^ 2 +
          (T : ℝ) * ζ'_const := by
      rw [Finset.sum_add_distrib,
        Finset.sum_range_sub' (fun t ↦ ‖mcegMeanZ P gx gy W η K₀ K z₀ t - zStar‖ ^ 2) T,
        mcegMeanZ_zero hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [sq_nonneg ‖mcegMeanZ P gx gy W η K₀ K z₀ T - zStar‖]
  have hg := hsmooth.hasPartialGrads_globalObjective
  obtain ⟨hconv_x, hconc_y⟩ := isGlobalConvexConcave_iff.mp hcc
  have hgap_erg := Optimization.saddle_gap_ergodicAvg_le
    (fun y _ ↦ (hconv_x y).subset (Set.subset_univ X) hdom.convex_fst)
    (fun x _ ↦ (hconc_y x).subset (Set.subset_univ Y) hdom.convex_snd)
    (fun x _ y _ ↦ hg.fst x y) (fun x _ y _ ↦ hg.snd x y)
    hT_ge1 hmem_seq hzStar_mem
  rw [← globalSaddleGrad_def, ← mcegErgodicZHalf_def] at hgap_erg
  have hgap_le_sum : globalObjective f zHat.fst zStar.snd -
      globalObjective f zStar.fst zHat.snd ≤
      ‖z₀ - zStar‖ ^ 2 / (2 * η * (T : ℝ)) + ζ'_const / (2 * η) := by
    have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * η * (T : ℝ))).mpr hsum_gap
    have hlhs : (2 * η * ∑ t ∈ Finset.range T,
        ⟪mcegMeanZHalf P gx gy W η K₀ K z₀ t - zStar,
          globalSaddleGrad gx gy (mcegMeanZHalf P gx gy W η K₀ K z₀ t)⟫_ℝ) /
        (2 * η * (T : ℝ)) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ⟪mcegMeanZHalf P gx gy W η K₀ K z₀ t - zStar,
            globalSaddleGrad gx gy (mcegMeanZHalf P gx gy W η K₀ K z₀ t)⟫_ℝ := by
      field_simp [hη_pos.ne', hT_pos.ne']
    have hrhs : (‖z₀ - zStar‖ ^ 2 + (T : ℝ) * ζ'_const) / (2 * η * (T : ℝ)) =
        ‖z₀ - zStar‖ ^ 2 / (2 * η * (T : ℝ)) + ζ'_const / (2 * η) := by
      field_simp [hη_pos.ne', hT_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hgap_erg.trans hdiv
  have hb1 : ‖z₀ - zStar‖ ^ 2 / (2 * η * (T : ℝ)) ≤ ε / 4 := by
    have hT_ge : 12 * L * ‖z₀ - zStar‖ ^ 2 / ε ≤ (T : ℝ) := by
      have hceil : Nat.ceil (12 * L * ‖z₀ - zStar‖ ^ 2 / ε) ≤ T := by
        rw [show T = mcegCcConstrainedT L z₀ zStar ε from rfl, mcegCcConstrainedT_def]
        exact le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * η * (T : ℝ)) (by norm_num)]
    have hm_εT := (div_le_iff₀ hε).mp hT_ge
    have hm_eta := mul_le_mul_of_nonneg_left hm_εT hη_pos.le
    have hc : η * (12 * L * ‖z₀ - zStar‖ ^ 2) = 2 * ‖z₀ - zStar‖ ^ 2 := by
      simp only [η]; field_simp [hL.ne']; ring
    linarith
  have hb2 : (η * D ^ 2 / β) / (2 * η) ≤ ε / 4 := by
    set M_D := max D 1
    have hMD_pos : 0 < M_D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hD_sq : D ^ 2 ≤ M_D ^ 2 := pow_le_pow_left₀ hdom.nonneg (le_max_left _ _) 2
    have hsim : (η * D ^ 2 / β) / (2 * η) = ε * D ^ 2 / (4 * M_D ^ 2) := by
      simp only [β, M_D]; field_simp [hη_pos.ne', hε.ne', hMD_pos.ne']; ring
    rw [hsim, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hD_sq hε.le]
  have hb3 : (12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η) ≤ ε / 8 := by
    have hδ1 : δ' ≤ Real.sqrt ((m : ℝ) * η * ε / (48 * (η ^ 2 + β * η) * L ^ 2)) := by
      rw [show δ' = mcegCcConstrainedDelta gx gy m L D zStar ε from rfl, mcegCcConstrainedDelta_def]
      exact min_le_left _ _
    have hsq1 : δ' ^ 2 ≤ (m : ℝ) * η * ε / (48 * (η ^ 2 + β * η) * L ^ 2) :=
      (pow_le_pow_left₀ hδ'_pos.le hδ1 2).trans_eq (Real.sq_sqrt (by positivity))
    have hc_pos : 0 < (η ^ 2 + β * η) * L ^ 2 := by positivity
    calc (12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η)
        = (6 * (η ^ 2 + β * η) * L ^ 2 / ((m : ℝ) * η)) * δ' ^ 2 := by
            field_simp [hm_pos.ne', hη_pos.ne']; ring
      _ ≤ (6 * (η ^ 2 + β * η) * L ^ 2 / ((m : ℝ) * η)) *
            ((m : ℝ) * η * ε / (48 * (η ^ 2 + β * η) * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = ε / 8 := by field_simp [hm_pos.ne', hη_pos.ne', hc_pos.ne']; ring
  have hb4 : (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m) / (2 * η) ≤ ε / 8 := by
    set M_C := max (mcegC1Hat gx gy L D zStar) 1
    have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδ2 : δ' ≤ Real.sqrt m * η * ε / (32 * M_C) := by
      rw [show δ' = mcegCcConstrainedDelta gx gy m L D zStar ε from rfl, mcegCcConstrainedDelta_def]
      exact min_le_right _ _
    have hm1 : mcegC1Hat gx gy L D zStar * δ' ≤ M_C * (Real.sqrt m * η * ε / (32 * M_C)) :=
      mul_le_mul (le_max_left _ _) hδ2 hδ'_pos.le hMC_pos.le
    have hc : M_C * (Real.sqrt m * η * ε / (32 * M_C)) = Real.sqrt m * η * ε / 32 := by
      field_simp [hMC_pos.ne']
    rw [hc] at hm1
    calc (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m) / (2 * η)
        = 4 / (Real.sqrt m * η) * (mcegC1Hat gx gy L D zStar * δ') := by
            field_simp [hrm_pos.ne', hη_pos.ne']; ring
      _ ≤ 4 / (Real.sqrt m * η) * (Real.sqrt m * η * ε / 32) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = ε / 8 := by field_simp [hrm_pos.ne', hη_pos.ne']; ring
  have hζ_split : ζ'_const / (2 * η) =
      (η * D ^ 2 / β) / (2 * η) +
        (12 * (η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η) +
        (8 * mcegC1Hat gx gy L D zStar * δ' / Real.sqrt m) / (2 * η) := by
    simp only [ζ'_const]; ring
  have hgap_eps : globalObjective f zHat.fst zStar.snd -
      globalObjective f zStar.fst zHat.snd ≤ ε := by linarith
  have hT_lt : (T : ℝ) ≤ 12 * L * ‖z₀ - zStar‖ ^ 2 / ε + 1 := by
    rw [show T = mcegCcConstrainedT L z₀ zStar ε from rfl, mcegCcConstrainedT_def]
    push_cast
    exact max_le (le_add_of_nonneg_left (by positivity))
      (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : (mcegSfoCallsPerAgent n T : ℝ) ≤
      24 * (n : ℝ) * L * ‖z₀ - zStar‖ ^ 2 / ε + 3 * (n : ℝ) := by
    rw [mcegSfoCallsPerAgent_def]; push_cast
    have hm_n := mul_le_mul_of_nonneg_left hT_lt (by positivity : 0 ≤ 2 * (n : ℝ))
    linarith [show 2 * (n : ℝ) * (12 * L * ‖z₀ - zStar‖ ^ 2 / ε + 1) =
      24 * (n : ℝ) * L * ‖z₀ - zStar‖ ^ 2 / ε + 2 * (n : ℝ) by ring]
  exact ⟨hzHat_mem, hgap_eps, hsfo,
    mcegCommRounds_constrained_le hdom.nonneg hδ'_pos gx gy W z₀ hT_lt⟩

end ConstrainedMainTheorems

end Papers.arxiv_2202_00509
