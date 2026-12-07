module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v2,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.McsvreConstrainedLemmas

/-!
# Main Constrained Convergence Theorems for Multi-Consensus SVRE (`MC-SVRE`)

Section 4.2 and Appendix C.3–C.4 main constrained convergence and SFO/communication complexity
theorems for Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`) of Luo and Ye, "Decentralized Stochastic
Variance Reduced Extragradient Method" (`arXiv:2202.00509`):

* `mcsvreConstrainedK`, `mcsvreConstrainedK₀`, `mcsvreScscConstrainedDelta`,
  `mcsvreScscConstrainedT`, and `thm_scsc_constrained` (`\label{thm:scsc-constrained}`).
* `mcsvreCcConstrainedDelta`, `mcsvreCcConstrainedT`, `mcsvreErgodicZHalf`, and
  `thm_cc_constrained` (`\label{thm:cc-constrained}`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

section ConstrainedMainTheorems

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Inner `FastMix` round count `K = ⌈4 √χ log(8 √14 (√m D + δ') / δ')⌉` for constrained
`MC-SVRE`. -/
noncomputable def mcsvreConstrainedK (W : Matrix (Fin m) (Fin m) ℝ) (D δ' : ℝ) : ℕ :=
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ'))

theorem mcsvreConstrainedK_def (W : Matrix (Fin m) (Fin m) ℝ) (D δ' : ℝ) :
    mcsvreConstrainedK W D δ' =
      Nat.ceil (4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ')) := by rfl

/-- Initial `FastMix` round count `K₀` ensuring `η * ‖vs_0 - replicateLp bs_0‖ ≤ δ'` for
constrained `MC-SVRE` with `η = (6 * √n * L)⁻¹`. -/
noncomputable def mcsvreConstrainedK₀ (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) (L : ℝ) (z₀ : ZPoint E₁ E₂) (δ' : ℝ) : ℕ :=
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  Nat.ceil (4 * Real.sqrt (gossipChi W) *
    Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
      (6 * Real.sqrt n * L * δ')))

theorem mcsvreConstrainedK₀_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) (L : ℝ) (z₀ : ZPoint E₁ E₂) (δ' : ℝ) :
    mcsvreConstrainedK₀ gx gy W n L z₀ δ' =
      (let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
       Nat.ceil (4 * Real.sqrt (gossipChi W) *
         Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
           (6 * Real.sqrt n * L * δ')))) := by rfl

private lemma mcsvre_init_tracker_err_le_of_K₀ (hm : 0 < m) (hn : 0 < n) {L δ' : ℝ}
    (hL : 0 < L) (hδ' : 0 < δ')
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (z₀ : ZPoint E₁ E₂) :
    let η := (6 * Real.sqrt n * L)⁻¹
    let K₀ := mcsvreConstrainedK₀ gx gy W n L z₀ δ'
    η * ‖(mcsvreInit gx gy W K₀ z₀).vs -
        replicateLp (Matrix.agentMean (mcsvreInit gx gy W K₀ z₀).vs)‖ ≤ δ' := by
  intro η K₀
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
  rw [mcsvreInit_vs, agentMean_fastMix]
  by_cases hg0 : ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0
  · have hle := (lem_fm W K₀ g₀).2
    rw [hg0, mul_zero] at hle
    have h0 : ‖fastMix W K₀ g₀ - replicateLp (Matrix.agentMean g₀)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero]; exact hδ'.le
  · have hg_pos : 0 < ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    set ρ₀ := 6 * Real.sqrt n * L * δ' / ‖g₀ - replicateLp (Matrix.agentMean g₀)‖
    have hρ₀_pos : 0 < ρ₀ := by positivity
    have hK₀_ge : Nat.ceil (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / ρ₀)) ≤ K₀ := by
      have hdiv : Real.sqrt 14 / ρ₀ =
          Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
            (6 * Real.sqrt n * L * δ') := by
        simp only [ρ₀]; field_simp [hg_pos.ne', hsn_pos.ne', hL.ne', hδ'.ne']
      rw [hdiv]; exact le_of_eq (mcsvreConstrainedK₀_def gx gy W n L z₀ δ').symm
    have hfm := norm_fastMix_sub_replicateLp_le W K₀ (fastMixBound_le_of_ceil W hρ₀_pos hK₀_ge) g₀
    have hcancel : ρ₀ * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ = 6 * Real.sqrt n * L * δ' :=
      div_mul_cancel₀ _ hg_pos.ne'
    rw [hcancel] at hfm
    have hm_eta := mul_le_mul_of_nonneg_left hfm (by positivity : 0 ≤ η)
    have hcancel2 : η * (6 * Real.sqrt n * L * δ') = δ' := by
      simp only [η]; field_simp [hsn_pos.ne', hL.ne']
    rwa [hcancel2] at hm_eta

private lemma mcsvreCommRounds_constrained_le {L D δ' T_bound : ℝ}
    (hD : 0 ≤ D) (hδ' : 0 < δ')
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : ZPoint E₁ E₂) {T : ℕ} (hT_lt : (T : ℝ) ≤ T_bound) :
    let K := mcsvreConstrainedK W D δ'
    let K₀ := mcsvreConstrainedK₀ gx gy W n L z₀ δ'
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    (mcsvreCommRounds K₀ K T : ℝ) ≤
      (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
        ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * Real.sqrt n * L * δ'))) + 1) +
      4 * (4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') + 1) * T_bound := by
  intro K K₀ g₀
  have hs14_ge : (1 : ℝ) ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hlogK_nn : 0 ≤ Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') := by
    refine Real.log_nonneg ?_; rw [one_le_div hδ']
    have hd0 : 0 ≤ Real.sqrt m * D := mul_nonneg (Real.sqrt_nonneg _) hD
    have h1 : (1 : ℝ) ≤ 8 * Real.sqrt 14 := by linarith
    calc δ' ≤ 1 * (Real.sqrt m * D + δ') := by linarith
      _ ≤ (8 * Real.sqrt 14) * (Real.sqrt m * D + δ') :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have hK_lt : (K : ℝ) ≤
      4 * Real.sqrt (gossipChi W) *
        Real.log (8 * Real.sqrt 14 * (Real.sqrt m * D + δ') / δ') + 1 := by
    rw [show K = mcsvreConstrainedK W D δ' from rfl, mcsvreConstrainedK_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hK₀_le_max : K₀ ≤ Nat.ceil (4 * Real.sqrt (gossipChi W) *
      max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
        (6 * Real.sqrt n * L * δ')))) := by
    rw [show K₀ = mcsvreConstrainedK₀ gx gy W n L z₀ δ' from rfl, mcsvreConstrainedK₀_def]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hK₀_lt : (K₀ : ℝ) ≤ 4 * Real.sqrt (gossipChi W) *
      max 0 (Real.log (Real.sqrt 14 * ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ /
        (6 * Real.sqrt n * L * δ'))) + 1 :=
    (Nat.cast_le.mpr hK₀_le_max).trans
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (le_max_left _ _))).le
  rw [mcsvreCommRounds_def]; push_cast
  have hKT := mul_le_mul hK_lt hT_lt (Nat.cast_nonneg T) (by positivity)
  linarith

/-- Target consensus tolerance `δ'` for constrained SCSC `MC-SVRE` (`main.tex:506`). -/
noncomputable def mcsvreScscConstrainedDelta (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m n : ℕ) (L μ D : ℝ)
    (zStar : ZPoint E₁ E₂) (ε : ℝ) : ℝ :=
  let κ := L / μ
  let η := (6 * Real.sqrt n * L)⁻¹
  let B := (n : ℝ) + 4 * κ * Real.sqrt n
  min (Real.sqrt ((m : ℝ) * ε / (192 * L * η * B * (2 * κ + 3 * L * η))))
    (Real.sqrt m * ε /
      (288 * B * max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1))

theorem mcsvreScscConstrainedDelta_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m n : ℕ) (L μ D : ℝ)
    (zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreScscConstrainedDelta gx gy m n L μ D zStar ε =
      (let κ := L / μ
       let η := (6 * Real.sqrt n * L)⁻¹
       let B := (n : ℝ) + 4 * κ * Real.sqrt n
       min (Real.sqrt ((m : ℝ) * ε / (192 * L * η * B * (2 * κ + 3 * L * η))))
         (Real.sqrt m * ε /
           (288 * B *
             max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1))) := by rfl

/-- Outer iteration count `T = ⌈6 (n + 4 κ √n) log(10 ‖z₀ - zStar‖ ^ 2 / ε + 1)⌉` for constrained
SCSC `MC-SVRE` (`main.tex:497`). -/
noncomputable def mcsvreScscConstrainedT (n : ℕ) (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  Nat.ceil (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n) *
    Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1))

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
theorem mcsvreScscConstrainedT_def (n : ℕ) (L μ : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreScscConstrainedT n L μ z₀ zStar ε =
      Nat.ceil (6 * ((n : ℝ) + 4 * (L / μ) * Real.sqrt n) *
        Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1)) := by rfl

/-- Main constrained strongly-convex-strongly-concave convergence and complexity theorem for
Algorithm 2 (`MC-SVRE`, `thm:scsc-constrained`, `main.tex:494-507`): for `2 ≤ n`, achieves
`bz_T ∈ Z` pointwise and `E[‖bz_T - zStar‖ ^ 2] ≤ ε` with expected SFO calls
`O((n + κ √n) log(1/ε))` per agent and `O((n + κ √n) √χ log(n κ / ε) log(1/ε))` communication
rounds. -/
theorem thm_scsc_constrained [CompleteSpace E₁] [CompleteSpace E₂]
    [Nontrivial (ZPoint E₁ E₂)] {L μ D ε : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hsc : IsGlobalStronglyConvexConcave μ f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn2 : 2 ≤ n) (hε : 0 < ε)
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y)
    (hzStar : IsSaddlePointOn X Y (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2) :
    let hn : 0 < n := by omega
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let p : ℝ := (2 * (n : ℝ))⁻¹
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
    let η : ℝ := (6 * Real.sqrt n * L)⁻¹
    let δ' := mcsvreScscConstrainedDelta gx gy m n L μ D zStar ε
    let K := mcsvreConstrainedK W D δ'
    let K₀ := mcsvreConstrainedK₀ gx gy W n L z₀ δ'
    let T := mcsvreScscConstrainedT n L μ z₀ zStar ε
    let μ_run := mcsvreRunMeasure m n hn p hp0 hp1 T
    let κ := L / μ
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    (∀ ω, Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vz ∈ Z) ∧
      (∫ ω, ‖Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2 ∂μ_run ≤ ε) ∧
      (∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
        (n : ℝ) + 9 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
          Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 / 2) ∧
      (mcsvreCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
          ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * Real.sqrt n * L * δ'))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) * Real.log (8 * Real.sqrt 14 *
          (Real.sqrt m * D + δ') / δ') + 1) *
          (6 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
            Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 1) := by
  intro hn Z P p hp0 hp1 η δ' K K₀ T μ_run κ g₀
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hsc.pos
  have hμL : μ ≤ L := hsc.mu_le_L hm hn hsmooth
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  obtain ⟨hn_pos, _, hsn_pos, _⟩ := nat_cast_pos_and_sqrt hn
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
  have hη_pos : 0 < η := by simp only [η]; positivity
  have hδ'_pos : 0 < δ' := by
    rw [show δ' = mcsvreScscConstrainedDelta gx gy m n L μ D zStar ε from rfl,
      mcsvreScscConstrainedDelta_def]
    dsimp only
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
    rw [hdiv]; exact le_of_eq (mcsvreConstrainedK_def W D δ').symm
  have hs₀ := mcsvre_init_tracker_err_le_of_K₀ hm hn hL hδ'_pos gx gy W z₀
  set c₁ := mcsvreLyapunovC1 μ η p
  set denom := 1 + η * μ / 2 - c₁ * p
  set B := (n : ℝ) + 4 * κ * Real.sqrt n
  have hB_pos : 0 < B := by positivity
  set rate := 1 - (6 * B)⁻¹
  obtain ⟨hc1_pos, hc1_le2, hdenom_pos, hrate0, hr1, hr2⟩ :=
    mcsvre_lyapunov_rate_bounds hn hL hμ hμL (rfl : p = (2 * (n : ℝ))⁻¹)
      (rfl : η = (6 * Real.sqrt n * L)⁻¹)
  have hc1_pos' : 0 < c₁ := hc1_pos
  have hc1_le2' : c₁ ≤ 2 := hc1_le2
  have hdenom_pos' : 0 < denom := hdenom_pos
  have hrate0' : 0 ≤ rate := hrate0
  have hr1' : (1 - p) / denom ≤ rate := hr1
  have hr2' : (p + c₁ * (1 - p)) / denom ≤ rate * (c₁ / denom) := hr2
  set ζ_max := 4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ) +
    6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m
  have hζ_nn : 0 ≤ ζ_max := by
    have hc1 := mcsvreC1_nonneg gx gy n hL hdom.nonneg zStar
    have hch := mcsvreCHalf_nonneg gx gy n hL hdom.nonneg zStar
    positivity
  -- Potential `Φ(st) = ‖bz - zStar‖^2 + (c₁ / denom) * ‖bw - zStar‖^2`
  let Φ : McsvreState E₁ E₂ m → ℝ := fun st ↦
    ‖Matrix.agentMean st.vz - zStar‖ ^ 2 + (c₁ / denom) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2
  let u : ℕ → ℝ := fun t ↦
    ∫ ω, Φ (mcsvreRun P gx gy W p η K₀ K z₀ t ω) ∂(mcsvreRunMeasure m n hn p hp0 hp1 t)
  have hrec : ∀ t, u (t + 1) ≤ rate * u t + ζ_max / denom := fun t ↦ by
    dsimp only [u]
    rw [integral_mcsvreRunMeasure_succ]
    have hstep_le : ∀ hist : Fin t → StepSample m n,
        (∫ ξ, Φ (mcsvreRun P gx gy W p η K₀ K z₀ (t + 1) (Fin.snoc hist ξ))
            ∂(mcsvreStepMeasure m n hn p hp0 hp1)) ≤
          rate * Φ (mcsvreRun P gx gy W p η K₀ K z₀ t hist) + ζ_max / denom := fun hist ↦ by
      simp_rw [mcsvreRun_snoc]
      set st := mcsvreRun P gx gy W p η K₀ K z₀ t hist
      have hvv := mcsvreRun_vv_eq P gx gy W p η K₀ K z₀ t hist
      have hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv := by
        rw [hvv]; exact lem_stst12_s P gx gy W p η K₀ K z₀ t hist
      have hrel := lem_rel_constrained (p := p) (η := η) hsmooth hsc hdom W hm hn rfl hp0 hp1 rfl
        c₁ K hvv hvs hzStar_mem hzStar
      have hzeta := lem_zeta (p := p) (η := η) hsmooth hsc hdom W hm hn hp0 hp1 rfl K₀ K hK_bound
        hδ'_pos le_rfl hz₀ hzStar_mem hs₀ t hist
      have hcomb : denom *
            (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vz - zStar‖ ^ 2
              ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
          c₁ *
            (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2
              ∂(mcsvreStepMeasure m n hn p hp0 hp1)) ≤
          (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
            (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 + ζ_max := by
        change denom *
              (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vz - zStar‖ ^ 2
                ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
            c₁ *
              (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2
                ∂(mcsvreStepMeasure m n hn p hp0 hp1)) ≤
            (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
              (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
              mcsvreZeta Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
                gx gy W hn p hp0 hp1 L μ η K st zStar at hrel
        change mcsvreZeta Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
            gx gy W hn p hp0 hp1 L μ η K st zStar ≤ ζ_max at hzeta
        exact hrel.trans (add_le_add le_rfl hzeta)
      have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hdenom_pos'.le)
      have hlhs : (∫ ξ, Φ (mcsvreStep P gx gy W p η K st ξ)
            ∂(mcsvreStepMeasure m n hn p hp0 hp1)) =
          denom⁻¹ * (denom *
            (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vz - zStar‖ ^ 2
              ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
            c₁ *
              (∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2
                ∂(mcsvreStepMeasure m n hn p hp0 hp1))) := by
        dsimp only [Φ]
        rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
          (integrable_mcsvreStepMeasure _ _ _ _ _ _ _), integral_const_mul,
          mul_add, inv_mul_cancel_left₀ hdenom_pos'.ne']
        ring
      have hrhs : denom⁻¹ * ((1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
            (p + c₁ * (1 - p)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 + ζ_max) =
          ((1 - p) / denom) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
            ((p + c₁ * (1 - p)) / denom) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 +
            ζ_max / denom := by
        have := hdenom_pos'.ne'; field_simp
      rw [← hlhs, hrhs] at hdiv
      have hm1 := mul_le_mul_of_nonneg_right hr1' (sq_nonneg ‖Matrix.agentMean st.vz - zStar‖)
      have hm2 := mul_le_mul_of_nonneg_right hr2' (sq_nonneg ‖Matrix.agentMean st.vw - zStar‖)
      dsimp only [Φ]
      generalize
        (∫ ξ, Φ (mcsvreStep P gx gy W p η K st ξ) ∂(mcsvreStepMeasure m n hn p hp0 hp1)) =
          I_phi at hdiv ⊢
      linarith [show rate * (‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
          c₁ / denom * ‖Matrix.agentMean st.vw - zStar‖ ^ 2) =
        rate * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 +
          (rate * (c₁ / denom)) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 by ring]
    refine (integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 t hstep_le).trans_eq ?_
    rw [integral_add (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _)
      (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _),
      integral_const_mul, integral_mcsvreRunMeasure_const]
  have hgeom := linear_rec_geom_bound hrate0' (by positivity : 0 < (6 * B)⁻¹) rfl hrec
    (div_nonneg hζ_nn hdenom_pos'.le) T
  -- Bound `denom ≥ 1 / 2` and `u 0 ≤ 5 * ‖z₀ - zStar‖^2`
  have hdenom_half : 1 / 2 ≤ denom := by
    have hp_quarter : p ≤ 1 / 4 := by
      simp only [p]; rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hcp : c₁ * p ≤ 1 / 2 :=
      (mul_le_mul hc1_le2' hp_quarter hp0 (by norm_num)).trans_eq (by norm_num)
    have hημ0 : 0 ≤ η * μ / 2 := by positivity
    simp only [denom]; linarith
  have hu0_le : u 0 ≤ 5 * ‖z₀ - zStar‖ ^ 2 := by
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    dsimp only [u, Φ]
    rw [integral_mcsvreRunMeasure_zero, mcsvreRun_zero, mcsvreInit_vz, mcsvreInit_vw,
      agentMean_replicateLp]
    have hc1_div : c₁ / denom ≤ 4 := by
      rw [div_le_iff₀ hdenom_pos']; linarith [hdenom_half, hc1_le2']
    linarith [mul_le_mul_of_nonneg_right hc1_div (sq_nonneg ‖z₀ - zStar‖)]
  have hpart1 : rate ^ T * u 0 ≤ ε / 2 := by
    set A := ‖z₀ - zStar‖ ^ 2
    have hA0 : 0 ≤ A := sq_nonneg _
    have hT_ge : (6 * B) * Real.log (10 * A / ε + 1) ≤ (T : ℝ) := by
      rw [show T = mcsvreScscConstrainedT n L μ z₀ zStar ε from rfl, mcsvreScscConstrainedT_def]
      exact Nat.le_ceil _
    have hlog_le : Real.log (10 * A / ε + 1) ≤ (T : ℝ) * (6 * B)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 6 * B)]; linarith
    have hpow : rate ^ T ≤ (10 * A / ε + 1)⁻¹ := by
      have hexp1 : rate ≤ Real.exp (-(6 * B)⁻¹) := by
        simp only [rate]; linarith [Real.add_one_le_exp (-(6 * B)⁻¹)]
      calc rate ^ T ≤ (Real.exp (-(6 * B)⁻¹)) ^ T := pow_le_pow_left₀ hrate0' hexp1 T
        _ = Real.exp (-(T : ℝ) * (6 * B)⁻¹) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (10 * A / ε + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = (10 * A / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    calc rate ^ T * u 0 ≤ rate ^ T * (5 * A) :=
          mul_le_mul_of_nonneg_left hu0_le (pow_nonneg hrate0' T)
      _ ≤ (10 * A / ε + 1)⁻¹ * (5 * A) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ ε / 2 := by
          have hd : 0 < 10 * A + ε := by positivity
          have heq : (10 * A / ε + 1)⁻¹ * (5 * A) = 5 * ε * A / (10 * A + ε) := by
            rw [div_add_one hε.ne', inv_div]; ring
          rw [heq, div_le_div_iff₀ hd (by norm_num)]
          linarith [sq_nonneg ε]
  have hpart2 : (ζ_max / denom) / (6 * B)⁻¹ ≤ ε / 2 := by
    rw [div_inv_eq_mul]
    have hinv_denom : denom⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀' hdenom_pos']; linarith [hdenom_half]
    have hle12 : (ζ_max / denom) * (6 * B) ≤ 12 * B * ζ_max := by
      rw [div_eq_mul_inv]
      have hm := mul_le_mul_of_nonneg_left hinv_denom (mul_nonneg hζ_nn (by positivity : 0 ≤ 6 * B))
      linarith
    have hδ1 : δ' ≤ Real.sqrt ((m : ℝ) * ε / (192 * L * η * B * (2 * κ + 3 * L * η))) := by
      rw [show δ' = mcsvreScscConstrainedDelta gx gy m n L μ D zStar ε from rfl,
        mcsvreScscConstrainedDelta_def]
      exact min_le_left _ _
    set M_C := max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1
    have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδ2 : δ' ≤ Real.sqrt m * ε / (288 * B * M_C) := by
      rw [show δ' = mcsvreScscConstrainedDelta gx gy m n L μ D zStar ε from rfl,
        mcsvreScscConstrainedDelta_def]
      exact min_le_right _ _
    have hsq1 : δ' ^ 2 ≤ (m : ℝ) * ε / (192 * L * η * B * (2 * κ + 3 * L * η)) :=
      (pow_le_pow_left₀ hδ'_pos.le hδ1 2).trans_eq (Real.sq_sqrt (by positivity))
    have ht1 : 12 * B * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ)) ≤ ε / 4 := by
      set D_all := 48 * L * η * B * (2 * κ + 3 * L * η)
      have hD_pos : 0 < D_all := by positivity
      have hsq1' : δ' ^ 2 ≤ (m : ℝ) * ε / (4 * D_all) :=
        hsq1.trans_eq (by simp only [D_all]; ring)
      calc 12 * B * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ))
          = (D_all / (m : ℝ)) * δ' ^ 2 := by simp only [D_all]; ring
        _ ≤ (D_all / (m : ℝ)) * ((m : ℝ) * ε / (4 * D_all)) :=
            mul_le_mul_of_nonneg_left hsq1' (by positivity)
        _ = ε / 4 := by
            have := hD_pos.ne'
            have := hm_pos.ne'
            field_simp
    have ht2 : 12 * B *
        (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' /
          Real.sqrt m) ≤ ε / 4 := by
      have hm1 : (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' ≤
          M_C * (Real.sqrt m * ε / (288 * B * M_C)) :=
        mul_le_mul (le_max_left _ _) hδ2 hδ'_pos.le hMC_pos.le
      have hc : M_C * (Real.sqrt m * ε / (288 * B * M_C)) = Real.sqrt m * ε / (288 * B) := by
        field_simp [hMC_pos.ne']
      rw [hc] at hm1
      calc 12 * B *
              (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' /
                Real.sqrt m)
          = (72 * B / Real.sqrt m) *
              ((mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ') := by ring
        _ ≤ (72 * B / Real.sqrt m) * (Real.sqrt m * ε / (288 * B)) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = ε / 4 := by field_simp [hrm_pos.ne', hB_pos.ne']; ring
    have hexp : 12 * B * ζ_max =
        12 * B * (4 * L * η * (2 * κ + 3 * L * η) * δ' ^ 2 / (m : ℝ)) +
          12 * B *
            (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' /
              Real.sqrt m) := by simp only [ζ_max]; ring
    linarith
  have hvz_le_Φ : ∀ ω : Fin T → StepSample m n,
      ‖Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2 ≤
        Φ (mcsvreRun P gx gy W p η K₀ K z₀ T ω) := fun ω ↦ by
    dsimp only [Φ]
    linarith [mul_nonneg (div_nonneg hc1_pos'.le hdenom_pos'.le)
      (sq_nonneg ‖Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vw - zStar‖)]
  have hconv : ∫ ω, ‖Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vz - zStar‖ ^ 2
        ∂μ_run ≤ ε := by
    have h1 := integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 T hvz_le_Φ
    have huT : u T ≤ ε := by linarith [hgeom, hpart1, hpart2]
    exact h1.trans huT
  have hmem_T : ∀ ω, Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ T ω).vz ∈ Z := fun ω ↦
    (mcsvreRun_mean_mem_projZ hm gx gy W hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp hp0 hp1 η K₀ K hz₀ T ω).1
  have hlogT_nn : 0 ≤ Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hT_lt : (T : ℝ) ≤
      6 * ((n : ℝ) + 4 * κ * Real.sqrt n) * Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 1 := by
    rw [show T = mcsvreScscConstrainedT n L μ z₀ zStar ε from rfl, mcsvreScscConstrainedT_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : ∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
      (n : ℝ) + 9 * ((n : ℝ) + 4 * κ * Real.sqrt n) *
        Real.log (10 * ‖z₀ - zStar‖ ^ 2 / ε + 1) + 3 / 2 := by
    rw [integral_mcsvreSfoCallsPerAgent_half_inv m n hn T]; linarith
  exact ⟨hmem_T, hconv, hsfo,
    mcsvreCommRounds_constrained_le hdom.nonneg hδ'_pos gx gy W z₀ hT_lt⟩

/-- Target consensus tolerance `δ'` for constrained convex-concave `MC-SVRE` (`main.tex:524`). -/
noncomputable def mcsvreCcConstrainedDelta (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m n : ℕ) (L D : ℝ)
    (zStar : ZPoint E₁ E₂) (ε : ℝ) : ℝ :=
  let η := (6 * Real.sqrt n * L)⁻¹
  let β := 2 * (max D 1) ^ 2 / ε
  min (Real.sqrt ((m : ℝ) * η * ε / (24 * (2 * η ^ 2 + β * η) * L ^ 2)))
    (Real.sqrt m * η * ε /
      (24 * max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1))

theorem mcsvreCcConstrainedDelta_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (m n : ℕ) (L D : ℝ)
    (zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreCcConstrainedDelta gx gy m n L D zStar ε =
      (let η := (6 * Real.sqrt n * L)⁻¹
       let β := 2 * (max D 1) ^ 2 / ε
       min (Real.sqrt ((m : ℝ) * η * ε / (24 * (2 * η ^ 2 + β * η) * L ^ 2)))
         (Real.sqrt m * η * ε /
           (24 * max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1))) := by rfl

/-- Outer iteration count `T = max 1 ⌈12 √n L ‖z₀ - zStar‖ ^ 2 / ε⌉` for constrained CC `MC-SVRE`
(`main.tex:515`). -/
noncomputable def mcsvreCcConstrainedT (n : ℕ) (L : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε))

omit [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂] in
theorem mcsvreCcConstrainedT_def (n : ℕ) (L : ℝ) (z₀ zStar : ZPoint E₁ E₂) (ε : ℝ) :
    mcsvreCcConstrainedT n L z₀ zStar ε =
      max 1 (Nat.ceil (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε)) := by rfl

/-- Trajectory ergodic midpoint output `(\hat x, \hat y) = T⁻¹ • ∑_{t=0}^{T-1} bz_{t+1/2}` of
`MC-SVRE` (`main.tex:529`). -/
noncomputable def mcsvreErgodicZHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (T : ℕ)
    (ω : Fin T → StepSample m n) : ZPoint E₁ E₂ :=
  Optimization.ergodicAvg
    (fun t ↦ if ht : t < T then
      Matrix.agentMean (mcsvreZHalf P W p η K
        (mcsvreRun P gx gy W p η K₀ K z₀ t (fun k ↦ ω (Fin.castLE ht.le k))))
     else z₀) T

theorem mcsvreErgodicZHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (T : ℕ)
    (ω : Fin T → StepSample m n) :
    mcsvreErgodicZHalf P gx gy W p η K₀ K z₀ T ω =
      Optimization.ergodicAvg
        (fun t ↦ if ht : t < T then
          Matrix.agentMean (mcsvreZHalf P W p η K
            (mcsvreRun P gx gy W p η K₀ K z₀ t (fun k ↦ ω (Fin.castLE ht.le k))))
         else z₀) T := by rfl

/-- Main constrained convex-concave convergence and complexity theorem for Algorithm 2 (`MC-SVRE`,
`thm:cc-constrained`, `main.tex:513-536`): for any comparator `(xStar, yStar) ∈ X × Y` (in
particular any saddle point), the ergodic midpoint output `zHat ω` lies in `X × Y` pointwise and
satisfies `E[f(\hat x, yStar) - f(xStar, \hat y)] ≤ ε` with expected SFO calls `O(n + √n L / ε)` per
agent and `O((√(n χ) L / ε) log(n L / ε))` communication rounds. -/
theorem thm_cc_constrained [CompleteSpace E₁] [CompleteSpace E₂]
    {L D ε : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsmooth : IsComponentSmooth L f gx gy) (hcc : IsGlobalConvexConcave f)
    (hdom : IsCompactConvexDomain D X Y) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (hm : 0 < m) (hn : 0 < n) (hε : 0 < ε)
    {z₀ zStar : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Optimization.prodSetLp X Y)
    (hzStar_mem : zStar ∈ Optimization.prodSetLp X Y) :
    let Z := Optimization.prodSetLp X Y
    let P := projZ Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp hdom.convex_prodSetLp
    let p : ℝ := (2 * (n : ℝ))⁻¹
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
    let η : ℝ := (6 * Real.sqrt n * L)⁻¹
    let δ' := mcsvreCcConstrainedDelta gx gy m n L D zStar ε
    let K := mcsvreConstrainedK W D δ'
    let K₀ := mcsvreConstrainedK₀ gx gy W n L z₀ δ'
    let T := mcsvreCcConstrainedT n L z₀ zStar ε
    let μ_run := mcsvreRunMeasure m n hn p hp0 hp1 T
    let zHat := mcsvreErgodicZHalf P gx gy W p η K₀ K z₀ T
    let g₀ := aggSaddleGrad gx gy (replicateLp z₀)
    (∀ ω, zHat ω ∈ Z) ∧
      (∫ ω, (globalObjective f (zHat ω).fst zStar.snd -
          globalObjective f zStar.fst (zHat ω).snd) ∂μ_run ≤ ε) ∧
      (∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
        (n : ℝ) + 18 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 3 / 2) ∧
      (mcsvreCommRounds K₀ K T : ℝ) ≤
        (4 * Real.sqrt (gossipChi W) * max 0 (Real.log (Real.sqrt 14 *
          ‖g₀ - replicateLp (Matrix.agentMean g₀)‖ / (6 * Real.sqrt n * L * δ'))) + 1) +
        4 * (4 * Real.sqrt (gossipChi W) * Real.log (8 * Real.sqrt 14 *
          (Real.sqrt m * D + δ') / δ') + 1) *
          (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 1) := by
  intro Z P p hp0 hp1 η δ' K K₀ T μ_run zHat g₀
  have hL : 0 < L := hsmooth.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  obtain ⟨hn_pos, _, hsn_pos, _⟩ := nat_cast_pos_and_sqrt hn
  have hη_pos : 0 < η := by simp only [η]; positivity
  have hηL_sq : L ^ 2 * η ^ 2 = (36 * (n : ℝ))⁻¹ := by
    have hηL : η * L = (6 * Real.sqrt n)⁻¹ := by simp only [η]; field_simp [hL.ne', hsn_pos.ne']
    calc L ^ 2 * η ^ 2 = (η * L) ^ 2 := by ring
      _ = ((6 * Real.sqrt n)⁻¹) ^ 2 := by rw [hηL]
      _ = (6 ^ 2 * (Real.sqrt n) ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
      _ = (36 * (n : ℝ))⁻¹ := by rw [Real.sq_sqrt hn_pos.le]; norm_num
  set β := 2 * (max D 1) ^ 2 / ε
  have hβ_pos : 0 < β := by simp only [β]; positivity
  have hδ'_pos : 0 < δ' := by
    rw [show δ' = mcsvreCcConstrainedDelta gx gy m n L D zStar ε from rfl,
      mcsvreCcConstrainedDelta_def]
    dsimp only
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
    rw [hdiv]; exact le_of_eq (mcsvreConstrainedK_def W D δ').symm
  have hs₀ := mcsvre_init_tracker_err_le_of_K₀ hm hn hL hδ'_pos gx gy W z₀
  have hT_ge1 : 1 ≤ T := by
    rw [show T = mcsvreCcConstrainedT n L z₀ zStar ε from rfl, mcsvreCcConstrainedT_def]
    exact le_max_left _ _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  let zSeq : (Fin T → StepSample m n) → ℕ → ZPoint E₁ E₂ := fun ω t ↦
    if ht : t < T then
      Matrix.agentMean (mcsvreZHalf P W p η K
        (mcsvreRun P gx gy W p η K₀ K z₀ t (fun k ↦ ω (Fin.castLE ht.le k))))
    else z₀
  have hzSeq_mem : ∀ ω, ∀ t < T, zSeq ω t ∈ Z := fun ω t ht ↦ by
    simp only [zSeq, ht, ↓reduceDIte]
    exact mcsvreMeanZHalf_mem_projZ hm W hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
      hdom.convex_prodSetLp p η K _
  have hzHat_mem : ∀ ω, zHat ω ∈ Z := fun ω ↦ by
    rw [show zHat ω = mcsvreErgodicZHalf P gx gy W p η K₀ K z₀ T ω from rfl,
      mcsvreErgodicZHalf_def]
    exact Optimization.ergodicAvg_mem_convex hdom.convex_prodSetLp hT_ge1 (hzSeq_mem ω)
  -- Per-step telescoping inequality (`ieq:cc-relation3`, `appendix.tex:1089-1101`)
  set ζ'_const := η * D ^ 2 / β + 6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) +
    6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m
  let Φ_cc : McsvreState E₁ E₂ m → ℝ := fun st ↦
    (1 - p) * ‖Matrix.agentMean st.vz - zStar‖ ^ 2 + ‖Matrix.agentMean st.vw - zStar‖ ^ 2
  let u_cc : ℕ → ℝ := fun t ↦
    ∫ hist, Φ_cc (mcsvreRun P gx gy W p η K₀ K z₀ t hist) ∂(mcsvreRunMeasure m n hn p hp0 hp1 t)
  have hstep_gap : ∀ t : ℕ,
      (∫ hist : Fin t → StepSample m n,
        2 * η * ⟪Matrix.agentMean (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ t hist)) -
            zStar,
          globalSaddleGrad gx gy
            (Matrix.agentMean
              (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ t hist)))⟫_ℝ
        ∂(mcsvreRunMeasure m n hn p hp0 hp1 t)) ≤
      u_cc t - u_cc (t + 1) + ζ'_const := fun t ↦ by
    have hpt_hist : ∀ hist : Fin t → StepSample m n,
        let st := mcsvreRun P gx gy W p η K₀ K z₀ t hist
        let bz_half := Matrix.agentMean (mcsvreZHalf P W p η K st)
        2 * η * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ ≤
          Φ_cc st -
            (∫ ξ, Φ_cc (mcsvreStep P gx gy W p η K st ξ)
              ∂(mcsvreStepMeasure m n hn p hp0 hp1)) + ζ'_const := fun hist ↦ by
      intro st bz_half
      let μ_step := mcsvreStepMeasure m n hn p hp0 hp1
      let vz_half := mcsvreZHalf P W p η K st
      set bz := Matrix.agentMean st.vz
      set bw := Matrix.agentMean st.vw
      set bz_prime := Matrix.agentMean (mcsvreZPrime p st)
      set bs := Matrix.agentMean st.vs
      have hvv := mcsvreRun_vv_eq P gx gy W p η K₀ K z₀ t hist
      have hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv := by
        rw [hvv]; exact lem_stst12_s P gx gy W p η K₀ K z₀ t hist
      have h_up : (∫ ξ, 2 * η * ⟪Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1),
            bz_half - zStar⟫_ℝ ∂μ_step) ≤
          (1 - p) * ‖bz - zStar‖ ^ 2 + p * ‖bw - zStar‖ ^ 2 -
            (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) -
            (1 / 2 : ℝ) *
              (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2
                ∂μ_step) -
            (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - bw‖ ^ 2 +
            6 * L ^ 2 * η ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 + ‖st.vw - replicateLp bw‖ ^ 2) +
            2 * (∫ ξ,
              ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
                  η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
                (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
                ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
                  hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) +
            2 * (∫ ξ,
              ‖(bz_half - bz_prime + η • bs) +
                (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
                ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
                  hdom.convex_prodSetLp W p η K st‖ ∂μ_step) :=
        mcsvre_constrained_inner_upper hsmooth W hm hn hdom.nonempty_prodSetLp
          hdom.isComplete_prodSetLp hdom.convex_prodSetLp hp0 hp1 hη_pos K hvv hzStar_mem
      obtain ⟨_, hez_half, hew, _, _, _, _, _, _⟩ :=
        lem_constrained_err hsmooth hdom W hm hn hp0 hp1 (rfl : η = (6 * Real.sqrt n * L)⁻¹)
          K₀ K hK_bound hδ'_pos le_rfl hz₀ hs₀ t hist
      have hproj : 2 * (∫ ξ,
            ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
                η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
              (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
              ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
                hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) +
          2 * (∫ ξ,
            ‖(bz_half - bz_prime + η • bs) +
              (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
              ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
                hdom.convex_prodSetLp W p η K st‖ ∂μ_step) ≤
          6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m :=
        mcsvre_proj_perturbation_bound hsmooth hdom W hm hn hp0 hp1
          (rfl : η = (6 * Real.sqrt n * L)⁻¹) K₀ K hK_bound hδ'_pos le_rfl hz₀ hzStar_mem hs₀ t hist
      -- Lower bound `∫ ξ, 2 * η * ⟪bs_half, bz_half - zStar⟫_ℝ ∂μ_step`
      rw [integral_const_mul, integral_inner_mcsvreStepMeasure_left] at h_up
      set es_mean := ∫ ξ, Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1) ∂μ_step
      have hy := two_inner_le_young hβ_pos (globalSaddleGrad gx gy bz_half - es_mean)
        (bz_half - zStar)
      rw [norm_sub_rev (globalSaddleGrad gx gy bz_half) es_mean] at hy
      have hgrad_sq : ‖es_mean - globalSaddleGrad gx gy bz_half‖ ^ 2 ≤
          L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (lem_grad_avg_sHalf P hm hn hsmooth W hp0 hp1 η K hvs) 2
        refine h1.trans_eq ?_
        rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
      have hbz_half_mem := mcsvreMeanZHalf_mem_projZ hm W hdom.nonempty_prodSetLp
        hdom.isComplete_prodSetLp hdom.convex_prodSetLp p η K st
      have hd_star : ‖bz_half - zStar‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdom.prod_diam_le hbz_half_mem hzStar_mem) 2
      have hsp_in : ⟪es_mean, bz_half - zStar⟫_ℝ =
          ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
            ⟪globalSaddleGrad gx gy bz_half - es_mean, bz_half - zStar⟫_ℝ := by
        rw [real_inner_comm (globalSaddleGrad gx gy bz_half) (bz_half - zStar), inner_sub_left]
        ring
      have h_low_raw : 2 * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
          β * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) - β⁻¹ * D ^ 2 ≤
          2 * ⟪es_mean, bz_half - zStar⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left hgrad_sq hβ_pos.le,
          mul_le_mul_of_nonneg_left hd_star (inv_nonneg.mpr hβ_pos.le)]
      have h_low := mul_le_mul_of_nonneg_left h_low_raw hη_pos.le
      have hexp_low : η * (2 * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
          β * (L ^ 2 / (m : ℝ) * ‖vz_half - replicateLp bz_half‖ ^ 2) - β⁻¹ * D ^ 2) =
          2 * η * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ -
            (β * η * L ^ 2 / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 -
            η * D ^ 2 / β := by ring
      rw [hexp_low, show η * (2 * ⟪es_mean, bz_half - zStar⟫_ℝ) =
          2 * η * ⟪es_mean, bz_half - zStar⟫_ℝ by ring] at h_low
      have hdrop_step : 0 ≤ (1 / 2 : ℝ) *
          (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hdrop_bw : 0 ≤ (p - 6 * L ^ 2 * η ^ 2) * ‖bz_half - Matrix.agentMean st.vw‖ ^ 2 := by
        have hp_gap : 0 ≤ p - 6 * L ^ 2 * η ^ 2 := by
          rw [show p = (2 * (n : ℝ))⁻¹ from rfl, mul_assoc 6, hηL_sq]
          have h1 : (2 * (n : ℝ))⁻¹ - 6 * (36 * (n : ℝ))⁻¹ = (3 * (n : ℝ))⁻¹ := by
            field_simp [hn_pos.ne']; ring
          rw [h1]; positivity
        exact mul_nonneg hp_gap (sq_nonneg _)
      have hΦ_step : (∫ ξ, Φ_cc (mcsvreStep P gx gy W p η K st ξ) ∂μ_step) =
          (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) +
            (1 - p) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 := by
        dsimp only [Φ_cc]
        rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
            (integrable_mcsvreStepMeasure _ _ _ _ _ _ _),
          integral_const_mul, mcsvre_step_w_dist_sq]
        simp_rw [mcsvreStep_vz]
        ring
      have hcons_comb : (β * η * L ^ 2 / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
          6 * L ^ 2 * η ^ 2 / (m : ℝ) *
            (‖vz_half - replicateLp bz_half‖ ^ 2 +
              ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2) ≤
          6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) := by
        have h1 : ‖vz_half - replicateLp bz_half‖ ^ 2 ≤ δ' ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hez_half 2
        have h2 : ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 ≤ δ' ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hew 2
        have hm1 := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ (6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ))
        have hm2 := mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ 6 * η ^ 2 * L ^ 2 / (m : ℝ))
        have hextra : 0 ≤ 5 * β * η * L ^ 2 * δ' ^ 2 / (m : ℝ) := by positivity
        linarith [show (β * η * L ^ 2 / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
            6 * L ^ 2 * η ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp bz_half‖ ^ 2 +
                ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2) =
          ((6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ)) * ‖vz_half - replicateLp bz_half‖ ^ 2 +
            (6 * η ^ 2 * L ^ 2 / (m : ℝ)) *
              ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 by ring,
          show ((6 * η ^ 2 + β * η) * L ^ 2 / (m : ℝ)) * δ' ^ 2 +
            (6 * η ^ 2 * L ^ 2 / (m : ℝ)) * δ' ^ 2 +
            5 * β * η * L ^ 2 * δ' ^ 2 / (m : ℝ) =
          6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) by ring]
      change 2 * η * ⟪bz_half - zStar, globalSaddleGrad gx gy bz_half⟫_ℝ ≤
        ((1 - p) * ‖bz - zStar‖ ^ 2 + ‖bw - zStar‖ ^ 2) -
          (∫ ξ, Φ_cc (mcsvreStep P gx gy W p η K st ξ) ∂μ_step) +
          (η * D ^ 2 / β + 6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ) +
            6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m)
      rw [hΦ_step]
      have hbw_eq : Matrix.agentMean st.vw = bw := rfl
      rw [hbw_eq] at hdrop_bw ⊢
      generalize
        (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2 ∂μ_step) =
          I_zn at h_up ⊢
      generalize
        (∫ ξ, ‖bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1)‖ ^ 2 ∂μ_step) =
          I_step at h_up hdrop_step
      generalize
        (∫ ξ, ‖(Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - bz_prime +
              η • Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)) +
            (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar)‖ *
            ‖mcsvreProjDeltaFull Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp gx gy W p η K st ξ.1‖ ∂μ_step) = I_p1 at h_up hproj
      generalize
        (∫ ξ, ‖(bz_half - bz_prime + η • bs) +
            (bz_half - Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ *
            ‖mcsvreProjDeltaHalf Z hdom.nonempty_prodSetLp hdom.isComplete_prodSetLp
              hdom.convex_prodSetLp W p η K st‖ ∂μ_step) = I_p2 at h_up hproj
      linarith
    refine (integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 t hpt_hist).trans_eq ?_
    rw [integral_add (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _)
        (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _),
      integral_sub (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _)
        (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _),
      integral_mcsvreRunMeasure_const]
    have hu_succ : u_cc (t + 1) =
        ∫ hist : Fin t → StepSample m n,
          (∫ ξ, Φ_cc (mcsvreStep P gx gy W p η K (mcsvreRun P gx gy W p η K₀ K z₀ t hist) ξ)
            ∂(mcsvreStepMeasure m n hn p hp0 hp1))
          ∂(mcsvreRunMeasure m n hn p hp0 hp1 t) := by
      dsimp only [u_cc]
      rw [integral_mcsvreRunMeasure_succ]
      simp_rw [mcsvreRun_snoc]
    rw [← hu_succ]
  -- Pointwise ergodic saddle-gap bound integrated over `μ_run`
  have hg : HasPartialGrads (globalObjective f) (globalPartialGradX gx) (globalPartialGradY gy) :=
    hsmooth.hasPartialGrads_globalObjective
  have hpt_erg : ∀ ω : Fin T → StepSample m n,
      globalObjective f (zHat ω).fst zStar.snd - globalObjective f zStar.fst (zHat ω).snd ≤
        (T : ℝ)⁻¹ * ∑ i : Fin T,
          ⟪Matrix.agentMean (mcsvreZHalf P W p η K
              (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))) - zStar,
            globalSaddleGrad gx gy
              (Matrix.agentMean (mcsvreZHalf P W p η K
                (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))))⟫_ℝ :=
    fun ω ↦ by
      obtain ⟨hconv_x, hconc_y⟩ := isGlobalConvexConcave_iff.mp hcc
      have herg := Optimization.saddle_gap_ergodicAvg_le
        (fun y _ ↦ (hconv_x y).subset (Set.subset_univ X) hdom.convex_fst)
        (fun x _ ↦ (hconc_y x).subset (Set.subset_univ Y) hdom.convex_snd)
        (fun x _ y _ ↦ hg.fst x y) (fun x _ y _ ↦ hg.snd x y)
        hT_ge1 (hzSeq_mem ω) hzStar_mem
      rw [← globalSaddleGrad_def, ← mcsvreErgodicZHalf_def, ← Fin.sum_univ_eq_sum_range] at herg
      refine herg.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [zSeq, i.isLt, ↓reduceDIte]
  have hint_erg := integral_mcsvreRunMeasure_mono m n hn p hp0 hp1 T hpt_erg
  rw [integral_const_mul, integral_mcsvreRunMeasure_sum m n hn p hp0 hp1 T Finset.univ] at hint_erg
  have hsum_int_le : 2 * η * (∑ i : Fin T,
        ∫ ω, ⟪Matrix.agentMean (mcsvreZHalf P W p η K
              (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))) - zStar,
            globalSaddleGrad gx gy
              (Matrix.agentMean (mcsvreZHalf P W p η K
                (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))))⟫_ℝ
          ∂μ_run) ≤
      2 * ‖z₀ - zStar‖ ^ 2 + (T : ℝ) * ζ'_const := by
    rw [Finset.mul_sum]
    have hterm_eq : ∀ i : Fin T,
        2 * η * (∫ ω, ⟪Matrix.agentMean (mcsvreZHalf P W p η K
              (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))) - zStar,
            globalSaddleGrad gx gy
              (Matrix.agentMean (mcsvreZHalf P W p η K
                (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))))⟫_ℝ
          ∂μ_run) =
        ∫ hist : Fin i.val → StepSample m n,
          2 * η * ⟪Matrix.agentMean
                (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ i.val hist)) - zStar,
              globalSaddleGrad gx gy
                (Matrix.agentMean
                  (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ i.val hist)))⟫_ℝ
          ∂(mcsvreRunMeasure m n hn p hp0 hp1 i.val) := fun i ↦ by
      rw [← integral_const_mul]
      exact integral_mcsvreRunMeasure_prefix m n hn p hp0 hp1 i.isLt.le
        (fun hist ↦ 2 * η *
          ⟪Matrix.agentMean
              (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ i.val hist)) - zStar,
            globalSaddleGrad gx gy
              (Matrix.agentMean
                (mcsvreZHalf P W p η K (mcsvreRun P gx gy W p η K₀ K z₀ i.val hist)))⟫_ℝ)
    simp_rw [hterm_eq]
    have hle := Finset.sum_le_sum fun (i : Fin T) (_ : i ∈ Finset.univ) ↦ hstep_gap i.val
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ u_cc t - u_cc (t + 1) + ζ'_const) T,
      Finset.sum_add_distrib, Finset.sum_range_sub' u_cc T, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    have hu0 : u_cc 0 ≤ 2 * ‖z₀ - zStar‖ ^ 2 := by
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      dsimp only [u_cc, Φ_cc]
      rw [integral_mcsvreRunMeasure_zero, mcsvreRun_zero, mcsvreInit_vz, mcsvreInit_vw,
        agentMean_replicateLp]
      linarith [mul_le_of_le_one_left (sq_nonneg ‖z₀ - zStar‖) (sub_le_self 1 hp0)]
    have huT_nn : 0 ≤ u_cc T :=
      integral_nonneg fun hist ↦ add_nonneg
        (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hgap_le : (∫ ω, (globalObjective f (zHat ω).fst zStar.snd -
        globalObjective f zStar.fst (zHat ω).snd) ∂μ_run) ≤
      ‖z₀ - zStar‖ ^ 2 / (η * (T : ℝ)) + ζ'_const / (2 * η) := by
    have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * η * (T : ℝ))).mpr
      hsum_int_le
    have hlhs : (2 * η * ∑ i : Fin T,
        ∫ ω, ⟪Matrix.agentMean (mcsvreZHalf P W p η K
              (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))) - zStar,
            globalSaddleGrad gx gy
              (Matrix.agentMean (mcsvreZHalf P W p η K
                (mcsvreRun P gx gy W p η K₀ K z₀ i.val (fun k ↦ ω (Fin.castLE i.isLt.le k)))))⟫_ℝ
          ∂μ_run) / (2 * η * (T : ℝ)) =
        (T : ℝ)⁻¹ * ∑ i : Fin T,
          ∫ ω, ⟪Matrix.agentMean (mcsvreZHalf P W p η K
                (mcsvreRun P gx gy W p η K₀ K z₀ i.val
                  (fun k ↦ ω (Fin.castLE i.isLt.le k)))) - zStar,
              globalSaddleGrad gx gy
                (Matrix.agentMean (mcsvreZHalf P W p η K
                  (mcsvreRun P gx gy W p η K₀ K z₀ i.val
                    (fun k ↦ ω (Fin.castLE i.isLt.le k)))))⟫_ℝ
            ∂μ_run := by
      field_simp [hη_pos.ne', hT_pos.ne']
    have hrhs : (2 * ‖z₀ - zStar‖ ^ 2 + (T : ℝ) * ζ'_const) / (2 * η * (T : ℝ)) =
        ‖z₀ - zStar‖ ^ 2 / (η * (T : ℝ)) + ζ'_const / (2 * η) := by
      field_simp [hη_pos.ne', hT_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact hint_erg.trans hdiv
  -- Parameter budget verification (`ε/2 + ε/4 + ε/8 + ε/8 = ε`)
  have hb1 : ‖z₀ - zStar‖ ^ 2 / (η * (T : ℝ)) ≤ ε / 2 := by
    have hT_ge : 12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε ≤ (T : ℝ) := by
      have hceil : Nat.ceil (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε) ≤ T := by
        rw [show T = mcsvreCcConstrainedT n L z₀ zStar ε from rfl, mcsvreCcConstrainedT_def]
        exact le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    rw [div_le_div_iff₀ (mul_pos hη_pos hT_pos) (by norm_num)]
    have hm_εT := (div_le_iff₀ hε).mp hT_ge
    have hm_eta := mul_le_mul_of_nonneg_left hm_εT hη_pos.le
    have hc : η * (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2) = 2 * ‖z₀ - zStar‖ ^ 2 := by
      simp only [η]; field_simp [hsn_pos.ne', hL.ne']; ring
    linarith
  have hb2 : (η * D ^ 2 / β) / (2 * η) ≤ ε / 4 := by
    set M_D := max D 1
    have hMD_pos : 0 < M_D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hD_sq : D ^ 2 ≤ M_D ^ 2 := pow_le_pow_left₀ hdom.nonneg (le_max_left _ _) 2
    have hsim : (η * D ^ 2 / β) / (2 * η) = ε * D ^ 2 / (4 * M_D ^ 2) := by
      simp only [β, M_D]; field_simp [hη_pos.ne', hε.ne', hMD_pos.ne']; ring
    rw [hsim, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hD_sq hε.le]
  have hb3 : (6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η) ≤ ε / 8 := by
    have hδ1 : δ' ≤ Real.sqrt ((m : ℝ) * η * ε / (24 * (2 * η ^ 2 + β * η) * L ^ 2)) := by
      rw [show δ' = mcsvreCcConstrainedDelta gx gy m n L D zStar ε from rfl,
        mcsvreCcConstrainedDelta_def]
      exact min_le_left _ _
    have hsq1 : δ' ^ 2 ≤ (m : ℝ) * η * ε / (24 * (2 * η ^ 2 + β * η) * L ^ 2) :=
      (pow_le_pow_left₀ hδ'_pos.le hδ1 2).trans_eq (Real.sq_sqrt (by positivity))
    have hc_pos : 0 < (2 * η ^ 2 + β * η) * L ^ 2 := by positivity
    calc (6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η)
        = (3 * (2 * η ^ 2 + β * η) * L ^ 2 / ((m : ℝ) * η)) * δ' ^ 2 := by
            field_simp [hm_pos.ne', hη_pos.ne']; ring
      _ ≤ (3 * (2 * η ^ 2 + β * η) * L ^ 2 / ((m : ℝ) * η)) *
            ((m : ℝ) * η * ε / (24 * (2 * η ^ 2 + β * η) * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = ε / 8 := by field_simp [hm_pos.ne', hη_pos.ne', hc_pos.ne']; ring
  have hb4 :
      (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m) /
        (2 * η) ≤ ε / 8 := by
    set M_C := max (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) 1
    have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδ2 : δ' ≤ Real.sqrt m * η * ε / (24 * M_C) := by
      rw [show δ' = mcsvreCcConstrainedDelta gx gy m n L D zStar ε from rfl,
        mcsvreCcConstrainedDelta_def]
      exact min_le_right _ _
    have hm1 : (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' ≤
        M_C * (Real.sqrt m * η * ε / (24 * M_C)) :=
      mul_le_mul (le_max_left _ _) hδ2 hδ'_pos.le hMC_pos.le
    have hc : M_C * (Real.sqrt m * η * ε / (24 * M_C)) = Real.sqrt m * η * ε / 24 := by
      field_simp [hMC_pos.ne']
    rw [hc] at hm1
    calc (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' / Real.sqrt m) /
            (2 * η)
        = (3 / (Real.sqrt m * η)) *
            ((mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ') := by
            field_simp [hrm_pos.ne', hη_pos.ne']; ring
      _ ≤ (3 / (Real.sqrt m * η)) * (Real.sqrt m * η * ε / 24) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = ε / 8 := by field_simp [hrm_pos.ne', hη_pos.ne']; ring
  have hζ_split : ζ'_const / (2 * η) =
      (η * D ^ 2 / β) / (2 * η) +
        (6 * (2 * η ^ 2 + β * η) * L ^ 2 * δ' ^ 2 / (m : ℝ)) / (2 * η) +
        (6 * (mcsvreC1 gx gy n L D zStar + mcsvreCHalf gx gy n L D zStar) * δ' /
          Real.sqrt m) / (2 * η) := by
    simp only [ζ'_const]; ring
  have hgap_eps : (∫ ω, (globalObjective f (zHat ω).fst zStar.snd -
      globalObjective f zStar.fst (zHat ω).snd) ∂μ_run) ≤ ε := by linarith
  have hT_lt : (T : ℝ) ≤ 12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 1 := by
    rw [show T = mcsvreCcConstrainedT n L z₀ zStar ε from rfl, mcsvreCcConstrainedT_def]
    push_cast
    exact max_le (le_add_of_nonneg_left (by positivity))
      (Nat.ceil_lt_add_one (by positivity)).le
  have hsfo : ∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂μ_run ≤
      (n : ℝ) + 18 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 3 / 2 := by
    rw [integral_mcsvreSfoCallsPerAgent_half_inv m n hn T]
    linarith [show (3 / 2 : ℝ) * (12 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 1) =
      18 * Real.sqrt n * L * ‖z₀ - zStar‖ ^ 2 / ε + 3 / 2 by ring]
  exact ⟨hzHat_mem, hgap_eps, hsfo,
    mcsvreCommRounds_constrained_le hdom.nonneg hδ'_pos gx gy W z₀ hT_lt⟩

end ConstrainedMainTheorems

end Papers.arxiv_2202_00509
