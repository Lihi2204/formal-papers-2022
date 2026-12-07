module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.ContinuousTracking
public import Papers.arxiv_2211_10020.LocalInvariance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time Local Positive Invariance and Scalar-Objective Joint Non-Vacuity

This module proves Theorem 2 (Eq. (16), `main-corrected-2.tex:645–657`) without a priori
state-domain containment (`x(t) \in \mathcal{X}` inside `IsPerceptionClosedLoopTrajectory`) or
a priori observation containment (`hQ_mem`), deriving both via continuous-time local positive
invariance from small thresholds `r_I, r_w, r_u, r_p > 0`, together with an unconditional
joint non-vacuity witness on bounded `X, Q` using scalar objectives `\phi, \psi` and explicit
Schur stability decay for the autonomous driving system.

## Main declarations

- `Papers.arxiv_2211_10020.perception_closedLoop_local_invariance_of_budget`: continuous-time
  local positive invariance on `[0, t]` from an explicit Schur/disturbance/error budget.
- `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound_local_invariance_of_schur`,
  `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound_local_invariance`:
  Theorem 2 under `IsPerceptionClosedLoopTrajectory f univ`, scalar objectives `\phi, \psi`,
  and an explicit diameter-overshoot margin (`r_{M_1}` explicit or `schurNormFactor M_1`),
  deriving `x(s) \in \mathcal{X}_{\mathrm{tr}} \subseteq X` and
  `q(x_k) \in Q, \hat p(q(x_k)) \in X` for any perception pair `(p, \bar\varepsilon)` and NN
  approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`.
- `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound_local_invariance_smallInit`:
  unconditional small-initial-error form for any `0 < r₀ \le r_{\mathrm{tr}} < r`.
- `Papers.arxiv_2211_10020.autonomous_driving_scalar_objectives_joint_nonvacuity`: unconditional
  non-vacuity witness for scalar-objective Theorem 2 with local invariance on bounded `X, Q`.

## Source correspondence

- `main-corrected-2.tex`, Theorem 2 (lines 645–657) and Section 5 (lines 683–736).
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

section ContinuousLocalInvariance

variable {E_x E_u E_w E_z : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- **Continuous-time local positive invariance from explicit Lyapunov budget**:
given `IsPerceptionClosedLoopTrajectory` with `X = univ`, whenever
`x 0 ∈ \mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}})`,
`\mathcal{X}_{eq} + \mathcal{B}_n(r) \subseteq X`, `q(\mathcal{X}_{\mathrm{tr}}) \subseteq Q`,
`r_{\mathrm{tr}} + e_{\mathrm{NN}} + \bar\varepsilon \le r`, and the Schur budget fits inside
`r_{\mathrm{tr}}`, step induction plus `local_interval_barrier` prove
`x s ∈ \mathcal{X}_{\mathrm{tr}} \subseteq X` on `[0, t]` and
`q(x(j \tau)) \in Q \wedge \hat p(q(x(j \tau))) \in X` for all `j \le \lfloor t/\tau \rfloor`. -/
theorem perception_closedLoop_local_invariance_of_budget
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN r_M1 c_M1 r_tr r w_bar Δu_bar t : ℝ}
    {σ_w : ℝ → ℝ}
    {w w' : ℝ → E_w} {x : ℝ → E_x} {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (htraj : IsPerceptionClosedLoopTrajectory f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x u_seq ζ_seq)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hw_sig : IsCompactDisturbanceSignal W W_c w)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ico 0 1)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN)
    (h_rad : r_tr + (e_NN + ε_bar) ≤ r)
    (ht : 0 ≤ t) (hw_bar : 0 ≤ w_bar) (hΔu_bar : 0 ≤ Δu_bar)
    (hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar)
    (hu_star : ∀ j ≤ ⌊t / τ⌋₊,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j))
    (hΔu_le : ∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar)
    (hx0 : x 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr)
    (hbudget :
      let c_P := projGradContractionFactor η μ ℓ
      let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
      let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
      let ω₀ := omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))
      (r_M1 * ‖ω₀‖ + (r_M1 / (1 - c_M1)) *
        (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
          ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
        Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr) :
    (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
      (∀ s ∈ Icc 0 t, x s ∈ X) ∧
      (∀ j ≤ ⌊t / τ⌋₊,
        q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) := by
  set k := ⌊t / τ⌋₊
  rcases isPerceptionClosedLoopTrajectory_iff.mp htraj with
    ⟨hτ, hη_pos, hu0_mem, hx_cont, hmem_all, hderiv_all, hζ_eq, hu_rec⟩
  rcases isCompactDisturbanceSignal_iff.mp hw_sig with ⟨hW_sub, _, hw_cont_Ici, hw_in_Wc⟩
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, _, _, hσ, _, _, _⟩
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, _, _, _, _, _, _, hUc_sub, hUc_conv, _⟩
  have ht_Ico : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
    have h_div_nonneg : 0 ≤ t / τ := div_nonneg ht (le_of_lt hτ)
    refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le h_div_nonneg), ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
  have hkτ_le_t : samplingTime τ k ≤ t := by simpa [samplingTime_def] using ht_Ico.1
  have hx0_eq : x (samplingTime τ 0) ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
    rwa [samplingTime_zero]
  have hIoo_k : Ioo 0 (samplingTime τ k) ⊆ Ioo 0 t :=
    fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hkτ_le_t⟩
  rcases sampled_closedLoop_local_invariance_of_budget htraj.to_isSampledClosedLoopSequence
      hU_ne hU_closed hXeq hh hw_sig hV hp hcost hlip hμℓ hη_cond hr_M1 hc_M1 hSchur hr_tr_lt
      hXr_sub hQ_sub hNN h_rad hw_bar hΔu_bar (fun s hs ↦ hw_deriv s (hIoo_k hs))
      (fun s hs ↦ hw_bound s (hIoo_k hs)) hu_star hΔu_le hx0_eq
      (by simpa [samplingTime_zero] using hbudget) with
    ⟨hx_seq_in, hflows_X, hQ_mem⟩
  have h_sub_X : closedThickenedEquilibriumSet h U_c W_c r_tr ⊆ X :=
    (closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt).trans hXr_sub
  have hx0_X : x (samplingTime τ 0) ∈ X := h_sub_X
    (thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx0_eq)
  have hu_seq_mem : ∀ j : ℕ, u_seq j ∈ U_c := by
    intro j
    cases j with
    | zero => exact hu0_mem
    | succ s => rw [hu_rec s]; exact projectedGradStep_mem hU_ne hU_closed hUc_conv _ _ _ _ _ _ _ _
  have h_seg : ∀ {j : ℕ} {t₁ : ℝ}, j ≤ k → samplingTime τ j ≤ t₁ →
      t₁ ≤ samplingTime τ (j + 1) → t₁ ≤ t →
      ∀ s ∈ Icc (samplingTime τ j) t₁, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
    intro j t₁ hj ht₁_ge ht₁_le ht₁_t
    have hj_le_t : samplingTime τ j ≤ t := le_trans ht₁_ge ht₁_t
    have hIoo_j : Ioo 0 (samplingTime τ j) ⊆ Ioo 0 t :=
      fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hj_le_t⟩
    have h_omega_j := omega_norm_bound_prefix hτ hη_pos hu0_mem hU_ne hU_closed hh hw_sig hV hp
      hcost hlip hμℓ hη_cond hr_M1 hc_M1 hNN hSchur hx0_X
      (fun s hs ↦ hflows_X s (lt_of_lt_of_le hs hj))
      (fun i _ ↦ hζ_eq i) (fun s _ ↦ hu_rec s) hw_bar
      (fun s hs ↦ hw_deriv s (hIoo_j hs)) (fun s hs ↦ hw_bound s (hIoo_j hs))
      (fun i hi ↦ hQ_mem i (le_trans hi hj)) (fun i hi ↦ hu_star i (le_trans hi hj))
      (fun s hs ↦ hΔu_le s (lt_of_lt_of_le hs hj))
    have he_nonneg : 0 ≤ e_NN + ε_bar :=
      add_nonneg (le_trans (norm_nonneg _) (hNN _ (hQ_mem 0 (Nat.zero_le k)).1))
        (isPerceptionObservationPair_iff.mp hp).1
    have h_omega_tri : ‖omegaVec Δu_bar (e_NN + ε_bar)‖ ≤ Δu_bar + (e_NN + ε_bar) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (add_nonneg hΔu_bar he_nonneg)]
      apply Real.sqrt_le_sqrt
      rw [norm_omegaVec_sq]; nlinarith
    let ω_j := omegaVec ‖u_seq j - u_star j‖
      (Real.sqrt (V (x (samplingTime τ j) - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j))))
    have hWj_le : Real.sqrt (V (x (samplingTime τ j) - h (u_seq j) (w (samplingTime τ j)))
        (u_seq j) (w (samplingTime τ j))) ≤ ‖ω_j‖ := by
      have hW_sq : Real.sqrt (V (x (samplingTime τ j) - h (u_seq j) (w (samplingTime τ j)))
          (u_seq j) (w (samplingTime τ j))) ^ 2 ≤ ‖ω_j‖ ^ 2 := by
        dsimp [ω_j]
        rw [norm_omegaVec_sq]
        linarith [sq_nonneg ‖u_seq j - u_star j‖]
      rw [← Real.sqrt_sq (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg ω_j)]
      exact Real.sqrt_le_sqrt hW_sq
    have h_budget_j :
        Real.sqrt (V (x (samplingTime τ j) - h (u_seq j) (w (samplingTime τ j)))
          (u_seq j) (w (samplingTime τ j))) / Real.sqrt d₁ +
          Real.sqrt ((t₁ - samplingTime τ j) / d₁) * Real.sqrt (σ_w w_bar) < r_tr := by
      have hc_le : r_M1 * c_M1 ^ j ≤ r_M1 := by
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hc_M1.1 (le_of_lt hc_M1.2))
          (le_of_lt hr_M1)
      have hW_bound : ‖ω_j‖ ≤
          r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
            (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
          (r_M1 / (1 - c_M1)) *
            (Matrix.l2OpNorm (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                d₂ η ℓ_x (ℓ_hu : ℝ)) * (Δu_bar + (e_NN + ε_bar)) +
              ‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
                Real.sqrt (σ_w w_bar)) := by
        have h1 := mul_le_mul_of_nonneg_right hc_le (norm_nonneg (omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x (samplingTime τ 0) - h (u_seq 0) (w (samplingTime τ 0)))
            (u_seq 0) (w (samplingTime τ 0))))))
        have h2 := mul_le_mul_of_nonneg_left h_omega_tri
          (Matrix.l2OpNorm_nonneg (repairedStabilityMatrixM2
            (projGradContractionFactor η μ ℓ) d₂ η ℓ_x (ℓ_hu : ℝ)))
        have h3 := mul_le_mul_of_nonneg_left
          (add_le_add_right h2
            (‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
              Real.sqrt (σ_w w_bar)))
          (div_nonneg (le_of_lt hr_M1) (sub_nonneg.mpr (le_of_lt hc_M1.2)))
        have hω₀_eq : omegaVec ‖u_seq 0 - u_star 0‖
            (Real.sqrt (V (x (samplingTime τ 0) - h (u_seq 0) (w (samplingTime τ 0)))
              (u_seq 0) (w (samplingTime τ 0)))) =
            omegaVec ‖u_seq 0 - u_star 0‖
              (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0))) := by
          simp [samplingTime_zero]
        rw [hω₀_eq] at h_omega_j h1
        linarith [h_omega_j]
      have hdiv : Real.sqrt (V (x (samplingTime τ j) - h (u_seq j) (w (samplingTime τ j)))
          (u_seq j) (w (samplingTime τ j))) / Real.sqrt d₁ ≤
          (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
            (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
          (r_M1 / (1 - c_M1)) *
            (Matrix.l2OpNorm (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                d₂ η ℓ_x (ℓ_hu : ℝ)) * (Δu_bar + (e_NN + ε_bar)) +
              ‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
                Real.sqrt (σ_w w_bar))) / Real.sqrt d₁ :=
        div_le_div_of_nonneg_right (le_trans hWj_le hW_bound) (Real.sqrt_nonneg _)
      have hdt : t₁ - samplingTime τ j ≤ τ := by
        have h1 : samplingTime τ (j + 1) = samplingTime τ j + τ := samplingTime_succ τ j
        linarith
      have hsq_dt : Real.sqrt ((t₁ - samplingTime τ j) / d₁) * Real.sqrt (σ_w w_bar) ≤
          Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) :=
        mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdt (le_of_lt hd₁)))
          (Real.sqrt_nonneg _)
      linarith [hbudget]
    have hj_nonneg : 0 ≤ samplingTime τ j := by
      rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg j) (le_of_lt hτ)
    have hIcc_0 : Icc (samplingTime τ j) t₁ ⊆ Ici 0 := fun s hs ↦ le_trans hj_nonneg hs.1
    have hIoo_t : Ioo (samplingTime τ j) t₁ ⊆ Ioo 0 t :=
      fun s hs ↦ ⟨lt_of_le_of_lt hj_nonneg hs.1, lt_of_lt_of_le hs.2 ht₁_t⟩
    refine local_interval_barrier hV hXeq hUc_sub hW_sub h_sub_X ht₁_ge hw_bar (hu_seq_mem j)
      (hx_cont.mono hIcc_0) (hw_cont_Ici.mono hIcc_0) (fun s hs ↦ hw_in_Wc s (hIcc_0 hs))
      (fun s hs ↦ hw_deriv s (hIoo_t hs)) (fun s hs ↦ hw_bound s (hIoo_t hs)) ?_
      (hx_seq_in j hj) h_budget_j
    intro s hs
    have hs_oo : s ∈ Ioo (samplingTime τ j) (samplingTime τ (j + 1)) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 ht₁_le⟩
    have hs_Ico : s ∈ Ico ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
      refine ⟨le_of_lt (by rw [← samplingTime_def]; exact hs_oo.1), ?_⟩
      have h2 := hs_oo.2
      rw [samplingTime_def] at h2
      exact h2
    simpa [zohControl_eq_of_mem_Ico hτ u_seq hs_Ico] using hderiv_all j s hs_oo
  have hx_in : ∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
    intro s hs
    rcases le_or_gt (samplingTime τ k) s with hk_le | hs_lt
    · have ht_lt : t ≤ samplingTime τ (k + 1) := by
        have h2 := ht_Ico.2
        rw [← samplingTime_def] at h2
        exact le_of_lt h2
      exact h_seg le_rfl hkτ_le_t ht_lt le_rfl s ⟨hk_le, hs.2⟩
    · set j := ⌊s / τ⌋₊
      have hs_Ico : s ∈ Ico ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
        have h_nonneg : 0 ≤ s / τ := div_nonneg hs.1 (le_of_lt hτ)
        refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le h_nonneg), ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (s / τ))
      have hj_lt : j < k := by
        by_contra hnot
        have hkj : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hnot)
        have hle : samplingTime τ k ≤ s := by
          rw [samplingTime_def]
          exact le_trans (mul_le_mul_of_nonneg_right hkj (le_of_lt hτ)) hs_Ico.1
        linarith
      have hj1_le_t : samplingTime τ (j + 1) ≤ t := by
        have h1 : samplingTime τ (j + 1) ≤ samplingTime τ k := by
          rw [samplingTime_def, samplingTime_def]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_lt) (le_of_lt hτ)
        exact le_trans h1 hkτ_le_t
      have hs_j1 : samplingTime τ j ≤ s := by
        rw [samplingTime_def]; exact hs_Ico.1
      have hs_j2 : s ≤ samplingTime τ (j + 1) := by
        have h2 := hs_Ico.2
        rw [← samplingTime_def] at h2
        exact le_of_lt h2
      have hj_succ : samplingTime τ j ≤ samplingTime τ (j + 1) := by
        rw [samplingTime_succ]; linarith
      exact h_seg (le_of_lt hj_lt) hj_succ le_rfl hj1_le_t s ⟨hs_j1, hs_j2⟩
  refine ⟨hx_in, fun s hs ↦ h_sub_X
    (thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl (hx_in s hs)), hQ_mem⟩

private lemma continuousTrackingGains_spec
    {d₁ d₂ τ r_M1 c_M1 ℓ_hu ℓ_hw normM2 normM3 : ℝ} {σ_w : ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 < τ) (hσ : ODE.IsClassK σ_w)
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ioo (0 : ℝ) 1)
    (hℓ_hu : 0 ≤ ℓ_hu) (hℓ_hw : 0 ≤ ℓ_hw) (hM2 : 0 ≤ normM2) (hM3 : 0 ≤ normM3) :
    let m₁ := min 1 (Real.sqrt d₁) / (1 + ℓ_hu)
    let m₂ := max 1 (Real.sqrt d₂) * (1 + ℓ_hu)
    let b := r_M1 / (m₁ * (1 - c_M1))
    let C_inter := 1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * ℓ_hu
    let β : ℝ → ℝ → ℝ := fun r t ↦
      (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) * r * Real.exp (-((-Real.log c_M1) / τ) * t)
    let γ_w : ℝ → ℝ := fun r ↦
      (C_inter * b * normM3 + Real.sqrt (τ / d₁)) * Real.sqrt (σ_w r) + (ℓ_hw * τ + 1) * r
    0 < m₁ ∧ 0 < m₂ ∧ 0 < b ∧ 0 < C_inter ∧
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ 0 < C_inter * b * normM2 + 1 := by
  intro m₁ m₂ b C_inter β γ_w
  have hm₁_pos : 0 < m₁ :=
    div_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hd₁)) (by positivity)
  have hm₂_pos : 0 < m₂ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (Real.sqrt d₂))) (by positivity)
  have hb_pos : 0 < b := div_pos hr_M1 (mul_pos hm₁_pos (sub_pos.mpr hc_M1.2))
  have hC_inter_pos : 0 < C_inter := by dsimp [C_inter]; positivity
  have hβ_KL : ODE.IsClassKL β := ODE.isClassKL_mul_exp
    (mul_pos (mul_pos hC_inter_pos (div_pos (mul_pos hr_M1 hm₂_pos) hm₁_pos))
      (inv_pos.mpr hc_M1.1))
    (div_pos (neg_pos.mpr (Real.log_neg hc_M1.1 hc_M1.2)) hτ)
  have hγ_w_KInf : ODE.IsClassKInf γ_w :=
    isClassKInf_add_linear ((isClassK_sqrt_comp hσ).const_mul
      (by have h1 : 0 ≤ C_inter * b * normM3 := by positivity
          have h2 : 0 < Real.sqrt (τ / d₁) := Real.sqrt_pos.mpr (div_pos hτ hd₁)
          linarith)) (by positivity)
  have h_Cup_pos : 0 < C_inter * b * normM2 + 1 := by
    have h1 : 0 ≤ C_inter * b * normM2 :=
      mul_nonneg (mul_nonneg (le_of_lt hC_inter_pos) (le_of_lt hb_pos)) hM2
    linarith
  exact ⟨hm₁_pos, hm₂_pos, hb_pos, hC_inter_pos, hβ_KL, hγ_w_KInf, h_Cup_pos⟩

private lemma thm2_local_invariance_and_bound_of_schur_budget
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN r_M1 c_M1 r_tr r w_bar Δu_star t : ℝ}
    {σ_w : ℝ → ℝ}
    {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
    {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hw_sig : IsCompactDisturbanceSignal W W_c w)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ioo (0 : ℝ) 1)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    (hr_tr_lt : r_tr < r) (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) (h_rad : r_tr + (e_NN + ε_bar) ≤ r)
    (htraj : IsPerceptionClosedLoopTrajectory f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x u_seq ζ_seq)
    (ht : 0 ≤ t) (hw_bar : 0 ≤ w_bar) (hΔu : 0 ≤ Δu_star) (he_p : 0 ≤ e_NN + ε_bar)
    (hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar)
    (hx0 : x 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr)
    (hopt : ∀ j ≤ ⌊t / τ⌋₊,
      IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
        (u_star j) (x_star j))
    (hΔu_le : ∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star)
    (hbudget :
      let c_P := projGradContractionFactor η μ ℓ
      let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
      let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
      let ω₀ := omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))
      (r_M1 * ‖ω₀‖ + (r_M1 / (1 - c_M1)) *
        (Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) +
          ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
        Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr) :
    let c_P := projGradContractionFactor η μ ℓ
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    let b := r_M1 / (m₁ * (1 - c_M1))
    let C_inter := 1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * (ℓ_hu : ℝ)
    (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
      (∀ s ∈ Icc 0 t, x s ∈ X) ∧
      (∀ j ≤ ⌊t / τ⌋₊,
        q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) ∧
      ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
        (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) *
            ‖continuousTrackingError τ x x_star u_seq u_star 0‖ *
            Real.exp (-((-Real.log c_M1) / τ) * t) +
          ((C_inter * b * ‖M₃‖ + Real.sqrt (τ / d₁)) * Real.sqrt (σ_w w_bar) +
            ((ℓ_hw : ℝ) * τ + 1) * w_bar) +
          (C_inter * b * Matrix.l2OpNorm M₂ + 1) * Δu_star +
          (C_inter * b * Matrix.l2OpNorm M₂ + 1) * (e_NN + ε_bar) := by
  intro c_P M₂ M₃ m₁ m₂ b C_inter
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, _, hσ, _, _, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  have hW_sub := (isCompactDisturbanceSignal_iff.mp hw_sig).1
  have hu_star : ∀ j ≤ ⌊t / τ⌋₊,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j) ∧
        x_star j = h (u_star j) (w (samplingTime τ j)) := by
    intro j hj
    have hwj : w (samplingTime τ j) ∈ W := by
      apply hW_sub
      refine (isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 _ ?_
      rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg j) (le_of_lt hτ)
    have hred := isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum.mp (hopt j hj)
    exact ⟨hred.1.isVariationalInequalitySol hUc_conv
      (hgrad.hasFDerivAt_steadyStateObjective
        (fun u' hu' w' hw' ↦ ((isSteadyStateEquilibriumMap_iff.mp hh).2.1 u' hu' w' hw').1)
        hwj (hUc_sub (isReducedSteadyStateOptimum_iff.mp hred.1).1)), hred.2⟩
  rcases perception_closedLoop_local_invariance_of_budget htraj hU_ne hU_closed hXeq hh hw_sig
      hV hp hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hSchur hr_tr_lt hXr_sub
      hQ_sub hNN h_rad ht hw_bar hΔu hw_deriv hw_bound (fun j hj ↦ (hu_star j hj).1) hΔu_le
      hx0 hbudget with
    ⟨hx_tr, hx_X, hQ_mem⟩
  refine ⟨hx_tr, hx_X, hQ_mem, ?_⟩
  set k := ⌊t / τ⌋₊
  have ht_Ico : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
    have h_div_nonneg : 0 ≤ t / τ := div_nonneg ht (le_of_lt hτ)
    refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le h_div_nonneg), ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
  have hkτ_le_t : samplingTime τ k ≤ t := by simpa [samplingTime_def] using ht_Ico.1
  have hIoo_sub : Ioo 0 (samplingTime τ k) ⊆ Ioo 0 t :=
    fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hkτ_le_t⟩
  rcases isPerceptionClosedLoopTrajectory_iff.mp htraj with
    ⟨_, hη_pos, hu0_mem, hx_cont, hmem_all, hderiv_all, hζ_eq, hu_rec⟩
  have hx0_eq : x (samplingTime τ 0) ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
    rwa [samplingTime_zero]
  rcases sampled_closedLoop_local_invariance_of_budget htraj.to_isSampledClosedLoopSequence
      hU_ne hU_closed hXeq hh hw_sig hV hp hcost hlip hμℓ hη_cond hr_M1
      ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hSchur hr_tr_lt hXr_sub hQ_sub hNN h_rad hw_bar hΔu
      (fun s hs ↦ hw_deriv s (hIoo_sub hs)) (fun s hs ↦ hw_bound s (hIoo_sub hs))
      (fun j hj ↦ (hu_star j hj).1) hΔu_le hx0_eq
      (by simpa [samplingTime_zero] using hbudget) with
    ⟨_, hflows_X, _⟩
  have h_zk := sampled_transient_bound_of_schur_prefix hτ hη_pos hu0_mem hU_ne hU_closed hh hw_sig
    hV hp hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hNN hSchur
    (by simpa [samplingTime_zero] using hx_X 0 (left_mem_Icc.mpr ht)) hflows_X
    (fun j _ ↦ hζ_eq j) (fun s _ ↦ hu_rec s)
    hw_bar (fun s hs ↦ hw_deriv s (hIoo_sub hs)) (fun s hs ↦ hw_bound s (hIoo_sub hs))
    hQ_mem hu_star hΔu_le
  have hkτ_nonneg : 0 ≤ samplingTime τ k := by
    rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg k) (le_of_lt hτ)
  have hIcc_kt : Icc (samplingTime τ k) t ⊆ Icc 0 t :=
    fun s hs ↦ ⟨le_trans hkτ_nonneg hs.1, hs.2⟩
  have huk_mem : u_seq k ∈ U := by
    have h1 := (hmem_all (samplingTime τ k) hkτ_nonneg).2.1
    rw [zohControl_samplingTime hτ] at h1; exact hUc_sub h1
  have h_zt := intersample_plant_tracking_bound_of_interval hτ hh hw_sig hV hw_bar ht_Ico huk_mem
    (hx_cont.mono (fun s hs ↦ le_trans hkτ_nonneg hs.1))
    (fun s hs ↦ ⟨hx_X s (hIcc_kt hs), (hmem_all s (le_trans hkτ_nonneg hs.1)).2.2⟩)
    (fun s hs ↦ by
      have hs_oo : s ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)) := by
        refine ⟨hs.1, lt_trans hs.2 ?_⟩
        rw [samplingTime_def]
        exact ht_Ico.2
      have hs_Ico : s ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
        refine ⟨le_of_lt ?_, ?_⟩
        · have h1 := hs_oo.1; rw [samplingTime_def] at h1; exact h1
        · have h2 := hs_oo.2; rw [samplingTime_def] at h2; exact h2
      simpa [zohControl_eq_of_mem_Ico hτ u_seq hs_Ico] using hderiv_all k s hs_oo)
    (hUc_sub (hu_star k le_rfl).1.1) (hu_star k le_rfl).2 hw_deriv hw_bound
  have h_z0_eq : ‖continuousTrackingError τ x x_star u_seq u_star 0‖ =
      ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖ := by
    have h0 := continuousTrackingError_samplingTime hτ x x_star u_seq u_star 0
    rw [samplingTime_zero] at h0; exact congrArg norm h0
  have h_decay := geometric_decay_le_continuous_exp hτ hc_M1.1 hc_M1.2 ht_Ico
  have h_omega_tri : ‖omegaVec Δu_star (e_NN + ε_bar)‖ ≤ Δu_star + (e_NN + ε_bar) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (add_nonneg hΔu he_p)]
    apply Real.sqrt_le_sqrt; rw [norm_omegaVec_sq]; nlinarith
  rcases continuousTrackingGains_spec hd₁ hd₂ hτ hσ hr_M1 hc_M1
      (NNReal.coe_nonneg ℓ_hu) (NNReal.coe_nonneg ℓ_hw) (Matrix.l2OpNorm_nonneg M₂)
      (norm_nonneg M₃) with
    ⟨_, _, hb_pos, hC_inter_pos, _, _, _⟩
  have h_hom_le : C_inter * ((r_M1 * m₂ / m₁) * c_M1 ^ k *
      ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖) ≤
      (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) *
        ‖continuousTrackingError τ x x_star u_seq u_star 0‖ *
        Real.exp (-((-Real.log c_M1) / τ) * t) := by
    rw [h_z0_eq]
    have h_coeff_nonneg : 0 ≤ C_inter * (r_M1 * m₂ / m₁) *
        ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star 0‖ := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left h_decay h_coeff_nonneg
    linarith
  have h_M2_nonneg : 0 ≤ C_inter * b * Matrix.l2OpNorm M₂ :=
    mul_nonneg (mul_nonneg (le_of_lt hC_inter_pos) (le_of_lt hb_pos)) (Matrix.l2OpNorm_nonneg M₂)
  have h_omega_mul :
      C_inter * (b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_star (e_NN + ε_bar)‖) ≤
        C_inter * b * Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) := by
    have h1 := mul_le_mul_of_nonneg_left h_omega_tri h_M2_nonneg
    linarith
  have h_zk_mul := mul_le_mul_of_nonneg_left h_zk (le_of_lt hC_inter_pos)
  change C_inter *
      ‖sampledTrackingError (fun s ↦ x (samplingTime τ s)) x_star u_seq u_star k‖ ≤
    C_inter * (r_M1 * m₂ / m₁ * c_M1 ^ k *
      ‖sampledTrackingError (fun s ↦ x (samplingTime τ s)) x_star u_seq u_star 0‖ +
      b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
      b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_star (e_NN + ε_bar)‖) at h_zk_mul
  have h_alg :
      C_inter * (r_M1 * m₂ / m₁ * c_M1 ^ k *
        ‖sampledTrackingError (fun s ↦ x (samplingTime τ s)) x_star u_seq u_star 0‖ +
        b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
        b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_star (e_NN + ε_bar)‖) =
      C_inter * ((r_M1 * m₂ / m₁) * c_M1 ^ k *
        ‖sampledTrackingError (fun s ↦ x (samplingTime τ s)) x_star u_seq u_star 0‖) +
      C_inter * b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
      C_inter * (b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_star (e_NN + ε_bar)‖) := by
    ring
  rw [h_alg] at h_zk_mul
  change ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
    C_inter * ‖sampledTrackingError (fun j ↦ x (samplingTime τ j)) x_star u_seq u_star k‖ +
      Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) + (ℓ_hw : ℝ) * τ * w_bar at h_zt
  linarith [hw_bar, hΔu, he_p]

/-- **Theorem 2 with local positive invariance (explicit Schur constants form)**
(`main-corrected-2.tex`, Theorem 2, lines 645–657): for any explicit Schur decay constants
`r_{M_1} > 0, c_{M_1} \in (0, 1)` satisfying
`r_{M_1}(\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}\,\mathrm{diam}(\mathcal{X}_{eq}))`
`/ \sqrt{d_1} < r_{\mathrm{tr}} < r`, constructs `\beta \in \mathcal{KL}`,
`\gamma_w, \gamma_u, \gamma_p \in \mathcal{K}_\infty`, and small thresholds
`r_I, r_w, r_u, r_p > 0` (`r_I < r_0`) under which, for any perception pair `(p, \bar\varepsilon)`
and NN approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`, every trajectory
starting in `u(0) \in \mathcal{U}_c`, `x(0) \in \mathcal{X}_{eq} + \mathcal{B}_n(r_I)` stays
positively invariant in `\mathcal{X}_{\mathrm{tr}} \subseteq X`, keeps `q(x_k) \in Q` and
`\hat p(q(x_k)) \in X`, and satisfies Eq. (16). -/
theorem thm2_continuous_perception_transient_bound_local_invariance_of_schur
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r_M1 c_M1 r₀ r_tr r diam_Uc diam_Xeq : ℝ}
    {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ioo (0 : ℝ) 1)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    (hr₀ : 0 < r₀) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hdiam_U : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖u₁ - u₂‖ ≤ diam_Uc)
    (hdiam_X : ∀ x₁ ∈ equilibriumSet h U_c W_c, ∀ x₂ ∈ equilibriumSet h U_c W_c,
      ‖x₁ - x₂‖ ≤ diam_Xeq)
    (hdiam_Uc0 : 0 ≤ diam_Uc) (hdiam_Xeq0 : 0 ≤ diam_Xeq)
    (hr_hom : r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ < r_tr) :
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ) (r_I r_w r_u r_p : ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧
      ODE.IsClassKInf γ_p ∧ 0 < r_I ∧ r_I < r₀ ∧ 0 < r_w ∧ 0 < r_u ∧ 0 < r_p ∧
      ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
        {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
        {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z} {w_bar Δu_star t : ℝ},
        IsPerceptionObservationPair X q p ε_bar →
        (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
        e_NN + ε_bar ≤ r_p →
        IsPerceptionClosedLoopTrajectory f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
          w x u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ t → 0 ≤ w_bar → w_bar ≤ r_w →
        0 ≤ Δu_star → Δu_star ≤ r_u →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) →
        x 0 ∈ thickenedEquilibriumSet h U_c W_c r_I →
        (∀ j ≤ ⌊t / τ⌋₊,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
            (u_star j) (x_star j)) →
        (∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) →
        (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
        (∀ s ∈ Icc 0 t, x s ∈ X) ∧
        (∀ j ≤ ⌊t / τ⌋₊,
          q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) ∧
        ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p (e_NN + ε_bar) := by
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, _, hσ, _, hquad, _⟩
  set c_P := projGradContractionFactor η μ ℓ
  set M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
  set M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
  set m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
  set m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
  set b := r_M1 / (m₁ * (1 - c_M1))
  set C_inter := 1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * (ℓ_hu : ℝ)
  let β : ℝ → ℝ → ℝ := fun r t ↦
    (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) * r * Real.exp (-((-Real.log c_M1) / τ) * t)
  let γ_w : ℝ → ℝ := fun r ↦
    (C_inter * b * ‖M₃‖ + Real.sqrt (τ / d₁)) * Real.sqrt (σ_w r) +
      ((ℓ_hw : ℝ) * τ + 1) * r
  let γ_u : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  let γ_p : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  rcases continuousTrackingGains_spec hd₁ hd₂ hτ hσ hr_M1 hc_M1
      (NNReal.coe_nonneg ℓ_hu) (NNReal.coe_nonneg ℓ_hw) (Matrix.l2OpNorm_nonneg M₂)
      (norm_nonneg M₃) with
    ⟨_, _, _, _, hβ_KL, hγ_w_KInf, h_Cup_pos⟩
  have hXeq : IsCompact (equilibriumSet h U_c W_c) :=
    isCompact_equilibriumSet hU_compact hWc_compact
      ((isSteadyStateEquilibriumMap_iff.mp hh).1.continuousOn.mono
        (prod_mono hUc_sub hWc_sub))
  let gap := r_tr - r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁
  have hgap : 0 < gap := sub_pos.mpr hr_hom
  have htr_pos : 0 < r_tr := by
    have h0 : 0 ≤ r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ := by positivity
    linarith
  rcases exists_budget_thresholds hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hd₁ hτ hσ
      (Matrix.l2OpNorm_nonneg M₂) (norm_nonneg M₃) hr₀ htr_pos hr_tr_lt
      (Real.sqrt_nonneg d₂) hgap with
    ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos, hr_I_r0, hr_I_tr, htr_rp_r,
      h_thr⟩
  refine ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ_KL, hγ_w_KInf,
    ODE.isClassKInf_mul_left h_Cup_pos, ODE.isClassKInf_mul_left h_Cup_pos,
    hr_I_pos, hr_I_r0, hr_w_pos, hr_u_pos, hr_p_pos, ?_⟩
  intro p p_hat ε_bar e_NN w w' x x_star u_seq u_star ζ_seq w_bar Δu_star t
    hp hNN he_p htraj hw_sig ht hw_bar hw_le hΔu hΔu_le hw_deriv hw_bound hx0 hopt
    hΔu_seq
  rcases isPerceptionClosedLoopTrajectory_iff.mp htraj with
    ⟨_, _, hu0_mem, _, _, _, _, _⟩
  have hW_sub := (isCompactDisturbanceSignal_iff.mp hw_sig).1
  have hw0_Wc : w 0 ∈ W_c := (isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 0 le_rfl
  have hx0_tr : x 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr :=
    mem_thickenedEquilibriumSet_iff.mpr <| by
      rcases mem_thickenedEquilibriumSet_iff.mp hx0 with ⟨x_eq, hx_eq, δ0, hδ0, hx0_eq⟩
      exact ⟨x_eq, hx_eq, δ0, lt_of_lt_of_le hδ0 hr_I_tr, hx0_eq⟩
  have hx0_X : x 0 ∈ X := hXr_sub <|
    closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt <|
      thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx0_tr
  have hred0 := isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum.mp
    (hopt 0 (Nat.zero_le _))
  have hu0_star : u_star 0 ∈ U_c := (isReducedSteadyStateOptimum_iff.mp hred0.1).1
  have hω₀_bound : ‖omegaVec ‖u_seq 0 - u_star 0‖
      (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ ≤
      diam_Uc + Real.sqrt d₂ * (diam_Xeq + r_I) := by
    have hq0 := (hquad (x 0) hx0_X (u_seq 0) (hUc_sub hu0_mem) (w 0) (hW_sub hw0_Wc)).2
    have hx0_diff : ‖x 0 - h (u_seq 0) (w 0)‖ ≤ diam_Xeq + r_I := by
      rcases mem_thickenedEquilibriumSet_iff.mp hx0 with ⟨x_eq, hx_eq, δ0, hδ0, hx0_eq⟩
      have hh_eq : h (u_seq 0) (w 0) ∈ equilibriumSet h U_c W_c :=
        mem_equilibriumSet_iff.mpr ⟨u_seq 0, hu0_mem, w 0, hw0_Wc, rfl⟩
      calc ‖x 0 - h (u_seq 0) (w 0)‖
          = ‖(x_eq - h (u_seq 0) (w 0)) + δ0‖ := by rw [← hx0_eq]; congr 1; abel
        _ ≤ ‖x_eq - h (u_seq 0) (w 0)‖ + ‖δ0‖ := norm_add_le _ _
        _ ≤ diam_Xeq + r_I := add_le_add (hdiam_X x_eq hx_eq _ hh_eq) (le_of_lt hδ0)
    have hV0_le : Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)) ≤
        Real.sqrt d₂ * (diam_Xeq + r_I) := by
      calc Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0))
          ≤ Real.sqrt (d₂ * ‖x 0 - h (u_seq 0) (w 0)‖ ^ 2) := Real.sqrt_le_sqrt hq0
        _ = Real.sqrt d₂ * ‖x 0 - h (u_seq 0) (w 0)‖ := by
            rw [Real.sqrt_mul (le_of_lt hd₂), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt d₂ * (diam_Xeq + r_I) :=
            mul_le_mul_of_nonneg_left hx0_diff (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (add_nonneg hdiam_Uc0 (mul_nonneg (Real.sqrt_nonneg _) (by positivity)))]
    apply Real.sqrt_le_sqrt; rw [norm_omegaVec_sq]
    have hs1 : ‖u_seq 0 - u_star 0‖ ^ 2 ≤ diam_Uc ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiam_U _ hu0_mem _ hu0_star) 2
    have hs2 : Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)) ^ 2 ≤
        (Real.sqrt d₂ * (diam_Xeq + r_I)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hV0_le 2
    nlinarith [mul_nonneg hdiam_Uc0 (mul_nonneg (Real.sqrt_nonneg d₂)
      (add_nonneg hdiam_Xeq0 (le_of_lt hr_I_pos)))]
  have hx0_Q := mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN (by linarith) hx0_tr
  have he_nonneg : 0 ≤ e_NN + ε_bar :=
    add_nonneg (le_trans (norm_nonneg _) (hNN _ hx0_Q.1)) (isPerceptionObservationPair_iff.mp hp).1
  have h_thr_ineq := h_thr hw_bar hw_le hΔu hΔu_le he_nonneg he_p
  have h_budget : (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
      (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
      (r_M1 / (1 - c_M1)) *
        (Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) +
          ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
      Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr := by
    have h0_le : r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ / Real.sqrt d₁ ≤
        r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ +
          (r_M1 * Real.sqrt d₂ / Real.sqrt d₁) * r_I := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω₀_bound (le_of_lt hr_M1)) (Real.sqrt_nonneg d₁)
      have h_eq : r_M1 * (diam_Uc + Real.sqrt d₂ * (diam_Xeq + r_I)) / Real.sqrt d₁ =
          r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ +
            (r_M1 * Real.sqrt d₂ / Real.sqrt d₁) * r_I := by ring
      linarith
    have h_gap_eq : r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ + gap = r_tr := by
      dsimp [gap]; ring
    have h_alg : (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
        (r_M1 / (1 - c_M1)) *
          (Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) +
            ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
        Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) =
        r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ / Real.sqrt d₁ +
        (r_M1 / (1 - c_M1) * Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) / Real.sqrt d₁ +
          (r_M1 / (1 - c_M1) * ‖M₃‖ / Real.sqrt d₁ + Real.sqrt (τ / d₁)) *
            Real.sqrt (σ_w w_bar)) := by ring
    linarith
  exact thm2_local_invariance_and_bound_of_schur_budget hτ hU_open hW_ne hU_ne hU_closed hXeq
    hUc_sub hUc_conv hh hw_sig hV hp hgrad hℓ_u hℓ_x hμ hlip_ϕ hlip_ψ hsc hlip
    hμℓ hη_cond hr_M1 hc_M1 hSchur hr_tr_lt hXr_sub hQ_sub hNN (by linarith) htraj ht hw_bar
    hΔu he_nonneg hw_deriv hw_bound hx0_tr hopt hΔu_seq h_budget

/-- **Theorem 2 with local positive invariance** (`main-corrected-2.tex`, Theorem 2,
lines 645–657): eliminates a priori `x(t) \in X` inside `IsPerceptionClosedLoopTrajectory`
and a priori `hQ_mem`, deriving both from small `r_I, r_w, r_u, r_p > 0` under the explicit
constructive overshoot margin
`schurNormFactor M_1 * (\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}\,\mathrm{diam}(\mathcal{X}_{eq}))`
`/ \sqrt{d_1} < r_{\mathrm{tr}} < r`, for any perception pair `(p, \bar\varepsilon)` and NN
approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`. -/
theorem thm2_continuous_perception_transient_bound_local_invariance
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r₀ r_tr r diam_Uc diam_Xeq : ℝ}
    {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hr₀ : 0 < r₀) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hdiam_U : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖u₁ - u₂‖ ≤ diam_Uc)
    (hdiam_X : ∀ x₁ ∈ equilibriumSet h U_c W_c, ∀ x₂ ∈ equilibriumSet h U_c W_c,
      ‖x₁ - x₂‖ ≤ diam_Xeq)
    (hdiam_Uc0 : 0 ≤ diam_Uc) (hdiam_Xeq0 : 0 ≤ diam_Xeq)
    (hr_hom :
      schurNormFactor
          (repairedStabilityMatrixM1 (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x
            (ℓ_hu : ℝ)) *
        (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ < r_tr) :
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ) (r_I r_w r_u r_p : ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧
      ODE.IsClassKInf γ_p ∧ 0 < r_I ∧ r_I < r₀ ∧ 0 < r_w ∧ 0 < r_u ∧ 0 < r_p ∧
      ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
        {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
        {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z} {w_bar Δu_star t : ℝ},
        IsPerceptionObservationPair X q p ε_bar →
        (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
        e_NN + ε_bar ≤ r_p →
        IsPerceptionClosedLoopTrajectory f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
          w x u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ t → 0 ≤ w_bar → w_bar ≤ r_w → 0 ≤ Δu_star → Δu_star ≤ r_u →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) →
        x 0 ∈ thickenedEquilibriumSet h U_c W_c r_I →
        (∀ j ≤ ⌊t / τ⌋₊,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j))
            (samplingTime τ j) (u_star j) (x_star j)) →
        (∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) →
        (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
        (∀ s ∈ Icc 0 t, x s ∈ X) ∧
        (∀ j ≤ ⌊t / τ⌋₊,
          q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) ∧
        ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p (e_NN + ε_bar) := by
  set c_P := projGradContractionFactor η μ ℓ
  set M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, _, _, _, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, hℓ_x', hℓ_hu', _, _, _, _, _, _, _⟩
  rcases satisfiesThm1Conditions_iff.mp hcond with ⟨hτ_cond, hη_cond⟩
  have hc_w_lt := (lyapunovDecayFactor_lt_one_iff hd₁ hd₂ hd₃).mpr hτ_cond
  have hc_P_Ico := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_cond.1) hℓ_x' hℓ_hu'
  have hM₁_11 : M₁ 1 1 < 1 := by
    simp only [M₁, repairedStabilityMatrixM1_one_one]
    have h1 : 0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 := by
      have hcw0 := lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ
      have hη0 := le_of_lt hη_cond.1
      positivity
    nlinarith [hc_P_Ico.1, hc_w_lt]
  have hM₁_tr := (trace_lt_one_add_det_repairedStabilityMatrixM1_iff hd₁ hd₂).mpr hsg
  rcases schurNormFactor_pos_and_exists_decay hM₁_nonneg hM₁_11 hM₁_tr with
    ⟨hr_M1, c_M1, hc_M1, hSchur⟩
  exact thm2_continuous_perception_transient_bound_local_invariance_of_schur hτ hU_open hW_ne
    hU_ne hU_closed hU_compact hUc_sub hUc_conv hWc_compact hWc_sub hh hV hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hlip hμℓ hη_cond hr_M1 hc_M1 hSchur hr₀ hr_tr_lt hXr_sub hQ_sub
    hdiam_U hdiam_X hdiam_Uc0 hdiam_Xeq0 hr_hom

/-- **Theorem 2 with local positive invariance (small initial tracking-error form)**
(`main-corrected-2.tex`, Theorem 2, lines 645–657): holds unconditionally for any
`0 < r₀ \le r_{\mathrm{tr}} < r` under `\|u(0) - u^*(0)\| < r_I` and
`\|x(0) - h(u(0), w(0))\| < r_I`, for any perception pair `(p, \bar\varepsilon)` and NN
approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`. -/
theorem thm2_continuous_perception_transient_bound_local_invariance_smallInit
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r₀ r_tr r : ℝ} {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hr₀ : 0 < r₀) (hr₀_tr : r₀ ≤ r_tr) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q) :
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ) (r_I r_w r_u r_p : ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧
      ODE.IsClassKInf γ_p ∧ 0 < r_I ∧ r_I < r₀ ∧ 0 < r_w ∧ 0 < r_u ∧ 0 < r_p ∧
      ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
        {w w' : ℝ → E_w} {x : ℝ → E_x} {x_star : ℕ → E_x}
        {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z} {w_bar Δu_star t : ℝ},
        IsPerceptionObservationPair X q p ε_bar →
        (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
        e_NN + ε_bar ≤ r_p →
        IsPerceptionClosedLoopTrajectory f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
          w x u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ t → 0 ≤ w_bar → w_bar ≤ r_w →
        0 ≤ Δu_star → Δu_star ≤ r_u →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) →
        ‖u_seq 0 - u_star 0‖ < r_I →
        ‖x 0 - h (u_seq 0) (w 0)‖ < r_I →
        (∀ j ≤ ⌊t / τ⌋₊,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
            (u_star j) (x_star j)) →
        (∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) →
        (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
        (∀ s ∈ Icc 0 t, x s ∈ X) ∧
        (∀ j ≤ ⌊t / τ⌋₊,
          q (x (samplingTime τ j)) ∈ Q ∧ p_hat (q (x (samplingTime τ j))) ∈ X) ∧
        ‖continuousTrackingError τ x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError τ x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p (e_NN + ε_bar) := by
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, hσ, _, hquad, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, hℓ_x', hℓ_hu', _, _, _, _, _, _, _⟩
  rcases satisfiesThm1Conditions_iff.mp hcond with ⟨hτ_cond, hη_cond⟩
  have hc_w_lt := (lyapunovDecayFactor_lt_one_iff hd₁ hd₂ hd₃).mpr hτ_cond
  have hc_P_Ico := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  set c_P := projGradContractionFactor η μ ℓ
  set M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
  set M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
  set M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
  set m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
  set m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
  set C_inter := 1 + Real.sqrt (d₂ / d₁) + (Real.sqrt (d₂ / d₁) + 1) * (ℓ_hu : ℝ)
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_cond.1) hℓ_x' hℓ_hu'
  have hM₁_11 : M₁ 1 1 < 1 := by
    simp only [M₁, repairedStabilityMatrixM1_one_one]
    have h1 : 0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 := by
      have hcw0 := lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ
      have hη0 := le_of_lt hη_cond.1
      positivity
    nlinarith [hc_P_Ico.1, hc_w_lt]
  have hM₁_tr := (trace_lt_one_add_det_repairedStabilityMatrixM1_iff hd₁ hd₂).mpr hsg
  rcases exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det hM₁_nonneg hM₁_11 hM₁_tr with
    ⟨r_M1, hr_M1, c_M1, hc_M1, hSchur⟩
  have hXeq : IsCompact (equilibriumSet h U_c W_c) :=
    isCompact_equilibriumSet hU_compact hWc_compact
      ((isSteadyStateEquilibriumMap_iff.mp hh).1.continuousOn.mono
        (prod_mono hUc_sub hWc_sub))
  have htr_pos : 0 < r_tr := lt_of_lt_of_le hr₀ hr₀_tr
  rcases exists_budget_thresholds hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hd₁ hτ hσ
      (Matrix.l2OpNorm_nonneg M₂) (norm_nonneg M₃) hr₀ htr_pos hr_tr_lt
      (by positivity : 0 ≤ 1 + Real.sqrt d₂) htr_pos with
    ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos, hr_I_r0, hr_I_tr, htr_rp_r,
      h_thr⟩
  set b := r_M1 / (m₁ * (1 - c_M1))
  let β : ℝ → ℝ → ℝ := fun r t ↦
    (C_inter * (r_M1 * m₂ / m₁) * c_M1⁻¹) * r * Real.exp (-((-Real.log c_M1) / τ) * t)
  let γ_w : ℝ → ℝ := fun r ↦
    (C_inter * b * ‖M₃‖ + Real.sqrt (τ / d₁)) * Real.sqrt (σ_w r) +
      ((ℓ_hw : ℝ) * τ + 1) * r
  let γ_u : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  let γ_p : ℝ → ℝ := fun r ↦ (C_inter * b * Matrix.l2OpNorm M₂ + 1) * r
  rcases continuousTrackingGains_spec hd₁ hd₂ hτ hσ hr_M1 hc_M1
      (NNReal.coe_nonneg ℓ_hu) (NNReal.coe_nonneg ℓ_hw) (Matrix.l2OpNorm_nonneg M₂)
      (norm_nonneg M₃) with
    ⟨_, _, _, _, hβ_KL, hγ_w_KInf, h_Cup_pos⟩
  refine ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ_KL, hγ_w_KInf,
    ODE.isClassKInf_mul_left h_Cup_pos, ODE.isClassKInf_mul_left h_Cup_pos,
    hr_I_pos, hr_I_r0, hr_w_pos, hr_u_pos, hr_p_pos, ?_⟩
  intro p p_hat ε_bar e_NN w w' x x_star u_seq u_star ζ_seq w_bar Δu_star t
    hp hNN he_p htraj hw_sig ht hw_bar hw_le hΔu hΔu_le hw_deriv hw_bound hu0_err hx0_err
    hopt hΔu_seq
  rcases isPerceptionClosedLoopTrajectory_iff.mp htraj with
    ⟨_, _, hu0_mem, _, _, _, _, _⟩
  have hW_sub := (isCompactDisturbanceSignal_iff.mp hw_sig).1
  have hw0_Wc : w 0 ∈ W_c := (isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 0 le_rfl
  have hx0_tr : x 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr :=
    mem_thickenedEquilibriumSet_iff.mpr
      ⟨h (u_seq 0) (w 0), mem_equilibriumSet_iff.mpr ⟨u_seq 0, hu0_mem, w 0, hw0_Wc, rfl⟩,
        x 0 - h (u_seq 0) (w 0), lt_of_lt_of_le hx0_err hr_I_tr, add_sub_cancel _ _⟩
  have hx0_X : x 0 ∈ X := hXr_sub <|
    closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt <|
      thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx0_tr
  have hω₀_bound : ‖omegaVec ‖u_seq 0 - u_star 0‖
      (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ ≤
      (1 + Real.sqrt d₂) * r_I := by
    have hq0 := (hquad (x 0) hx0_X (u_seq 0) (hUc_sub hu0_mem) (w 0) (hW_sub hw0_Wc)).2
    have hV0_le :
        Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)) ≤ Real.sqrt d₂ * r_I := by
      calc Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0))
          ≤ Real.sqrt (d₂ * ‖x 0 - h (u_seq 0) (w 0)‖ ^ 2) := Real.sqrt_le_sqrt hq0
        _ = Real.sqrt d₂ * ‖x 0 - h (u_seq 0) (w 0)‖ := by
            rw [Real.sqrt_mul (le_of_lt hd₂), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt d₂ * r_I :=
            mul_le_mul_of_nonneg_left (le_of_lt hx0_err) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (by positivity) (le_of_lt hr_I_pos))]
    apply Real.sqrt_le_sqrt; rw [norm_omegaVec_sq]
    have hs1 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hu0_err) 2
    have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV0_le 2
    nlinarith [mul_nonneg (sq_nonneg r_I) (Real.sqrt_nonneg d₂)]
  have hx0_Q := mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN (by linarith) hx0_tr
  have he_nonneg : 0 ≤ e_NN + ε_bar :=
    add_nonneg (le_trans (norm_nonneg _) (hNN _ hx0_Q.1)) (isPerceptionObservationPair_iff.mp hp).1
  have h_thr_ineq := h_thr hw_bar hw_le hΔu hΔu_le he_nonneg he_p
  have h_budget : (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
      (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
      (r_M1 / (1 - c_M1)) *
        (Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) +
          ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
      Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr := by
    have h0_le : r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ / Real.sqrt d₁ ≤
        (r_M1 * (1 + Real.sqrt d₂) / Real.sqrt d₁) * r_I := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω₀_bound (le_of_lt hr_M1)) (Real.sqrt_nonneg d₁)
      have h_eq : r_M1 * ((1 + Real.sqrt d₂) * r_I) / Real.sqrt d₁ =
          (r_M1 * (1 + Real.sqrt d₂) / Real.sqrt d₁) * r_I := by ring
      linarith
    have h_alg : (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ +
        (r_M1 / (1 - c_M1)) *
          (Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) +
            ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
        Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) =
        r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x 0 - h (u_seq 0) (w 0)) (u_seq 0) (w 0)))‖ / Real.sqrt d₁ +
        (r_M1 / (1 - c_M1) * Matrix.l2OpNorm M₂ * (Δu_star + (e_NN + ε_bar)) / Real.sqrt d₁ +
          (r_M1 / (1 - c_M1) * ‖M₃‖ / Real.sqrt d₁ + Real.sqrt (τ / d₁)) *
            Real.sqrt (σ_w w_bar)) := by ring
    linarith
  exact thm2_local_invariance_and_bound_of_schur_budget hτ hU_open hW_ne hU_ne hU_closed hXeq
    hUc_sub hUc_conv hh hw_sig hV hp hgrad hℓ_u hℓ_x hμ hlip_ϕ hlip_ψ hsc hlip
    hμℓ hη_cond hr_M1 hc_M1 hSchur hr_tr_lt hXr_sub hQ_sub hNN (by linarith) htraj ht hw_bar
    hΔu he_nonneg hw_deriv hw_bound hx0_tr hopt hΔu_seq h_budget

/-- **Joint non-vacuity on genuinely bounded `X, Q` for scalar-objective Theorem 2 with
local positive invariance**: instantiates
`thm2_continuous_perception_transient_bound_local_invariance_of_schur`
for the stabilized 2D planar tracking plant with `X = \mathrm{ball}(0, 20)`,
`Q = \mathrm{closedBall}(0, 18)`, `U = \mathrm{ball}(0, 20)`, `W = \mathrm{ball}(0, 1)`,
scalar objectives `\phi(u, t) = 0`, `\psi(x, t) = \frac{1}{2}\|x - x_d\|^2`,
Fréchet gradients `grad_ϕ, grad_ψ, H`, and explicit Schur bound `‖M₁^j‖₂ ≤ 4 (9/10)^j`,
yielding nontrivial thresholds `r_I, r_w, r_u, r_p > 0` under which trajectories starting in
`X_{eq} + B_n(r_I)` remain positively invariant in `X_{eq} + B_n(17) ⊆ X`. -/
theorem autonomous_driving_scalar_objectives_joint_nonvacuity
    (x_d : EuclideanSpace ℝ (Fin 2)) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f : E₂ → E₂ → E₂ → E₂ := fun x u _ ↦ -(x - u)
    let h : E₂ → E₂ → E₂ := fun u _ ↦ u
    let X : Set E₂ := Metric.ball 0 20
    let W : Set E₂ := Metric.ball 0 1
    let U_c : Set E₂ := Metric.closedBall 0 1
    let W_c : Set E₂ := {0}
    let Q : Set E₂ := Metric.closedBall 0 18
    let ϕ : E₂ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : E₂ → ℝ → ℝ := fun x _ ↦ (1 / 2) * ‖x - x_d‖ ^ 2
    let grad_ϕ : ℝ → E₂ → E₂ := fun _ _ ↦ 0
    let grad_ψ : ℝ → E₂ → E₂ := fun _ x ↦ x - x_d
    let H : E₂ → (E₂ →L[ℝ] E₂) := fun _ ↦ ContinuousLinearMap.id ℝ E₂
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ) (r_I r_w r_u r_p : ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧
      ODE.IsClassKInf γ_p ∧ 0 < r_I ∧ r_I < 1 ∧ 0 < r_w ∧ 0 < r_u ∧ 0 < r_p ∧
      ∀ {p_hat : E₂ → E₂} {e_NN : ℝ}
        {w w' : ℝ → E₂} {x : ℝ → E₂} {x_star : ℕ → E₂}
        {u_seq u_star : ℕ → E₂} {ζ_seq : ℕ → E₂} {w_bar Δu_star t : ℝ},
        (∀ ζ ∈ Q, ‖p_hat ζ - ζ‖ ≤ e_NN) →
        e_NN ≤ r_p →
        IsPerceptionClosedLoopTrajectory f univ U_c W id p_hat grad_ϕ grad_ψ H (Real.log 4) 1
          w x u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ t → 0 ≤ w_bar → w_bar ≤ r_w →
        0 ≤ Δu_star → Δu_star ≤ r_u →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) →
        x 0 ∈ thickenedEquilibriumSet h U_c W_c r_I →
        (∀ j ≤ ⌊t / Real.log 4⌋₊,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime (Real.log 4) j))
            (samplingTime (Real.log 4) j) (u_star j) (x_star j)) →
        (∀ s < ⌊t / Real.log 4⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) →
        (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c 17) ∧
        (∀ s ∈ Icc 0 t, x s ∈ X) ∧
        (∀ j ≤ ⌊t / Real.log 4⌋₊,
          x (samplingTime (Real.log 4) j) ∈ Q ∧
            p_hat (x (samplingTime (Real.log 4) j)) ∈ X) ∧
        ‖continuousTrackingError (Real.log 4) x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError (Real.log 4) x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p e_NN := by
  intro E₂ f h X W U_c W_c Q ϕ ψ grad_ϕ grad_ψ H
  let V : E₂ → E₂ → E₂ → ℝ := fun x_tilde _ _ ↦ ‖x_tilde‖ ^ 2
  let U : Set E₂ := Metric.ball 0 20
  have hτ : 0 < Real.log 4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hUc_sub : U_c ⊆ U := fun u hu ↦ by
    simp only [U, U_c, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hu ⊢
    linarith
  have hWc_sub : W_c ⊆ W := fun w hw ↦ by
    simp only [W, W_c, Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [hw, norm_zero]
    norm_num
  have hh : IsSteadyStateEquilibriumMap f X U W h id (fun _ ↦ 0) 1 0 := by
    rw [isSteadyStateEquilibriumMap_iff]
    refine ⟨contDiff_fst.contDiffOn, ?_, ?_, ?_, LipschitzWith.id.lipschitzOnWith,
      (LipschitzWith.const 0).lipschitzOnWith⟩
    · intro u hu w _
      exact ⟨hu, by simp [f, h]⟩
    · intro u _ w _ x _ hfx
      exact sub_eq_zero.mp (neg_eq_zero.mp hfx)
    · intro u _ w _
      simp [h]
  have hV : IsPlantLyapunovFunction f X U W h V 1 1 2 id := by
    rw [isPlantLyapunovFunction_iff]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_two, ODE.isClassK_id, ?_, ?_, ?_⟩
    · have h_eq : (fun p : E₂ × E₂ × E₂ ↦ V (p.1 - h p.2.1 p.2.2) p.2.1 p.2.2) =
          fun p ↦ ⟪p.1 - p.2.1, p.1 - p.2.1⟫_ℝ := by
        ext p; simp [V, h]
      rw [h_eq]
      exact (ContDiff.inner ℝ (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))
        (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))).contDiffOn
    · intro x _ u _ w _; simp [V]
    · intro t₀ t₁ u x w w' _ _ hx_cont _ _ hderiv
      refine ⟨(hx_cont.sub continuousOn_const).norm.pow 2, fun t ↦ -2 * ‖x t - u‖ ^ 2, ?_⟩
      intro t ht
      have hx_d : HasDerivAt (fun s ↦ x s - u) (-(x t - u)) t := by
        simpa [f] using (hderiv t ht).1.sub_const u
      have hV_d : HasDerivAt (fun s ↦ ‖x s - u‖ ^ 2) (-2 * ‖x t - u‖ ^ 2) t := by
        have h_in := HasDerivAt.inner ℝ hx_d hx_d
        have h_fn : (fun s ↦ ⟪x s - u, x s - u⟫_ℝ) = fun s ↦ ‖x s - u‖ ^ 2 := by
          ext s; exact real_inner_self_eq_norm_sq (x s - u)
        have h_val :
            ⟪x t - u, -(x t - u)⟫_ℝ + ⟪-(x t - u), x t - u⟫_ℝ =
              -2 * ‖x t - u‖ ^ 2 := by
          rw [inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq]; ring
        rwa [h_fn, h_val] at h_in
      refine ⟨hV_d, ?_⟩
      have hwn : 0 ≤ ‖w' t‖ := norm_nonneg _
      dsimp [V, h]
      linarith
  have hp : IsPerceptionObservationPair X (id : E₂ → E₂) id 0 := by
    rw [isPerceptionObservationPair_iff]
    refine ⟨le_rfl, fun K _ hK ↦ by simpa using hK, fun x _ ↦ by simp⟩
  have hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H := by
    rw [hasSteadyStateObjectiveGradients_iff]
    refine ⟨fun _ u _ ↦ ?_, fun _ x _ ↦ ?_, fun _ _ u _ ↦ hasFDerivAt_id u⟩
    · simpa [grad_ϕ] using hasFDerivAt_const (0 : ℝ) u
    · have h_sub : HasFDerivAt (fun x' : E₂ ↦ x' - x_d) (ContinuousLinearMap.id ℝ E₂) x :=
        (hasFDerivAt_id x).sub_const x_d
      have h_fn : (fun x' ↦ (1 / 2 : ℝ) * ‖x' - x_d‖ ^ 2) =
          fun x' ↦ (1 / 2 : ℝ) * ⟪x' - x_d, x' - x_d⟫_ℝ := by
        ext x'; rw [real_inner_self_eq_norm_sq]
      rw [h_fn]
      refine ((h_sub.inner ℝ h_sub).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [one_div, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        smul_eq_mul, coe_innerSL_apply]
      dsimp only [grad_ψ]
      rw [real_inner_comm (x - x_d) v]
      ring
  have hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U 1 (steadyStateObjective ϕ ψ h w t) := by
    intro t w _
    rw [strongConvexOn_iff_convex]
    have h_eq :
        (fun u : E₂ ↦ steadyStateObjective ϕ ψ h w t u - (1 / 2 : ℝ) * ‖u‖ ^ 2) =
          fun u ↦ -⟪u, x_d⟫_ℝ + (1 / 2 : ℝ) * ‖x_d‖ ^ 2 := by
      ext u
      rw [steadyStateObjective_apply]
      dsimp [ϕ, ψ, h]
      have hnorm : ‖u - x_d‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, x_d⟫_ℝ + ‖x_d‖ ^ 2 :=
        norm_sub_sq_real u x_d
      rw [hnorm]; ring
    rw [h_eq]
    refine convexOn_iff_forall_pos.mpr ⟨convex_ball 0 20, ?_⟩
    intro u₁ _ u₂ _ a b _ _ hab
    have hlin : -⟪a • u₁ + b • u₂, x_d⟫_ℝ + (1 / 2 : ℝ) * ‖x_d‖ ^ 2 =
        a * (-⟪u₁, x_d⟫_ℝ + (1 / 2 : ℝ) * ‖x_d‖ ^ 2) +
          b * (-⟪u₂, x_d⟫_ℝ + (1 / 2 : ℝ) * ‖x_d‖ ^ 2) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc -(a * ⟪u₁, x_d⟫_ℝ + b * ⟪u₂, x_d⟫_ℝ) + (1 / 2 : ℝ) * ‖x_d‖ ^ 2
          = -(a * ⟪u₁, x_d⟫_ℝ + b * ⟪u₂, x_d⟫_ℝ) +
              (a + b) * ((1 / 2 : ℝ) * ‖x_d‖ ^ 2) := by rw [hab, one_mul]
        _ = _ := by ring
    exact hlin.le
  have hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ 1 * ‖u₁ - u₂‖ := by
    intro t w_val _ u₁ _ u₂ _
    simp [trueCompositeGrad_apply, grad_ϕ, grad_ψ, H, h, ContinuousLinearMap.adjoint_id]
  have hSchur : ∀ j : ℕ, Matrix.l2OpNorm (repairedStabilityMatrixM1
      (projGradContractionFactor 1 1 1) 1 1 2 (Real.log 4) 1 1 (1 : ℝ) ^ j) ≤
      (4 : ℝ) * (9 / 10 : ℝ) ^ j := by
    have hcP : projGradContractionFactor 1 1 1 = 0 := by
      rw [projGradContractionFactor_apply]; norm_num
    have hexp : Real.exp (-2 * Real.log 4 / 2) = 1 / 4 := by
      have h1 : -2 * Real.log 4 / 2 = -Real.log 4 := by ring
      rw [h1, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    have hcw : lyapunovDecayFactor 1 1 2 (Real.log 4) = 1 / 4 := by
      rw [lyapunovDecayFactor_apply, div_self one_ne_zero, Real.sqrt_one, mul_one, hexp]
    let M₁ := repairedStabilityMatrixM1 (projGradContractionFactor 1 1 1) 1 1 2 (Real.log 4) 1 1 1
    have hM₁_nn : ∀ i j, 0 ≤ M₁ i j :=
      repairedStabilityMatrixM1_nonneg (by rw [hcP]) zero_le_one zero_le_one zero_le_one
    have hrow0 : M₁ 0 0 * 2 + M₁ 0 1 * 5 ≤ (9 / 10 : ℝ) * 2 := by
      have hM00 : M₁ 0 0 = 0 := by
        dsimp [M₁]; rw [repairedStabilityMatrixM1_zero_zero, hcP]
      have hM01 : M₁ 0 1 = 1 / 4 := by
        dsimp [M₁]; rw [repairedStabilityMatrixM1_zero_one, hexp]; norm_num
      rw [hM00, hM01]; norm_num
    have hrow1 : M₁ 1 0 * 2 + M₁ 1 1 * 5 ≤ (9 / 10 : ℝ) * 5 := by
      have hM10 : M₁ 1 0 = 1 := by
        dsimp [M₁]; rw [repairedStabilityMatrixM1_one_zero]; norm_num
      have hM11 : M₁ 1 1 = 1 / 2 := by
        dsimp [M₁]; rw [repairedStabilityMatrixM1_one_one, hcw]; norm_num
      rw [hM10, hM11]; norm_num
    have hbound := l2OpNorm_pow_le_of_vec_mul_le hM₁_nn two_pos (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 9 / 10) hrow0 hrow1
    have hsqrt2 : Real.sqrt 2 * (max (2 : ℝ) 5 / min (2 : ℝ) 5) ≤ 4 := by
      have hmax : max (2 : ℝ) 5 / min (2 : ℝ) 5 = 5 / 2 := by norm_num
      have hs : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      rw [hmax]
      linarith
    intro j
    exact (hbound j).trans (mul_le_mul_of_nonneg_right hsqrt2 (pow_nonneg (by norm_num) j))
  have hXr_sub : thickenedEquilibriumSet h U_c W_c 18 ⊆ X := by
    intro x hx
    rcases mem_thickenedEquilibriumSet_iff.mp hx with ⟨x_eq, hx_eq, δ, hδ, rfl⟩
    rcases mem_equilibriumSet_iff.mp hx_eq with ⟨u, hu, w, _, rfl⟩
    simp only [U_c, Metric.mem_closedBall, dist_zero_right] at hu
    simp only [X, h, Metric.mem_ball, dist_zero_right]
    calc ‖u + δ‖ ≤ ‖u‖ + ‖δ‖ := norm_add_le u δ
      _ < 1 + 18 := add_lt_add_of_le_of_lt hu hδ
      _ < 20 := by norm_num
  have hQ_sub : perceptionTrainingSet (id : E₂ → E₂) h U_c W_c 17 ⊆ Q := by
    intro ζ hζ
    rcases mem_perceptionTrainingSet_iff.mp hζ with ⟨x, hx, rfl⟩
    rcases mem_closedThickenedEquilibriumSet_iff.mp hx with ⟨x_eq, hx_eq, δ, hδ, rfl⟩
    rcases mem_equilibriumSet_iff.mp hx_eq with ⟨u, hu, w, _, rfl⟩
    simp only [U_c, Metric.mem_closedBall, dist_zero_right] at hu
    simp only [Q, id, h, Metric.mem_closedBall, dist_zero_right]
    calc ‖u + δ‖ ≤ ‖u‖ + ‖δ‖ := norm_add_le u δ
      _ ≤ 1 + 17 := add_le_add hu hδ
      _ = 18 := by norm_num
  have hdiam_U : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖u₁ - u₂‖ ≤ (2 : ℝ) := by
    intro u₁ hu₁ u₂ hu₂
    simp only [U_c, Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂
    calc ‖u₁ - u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_sub_le u₁ u₂
      _ ≤ 1 + 1 := add_le_add hu₁ hu₂
      _ = 2 := by norm_num
  have hdiam_X : ∀ x₁ ∈ equilibriumSet h U_c W_c, ∀ x₂ ∈ equilibriumSet h U_c W_c,
      ‖x₁ - x₂‖ ≤ (2 : ℝ) := by
    intro x₁ hx₁ x₂ hx₂
    rcases mem_equilibriumSet_iff.mp hx₁ with ⟨u₁, hu₁, w₁, _, rfl⟩
    rcases mem_equilibriumSet_iff.mp hx₂ with ⟨u₂, hu₂, w₂, _, rfl⟩
    exact hdiam_U u₁ hu₁ u₂ hu₂
  have hr_hom : (4 : ℝ) * (2 + Real.sqrt 1 * 2) / Real.sqrt 1 < 17 := by
    rw [Real.sqrt_one]; norm_num
  rcases thm2_continuous_perception_transient_bound_local_invariance_of_schur
    hτ Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall
    (isCompact_closedBall 0 1) hUc_sub (convex_closedBall 0 1) isCompact_singleton
    hWc_sub hh hV hgrad le_rfl zero_le_one zero_lt_one
    (fun _ _ _ _ _ ↦ by simp [grad_ϕ])
    (fun _ x₁ _ x₂ _ ↦ by dsimp [grad_ψ]; rw [one_mul, sub_sub_sub_cancel_right])
    hsc hlip le_rfl (by constructor <;> norm_num) (by norm_num : (0 : ℝ) < 4)
    (by constructor <;> norm_num) hSchur zero_lt_one (by norm_num : (17 : ℝ) < 18)
    hXr_sub hQ_sub hdiam_U hdiam_X (by norm_num) (by norm_num) hr_hom with
    ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ, hγ_w, hγ_u, hγ_p, hr_I0, hr_Ir, hr_w0, hr_u0,
      hr_p0, h_all⟩
  refine ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ, hγ_w, hγ_u, hγ_p, hr_I0, hr_Ir, hr_w0, hr_u0,
    hr_p0, fun hNN he_p htraj hw_sig ht hw_bar hw_le hΔu hΔu_le hw_deriv hw_bound hx0 hopt
      hΔu_seq ↦ ?_⟩
  simpa only [add_zero, id_eq] using
    h_all hp hNN (by simpa using he_p) htraj hw_sig ht hw_bar hw_le hΔu hΔu_le hw_deriv hw_bound
      hx0 hopt hΔu_seq

/-- **Unconditional multi-step non-stationary trajectory non-vacuity witness** for
`autonomous_driving_scalar_objectives_joint_nonvacuity`: for every target `x_d`, the existential
parameters `(β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p)` admit a genuinely dynamic closed-loop
perception trajectory on `[0, 2 \log 4]` with multiple sampling updates
(`1 \le \lfloor t / \log 4 \rfloor`), nonzero initial tracking error (`0 < \|z(0)\|`), and nonzero
neural-network perception error (`0 < e_{\mathrm{NN}}`), satisfying every hypothesis and conclusion
of `autonomous_driving_scalar_objectives_joint_nonvacuity`. -/
theorem autonomous_driving_scalar_objectives_trajectory_nonvacuity
    (x_d : EuclideanSpace ℝ (Fin 2)) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f : E₂ → E₂ → E₂ → E₂ := fun x u _ ↦ -(x - u)
    let h : E₂ → E₂ → E₂ := fun u _ ↦ u
    let X : Set E₂ := Metric.ball 0 20
    let W : Set E₂ := Metric.ball 0 1
    let U_c : Set E₂ := Metric.closedBall 0 1
    let W_c : Set E₂ := {0}
    let Q : Set E₂ := Metric.closedBall 0 18
    let ϕ : E₂ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : E₂ → ℝ → ℝ := fun x _ ↦ (1 / 2) * ‖x - x_d‖ ^ 2
    let grad_ϕ : ℝ → E₂ → E₂ := fun _ _ ↦ 0
    let grad_ψ : ℝ → E₂ → E₂ := fun _ x ↦ x - x_d
    let H : E₂ → (E₂ →L[ℝ] E₂) := fun _ ↦ ContinuousLinearMap.id ℝ E₂
    ∃ (β : ℝ → ℝ → ℝ) (γ_w γ_u γ_p : ℝ → ℝ) (r_I r_w r_u r_p : ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf γ_w ∧ ODE.IsClassKInf γ_u ∧
      ODE.IsClassKInf γ_p ∧ 0 < r_I ∧ r_I < 1 ∧ 0 < r_w ∧ 0 < r_u ∧ 0 < r_p ∧
      ∃ (p_hat : E₂ → E₂) (e_NN : ℝ)
        (w w' : ℝ → E₂) (x : ℝ → E₂) (x_star : ℕ → E₂)
        (u_seq u_star : ℕ → E₂) (ζ_seq : ℕ → E₂) (w_bar Δu_star t : ℝ),
        0 < t ∧ 1 ≤ ⌊t / Real.log 4⌋₊ ∧ 0 < e_NN ∧
        0 < ‖continuousTrackingError (Real.log 4) x x_star u_seq u_star 0‖ ∧
        (∀ ζ ∈ Q, ‖p_hat ζ - ζ‖ ≤ e_NN) ∧
        e_NN ≤ r_p ∧
        IsPerceptionClosedLoopTrajectory f univ U_c W id p_hat grad_ϕ grad_ψ H (Real.log 4) 1
          w x u_seq ζ_seq ∧
        IsCompactDisturbanceSignal W W_c w ∧
        0 ≤ t ∧ 0 ≤ w_bar ∧ w_bar ≤ r_w ∧
        0 ≤ Δu_star ∧ Δu_star ≤ r_u ∧
        (∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s) ∧
        (∀ s ∈ Ioo 0 t, ‖w' s‖ ≤ w_bar) ∧
        x 0 ∈ thickenedEquilibriumSet h U_c W_c r_I ∧
        (∀ j ≤ ⌊t / Real.log 4⌋₊,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime (Real.log 4) j))
            (samplingTime (Real.log 4) j) (u_star j) (x_star j)) ∧
        (∀ s < ⌊t / Real.log 4⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ Δu_star) ∧
        (∀ s ∈ Icc 0 t, x s ∈ thickenedEquilibriumSet h U_c W_c 17) ∧
        (∀ s ∈ Icc 0 t, x s ∈ X) ∧
        (∀ j ≤ ⌊t / Real.log 4⌋₊,
          x (samplingTime (Real.log 4) j) ∈ Q ∧
            p_hat (x (samplingTime (Real.log 4) j)) ∈ X) ∧
        ‖continuousTrackingError (Real.log 4) x x_star u_seq u_star t‖ ≤
          β ‖continuousTrackingError (Real.log 4) x x_star u_seq u_star 0‖ t +
            γ_w w_bar + γ_u Δu_star + γ_p e_NN := by
  intro E₂ f h X W U_c W_c Q ϕ ψ grad_ϕ grad_ψ H
  rcases autonomous_driving_scalar_objectives_joint_nonvacuity x_d with
    ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ, hγ_w, hγ_u, hγ_p, hr_I0, hr_Ir, hr_w0, hr_u0,
      hr_p0, h_all⟩
  have hUc_ne : U_c.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hUc_cl : IsClosed U_c := Metric.isClosed_closedBall
  have hUc_cv : Convex ℝ U_c := convex_closedBall 0 1
  let τ : ℝ := Real.log 4
  have hτ : 0 < τ := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hexp_τ : Real.exp (-τ) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  let u₀ : E₂ := Optimization.metricProj U_c x_d
  have hu₀_mem : u₀ ∈ U_c := Optimization.metricProj_mem hUc_ne hUc_cl hUc_cv x_d
  let e₀ : E₂ := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  let e_NN : ℝ := r_p / 2
  have he_pos : 0 < e_NN := half_pos hr_p0
  have he_p : e_NN ≤ r_p := by dsimp [e_NN]; linarith
  let p_hat : E₂ → E₂ := fun ζ ↦ ζ + e_NN • e₀
  let step : E₂ × E₂ → E₂ × E₂ := fun p ↦
    let x' := p.2 + (1 / 4 : ℝ) • (p.1 - p.2)
    (x', Optimization.metricProj U_c (p.2 - (p_hat x' - x_d)))
  let seq : ℕ → E₂ × E₂ := Nat.rec (u₀ + (r_I / 2) • e₀, u₀) (fun _ p ↦ step p)
  let x_seq : ℕ → E₂ := fun k ↦ (seq k).1
  let u_seq : ℕ → E₂ := fun k ↦ (seq k).2
  have hu_seq_mem : ∀ k, u_seq k ∈ U_c := fun k ↦ by
    cases k with
    | zero => exact hu₀_mem
    | succ _ => exact Optimization.metricProj_mem hUc_ne hUc_cl hUc_cv _
  let g : ℕ → ℝ → E₂ := fun k s ↦
    u_seq k + Real.exp (-(s - (k : ℝ) * τ)) • (x_seq k - u_seq k)
  let x : ℝ → E₂ := fun s ↦ g ⌊s / τ⌋₊ s
  let w : ℝ → E₂ := fun _ ↦ 0
  let w' : ℝ → E₂ := fun _ ↦ 0
  let x_star : ℕ → E₂ := fun _ ↦ u₀
  let u_star : ℕ → E₂ := fun _ ↦ u₀
  let ζ_seq : ℕ → E₂ := fun k ↦ x (samplingTime τ k)
  let t : ℝ := 2 * τ
  have hfl_Ico : ∀ (k : ℕ), ∀ s ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ), ⌊s / τ⌋₊ = k := by
    intro k s hs
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg k) hτ.le) hs.1) hτ.le)]
    exact ⟨(le_div_iff₀ hτ).mpr hs.1,
      (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hs.2)⟩
  have hg_left : ∀ k, g k ((k : ℝ) * τ) = x_seq k := fun k ↦ by simp [g]
  have hg_right : ∀ k, g k (((k + 1 : ℕ) : ℝ) * τ) = x_seq (k + 1) := fun k ↦ by
    have hsub : -((((k + 1 : ℕ) : ℝ) * τ) - (k : ℝ) * τ) = -τ := by push_cast; ring
    dsimp [g]; rw [hsub, hexp_τ]
  have hx_samp : ∀ k, x (samplingTime τ k) = x_seq k := fun k ↦ by
    have hmem : samplingTime τ k ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      rw [samplingTime_def]; exact ⟨le_rfl, by push_cast; nlinarith⟩
    dsimp [x]; rw [hfl_Ico k _ hmem, samplingTime_def]; exact hg_left k
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦
    continuous_const.add
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const)
  have hx_cont : ContinuousOn x (Ici 0) := by
    intro s hs
    set k := ⌊s / τ⌋₊
    have hs_ge : (k : ℝ) * τ ≤ s := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hs hτ.le))
    have hs_lt : s < ((k + 1 : ℕ) : ℝ) * τ :=
      (div_lt_iff₀ hτ).mp (by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (s / τ))
    rcases eq_or_lt_of_le hs_ge with heq | hgt
    · have hcr : ContinuousWithinAt x (Ici s) s := by
        have h_ev : x =ᶠ[𝓝[Ici s] s] g k := by
          filter_upwards [Ico_mem_nhdsGE hs_lt] with r hr
          dsimp [x]; rw [hfl_Ico k r ⟨heq.le.trans hr.1, hr.2⟩]
        exact (hg_cont k).continuousWithinAt.congr_of_eventuallyEq h_ev rfl
      cases hk : k with
      | zero =>
          have hs0 : s = 0 := by rw [hk] at heq; simpa using heq.symm
          simpa [hs0] using hcr
      | succ m =>
          have heq' : ((m + 1 : ℕ) : ℝ) * τ = s := by rwa [hk] at heq
          have hm_lt : (m : ℝ) * τ < s := by rw [← heq']; push_cast; linarith
          have hxs_gm : x s = g m s := by
            rw [← heq', ← samplingTime_def, hx_samp (m + 1), samplingTime_def, hg_right]
          have hcl : ContinuousWithinAt x (Iic s) s := by
            have h_ev : x =ᶠ[𝓝[Iic s] s] g m := by
              filter_upwards [Icc_mem_nhdsLE hm_lt] with r hr
              rcases eq_or_lt_of_le hr.2 with rfl | hlt
              · exact hxs_gm
              · dsimp [x]; rw [hfl_Ico m r ⟨hr.1, heq' ▸ hlt⟩]
            exact (hg_cont m).continuousWithinAt.congr_of_eventuallyEq h_ev hxs_gm
          exact (continuousAt_iff_continuous_left_right.mpr ⟨hcl, hcr⟩).continuousWithinAt
    · have h_ev : x =ᶠ[𝓝 s] g k := by
        filter_upwards [Ioo_mem_nhds hgt hs_lt] with r hr
        dsimp [x]; rw [hfl_Ico k r ⟨hr.1.le, hr.2⟩]
      exact ((hg_cont k).continuousAt.congr h_ev.symm).continuousWithinAt
  have hNN : ∀ ζ ∈ Q, ‖p_hat ζ - ζ‖ ≤ e_NN := fun _ _ ↦ by
    simp [p_hat, norm_smul, he₀, abs_of_pos he_pos]
  have htraj : IsPerceptionClosedLoopTrajectory f univ U_c W id p_hat grad_ϕ grad_ψ H τ 1
      w x u_seq ζ_seq := by
    rw [isPerceptionClosedLoopTrajectory_iff]
    refine ⟨hτ, zero_lt_one, hu₀_mem, hx_cont, ?_, ?_, fun _ ↦ rfl, ?_⟩
    · intro s _
      exact ⟨mem_univ _, by rw [zohControl_def]; exact hu_seq_mem _, by simp [w, W]⟩
    · intro k s hs
      have hs_oo : s ∈ Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
        rw [samplingTime_def, samplingTime_def] at hs; exact hs
      have h_ev : x =ᶠ[𝓝 s] g k := by
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with r hr
        dsimp [x]; rw [hfl_Ico k r ⟨hr.1.le, hr.2⟩]
      have hd_arg : HasDerivAt (fun r : ℝ ↦ -(r - (k : ℝ) * τ)) (-1) s :=
        ((hasDerivAt_id s).sub_const ((k : ℝ) * τ)).neg
      have hd_g : HasDerivAt (g k) (-(g k s - u_seq k)) s := by
        have h1 := ((by simpa using hd_arg.exp :
          HasDerivAt (fun r : ℝ ↦ Real.exp (-(r - (k : ℝ) * τ)))
            (-Real.exp (-(s - (k : ℝ) * τ))) s).smul_const (x_seq k - u_seq k)).const_add (u_seq k)
        convert h1 using 1
        dsimp [g]; simp [neg_smul]
      have hxs : x s = g k s := by dsimp [x]; rw [hfl_Ico k s ⟨hs_oo.1.le, hs_oo.2⟩]
      rw [zohControl_eq_of_mem_Ico hτ u_seq ⟨hs_oo.1.le, hs_oo.2⟩, hxs]
      exact hd_g.congr_of_eventuallyEq h_ev
    · intro k
      dsimp only [ζ_seq]
      rw [projectedGradStep_apply, sampledGradMap_apply, hx_samp (k + 1)]
      simp only [grad_ϕ, grad_ψ, H, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        zero_add, one_smul]
      rfl
  have hw_sig : IsCompactDisturbanceSignal W W_c w := by
    rw [isCompactDisturbanceSignal_iff]
    refine ⟨fun y hy ↦ ?_, isCompact_singleton, continuousOn_const, fun _ _ ↦ rfl⟩
    simp only [W_c, Set.mem_singleton_iff] at hy
    rw [hy]; exact Metric.mem_ball_self zero_lt_one
  have ht_pos : 0 < t := by positivity
  have hfl_t : ⌊t / τ⌋₊ = 2 := by
    have hdiv : t / τ = 2 := by dsimp [t]; field_simp [ne_of_gt hτ]
    rw [hdiv]; norm_num
  have hx0_eq : x 0 = u₀ + (r_I / 2) • e₀ := by
    simpa [samplingTime_zero, x_seq, seq] using hx_samp 0
  have hx0 : x 0 ∈ thickenedEquilibriumSet h U_c W_c r_I :=
    mem_thickenedEquilibriumSet_iff.mpr
      ⟨u₀, mem_equilibriumSet_iff.mpr ⟨u₀, hu₀_mem, 0, rfl, rfl⟩, (r_I / 2) • e₀,
        by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_I0)]; linarith,
        hx0_eq.symm⟩
  have hz0_pos : 0 < ‖continuousTrackingError τ x x_star u_seq u_star 0‖ := by
    have h0 := continuousTrackingError_samplingTime hτ x x_star u_seq u_star 0
    rw [samplingTime_zero] at h0
    rw [h0, norm_sampledTrackingError, samplingTime_zero, hx0_eq]
    have hsub : u₀ + (r_I / 2) • e₀ - x_star 0 = (r_I / 2) • e₀ := by dsimp [x_star]; abel
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_I0)]
    positivity
  have hopt : ∀ j ≤ ⌊t / τ⌋₊,
      IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j))
        (samplingTime τ j) (u_star j) (x_star j) := by
    intro j _
    have hvi : GameTheory.IsVariationalInequalitySol U_c (fun u ↦ u - x_d) u₀ := by
      rw [isVariationalInequalitySol_iff_metricProj_eq hUc_ne hUc_cl hUc_cv zero_lt_one]
      simp [u₀]
    refine isConstrainedSteadyStateOptimum_iff.mpr ⟨hu₀_mem, rfl, fun u hu x' hx' ↦ ?_⟩
    have hsq : ‖x' - x_d‖ ^ 2 = ‖u - u₀‖ ^ 2 + 2 * ⟪u - u₀, u₀ - x_d⟫_ℝ + ‖u₀ - x_d‖ ^ 2 := by
      rw [hx', show h u (w (samplingTime τ j)) - x_d = (u - u₀) + (u₀ - x_d) by dsimp [h]; abel]
      exact norm_add_sq_real _ _
    have hge : 0 ≤ ⟪u - u₀, u₀ - x_d⟫_ℝ := by rw [real_inner_comm]; exact hvi.2 u hu
    dsimp [ϕ, ψ, x_star]; linarith [sq_nonneg ‖u - u₀‖]
  have hΔu_seq : ∀ s < ⌊t / τ⌋₊, ‖u_star (s + 1) - u_star s‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp [u_star]
  rcases h_all hNN he_p htraj hw_sig ht_pos.le le_rfl hr_w0.le le_rfl hr_u0.le
      (fun s _ ↦ hasDerivAt_const s (0 : E₂)) (fun _ _ ↦ by simp) hx0 hopt hΔu_seq with
    ⟨h_in17, h_inX, h_inQ, h_bnd⟩
  exact ⟨β, γ_w, γ_u, γ_p, r_I, r_w, r_u, r_p, hβ, hγ_w, hγ_u, hγ_p, hr_I0, hr_Ir, hr_w0, hr_u0,
    hr_p0, p_hat, e_NN, w, w', x, x_star, u_seq, u_star, ζ_seq, 0, 0, t,
    ht_pos, by rw [hfl_t]; norm_num, he_pos, hz0_pos, hNN, he_p, htraj, hw_sig, ht_pos.le,
    le_rfl, hr_w0.le, le_rfl, hr_u0.le, fun s _ ↦ hasDerivAt_const s (0 : E₂),
    fun _ _ ↦ by simp [w'], hx0, hopt, hΔu_seq, h_in17, h_inX, h_inQ, h_bnd⟩

end ContinuousLocalInvariance

end Papers.arxiv_2211_10020
