module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02070.Defs
public import Papers.arxiv_2210_02070.ExplicitCycle
public import Papers.arxiv_2210_02070.ImplicitPersistence
public import Papers.arxiv_2210_02070.NonautonomousConvergence
public import Papers.arxiv_2210_02070.TwoStepContraction

/-!
# Main Theorems: Local Stability and Non-Global Convergence of Adam

Combines Steps 1–4 of Bock and Weiß (`arXiv:2210.02070v1`) to establish:
1. Equivalence of the local hyperparameter stability bound (`\label{eq:Our_inequality}`, line 555)
   with the bifurcation threshold `α < α_Bifurcation` (line 642) and the Schur–Cohn stability
   criterion at the critical point `(0, 0, 0)`.
2. Existence of bias-corrected Adam trajectories converging exponentially to the persistent
   period-2 limit cycles of the autonomous system `T̄(·; ε)` for all sufficiently small `ε > 0`,
   establishing that Adam is not globally convergent even on strictly convex quadratic objectives
   `f(w) = (1 / 2) c w ^ 2` (`c > 0`) (Theorem 2, `ICANN_2019.tex:534-542`, generalized to all
   `c > 0` without the spurious restriction `c ≠ ĉ(α, β₁, β₂)`).
3. A concrete non-vacuity instantiation at `(α, β₁, β₂, c) = (1, 1 / 10, 1 / 5, 1)`.

## Main declarations

- **Local stability & bifurcation threshold**: `satisfiesLocalStabilityBound_iff_lt_bifurcation`,
  `originJacobian`, `schurCohn_origin_iff`.
- **Main theorem (Theorem 2)**: `adam_two_limit_cycle_convergence`,
  `adam_not_globally_convergent`, `adam_non_global_convergence_witness`.

## Source correspondence

Anchored to `ICANN_2019.tex` (`arXiv:2210.02070v1`):
- Equation `(6)` (`\label{eq:Our_inequality}`, line 555) & bifurcation formula (line 642):
  `satisfiesLocalStabilityBound_iff_lt_bifurcation`, `originJacobian`, `schurCohn_origin_iff`.
- Theorem 2 (lines 534–542): `adam_two_limit_cycle_convergence`,
  `adam_not_globally_convergent`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_02070

open Optimization Filter Topology

/-! ### Local stability inequality and bifurcation threshold -/

/-- For `β₁ < 1`, `0 < ε`, and `0 < μMax`, the local stability inequality
`α * μMax / √ε * (1 - β₁) < 2 β₁ + 2` (`\label{eq:Our_inequality}`, line 555) is equivalent to
`α < bifurcationLearningRate β₁ ε μMax` (line 642). -/
theorem satisfiesLocalStabilityBound_iff_lt_bifurcation {cfg : AdamParams} {μMax : ℝ}
    (hb1 : cfg.beta1 < 1) (heps : 0 < cfg.eps) (hμ : 0 < μMax) :
    SatisfiesLocalStabilityBound cfg μMax ↔
      cfg.lr < bifurcationLearningRate cfg.beta1 cfg.eps μMax := by
  rw [satisfiesLocalStabilityBound_def, bifurcationLearningRate_def]
  have h1b1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hb1
  have hsq : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr heps
  have hden : 0 < (1 - cfg.beta1) * μMax := mul_pos h1b1 hμ
  rw [div_mul_eq_mul_div, div_lt_iff₀ hsq, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Jacobian `D T̄(0, 0, 0)` of the autonomous scalar quadratic Adam map at the critical point
`(0, 0, 0)` for `ε > 0`. -/
noncomputable def originJacobian (α β₁ β₂ ε c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![β₁, 0, (1 - β₁) * c;
     0, β₂, 0;
     -(α * β₁ / Real.sqrt ε), 0, 1 - α * c * (1 - β₁) / Real.sqrt ε]

/-- Schur–Cohn stability equivalence for the `2 × 2` `(m, w)` block of `originJacobian`: for
`0 < α`, `0 < c`, `0 < β₁`, `β₁ < 1`, `0 < ε`, the trace `τ = 1 + β₁ - α c (1 - β₁) / √ε` and
determinant `Δ = β₁` satisfy `|Δ| < 1` and `|τ| < 1 + Δ` if and only if
`α c / √ε * (1 - β₁) < 2 β₁ + 2`. -/
theorem schurCohn_origin_iff {cfg : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdmissibleAdam cfg) (hc : 0 < c) :
    let τ : ℝ := 1 + cfg.beta1 - cfg.lr * c * (1 - cfg.beta1) / Real.sqrt cfg.eps
    let Δ : ℝ := cfg.beta1
    (|Δ| < 1 ∧ |τ| < 1 + Δ) ↔ SatisfiesLocalStabilityBound cfg c := by
  dsimp only
  rw [satisfiesLocalStabilityBound_def]
  rcases hcfg with ⟨⟨hlr, hb1₀, hb1₁, _, _⟩, heps⟩
  have h1b1 : 0 < 1 - cfg.beta1 := sub_pos.mpr hb1₁
  have hsq : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr heps
  have hpos : 0 < cfg.lr * c * (1 - cfg.beta1) / Real.sqrt cfg.eps := by positivity
  rw [abs_of_pos hb1₀, abs_lt]
  constructor
  · rintro ⟨_, hlow, _⟩
    have : cfg.lr * c / Real.sqrt cfg.eps * (1 - cfg.beta1) =
        cfg.lr * c * (1 - cfg.beta1) / Real.sqrt cfg.eps := by ring
    linarith
  · intro hbound
    have : cfg.lr * c * (1 - cfg.beta1) / Real.sqrt cfg.eps < 2 * cfg.beta1 + 2 := by
      have hrew : cfg.lr * c * (1 - cfg.beta1) / Real.sqrt cfg.eps =
          cfg.lr * c / Real.sqrt cfg.eps * (1 - cfg.beta1) := by ring
      linarith
    exact ⟨hb1₁, by linarith, by linarith⟩

/-! ### Main Theorem: Convergence to 2-Limit-Cycles and Non-Global Convergence of Adam -/

private lemma tendsto_two_mul_nat : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private lemma tendsto_two_mul_add_one_nat : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- **Theorem 2 (`ICANN_2019.tex:534-542`, generalized to all `c > 0`)**: For the scalar quadratic
objective `f(w) = (1 / 2) c w ^ 2` (`c > 0`), under `HasStrictAdamDecay cfg` and local attractivity
of the `ε = 0` 2-limit-cycle (`IsLocallyAttractiveCycle cfg.beta1 cfg.beta2`), there exists
`ε₁ > 0` such that for every `0 < ε < ε₁`, the autonomous system `T̄(·; ε)` possesses a nontrivial
period-2 limit cycle `{xStar₁, xStar₂}` (`xStar₁ ≠ xStar₂`) and there exist `t₀ : ℕ` and a
nonempty open set `U` containing `xStar₁` such that every non-autonomous bias-corrected trajectory
`x_{t+1} = T(t, x_t; p)` starting in `U` at time `t₀` converges exponentially along even steps to
`xStar₁` and along odd steps to `xStar₂`. -/
theorem adam_two_limit_cycle_convergence {cfg : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdamDecay cfg) (hc : 0 < c)
    (hattr : IsLocallyAttractiveCycle cfg.beta1 cfg.beta2) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      let cfgε : AdamParams := { cfg with eps := ε }
      ∃ (xStar₁ xStar₂ : Fin 3 → ℝ) (t₀ : ℕ) (U : Set (Fin 3 → ℝ)),
        IsOpen U ∧ xStar₁ ∈ U ∧ xStar₁ ≠ xStar₂ ∧
        quadAutonomousMap cfgε c xStar₁ = xStar₂ ∧
        quadAutonomousMap cfgε c xStar₂ = xStar₁ ∧
        ∀ x₀ ∈ U,
          (∃ M₁ γ₁ : ℝ, 0 ≤ M₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧
            ∀ j : ℕ, ‖quadOrbitFrom cfgε c t₀ x₀ (2 * j) - xStar₁‖ ≤ M₁ * γ₁ ^ j) ∧
          (Tendsto (fun j : ℕ ↦ quadOrbitFrom cfgε c t₀ x₀ (2 * j + 1)) atTop (𝓝 xStar₂)) := by
  rcases hcfg with ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩
  have hderiv₁ :=
    hasStrictFDerivAt_quadAutonomousMap_iter2_explicitCyclePt₁ (β₂ := cfg.beta2) hlr hc hb1₀ hb1₁
  obtain ⟨ε₁, yStar, P, δ, L₀, η, hε₁, hP, hδ, hL₀₀, hL₀₁, hη, _, _, hprop⟩ :=
    exists_autonomous_contractive_ball
      (cfg := cfg) (c := c) ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩ hc
      ⟨quadAutonomousMap_explicitCyclePt₁ (β₂ := cfg.beta2) hlr hc (by linarith) hb1₁,
       quadAutonomousMap_explicitCyclePt₂ (β₂ := cfg.beta2) hlr hc (by linarith) hb1₁⟩
      hderiv₁ hattr
  refine ⟨ε₁, hε₁, fun ε hε₀ hε₁' ↦ ?_⟩
  dsimp only
  let cfgε : AdamParams := { cfg with eps := ε }
  obtain ⟨hx_fix, hx_ne_raw, _, hlip_set, hrad_set⟩ :=
    hprop ε (by rw [abs_of_pos hε₀]; exact hε₁')
  dsimp only at hx_fix hx_ne_raw hlip_set hrad_set
  let xStar₁ : Fin 3 → ℝ := yStar ε
  let xStar₂ : Fin 3 → ℝ := quadAutonomousMap cfgε c xStar₁
  have hx_ne : xStar₁ ≠ xStar₂ := hx_ne_raw.symm
  have hlip₁ : ∀ x, ‖P⁻¹.mulVec (x - xStar₁)‖ ≤ δ →
      ∀ y, ‖P⁻¹.mulVec (y - xStar₁)‖ ≤ δ →
      ‖P⁻¹.mulVec (quadAutonomousMap cfgε c (quadAutonomousMap cfgε c x) -
        quadAutonomousMap cfgε c (quadAutonomousMap cfgε c y))‖ ≤
        L₀ * ‖P⁻¹.mulVec (x - y)‖ :=
    fun x hx y hy ↦ hlip_set x hx y hy
  have hrad₁ : ∀ x, ‖P⁻¹.mulVec (x - xStar₁)‖ ≤ δ →
      η ≤ cfgε.beta2 * x 1 + (1 - cfgε.beta2) * (c * x 2) ^ 2 + cfgε.eps ∧
      η ≤ cfgε.beta2 * (quadAutonomousMap cfgε c x 1) +
        (1 - cfgε.beta2) * (c * (quadAutonomousMap cfgε c x 2)) ^ 2 + cfgε.eps :=
    fun x hx ↦ hrad_set x hx
  obtain ⟨k₀, hS_conj_maps, hS_conj_lip, C_s, hC_s, hS_conj_diff⟩ :=
    exists_twoStep_uniform_contraction (cfgε := cfgε)
      ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩ hε₀ hP hδ hL₀₀ hL₀₁ hη hx_fix hlip₁ hrad₁
  let uCenter := P⁻¹.mulVec xStar₁
  let X : Set (Fin 3 → ℝ) := Metric.closedBall uCenter δ
  let S_conj : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun j u ↦
    P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u))
  let β : ℝ := max cfgε.beta1 cfgε.beta2
  have hβ_nonneg : 0 ≤ β := le_trans hb1₀.le (le_max_left _ _)
  have hβ_lt : β < 1 := max_lt hb1₁ hb2₁
  obtain ⟨xLim, hxLim_mem, hxLim_tendsto, _, hexp_u⟩ :=
    nonautonomous_contraction_asymptotic_fixedPt ⟨uCenter, Metric.mem_closedBall_self hδ.le⟩
      Metric.isClosed_closedBall hS_conj_maps (by linarith : (L₀ + 1) / 2 < 1) hS_conj_lip hC_s
      (sq_pos_of_pos (lt_of_lt_of_le hb1₀ (le_max_left _ _)))
      (pow_lt_one₀ hβ_nonneg hβ_lt (by decide)) hS_conj_diff
  have hP_mul_inv : ∀ z : Fin 3 → ℝ, P.mulVec (P⁻¹.mulVec z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  let ePinv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  let eP : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  have hxStar₁_mem : ‖P⁻¹.mulVec (xStar₁ - xStar₁)‖ ≤ δ := by
    simp only [sub_self, Matrix.mulVec_zero, norm_zero, hδ.le]
  have huCenter_lim : Tendsto (fun j : ℕ ↦ S_conj j uCenter) atTop (𝓝 uCenter) := by
    obtain ⟨hd1, hd2⟩ := hrad₁ xStar₁ hxStar₁_mem
    obtain ⟨C₂, _, hdist2⟩ := quadNonautonomousMap_iter2_sub_autonomous_bound (cfg := cfgε)
      ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩ hε₀.le c ‖xStar₁‖ η (norm_nonneg _) hη
    rw [Metric.tendsto_atTop]
    intro ε_tol hε_tol
    have hpow0 : Tendsto (fun j : ℕ ↦ ‖ePinv‖ * (C₂ * β ^ (2 * (k₀ + j)))) atTop (𝓝 0) := by
      have hidx : Tendsto (fun j : ℕ ↦ 2 * (k₀ + j)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
      have hsub : Tendsto (fun j : ℕ ↦ β ^ (2 * (k₀ + j))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nonneg hβ_lt).comp hidx
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hsub)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hε_tol))
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hstep := hdist2 (2 * (k₀ + j)) xStar₁ le_rfl hd1 hd2
    have hS_conj_eq : S_conj j uCenter - uCenter =
        P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) xStar₁ -
          quadAutonomousMap cfgε c (quadAutonomousMap cfgε c xStar₁)) := by
      dsimp [S_conj, uCenter]; rw [hP_mul_inv, hx_fix, Matrix.mulVec_sub]
    rw [hS_conj_eq]
    calc
      ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) xStar₁ -
          quadAutonomousMap cfgε c (quadAutonomousMap cfgε c xStar₁))‖
        ≤ ‖ePinv‖ * ‖quadNonautonomousTwoStep cfgε c (k₀ + j) xStar₁ -
            quadAutonomousMap cfgε c (quadAutonomousMap cfgε c xStar₁)‖ :=
          ePinv.le_opNorm _
      _ ≤ ‖ePinv‖ * (C₂ * β ^ (2 * (k₀ + j))) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
      _ < ε_tol := hN j hj
  have hxLim_eq : xLim = uCenter := by
    change Tendsto (fun j : ℕ ↦ S_conj j xLim) atTop (𝓝 xLim) at hxLim_tendsto
    have hlim_lhs : Tendsto (fun j : ℕ ↦ ‖S_conj j xLim - uCenter‖) atTop
        (𝓝 ‖xLim - uCenter‖) :=
      (continuous_norm.tendsto _).comp (hxLim_tendsto.sub tendsto_const_nhds)
    have hlim_rhs : Tendsto (fun j : ℕ ↦
        ((L₀ + 1) / 2) * ‖xLim - uCenter‖ + ‖S_conj j uCenter - uCenter‖) atTop
        (𝓝 (((L₀ + 1) / 2) * ‖xLim - uCenter‖ + ‖uCenter - uCenter‖)) :=
      tendsto_const_nhds.add ((continuous_norm.tendsto _).comp
        (huCenter_lim.sub tendsto_const_nhds))
    rw [sub_self, norm_zero, add_zero] at hlim_rhs
    have hle_norm : ‖xLim - uCenter‖ ≤ ((L₀ + 1) / 2) * ‖xLim - uCenter‖ := by
      refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun j ↦ ?_
      have htri : ‖S_conj j xLim - uCenter‖ ≤
          ‖S_conj j xLim - S_conj j uCenter‖ + ‖S_conj j uCenter - uCenter‖ := by
        simpa using norm_add_le (S_conj j xLim - S_conj j uCenter) (S_conj j uCenter - uCenter)
      exact htri.trans (add_le_add (hS_conj_lip j xLim uCenter hxLim_mem
        (Metric.mem_closedBall_self hδ.le)) le_rfl)
    have hzero_norm : ‖xLim - uCenter‖ = 0 := by
      have hnonneg : 0 ≤ ‖xLim - uCenter‖ := norm_nonneg _
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero_norm)
  let U : Set (Fin 3 → ℝ) := ePinv ⁻¹' Metric.ball uCenter δ
  refine ⟨xStar₁, xStar₂, 2 * k₀, U, Metric.isOpen_ball.preimage ePinv.continuous, ?_, hx_ne, rfl,
    hx_fix, fun x₀ hx₀ ↦ ?_⟩
  · change P⁻¹.mulVec xStar₁ ∈ Metric.ball uCenter δ
    exact Metric.mem_ball_self hδ
  · have hu₀_mem : P⁻¹.mulVec x₀ ∈ X := Metric.ball_subset_closedBall hx₀
    obtain ⟨M₀, γ₁, hM₀, hγ₁₀, hγ₁₁, hexp_j⟩ := hexp_u (P⁻¹.mulVec x₀) hu₀_mem
    rw [hxLim_eq] at hexp_j
    have heven : ∀ j : ℕ, ‖quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j) - xStar₁‖ ≤
        (‖eP‖ * M₀) * γ₁ ^ j := by
      intro j
      have horb : quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j) =
          P.mulVec (nonautonomousOrbit S_conj (P⁻¹.mulVec x₀) j) := by
        rw [quadOrbitFrom_even_eq_twoStepOrbit]
        induction j with
        | zero => simp [hP_mul_inv]
        | succ j ih =>
          rw [nonautonomousOrbit_succ, nonautonomousOrbit_succ, ih]
          dsimp [S_conj]; rw [hP_mul_inv]
      rw [horb, ← hP_mul_inv xStar₁, ← Matrix.mulVec_sub]
      calc
        ‖P.mulVec (nonautonomousOrbit S_conj (P⁻¹.mulVec x₀) j - uCenter)‖
          ≤ ‖eP‖ * ‖nonautonomousOrbit S_conj (P⁻¹.mulVec x₀) j - uCenter‖ := eP.le_opNorm _
        _ ≤ ‖eP‖ * (M₀ * γ₁ ^ j) := mul_le_mul_of_nonneg_left (hexp_j j) (norm_nonneg _)
        _ = (‖eP‖ * M₀) * γ₁ ^ j := by ring
    refine ⟨⟨‖eP‖ * M₀, γ₁, mul_nonneg (norm_nonneg _) hM₀, hγ₁₀, hγ₁₁, heven⟩, ?_⟩
    have heven_lim : Tendsto (fun j : ℕ ↦ quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j))
        atTop (𝓝 xStar₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun j : ℕ ↦ (‖eP‖ * M₀) * γ₁ ^ j) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₁₀.le hγ₁₁)
      exact squeeze_zero (fun j ↦ norm_nonneg _) heven h0
    have hrad_xStar₁ : 0 < cfgε.beta2 * xStar₁ 1 +
        (1 - cfgε.beta2) * (c * xStar₁ 2) ^ 2 + cfgε.eps := by
      obtain ⟨hd1, _⟩ := hrad₁ xStar₁ hxStar₁_mem
      exact lt_of_lt_of_le hη hd1
    have hcont_aut : ContinuousAt (quadAutonomousMap cfgε c) xStar₁ := by
      have hsm := contDiffAt_quadAutonomousMap_prod cfgε c (n := 1)
        (q := (xStar₁, cfgε.eps)) hrad_xStar₁
      exact ContinuousAt.comp
        (g := fun q : (Fin 3 → ℝ) × ℝ ↦ quadAutonomousMap { cfgε with eps := q.2 } c q.1)
        (f := fun w : Fin 3 → ℝ ↦ (w, cfgε.eps))
        hsm.continuousAt (continuousAt_id.prodMk (continuousAt_const (y := cfgε.eps)))
    have haut_lim : Tendsto
        (fun j : ℕ ↦ quadAutonomousMap cfgε c (quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j)))
        atTop (𝓝 xStar₂) := hcont_aut.tendsto.comp heven_lim
    have hden_ev : ∀ᶠ j : ℕ in atTop,
        (cfgε.beta2 * xStar₁ 1 + (1 - cfgε.beta2) * (c * xStar₁ 2) ^ 2 + cfgε.eps) / 2 ≤
          cfgε.beta2 * (quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j) 1) +
            (1 - cfgε.beta2) * (c * (quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j) 2)) ^ 2 +
            cfgε.eps := by
      have hcont_den : Continuous (fun z : Fin 3 → ℝ ↦
          cfgε.beta2 * z 1 + (1 - cfgε.beta2) * (c * z 2) ^ 2 + cfgε.eps) := by
        fun_prop
      exact ((hcont_den.tendsto xStar₁).comp heven_lim).eventually
        (le_mem_nhds (half_lt_self hrad_xStar₁))
    have hnorm_ev : ∀ᶠ j : ℕ in atTop,
        ‖quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j)‖ ≤ ‖xStar₁‖ + 1 :=
      ((continuous_norm.tendsto xStar₁).comp heven_lim).eventually
        (ge_mem_nhds (lt_add_one _))
    obtain ⟨C₁, _, hstep1⟩ := quadNonautonomousMap_sub_autonomous_bound (cfg := cfgε)
      ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩ c (‖xStar₁‖ + 1)
      ((cfgε.beta2 * xStar₁ 1 + (1 - cfgε.beta2) * (c * xStar₁ 2) ^ 2 + cfgε.eps) / 2)
      (by positivity) (half_pos hrad_xStar₁)
    have hpert_lim : Tendsto (fun j : ℕ ↦
        quadNonautonomousMap cfgε c (2 * k₀ + 2 * j) (quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j)) -
          quadAutonomousMap cfgε c (quadOrbitFrom cfgε c (2 * k₀) x₀ (2 * j)))
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have h0 : Tendsto (fun j : ℕ ↦ C₁ * β ^ (2 * k₀ + 2 * j)) atTop (𝓝 0) := by
        have hidx : Tendsto (fun j : ℕ ↦ 2 * k₀ + 2 * j) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
        have hsub : Tendsto (fun j : ℕ ↦ β ^ (2 * k₀ + 2 * j)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nonneg hβ_lt).comp hidx
        simpa using tendsto_const_nhds.mul hsub
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [hnorm_ev, hden_ev] with j hnj hdj
      exact hstep1 (2 * k₀ + 2 * j) _ hnj hdj
    have hsum_lim := haut_lim.add hpert_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr fun j ↦ ?_
    rw [quadOrbitFrom_succ]
    abel

/-- **Non-Global Convergence of Adam (`ICANN_2019.tex:540-541`)**: Under the hypotheses of
`adam_two_limit_cycle_convergence`, for every sufficiently small `ε > 0`, there exist trajectories
of the bias-corrected Adam dynamical system that do not converge to the unique global minimizer
`w = 0` of `f(w) = (1 / 2) c w ^ 2`. -/
theorem adam_not_globally_convergent {cfg : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdamDecay cfg) (hc : 0 < c)
    (hattr : IsLocallyAttractiveCycle cfg.beta1 cfg.beta2) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      let cfgε : AdamParams := { cfg with eps := ε }
      ∃ (t₀ : ℕ) (x₀ : Fin 3 → ℝ),
        ¬ Tendsto (fun m : ℕ ↦ quadOrbitFrom cfgε c t₀ x₀ m 2) atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, hconv⟩ := adam_two_limit_cycle_convergence hcfg hc hattr
  refine ⟨ε₁, hε₁, fun ε hε₀ hε₁' ↦ ?_⟩
  dsimp only
  obtain ⟨xStar₁, xStar₂, t₀, U, _, hxStar₁_mem, hx_ne, hT12, hT21, htrajs⟩ := hconv ε hε₀ hε₁'
  refine ⟨t₀, xStar₁, fun hzero ↦ ?_⟩
  obtain ⟨⟨M₁, γ₁, _, hγ₁₀, hγ₁₁, heven⟩, hodd⟩ := htrajs xStar₁ hxStar₁_mem
  have heven_lim : Tendsto (fun j : ℕ ↦ quadOrbitFrom { cfg with eps := ε } c t₀ xStar₁ (2 * j))
      atTop (𝓝 xStar₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun j : ℕ ↦ M₁ * γ₁ ^ j) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₁₀.le hγ₁₁)
    exact squeeze_zero (fun j ↦ norm_nonneg _) heven h0
  have heven_w : Tendsto (fun j : ℕ ↦ quadOrbitFrom { cfg with eps := ε } c t₀ xStar₁ (2 * j) 2)
      atTop (𝓝 (xStar₁ 2)) :=
    (continuous_apply 2).continuousAt.tendsto.comp heven_lim
  have hodd_w :
      Tendsto (fun j : ℕ ↦ quadOrbitFrom { cfg with eps := ε } c t₀ xStar₁ (2 * j + 1) 2)
        atTop (𝓝 (xStar₂ 2)) :=
    (continuous_apply 2).continuousAt.tendsto.comp hodd
  have hw₁_zero : xStar₁ 2 = 0 := tendsto_nhds_unique heven_w (hzero.comp tendsto_two_mul_nat)
  have hw₂_zero : xStar₂ 2 = 0 := tendsto_nhds_unique hodd_w
    (hzero.comp tendsto_two_mul_add_one_nat)
  apply hx_ne
  have hm_eq : xStar₁ 0 = xStar₂ 0 := by
    have h1 := congrFun hT12 0
    have h2 := congrFun hT21 0
    simp only [quadAutonomousMap_zero, hw₁_zero, hw₂_zero, mul_zero, add_zero] at h1 h2
    nlinarith [hcfg.2.1, hcfg.2.2.1]
  have hv_eq : xStar₁ 1 = xStar₂ 1 := by
    have h1 := congrFun hT12 1
    have h2 := congrFun hT21 1
    simp only [quadAutonomousMap_one, hw₁_zero, hw₂_zero, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
    nlinarith [hcfg.2.2.2.1, hcfg.2.2.2.2]
  ext i
  fin_cases i
  · exact hm_eq
  · exact hv_eq
  · exact hw₁_zero.trans hw₂_zero.symm

/-- Concrete non-vacuity witness for `adam_not_globally_convergent` at
`(α, β₁, β₂, c) = (1, 1 / 10, 1 / 5, 1)`. -/
theorem adam_non_global_convergence_witness :
    let cfg : AdamParams := { lr := 1, beta1 := 1 / 10, beta2 := 1 / 5, eps := 0 }
    HasStrictAdamDecay cfg ∧
    IsLocallyAttractiveCycle cfg.beta1 cfg.beta2 ∧
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      let cfgε : AdamParams := { cfg with eps := ε }
      ∃ (t₀ : ℕ) (x₀ : Fin 3 → ℝ),
        ¬ Tendsto (fun m : ℕ ↦ quadOrbitFrom cfgε 1 t₀ x₀ m 2) atTop (𝓝 0) := by
  dsimp only
  have hcfg : HasStrictAdamDecay { lr := 1, beta1 := 1 / 10, beta2 := 1 / 5, eps := 0 } := by
    rw [hasStrictAdamDecay_iff]; norm_num
  refine ⟨hcfg, isLocallyAttractiveCycle_one_tenth_one_fifth,
    adam_not_globally_convergent hcfg zero_lt_one isLocallyAttractiveCycle_one_tenth_one_fifth⟩

end Papers.arxiv_2210_02070
