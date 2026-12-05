module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.StateFeedbackBlockStep

/-!
# Closed-Loop Recursive Feasibility, Constraint Satisfaction, and Practical Stability

Formalizes Subsection 3.2 (, Theorem 1 ) of Klöppelt,
Berberich, Allgöwer, and Müller (`arXiv:2203.07055v1`), establishing recursive feasibility,
closed-loop state and input constraint satisfaction, and practical exponential stability of the
`n`-step state-feedback data-driven MPC scheme.

## Main declarations

- `state_feedback_mpc_guarantees`: Theorem 1, proving recursive feasibility, closed-loop
  constraint satisfaction (`x_t ∈ 𝕏`, `u_t ∈ 𝕌`), and
  practical exponential stability.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 3.2,
Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

/-! ### Main Theorem 1: Recursive feasibility, constraint satisfaction, and stability -/

section Theorem1SF

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

private lemma state_feedback_mpc_guarantees_core
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hAB : Matrix.IsControllable A B)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N,
      xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    (hPE : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card n + 1)
      (N + 1 - (L + Fintype.card n + 1)))
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax) (huMax : 0 < uMax)
    (hkBar : Matrix.maxRowL1Norm K ≤ kBar)
    {V_ROA : ℝ} (hV : 0 < V_ROA)
    (P : TunedParamsSF A B K Q R N L hdim xMax uMax kBar V_ROA)
    (hcPe_eq : P.cPe = cPeConstant nu_d xHat_d L N)
    (hGamma_eq : P.Gamma = Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB))
    (hwBar_pos : 0 < P.wBar) (hcPeBar_pos : 0 < P.cPeBar)
    (hbetaSlope_pos : 0 < P.betaSlope)
    (hwBar_le_wBar0 : P.wBar ≤ P.wBar0) (hcPeBar_le0 : P.cPeBar ≤ P.cPeBar0)
    (hbBar_V : P.betaSlope * P.wBar ≤ V_ROA)
    (hrho_nonneg : 0 ≤ P.rho) (hrho_lt_one : P.rho < 1)
    (hdb_all : ∀ (lamAlpha lamSigma wMax : ℝ) (w_d : ℕ → n → ℝ),
      1 ≤ lamAlpha → lamAlpha ≤ 2 → 1 ≤ lamSigma → lamSigma ≤ 2 →
      0 < wMax → wMax ≤ min P.wBar0 (P.cPeBar0 / P.cPe) →
      (∀ i < N, inDisturbanceBox wMax (w_d i)) →
      ∀ x₀ : n → ℝ, ‖x₀‖ ≤ P.r0 →
        (feasibleSetSF nu_d (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
          K N L hdim (canonicalPowerBound (preStabMatrix A B K))
          (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
          P.cPe P.Gamma xMax uMax kBar x₀).Nonempty ∧
        optimalValueSF Q R lamAlpha lamSigma wMax nu_d
          (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
          K N L hdim (canonicalPowerBound (preStabMatrix A B K))
          (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
          P.cPe P.Gamma xMax uMax kBar x₀ ≤ P.C_upper * ‖x₀‖ ^ 2) :
    ∃ (wBar cPeBar : ℝ) (beta : ℝ → ℝ),
      0 < wBar ∧ 0 < cPeBar ∧
      Continuous beta ∧ StrictMono beta ∧ beta 0 = 0 ∧ beta wBar ≤ V_ROA ∧
      ∀ (wMax : ℝ) (w_d w : ℕ → n → ℝ),
        let cPe := cPeConstant nu_d xHat_d L N
        let x_d := fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k
        let rhoA := canonicalPowerBound (preStabMatrix A B K)
        let dBar := canonicalDisturbanceBound (preStabMatrix A B K) wMax
        let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
        0 < wMax → wMax ≤ min wBar (cPeBar / cPe) →
        (∀ i < N, inDisturbanceBox wMax (w_d i)) →
        (∀ t : ℕ, inDisturbanceBox wMax (w t)) →
        ∀ x₀ : n → ℝ,
          (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x₀).Nonempty →
          optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
            cPe Gamma xMax uMax kBar x₀ ≤ V_ROA →
          ∃ (x : ℕ → n → ℝ) (z : ℕ → DecisionSF n m L (N + 1 - L)) (rho : ℝ),
            IsClosedLoopRunSF A B K Q R P.lamAlpha P.lamSigma wMax nu_d x_d N L
              hdim (by omega) rhoA dBar cPe Gamma xMax uMax kBar x₀ w x z ∧
            0 ≤ rho ∧ rho < 1 ∧
            (∀ mStep : ℕ,
              (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar
                (x (mStep * Fintype.card n))).Nonempty) ∧
            (∀ t : ℕ,
              inStateBox xMax (x t) ∧
              inInputBox uMax (closedLoopInputSF K (by omega) hdim z x t)) ∧
            (∀ mStep : ℕ,
              optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
                cPe Gamma xMax uMax kBar (x (mStep * Fintype.card n)) ≤
                rho ^ mStep * V_ROA + beta wMax ∧
              beta wMax ≤ beta wBar) := by
  classical
  let dim := Fintype.card n
  let M_cols : ℕ := N + 1 - L
  refine ⟨P.wBar, P.cPeBar, fun w ↦ P.betaSlope * w, hwBar_pos, hcPeBar_pos,
    continuous_const.mul continuous_id, strictMono_id.const_mul hbetaSlope_pos, mul_zero _,
    hbBar_V, ?_⟩
  intro wMax w_d w cPe x_d rhoA dBar Gamma hwMax_pos hwMax_le hw_d hw x₀ hfeas₀ hJ₀
  have hcPe_subst : cPe = P.cPe := hcPe_eq.symm
  have hGamma_subst : Gamma = P.Gamma := hGamma_eq.symm
  rw [hcPe_subst] at hwMax_le hfeas₀ hJ₀ ⊢
  rw [hGamma_subst] at hfeas₀ hJ₀ ⊢
  have hwMax_le_wBar : wMax ≤ P.wBar := le_trans hwMax_le (min_le_left _ _)
  have hwMax_le_cPe : wMax ≤ P.cPeBar / P.cPe := le_trans hwMax_le (min_le_right _ _)
  have hwMax_le_wBar0 : wMax ≤ P.wBar0 := le_trans hwMax_le_wBar hwBar_le_wBar0
  have hwMax_le_db : wMax ≤ min P.wBar0 (P.cPeBar0 / P.cPe) := by
    refine le_min hwMax_le_wBar0 ((le_div_iff₀ P.hcPe_pos).mpr ?_)
    have h1 := (le_div_iff₀ P.hcPe_pos).mp hwMax_le_cPe
    linarith only [h1, hcPeBar_le0]
  have hdb_origin := hdb_all P.lamAlpha P.lamSigma wMax w_d P.hlaMin P.hlaMax P.hlsMin P.hlsMax
    hwMax_pos hwMax_le_db hw_d
  let BlockState := Σ (xB : ℕ → n → ℝ), DecisionSF n m L M_cols
  let BlockInv : ℕ → BlockState → Prop := fun mStep s ↦
    IsOptimalSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      P.cPe P.Gamma xMax uMax kBar (s.1 0) s.2 ∧
    (∀ (j : ℕ) (hj : j < dim),
      s.1 (j + 1) = A *ᵥ s.1 j +
        B *ᵥ (K *ᵥ s.1 j + s.2.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) +
        w (mStep * dim + j)) ∧
    (∀ (j : ℕ) (hj : j < dim),
      inStateBox xMax (s.1 j) ∧
      inInputBox uMax (K *ᵥ s.1 j + s.2.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩)) ∧
    (feasibleSetSF nu_d x_d K N L hdim rhoA dBar P.cPe P.Gamma xMax uMax kBar
      (s.1 dim)).Nonempty ∧
    optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      P.cPe P.Gamma xMax uMax kBar (s.1 dim) ≤
      P.rho ^ (mStep + 1) * V_ROA + (1 - P.rho ^ (mStep + 1)) * (P.betaSlope * wMax)
  have hbase_ex : ∃ s₀ : BlockState, s₀.1 0 = x₀ ∧ BlockInv 0 s₀ := by
    obtain ⟨z₀, xB₀, hz₀, hx0, hst, hbc, hfe, hcd⟩ :=
      single_block_step_sf hAB hQ hR hdim hdim_lt_L hLN hxHat_d hPE hxMax huMax hkBar hV
        P hcPe_eq hwMax_pos hwMax_le_wBar hwMax_le_cPe hw_d hdb_origin
        x₀ (fun j ↦ w j) (fun j hj ↦ hw j) hfeas₀ hJ₀
    have hst' : ∀ (j : ℕ) (hj : j < dim),
        xB₀ (j + 1) = A *ᵥ xB₀ j +
          B *ᵥ (K *ᵥ xB₀ j + z₀.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) +
          w (0 * dim + j) := by
      intro j hj
      simpa only [zero_mul, zero_add] using hst j hj
    have hcd' : optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar (xB₀ dim) ≤
        P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
          P.cPe P.Gamma xMax uMax kBar x₀ + (1 - P.rho) * (P.betaSlope * wMax) := hcd
    refine ⟨⟨xB₀, z₀⟩, hx0, ?_, hst', hbc, hfe, ?_⟩
    · dsimp only
      rw [hx0]
      exact hz₀
    · dsimp only
      have hrho_le : P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim
          rhoA dBar P.cPe P.Gamma xMax uMax kBar x₀ ≤ P.rho * V_ROA :=
        mul_le_mul_of_nonneg_left hJ₀ hrho_nonneg
      rw [zero_add, pow_one]
      linarith only [hcd', hrho_le]
  have hstep_ex : ∀ (mStep : ℕ) (s : BlockState), BlockInv mStep s →
      ∃ sNext : BlockState, sNext.1 0 = s.1 dim ∧ BlockInv (mStep + 1) sNext := by
    intro mStep s hs
    have hJ_le_V : optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar (s.1 dim) ≤ V_ROA := by
      have hrho_pow_nn : 0 ≤ P.rho ^ (mStep + 1) := pow_nonneg hrho_nonneg _
      have hrho_pow_le : P.rho ^ (mStep + 1) ≤ 1 := pow_le_one₀ hrho_nonneg hrho_lt_one.le
      have h1sub_nn : 0 ≤ 1 - P.rho ^ (mStep + 1) := sub_nonneg.mpr hrho_pow_le
      have hbeta_le_V : P.betaSlope * wMax ≤ V_ROA :=
        le_trans (mul_le_mul_of_nonneg_left hwMax_le_wBar hbetaSlope_pos.le) hbBar_V
      have h2 := mul_le_mul_of_nonneg_left hbeta_le_V h1sub_nn
      have h3 := hs.2.2.2.2
      linarith only [h2, h3]
    obtain ⟨zN, xBN, hzN, hxN0, hstN, hbcN, hfeN, hcdN⟩ :=
      single_block_step_sf hAB hQ hR hdim hdim_lt_L hLN hxHat_d hPE hxMax huMax hkBar hV
        P hcPe_eq hwMax_pos hwMax_le_wBar hwMax_le_cPe hw_d hdb_origin
        (s.1 dim) (fun j ↦ w ((mStep + 1) * dim + j))
        (fun j _ ↦ hw _) hs.2.2.2.1 hJ_le_V
    have hcdN' : optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar (xBN dim) ≤
        P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
          P.cPe P.Gamma xMax uMax kBar (s.1 dim) + (1 - P.rho) * (P.betaSlope * wMax) := hcdN
    refine ⟨⟨xBN, zN⟩, hxN0, ?_, hstN, hbcN, hfeN, ?_⟩
    · dsimp only
      rw [hxN0]
      exact hzN
    · dsimp only
      have h1 := hs.2.2.2.2
      calc
        optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
            P.cPe P.Gamma xMax uMax kBar (xBN dim)
            ≤ P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
                P.cPe P.Gamma xMax uMax kBar (s.1 dim) + (1 - P.rho) * (P.betaSlope * wMax) :=
              hcdN'
        _ ≤ P.rho * (P.rho ^ (mStep + 1) * V_ROA +
                (1 - P.rho ^ (mStep + 1)) * (P.betaSlope * wMax)) +
              (1 - P.rho) * (P.betaSlope * wMax) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hrho_nonneg) le_rfl
        _ = P.rho ^ (mStep + 1 + 1) * V_ROA +
              (1 - P.rho ^ (mStep + 1 + 1)) * (P.betaSlope * wMax) := by
              rw [pow_succ']
              ring
  let seqSub : ∀ mStep : ℕ, { s : BlockState // BlockInv mStep s } :=
    Nat.rec ⟨Classical.choose hbase_ex, (Classical.choose_spec hbase_ex).2⟩ fun mStep prev ↦
      ⟨Classical.choose (hstep_ex mStep prev.1 prev.2),
        (Classical.choose_spec (hstep_ex mStep prev.1 prev.2)).2⟩
  let seq : ℕ → BlockState := fun mStep ↦ (seqSub mStep).1
  have hseq_inv : ∀ mStep : ℕ, BlockInv mStep (seq mStep) := fun mStep ↦ (seqSub mStep).2
  have hseq_link : ∀ mStep : ℕ, (seq (mStep + 1)).1 0 = (seq mStep).1 dim := fun mStep ↦
    (Classical.choose_spec (hstep_ex mStep (seq mStep) (hseq_inv mStep))).1
  let x : ℕ → n → ℝ := fun t ↦ (seq (t / dim)).1 (t % dim)
  let z : ℕ → DecisionSF n m L M_cols := fun mStep ↦ (seq mStep).2
  have hx_block_start : ∀ mStep : ℕ, x (mStep * dim) = (seq mStep).1 0 := by
    intro mStep
    dsimp only [x]
    rw [Nat.mul_div_cancel mStep hdim, Nat.mul_mod_left]
  have hx0_eq : x 0 = x₀ := by
    rw [show (0 : ℕ) = 0 * dim by ring, hx_block_start 0]
    exact (Classical.choose_spec hbase_ex).1
  have hx_step : ∀ t : ℕ,
      x (t + 1) = A *ᵥ x t + B *ᵥ closedLoopInputSF K (by omega) hdim z x t + w t := by
    intro t
    let q := t / dim
    let r := t % dim
    have hr : r < dim := Nat.mod_lt t hdim
    have ht_eq : t = q * dim + r := by
      rw [mul_comm]
      exact (Nat.div_add_mod t dim).symm
    have hxt : x t = (seq q).1 r := rfl
    have hstep_q := (hseq_inv q).2.1 r hr
    rw [← ht_eq] at hstep_q
    have hnext : x (t + 1) = (seq q).1 (r + 1) := by
      by_cases hr1 : r + 1 < dim
      · have hq1 : (t + 1) / dim = q := by
          rw [ht_eq, show q * dim + r + 1 = (r + 1) + q * dim by ring,
            Nat.add_mul_div_right _ _ hdim, Nat.div_eq_of_lt hr1, zero_add]
        have hr1_mod : (t + 1) % dim = r + 1 := by
          rw [ht_eq, show q * dim + r + 1 = (r + 1) + q * dim by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
        dsimp only [x]
        rw [hq1, hr1_mod]
      · have hr_eq : r + 1 = dim := by omega
        have ht1_eq : t + 1 = (q + 1) * dim := by
          calc
            t + 1 = q * dim + r + 1 := by rw [ht_eq]
            _ = q * dim + (r + 1) := by ring
            _ = q * dim + dim := by rw [hr_eq]
            _ = (q + 1) * dim := by ring
        rw [ht1_eq, hx_block_start (q + 1), hseq_link q, hr_eq]
    rw [closedLoopInputSF_def]
    dsimp only [z, dim] at hxt hstep_q ⊢
    rw [hnext, hxt]
    exact hstep_q
  refine ⟨x, z, P.rho, ⟨hx0_eq, hw, ?_, hx_step⟩, hrho_nonneg, hrho_lt_one, ?_, ?_, ?_⟩
  · intro mStep
    rw [hx_block_start mStep]
    exact (hseq_inv mStep).1
  · intro mStep
    rw [hx_block_start mStep]
    exact ⟨(seq mStep).2, (hseq_inv mStep).1.1⟩
  · intro t
    let q := t / dim
    let r := t % dim
    have hr : r < dim := Nat.mod_lt t hdim
    have hbc := (hseq_inv q).2.2.1 r hr
    dsimp only [z, dim]
    rw [closedLoopInputSF_def]
    exact ⟨hbc.1, hbc.2⟩
  · intro mStep
    refine ⟨?_, mul_le_mul_of_nonneg_left hwMax_le_wBar hbetaSlope_pos.le⟩
    cases mStep with
    | zero =>
      rw [zero_mul, hx0_eq, pow_zero, one_mul]
      have hbeta_nn : 0 ≤ P.betaSlope * wMax := mul_nonneg hbetaSlope_pos.le hwMax_pos.le
      linarith only [hJ₀, hbeta_nn]
    | succ mStep =>
      rw [hx_block_start (mStep + 1), hseq_link mStep]
      have hinv := (hseq_inv mStep).2.2.2.2
      have hbeta_nn : 0 ≤ P.betaSlope * wMax := mul_nonneg hbetaSlope_pos.le hwMax_pos.le
      have hrho_pow_nn : 0 ≤ P.rho ^ (mStep + 1) := pow_nonneg hrho_nonneg _
      have hle : (1 - P.rho ^ (mStep + 1)) * (P.betaSlope * wMax) ≤ P.betaSlope * wMax := by
        nlinarith only [hbeta_nn, hrho_pow_nn]
      linarith only [hinv, hle]

/-- **Theorem 1 — Closed-loop recursive feasibility, constraint satisfaction,
and practical exponential stability of the `n`-step state-feedback data-driven MPC scheme**:

Under persistency of excitation of order `L + n + 1`, for any region-of-attraction
level `V_ROA > 0`, there exist regularization parameter intervals
`0 < λ_α_min ≤ λ_α ≤ λ_α_max` and `0 < λ_σ_min ≤ λ_σ ≤ λ_σ_max`, disturbance and excitation
thresholds `w̄_max > 0`, `c̄_{pe} > 0`, and a continuous, strictly increasing gain function
`β : ℝ → ℝ` with `β(0) = 0` and `β(w̄_max) ≤ V_ROA` such that for all `w_max > 0` with
`w_max ≤ min {w̄_max, c̄_{pe} / c_{pe}}`, every initial state `x₀` with `J_L^*(x₀) ≤ V_ROA`
generates a closed-loop `n`-step MPC execution satisfying:
1. **(i) Recursive feasibility**: the OCP is feasible
   at every `n`-step decision time `m n` (`m ∈ ℕ`) and `J_L^*(x_{m n}) ≤ V_ROA` for all `m ∈ ℕ`
   (see `StateFeedbackErrata.lean` for why intermediate steps `t ∉ n ℕ` fail when `n ≥ 2`).
2. **(ii) Constraint satisfaction & practical exponential stability**:
   `x_t ∈ 𝕏` and `u_t ∈ 𝕌` for all `t ≥ 0`, and `J_L^*(x_{m n})` decays exponentially
   (`J_L^*(x_{m n}) ≤ ρ^m V_ROA + β(w_max)`) into the neighborhood `J_L^*(x_{m n}) ≤ β(w̄_max)`. -/
theorem state_feedback_mpc_guarantees
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hAB : Matrix.IsControllable A B)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N,
      xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    (hPE : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card n + 1)
      (N + 1 - (L + Fintype.card n + 1)))
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax) (huMax : 0 < uMax)
    (hkBar : Matrix.maxRowL1Norm K ≤ kBar)
    {V_ROA : ℝ} (hV : 0 < V_ROA) :
    ∃ (lamAlphaMin lamAlphaMax lamSigmaMin lamSigmaMax : ℝ),
      0 < lamAlphaMin ∧ lamAlphaMin ≤ lamAlphaMax ∧
      0 < lamSigmaMin ∧ lamSigmaMin ≤ lamSigmaMax ∧
      ∀ lamAlpha lamSigma : ℝ,
        lamAlphaMin ≤ lamAlpha → lamAlpha ≤ lamAlphaMax →
        lamSigmaMin ≤ lamSigma → lamSigma ≤ lamSigmaMax →
        ∃ (wBar cPeBar : ℝ) (beta : ℝ → ℝ),
          0 < wBar ∧ 0 < cPeBar ∧
          Continuous beta ∧ StrictMono beta ∧ beta 0 = 0 ∧ beta wBar ≤ V_ROA ∧
          ∀ (wMax : ℝ) (w_d w : ℕ → n → ℝ),
            let cPe := cPeConstant nu_d xHat_d L N
            let x_d := fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k
            let rhoA := canonicalPowerBound (preStabMatrix A B K)
            let dBar := canonicalDisturbanceBound (preStabMatrix A B K) wMax
            let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
            0 < wMax → wMax ≤ min wBar (cPeBar / cPe) →
            (∀ i < N, inDisturbanceBox wMax (w_d i)) →
            (∀ t : ℕ, inDisturbanceBox wMax (w t)) →
            ∀ x₀ : n → ℝ,
              (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x₀).Nonempty →
              optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
                cPe Gamma xMax uMax kBar x₀ ≤ V_ROA →
              ∃ (x : ℕ → n → ℝ) (z : ℕ → DecisionSF n m L (N + 1 - L)) (rho : ℝ),
                IsClosedLoopRunSF A B K Q R lamAlpha lamSigma wMax nu_d x_d N L
                  hdim (by omega) rhoA dBar cPe Gamma xMax uMax kBar x₀ w x z ∧
                0 ≤ rho ∧ rho < 1 ∧
                (∀ mStep : ℕ,
                  (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar
                    (x (mStep * Fintype.card n))).Nonempty) ∧
                (∀ t : ℕ,
                  inStateBox xMax (x t) ∧
                  inInputBox uMax (closedLoopInputSF K (by omega) hdim z x t)) ∧
                (∀ mStep : ℕ,
                  optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
                    cPe Gamma xMax uMax kBar (x (mStep * Fintype.card n)) ≤
                    rho ^ mStep * V_ROA + beta wMax ∧
                  beta wMax ≤ beta wBar) := by
  classical
  let dim := Fintype.card n
  let A_K := preStabMatrix A B K
  let rhoA := canonicalPowerBound A_K
  let dUnit := canonicalDisturbanceBound A_K 1
  let cPe := cPeConstant nu_d xHat_d L N
  have hL1 : 1 ≤ L := by omega
  have hPE_L : Matrix.IsColPersistentlyExciting nu_d (L + dim) (N + 1 - (L + dim)) :=
    hPE.mono_totalLength (by omega) (by omega) (by omega)
  have hcPe_pos : 0 < cPe := cPeConstant_pos_of_pe
    ((Matrix.isControllable_add_mul_iff K).mpr hAB) hdim hL1 (by omega)
    (fun k hk ↦ hxHat_d k (by omega)) hPE_L
  have hGamma_spec := Classical.choose_spec (exists_hasDeadbeatGain_of_isControllable K hAB)
  let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
  have hGamma_pos : 0 < Gamma := hGamma_spec.1
  obtain ⟨cQ, hcQ_pos, hQ_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hQ
  obtain ⟨cR, hcR_pos, hR_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hR
  obtain ⟨CQ, hCQ_nn, hCQ_entry⟩ := matrix_entry_bound_exists Q
  obtain ⟨CR, hCR_nn, hCR_entry⟩ := matrix_entry_bound_exists R
  have hkBar_nn : 0 ≤ kBar := le_trans (Matrix.maxRowL1Norm_nonneg K) hkBar
  have hrho_nn : ∀ k, 0 ≤ rhoA k := fun k ↦ Matrix.maxRowL1Norm_nonneg _
  have hdUnit_nn : ∀ k, 0 ≤ dUnit k :=
    (isDisturbanceBound_canonical A_K 1).nonneg zero_le_one
  obtain ⟨AU, AA, AS, AC, BU, BA, BS, BC,
    hAU, hAA, hAS, hAC, hBU, hBA, hBS, hBC, htight_bnd⟩ :=
    tightening_block_bounds dim N L hdim rhoA dUnit hrho_nn hdUnit_nn
      Gamma xMax kBar hGamma_pos.le hxMax.le hkBar_nn L
  obtain ⟨r0, C_upper, wBar0, cPeBar0, hr0_pos, hCupper_pos, hwBar0_pos, hcPeBar0_pos, hdb_all⟩ :=
    deadbeat_origin_upper_bound_sf hAB hQ hR hdim hdim_lt_L hLN hxHat_d hPE hxMax huMax hkBar
  refine ⟨1, 2, 1, 2, zero_lt_one, by norm_num, zero_lt_one, by norm_num, ?_⟩
  intro lamAlpha lamSigma hlaMin hlaMax hlsMin hlsMax
  let M_cols : ℕ := N + 1 - L
  have hM_pos : 0 < M_cols := by omega
  let C_alpha : ℝ := Real.sqrt ((M_cols : ℝ) * V_ROA / lamAlpha)
  let C_sigma : ℝ := Real.sqrt (V_ROA / lamSigma)
  have hCa_nn : 0 ≤ C_alpha := Real.sqrt_nonneg _
  have hCs_nn : 0 ≤ C_sigma := Real.sqrt_nonneg _
  let cAL : ℝ := cAlpha rhoA dUnit N L L
  let cSL : ℝ := cSigma rhoA L
  have hcAL_nn : 0 ≤ cAL := cAlpha_nonneg hrho_nn hdUnit_nn N L L
  have hcSL_nn : 0 ≤ cSL := cSigma_nonneg hrho_nn L
  let E_L : ℝ := cAL * C_alpha + cSL * C_sigma
  have hEL_nn : 0 ≤ E_L := by positivity
  let rhoMax : ℝ := (Finset.range (L + 1)).sum rhoA
  let bMax : ℝ := Matrix.maxRowL1Norm B + 1
  have hrhoMax_nn : 0 ≤ rhoMax := Finset.sum_nonneg fun k _ ↦ hrho_nn k
  have hbMax_pos : 0 < bMax := by have := Matrix.maxRowL1Norm_nonneg B; linarith
  let E_tail : ℝ := rhoMax * E_L + rhoMax * bMax * (Gamma * E_L)
  have hEtail_nn : 0 ≤ E_tail := by positivity
  let maxNuBound : ℝ := (L : ℝ) * (Fintype.card m : ℝ) * uMax + Gamma * E_L
  have hmaxNu_nn : 0 ≤ maxNuBound := by positivity
  let dN : ℝ := dUnit N
  let dd : ℝ := dUnit dim
  have hdN_nn : 0 ≤ dN := hdUnit_nn N
  have hdd_nn : 0 ≤ dd := hdUnit_nn dim
  let maxAlphaBound : ℝ := cPe * (maxNuBound + (dim : ℝ) * xMax + (dim : ℝ) * dd)
  have hmaxAlpha_nn : 0 ≤ maxAlphaBound := by positivity
  let maxSigmaBound : ℝ := dN * maxAlphaBound + dd
  have hmaxSigma_nn : 0 ≤ maxSigmaBound := by positivity
  let tailSlackX : ℝ := E_tail + AU * maxNuBound + AA * maxAlphaBound + AS * maxSigmaBound + 2 * AC
  let tailSlackU : ℝ :=
    Gamma * E_L + BU * maxNuBound + BA * maxAlphaBound + BS * maxSigmaBound + 2 * BC + kBar * E_tail
  have htailSX_nn : 0 ≤ tailSlackX := by positivity
  have htailSU_nn : 0 ≤ tailSlackU := by positivity
  let kappa : ℝ := min (1 / 2) (min (cQ / C_upper) (cQ * r0 ^ 2 / V_ROA))
  have hkappa_pos : 0 < kappa :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hkappa_le : kappa ≤ 1 / 2 := min_le_left _ _
  let rho : ℝ := 1 - kappa / 2
  have hrho_nonneg : 0 ≤ rho := by dsimp only [rho]; linarith only [hkappa_pos, hkappa_le]
  have hrho_lt_one : rho < 1 := by dsimp only [rho]; linarith only [hkappa_pos, hkappa_le]
  let cAmax : ℝ := (Finset.range (L + 1)).sum fun k ↦ cAlpha rhoA dUnit N L k
  let cSmax : ℝ := (Finset.range (L + 1)).sum fun k ↦ cSigma rhoA k
  have hcAmax_nn : 0 ≤ cAmax := Finset.sum_nonneg fun k _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L k
  have hcSmax_nn : 0 ≤ cSmax := Finset.sum_nonneg fun k _ ↦ cSigma_nonneg hrho_nn k
  let K_stage : ℝ := (L : ℝ) * ((dim : ℝ) ^ 2 * CQ)
  have hKstage_nn : 0 ≤ K_stage := by positivity
  let eps1 : ℝ := kappa / (8 * (K_stage * cAmax * xMax * ((N + 1 - L : ℕ) : ℝ) + 1))
  let eps2 : ℝ := kappa / (8 * (K_stage * cSmax * xMax + 1))
  have heps1_pos : 0 < eps1 := by positivity
  have heps2_pos : 0 < eps2 := by positivity
  let C_tail_coef : ℝ :=
    (dim : ℝ) * (2 * (Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 +
      2 * (dim : ℝ) ^ 2 * CQ * (rhoMax * (1 + bMax * Gamma)) ^ 2) *
      (cAL ^ 2 * (M_cols : ℝ) / lamAlpha + cSL ^ 2 / lamSigma)
  let C_reg_alpha : ℝ := lamAlpha * maxAlphaBound ^ 2
  let C_reg_sigma : ℝ := lamSigma * ((L + 1) * dim : ℝ) * maxSigmaBound ^ 2
  let C_err_sq : ℝ :=
    3 * K_stage * (cAmax ^ 2 * (M_cols : ℝ) * V_ROA / lamAlpha +
      cSmax ^ 2 * V_ROA / lamSigma + dd ^ 2)
  let C_young : ℝ :=
    K_stage * xMax * (cAmax * ((M_cols : ℝ) / eps1) + cSmax * (1 / eps2) + 2 * dd)
  let C_beta : ℝ := C_err_sq + C_young + C_reg_alpha + C_reg_sigma + 1
  have hCrega_nn : 0 ≤ C_reg_alpha := by positivity
  have hCregs_nn : 0 ≤ C_reg_sigma := by positivity
  have hCerr_nn : 0 ≤ C_err_sq := by positivity
  have hCyoung_nn : 0 ≤ C_young := by positivity
  have hCbeta_pos : 0 < C_beta := by positivity
  let betaSlope : ℝ := C_beta / (1 - rho) + 1
  have hbetaSlope_pos : 0 < betaSlope := by
    have h1 : 0 < 1 - rho := by linarith only [hrho_lt_one]
    positivity
  let b1 : ℝ := (xMax / (2 * (tailSlackX + 1))) ^ 2
  let b2 : ℝ := (uMax / (2 * (tailSlackU + 1))) ^ 2
  let b3 : ℝ := xMax / (4 * (AC + 1))
  let b4 : ℝ := uMax / (4 * (BC + 1))
  let b5 : ℝ := kappa / (8 * (C_tail_coef + 1))
  let b6 : ℝ := V_ROA / betaSlope
  let b7 : ℝ := 1 / (1 + cPe ^ 2)
  have hCtail_nn : 0 ≤ C_tail_coef := by
    have hla : 0 ≤ lamAlpha := by linarith only [hlaMin]
    have hls : 0 ≤ lamSigma := by linarith only [hlsMin]
    positivity
  have hb1_pos : 0 < b1 := by positivity
  have hb2_pos : 0 < b2 := by positivity
  have hb3_pos : 0 < b3 := by positivity
  have hb4_pos : 0 < b4 := by positivity
  have hb5_pos : 0 < b5 := by positivity
  have hb6_pos : 0 < b6 := by positivity
  have hb7_pos : 0 < b7 := by positivity
  let wBar : ℝ := min 1 (min wBar0 (min b1 (min b2 (min b3 (min b4 (min b5 (min b6 b7)))))))
  have hwBar_pos : 0 < wBar :=
    lt_min zero_lt_one (lt_min hwBar0_pos (lt_min hb1_pos (lt_min hb2_pos
      (lt_min hb3_pos (lt_min hb4_pos (lt_min hb5_pos (lt_min hb6_pos hb7_pos)))))))
  let cPeBar : ℝ := min 1 (min cPeBar0 (min b3 b4))
  have hcPeBar_pos : 0 < cPeBar :=
    lt_min zero_lt_one (lt_min hcPeBar0_pos (lt_min hb3_pos hb4_pos))
  have hwBar_le_wBar0 : wBar ≤ wBar0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcPeBar_le0 : cPeBar ≤ cPeBar0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hwBar_le_b6 : wBar ≤ b6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))))))
  have hbBar_V : betaSlope * wBar ≤ V_ROA := by
    calc
      betaSlope * wBar ≤ betaSlope * b6 := mul_le_mul_of_nonneg_left hwBar_le_b6 hbetaSlope_pos.le
      _ = V_ROA := mul_div_cancel₀ V_ROA hbetaSlope_pos.ne'
  let P : TunedParamsSF A B K Q R N L hdim xMax uMax kBar V_ROA :=
    { lamAlpha := lamAlpha, lamSigma := lamSigma,
      hlaMin := hlaMin, hlaMax := hlaMax, hlsMin := hlsMin, hlsMax := hlsMax,
      cQ := cQ, hcQ_pos := hcQ_pos, hQ_lb := hQ_lb,
      cR := cR, hcR_pos := hcR_pos, hR_lb := hR_lb,
      CQ := CQ, hCQ_nn := hCQ_nn, hCQ_entry := hCQ_entry,
      CR := CR, hCR_nn := hCR_nn, hCR_entry := hCR_entry,
      cPe := cPe, hcPe_pos := hcPe_pos,
      Gamma := Gamma, hGamma_pos := hGamma_pos, hGamma_spec := hGamma_spec,
      AU := AU, AA := AA, AS := AS, AC := AC, BU := BU, BA := BA, BS := BS, BC := BC,
      hAU := hAU, hAA := hAA, hAS := hAS, hAC := hAC,
      hBU := hBU, hBA := hBA, hBS := hBS, hBC := hBC,
      htight_bnd := fun wMax cPe' hw0 hw1 hcp0 hcp1 k hk ↦
        htight_bnd wMax cPe' hw0 hw1 hcp0 hcp1 k hk,
      r0 := r0, C_upper := C_upper, wBar0 := wBar0, cPeBar0 := cPeBar0,
      hr0_pos := hr0_pos, hCupper_pos := hCupper_pos,
      hwBar0_pos := hwBar0_pos, hcPeBar0_pos := hcPeBar0_pos,
      C_alpha := C_alpha, hC_alpha := rfl,
      C_sigma := C_sigma, hC_sigma := rfl,
      cAL := cAL, hcAL := rfl, cSL := cSL, hcSL := rfl,
      E_L := E_L, hE_L := rfl, rhoMax := rhoMax, hrhoMax := rfl, bMax := bMax, hbMax := rfl,
      E_tail := E_tail, hE_tail := rfl, maxNuBound := maxNuBound, hmaxNuBound := rfl,
      dN := dN, hdN := rfl, dd := dd, hdd := rfl,
      maxAlphaBound := maxAlphaBound, hmaxAlphaBound := rfl,
      maxSigmaBound := maxSigmaBound, hmaxSigmaBound := rfl,
      tailSlackX := tailSlackX, htailSlackX := rfl,
      tailSlackU := tailSlackU, htailSlackU := rfl,
      kappa := kappa, hkappa := rfl, hkappa_pos := hkappa_pos, hkappa_le := hkappa_le,
      rho := rho, hrho := rfl, cAmax := cAmax, hcAmax := rfl, cSmax := cSmax, hcSmax := rfl,
      K_stage := K_stage, hK_stage := rfl,
      eps1 := eps1, heps1 := rfl, eps2 := eps2, heps2 := rfl,
      C_tail_coef := C_tail_coef, hC_tail_coef := rfl,
      C_reg_alpha := C_reg_alpha, hC_reg_alpha := rfl,
      C_reg_sigma := C_reg_sigma, hC_reg_sigma := rfl,
      C_err_sq := C_err_sq, hC_err_sq := rfl,
      C_young := C_young, hC_young := rfl,
      C_beta := C_beta, hC_beta := rfl, betaSlope := betaSlope, hbetaSlope := rfl,
      b1 := b1, hb1 := rfl, b2 := b2, hb2 := rfl, b3 := b3, hb3 := rfl, b4 := b4, hb4 := rfl,
      b5 := b5, hb5 := rfl, b6 := b6, hb6 := rfl, b7 := b7, hb7 := rfl,
      wBar := wBar, hwBar := rfl, cPeBar := cPeBar, hcPeBar := rfl }
  exact state_feedback_mpc_guarantees_core hAB hQ hR hdim hdim_lt_L hLN hxHat_d hPE
    hxMax huMax hkBar hV P rfl rfl hwBar_pos hcPeBar_pos hbetaSlope_pos
    hwBar_le_wBar0 hcPeBar_le0 hbBar_V hrho_nonneg hrho_lt_one hdb_all

end Theorem1SF

/-- **Joint non-vacuity of ALL Section 3 / Theorem 1 standing hypotheses**:
on the Schur-stable (`A_K² = 0`) controllable 2-state system `(A = (1/2) • shiftMatrixFinTwo,
B = singleInputFinTwo, K = 0)` with `L = 4`, `N = 13`, `Q = I₂`, `R = I₁`, `x_max = u_max = 10`,
`k̄ = 0`, and `V_ROA = 1`, all standing hypotheses of `state_feedback_mpc_guarantees` hold
simultaneously and admit a non-zero initial state `x₀ ≠ 0` (`J_L^*(x₀) ≤ V_ROA`) within the
guaranteed closed-loop stability regime. -/
theorem sf_standing_hypotheses_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.shiftMatrixFinTwo
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 13
    let L : ℕ := 4
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 6 then 1 else 0
    let xHat_d : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory (preStabMatrix A B K) B 0 nu_d
    let xMax : ℝ := 10
    let uMax : ℝ := 10
    let kBar : ℝ := 0
    let V_ROA : ℝ := 1
    ∃ (hAB : Matrix.IsControllable A B)
      (_ : Q.PosDef) (_ : R.PosDef)
      (hdim : 0 < Fintype.card (Fin 2)) (_ : Fintype.card (Fin 2) < L)
      (_ : L + Fintype.card (Fin 2) + 1 ≤ N)
      (_ : ∀ k < N,
        xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
      (_ : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card (Fin 2) + 1)
        (N + 1 - (L + Fintype.card (Fin 2) + 1)))
      (_ : 0 < xMax) (_ : 0 < uMax)
      (_ : Matrix.maxRowL1Norm K ≤ kBar)
      (_ : 0 < V_ROA),
      ∃ (lamAlpha lamSigma wMax : ℝ) (w_d w : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ),
        let cPe := cPeConstant nu_d xHat_d L N
        let x_d := fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k
        let rhoA := canonicalPowerBound (preStabMatrix A B K)
        let dBar := canonicalDisturbanceBound (preStabMatrix A B K) wMax
        let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
        x₀ ≠ 0 ∧ 0 < wMax ∧
        (∀ i < N, inDisturbanceBox wMax (w_d i)) ∧
        (∀ t : ℕ, inDisturbanceBox wMax (w t)) ∧
        (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x₀).Nonempty ∧
        optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
          cPe Gamma xMax uMax kBar x₀ ≤ V_ROA := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.shiftMatrixFinTwo
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo
  let K : Matrix (Fin 1) (Fin 2) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let N : ℕ := 13
  let L : ℕ := 4
  let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 6 then 1 else 0
  let xHat_d : ℕ → Fin 2 → ℝ := Matrix.controlTrajectory (preStabMatrix A B K) B 0 nu_d
  let xMax : ℝ := 10
  let uMax : ℝ := 10
  let kBar : ℝ := 0
  let V_ROA : ℝ := 1
  have hAB : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
    have hx : x = (2 * x 0) • ((A ^ 1 * B) *ᵥ fun _ ↦ 1) + x 1 • (B *ᵥ fun _ ↦ 1) := by
      ext i; fin_cases i <;>
        simp [A, B, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.shiftMatrixFinTwo_apply, Matrix.singleInputFinTwo_apply]
      ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 _))
      (Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule A B _))
  have hPE7 : Matrix.IsColPersistentlyExciting nu_d 7 7 := by
    rw [Matrix.isColPersistentlyExciting_iff_mulVec_surjective]; intro y
    refine ⟨fun j ↦ y (⟨6 - j.1, by omega⟩, 0), ?_⟩
    ext ⟨i, r⟩; rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply,
      Finset.sum_eq_single (⟨6 - i.1, by omega⟩ : Fin 7)]
    · simp [nu_d, show i.1 + (6 - i.1) = 6 by omega, show 6 - (6 - i.1) = i.1 by omega]
    · intro j _ hj
      simp [nu_d, show i.1 + j.1 ≠ 6 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPE : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card (Fin 2) + 1)
      (N + 1 - (L + Fintype.card (Fin 2) + 1)) := hPE7
  have hkBar : Matrix.maxRowL1Norm K ≤ kBar := by
    simp [K, kBar]
  obtain ⟨lamAlphaMin, _, lamSigmaMin, _, hlaMin_pos, hlaMax, hlsMin_pos, hlsMax, hsf⟩ :=
    state_feedback_mpc_guarantees hAB Matrix.PosDef.one Matrix.PosDef.one (by decide) (by decide)
      (by decide) (xHat_d := xHat_d)
      (fun k _ ↦ Matrix.controlTrajectory_succ (preStabMatrix A B K) B 0 nu_d k) hPE
      (xMax := (10 : ℝ)) (uMax := (10 : ℝ)) (by norm_num) (by norm_num) hkBar
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨wBar, cPeBar, _, hwBar_pos, hcPeBar_pos, _⟩ :=
    hsf lamAlphaMin lamSigmaMin le_rfl hlaMax le_rfl hlsMax
  let A_K := preStabMatrix A B K
  let cPe := cPeConstant nu_d xHat_d L N
  let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
  have hcPe_pos : 0 < cPe := cPeConstant_pos_of_pe
    ((Matrix.isControllable_add_mul_iff K).mpr hAB) (by decide) (by decide) (by decide)
    (fun k _ ↦ Matrix.controlTrajectory_succ _ _ _ _ k)
    (hPE.mono_totalLength (by decide) (by decide) (by decide))
  have hGamma_pos : 0 < Gamma :=
    (Classical.choose_spec (exists_hasDeadbeatGain_of_isControllable K hAB)).1
  let wMax : ℝ := min (min wBar (cPeBar / cPe))
    (1 / (300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1)))
  have hwMax_pos : 0 < wMax :=
    lt_min (lt_min hwBar_pos (div_pos hcPeBar_pos hcPe_pos)) (by positivity)
  have hcg_pos : 0 < 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) := by positivity
  have hcg_lam_bd : 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) * wMax ≤ 1 := by
    calc 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) * wMax
        ≤ 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) *
            (1 / (300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hcg_pos.le
      _ = 1 := mul_div_cancel₀ 1 hcg_pos.ne'
  have hcg_bd : 300 * (cPe + 1) * (Gamma + 1) * wMax ≤ 1 := by
    calc 300 * (cPe + 1) * (Gamma + 1) * wMax
        = 300 * (cPe + 1) * (Gamma + 1) * 1 * wMax := by ring
      _ ≤ 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) * wMax := by
          gcongr; linarith only [hlaMin_pos]
      _ ≤ 1 := hcg_lam_bd
  have hw_tenth : wMax ≤ 1 / 300 := by
    have h2 : 300 * wMax ≤ 1 := by
      calc 300 * wMax = 300 * 1 * 1 * wMax := by ring
        _ ≤ 300 * (cPe + 1) * (Gamma + 1) * wMax := by
            gcongr <;> linarith only [hcPe_pos, hGamma_pos]
        _ ≤ 1 := hcg_bd
    linarith only [h2]
  have hlam_w : lamAlphaMin * wMax ≤ 1 / 300 := by
    have h1 : 300 * (lamAlphaMin * wMax) ≤ 1 := by
      calc 300 * (lamAlphaMin * wMax) = 300 * 1 * 1 * lamAlphaMin * wMax := by ring
        _ ≤ 300 * (cPe + 1) * (Gamma + 1) * (lamAlphaMin + 1) * wMax := by
            gcongr <;> linarith only [hcPe_pos, hGamma_pos, hlaMin_pos]
        _ ≤ 1 := hcg_lam_bd
    linarith only [h1]
  let rhoA := canonicalPowerBound A_K
  let dBar := canonicalDisturbanceBound A_K wMax
  have hAK_eq : A_K = (1 / 2 : ℝ) • Matrix.shiftMatrixFinTwo := by
    ext i j; simp [A_K, preStabMatrix_def, A, K]
  have hAK_sq : A_K ^ 2 = 0 := by
    rw [hAK_eq, smul_pow, sq Matrix.shiftMatrixFinTwo]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.shiftMatrixFinTwo_apply]
  have hrho0 : rhoA 0 = 1 := by
    dsimp only [rhoA]; rw [canonicalPowerBound_def, pow_zero]
    refine le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ by
      fin_cases i <;> simp [Matrix.rowL1Norm_def, Fin.sum_univ_two]⟩)
      (le_trans (by simp [Matrix.rowL1Norm_def, Fin.sum_univ_two])
        (Matrix.rowL1Norm_le_maxRowL1Norm _ 0))
  have hrho1 : rhoA 1 = 1 / 2 := by
    dsimp only [rhoA]; rw [canonicalPowerBound_def, pow_one, hAK_eq]
    refine le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨by norm_num, fun i ↦ by
      fin_cases i <;> simp [Matrix.rowL1Norm_def, Fin.sum_univ_two,
        Matrix.shiftMatrixFinTwo_apply]⟩)
      (le_trans (by simp [Matrix.rowL1Norm_def, Fin.sum_univ_two,
        Matrix.shiftMatrixFinTwo_apply])
        (Matrix.rowL1Norm_le_maxRowL1Norm _ 0))
  have hrho2 : ∀ k, 2 ≤ k → rhoA k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp only [rhoA]
    rw [canonicalPowerBound_def, pow_add, hAK_sq, mul_zero, Matrix.maxRowL1Norm_zero]
  have hd0 : dBar 0 = 0 := by simp [dBar, canonicalDisturbanceBound_def]
  have hd1 : dBar 1 = wMax := by
    have h1 : Matrix.maxRowL1Norm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := hrho0
    simp [dBar, canonicalDisturbanceBound_def, h1]
  have hd2 : ∀ k, 2 ≤ k → dBar k = (3 / 2) * wMax := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      change ∑ i ∈ Finset.range (0 + 2), rhoA (0 + 2 - 1 - i) * wMax = (3 / 2) * wMax
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [tsub_zero, tsub_self, hrho1, hrho0]
      ring
    | succ m ih =>
      change ∑ i ∈ Finset.range (m + 1 + 2), rhoA (m + 1 + 2 - 1 - i) * wMax = (3 / 2) * wMax
      have hsub : ∀ i ∈ Finset.range (m + 1 + 2),
          rhoA (m + 1 + 2 - 1 - i) * wMax = rhoA (m + 1 + 1 - i) * wMax := fun i _ ↦ by
        rw [show m + 1 + 2 - 1 - i = m + 1 + 1 - i by omega]
      rw [Finset.sum_congr rfl hsub, Finset.sum_range_succ', Nat.sub_zero, hrho2 _ (by omega),
        zero_mul, add_zero]
      have hsub' : ∀ i ∈ Finset.range (m + 2),
          rhoA (m + 1 + 1 - (i + 1)) * wMax = rhoA (m + 2 - 1 - i) * wMax := fun i _ ↦ by
        rw [show m + 1 + 1 - (i + 1) = m + 2 - 1 - i by omega]
      rw [Finset.sum_congr rfl hsub']; exact ih (by omega)
  have ha_le : ∀ k : Fin 4, aAlpha (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
      xMax k.1 ≤ 4 * wMax ∧ aC (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
      xMax k.1 ≤ 1 := by
    have hca : ∀ j, 2 ≤ j → cAlpha rhoA dBar N L j = (3 / 2) * wMax := fun j hj ↦ by
      simp [cAlpha_def, N, L, hrho2 j hj, hd2 (9 + j) (by omega)]
    have hca0 : cAlpha rhoA dBar N L 0 = 3 * wMax := by
      simp [cAlpha_def, N, L, hrho0, hd2 9 (by decide)]; ring
    have hca1 : cAlpha rhoA dBar N L 1 = (9 / 4) * wMax := by
      simp [cAlpha_def, N, L, hrho1, hd2 9 (by decide), hd2 10 (by decide)]; ring
    have hcs0 : cSigma rhoA 0 = 2 := by simp [cSigma_def, hrho0]; norm_num
    have hcs1 : cSigma rhoA 1 = 3 / 2 := by simp [cSigma_def, hrho1]; norm_num
    have hcgw : 0 ≤ cPe * Gamma * wMax := by positivity
    have hcw : 0 ≤ cPe * wMax := by positivity
    have hgw : 0 ≤ Gamma * wMax := by positivity
    have hsq : cPe * Gamma * wMax * wMax ≤ cPe * Gamma * wMax := by
      nlinarith only [hw_tenth, hcgw]
    intro k; fin_cases k
    · have ht := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 0) (by decide)
      simp only [aAlpha_def, aC_def, ht, hca0, hd0]; constructor <;> linarith only [hwMax_pos]
    · have ht := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 1) (by decide)
      simp only [aAlpha_def, aC_def, ht, hca1, hd1]
      constructor <;> linarith only [hwMax_pos, hw_tenth]
    · have ht := stateTighteningTuple_add_dim (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax 0
      rw [stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 0) (by decide)] at ht
      change (stateTighteningTuple (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
          xMax (0 + Fintype.card (Fin 2))).2.1 ≤ 4 * wMax ∧
        (stateTighteningTuple (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
          xMax (0 + Fintype.card (Fin 2))).2.2.2 ≤ 1
      rw [ht]
      simp only [Fintype.card_fin, zero_add, hca0, hcs0, hd0, hd2 2 le_rfl, hd2 13 (by decide),
        hca 4 (by decide), hca 2 le_rfl, N, L, xMax, Nat.cast_ofNat]
      constructor <;> nlinarith only [hcg_bd, hsq, hcw, hgw, hwMax_pos]
    · have ht := stateTighteningTuple_add_dim (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax 1
      rw [stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 1) (by decide)] at ht
      change (stateTighteningTuple (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
          xMax (1 + Fintype.card (Fin 2))).2.1 ≤ 4 * wMax ∧
        (stateTighteningTuple (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma
          xMax (1 + Fintype.card (Fin 2))).2.2.2 ≤ 1
      rw [ht]
      simp only [Fintype.card_fin, hca1, hcs1, hd1, hd2 2 le_rfl, hd2 13 (by decide),
        hca 4 (by decide), hca 3 (by decide), zero_add, N, L, xMax, Nat.cast_ofNat]
      constructor <;> nlinarith only [hcg_bd, hsq, hcw, hgw, hwMax_pos]
  let s : ℝ := min (1 / 2) (1 / (4 * (lamAlphaMin + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_half : s ≤ 1 / 2 := min_le_left _ _
  let x₀ : Fin 2 → ℝ := ![s, 0]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp [x₀] at h0; linarith only [hs_pos, h0]
  let alpha₀ : Fin (N + 1 - L) → ℝ := Pi.single ⟨8, by decide⟩ (2 * s)
  let xBar₀ : Fin (L + 1) → Fin 2 → ℝ := fun k ↦ if k.1 = 0 then ![s, 0] else 0
  let z₀ : DecisionSF (Fin 2) (Fin 1) L (N + 1 - L) := (alpha₀, 0, 0, xBar₀)
  have hxHat_vals : (∀ k ≤ 6, xHat_d k = 0) ∧ xHat_d 7 = ![0, 1] ∧
      xHat_d 8 = ![1 / 2, 0] ∧ (∀ m, xHat_d (9 + m) = 0) := by
    have hnu0 : ∀ k, k ≠ 6 → nu_d k = 0 := fun k hk ↦ by ext; simp [nu_d, hk]
    have h06 : ∀ k ≤ 6, xHat_d k = 0 := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show xHat_d (k + 1) = A_K *ᵥ xHat_d k + B *ᵥ nu_d k from
          Matrix.controlTrajectory_succ _ _ _ _ k, ih (by omega), hnu0 k (by omega)]; simp
    have h7 : xHat_d 7 = ![0, 1] := by
      rw [show xHat_d 7 = A_K *ᵥ xHat_d 6 + B *ᵥ nu_d 6 from
        Matrix.controlTrajectory_succ _ _ _ _ 6, h06 6 le_rfl]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, B, Matrix.singleInputFinTwo_apply, nu_d]
    have h8 : xHat_d 8 = ![1 / 2, 0] := by
      rw [show xHat_d 8 = A_K *ᵥ xHat_d 7 + B *ᵥ nu_d 7 from
        Matrix.controlTrajectory_succ _ _ _ _ 7, h7]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, hAK_eq, B, Matrix.shiftMatrixFinTwo_apply,
          Matrix.singleInputFinTwo_apply, nu_d]
    have h9 : xHat_d 9 = 0 := by
      rw [show xHat_d 9 = A_K *ᵥ xHat_d 8 + B *ᵥ nu_d 8 from
        Matrix.controlTrajectory_succ _ _ _ _ 8, h8]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, hAK_eq, B, Matrix.shiftMatrixFinTwo_apply,
          Matrix.singleInputFinTwo_apply, nu_d]
    refine ⟨h06, h7, h8, fun m ↦ ?_⟩
    induction m with
    | zero => simpa using h9
    | succ m ih =>
      rw [show 9 + (m + 1) = (9 + m) + 1 by omega,
        show xHat_d ((9 + m) + 1) = A_K *ᵥ xHat_d (9 + m) + B *ᵥ nu_d (9 + m) from
          Matrix.controlTrajectory_succ _ _ _ _ (9 + m), ih, hnu0 (9 + m) (by omega)]; simp
  have hx8_add : ∀ m : ℕ, xHat_d (m + 8) = if m = 0 then ![1 / 2, 0] else 0 := fun m ↦ by
    cases m with
    | zero => simp [hxHat_vals.2.2.1]
    | succ m =>
      rw [show m + 1 + 8 = 9 + m by omega, hxHat_vals.2.2.2 m]; simp
  have hsum_a0 : (∑ j : Fin (N + 1 - L), |alpha₀ j|) = 2 * s := by
    dsimp [N, L, alpha₀]; rw [Finset.sum_eq_single ⟨8, by decide⟩
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (b : ℕ) ≠ 8 from
        fun h ↦ hb (Fin.ext h)))]; simp) (by simp)]
    simp [abs_of_pos (by linarith only [hs_pos] : 0 < 2 * s)]
  have hb_zero : ∀ dim (hdim : 0 < dim) (k : ℕ),
      inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax 0 k = (0, 0, 0, 0) :=
    fun dim hdim k ↦ by
      induction k using Nat.strong_induction_on with | ind k ih =>
      by_cases hk : k < dim
      · rw [inputTighteningTuple_of_lt hdim rhoA dBar cPe Gamma xMax 0 hk]; simp
      · rw [← Nat.sub_add_cancel (Nat.not_lt.mp hk), inputTighteningTuple_add_dim,
          ih _ (Nat.sub_lt (by omega) hdim)]; simp
  have hfeas₀ : IsFeasibleSF nu_d xHat_d K N L (by decide) rhoA dBar cPe Gamma
      xMax uMax kBar x₀ z₀ := by
    refine ⟨fun k r ↦ ?_, fun k i ↦ ?_, rfl, ?_, fun k ↦ ?_, fun k ↦ by
        simp [bU_def, bAlpha_def, bSigma_def, bC_def, hb_zero _ _ k.1, z₀, K, uMax, kBar]⟩
    · rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply]; dsimp [z₀, alpha₀, N, L]
      rw [Finset.sum_eq_single ⟨8, by decide⟩ (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (j : ℕ) ≠ 8 from
          fun h ↦ hj (Fin.ext h))), mul_zero]) (by simp)]
      simp [nu_d, show k.1 + 8 ≠ 6 by omega]
    · dsimp [z₀, alpha₀, N, L, xBar₀]; rw [Matrix.colBlockHankel_mulVec_apply,
        Finset.sum_eq_single ⟨8, by decide⟩ (fun j _ hj ↦ by
          rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (j : ℕ) ≠ 8 from
            fun h ↦ hj (Fin.ext h))), mul_zero]) (by simp)]
      rw [hx8_add k.1]; split_ifs with hk0
      · fin_cases i <;> simp
      · simp
    · ext i; fin_cases i <;> simp [z₀, xBar₀, L]
    · have hxb : ‖z₀.2.2.2 k.castSucc‖ ≤ 1 / 2 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
        dsimp [z₀, xBar₀]; split_ifs
        · fin_cases i <;> simp [abs_of_pos hs_pos]; linarith only [hs_half]
        · simp
      have haa : aAlpha (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma xMax k.1 *
          (∑ j : Fin (N + 1 - L), |z₀.1 j|) ≤ 4 * wMax := by
        rw [show z₀.1 = alpha₀ from rfl, hsum_a0]
        calc aAlpha (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma xMax k.1 * (2 * s)
            ≤ (4 * wMax) * 1 :=
              mul_le_mul (ha_le k).1 (by linarith only [hs_half]) (by positivity) (by positivity)
          _ = 4 * wMax := mul_one _
      have hac : aC (Fintype.card (Fin 2)) N L (by decide) rhoA dBar cPe Gamma xMax k.1 ≤ 1 :=
        (ha_le k).2
      have hsu : (∑ j : Fin L, ∑ r : Fin 1, |z₀.2.2.1 j r|) = 0 := by simp [z₀]
      simp only [hsu, show z₀.2.1 = 0 from rfl, norm_zero, mul_zero, add_zero]
      linarith only [hxb, haa, hac, hw_tenth]
  have hfeas_eq : ∀ h1 h2,
      feasibleSetSF nu_d (fun k ↦ xHat_d k + cumulatedDisturbance A_K 0 k) K N L
        h1 rhoA dBar cPe Gamma xMax uMax kBar x₀ =
      feasibleSetSF nu_d xHat_d K N L h2 rhoA dBar cPe Gamma xMax uMax kBar x₀ := fun _ _ ↦ by
    simp [cumulatedDisturbance_def]
  have hval_le : optimalValueSF Q R lamAlphaMin lamSigmaMin wMax nu_d
      (fun k ↦ xHat_d k + cumulatedDisturbance A_K 0 k) K N L (by decide) rhoA dBar
      cPe Gamma xMax uMax kBar x₀ ≤ V_ROA := by
    rw [optimalValueSF_def, hfeas_eq _ (by decide)]
    have hBdd : BddBelow (objectiveSF Q R lamAlphaMin lamSigmaMin wMax ''
        feasibleSetSF nu_d xHat_d K N L (by decide) rhoA dBar cPe Gamma xMax uMax kBar x₀) :=
      ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ objectiveSF_nonneg Matrix.PosDef.one Matrix.PosDef.one
        hlaMin_pos.le hlsMin_pos.le hwMax_pos z⟩
    have ha_sq : (∑ j : Fin (N + 1 - L), (alpha₀ j) ^ 2) = 4 * s ^ 2 := by
      dsimp [alpha₀]; rw [Finset.sum_eq_single ⟨8, by decide⟩
        (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (b : ℕ) ≠ 8 from
          fun h ↦ hb (Fin.ext h)))]; simp) (by simp)]
      have hsingle : (Pi.single ⟨8, by decide⟩ (2 * s) : Fin (N + 1 - L) → ℝ)
          ⟨8, by decide⟩ = 2 * s := Pi.single_eq_same _ _
      rw [hsingle]; ring
    have hstage_sum : (∑ k : Fin L, stageCostSF Q R (z₀.2.2.1 k) (z₀.2.2.2 k.castSucc)) =
        s ^ 2 := by
      dsimp [L, z₀, stageCostSF_def, Q, R, xBar₀]; rw [Fin.sum_univ_four]
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hobj_le : objectiveSF Q R lamAlphaMin lamSigmaMin wMax z₀ ≤ 1 := by
      have hsig0 : (∑ k : Fin (L + 1), ∑ i : Fin 2, (z₀.2.1 k i) ^ 2) = 0 := by simp [z₀]
      rw [objectiveSF_def, hstage_sum, ha_sq, hsig0, mul_zero, add_zero]
      have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs_pos, hs_half]
      have hla_w : lamAlphaMin * wMax * (4 * s ^ 2) ≤ 1 / 4 := by
        nlinarith only [hlam_w, hs2, hs_pos]
      linarith only [hs2, hla_w]
    exact le_trans (csInf_le hBdd ⟨z₀, hfeas₀, rfl⟩) hobj_le
  refine ⟨hAB, Matrix.PosDef.one, Matrix.PosDef.one, by decide, by decide, by decide,
    fun k _ ↦ Matrix.controlTrajectory_succ _ _ _ _ k, hPE, by norm_num, by norm_num, hkBar,
    by norm_num, lamAlphaMin, lamSigmaMin, wMax, 0, 0, x₀, hx₀_ne, hwMax_pos,
    fun _ _ ↦ (inDisturbanceBox_iff).mpr (by simpa using hwMax_pos.le),
    fun _ ↦ (inDisturbanceBox_iff).mpr (by simpa using hwMax_pos.le), ?_, hval_le⟩
  rw [hfeas_eq _ (by decide)]; exact ⟨z₀, hfeas₀⟩

end Papers.arxiv_2203_07055
