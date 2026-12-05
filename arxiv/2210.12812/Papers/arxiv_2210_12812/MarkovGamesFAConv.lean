module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesFABridge

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform-Split FA Convergence of Two-Timescale Optimistic NPG for Markov Games

Formalization of the uniform-split function-approximation Markov-game convergence theory in
Appendix E.2 of Pattathil, Zhang, and Ozdaglar, *Symmetric (Optimistic) Natural Policy Gradient
for Multi-agent Learning with Parameter Convergence* (`arXiv:2210.12812v1`), building on the
inner-loop FA bridge in `MarkovGamesFABridge.lean` (see `MarkovGamesFAHetConv.lean` for the
state-varying active-action generalization `Appendix.tex` lines 1505–1716):

* Heterogeneous-action optimal regularized value and Q-matrix bounds (`mgFAOptValue_mem_Icc_het`,
  `mgFAOptQ_mem_Icc_het`) without requiring `|A| = |B|`.
* Uniform-split two-timescale FA ONPG (`FAMGONPGState`, `faMGONPGIter`), Q-box invariance and
  contraction (`faMGONPG_Q_bound_and_err`), FA parameter error decomposition
  (`thm_Markov_game_convergence_func_decomp`), global and per-state parameter convergence
  (`thm_Markov_game_convergence_func_uniform`), and unregularized `ε`-in-class NE reduction
  (`cor_MG_relation_unreg_func_uniform`).

## Source correspondence

`Appendix.tex` (Appendix E.2: `\label{ass:phi_mg}`) and
`Markov.tex`.

## Formalization Notes

* Under linear function approximation `Φ_s = [M_s | 0]`, parameter convergence necessarily
  depends on the feature left-inverse norm `[(M_sᵀ)⁻¹ | 0] P̃_s`
  (`erratum_fa_matrix_missing_feature_scale`), and squaring `θ*_Q` yields `1 / τ²` sensitivity
  (`erratum_markov_param_sensitivity_tau_sq`).
* `thm_Markov_game_convergence_func_uniform` incorporates the exact feature-inverse Frobenius
  constant `F` and `1 / τ²` sensitivity scaling, and handles unequal action cardinalities
  `|A| ≠ |B|`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

section UniformFAMG

/-- Optimal regularized FA value bounds for general (possibly unequal-cardinality) action spaces
`D₁ ⊕ R₁` and `D₂ ⊕ R₂` with `|D₁ ⊕ R₁| ≤ n` and `|D₂ ⊕ R₂| ≤ n`. -/
theorem mgFAOptValue_mem_Icc_het {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Nonempty R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    [Nonempty R₂] (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) (hA : Fintype.card (D₁ ⊕ R₁) ≤ n) (hB : Fintype.card (D₂ ⊕ R₂) ≤ n) (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    a0 ≤ mgFAOptValue G τ s ∧ mgFAOptValue G τ s ≤ 1 / (1 - G.γ) + b0 ∧
      -(τ * Real.log (n : ℝ) / (1 - G.γ)) ≤ mgFAOptValue G τ s ∧
      mgFAOptValue G τ s ≤ (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro shiftAB a0 b0
  have h1γ := G.one_sub_gamma_pos
  obtain ⟨_, _, ha_lo, hb_hi, ha_step, hb_step, _⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ n hA hB
  have hc := contractingWith_mgFABellmanOp G hτ
  have hfp : mgFAOptValue G τ = hc.fixedPoint (mgFABellmanOp G τ) :=
    (mgFAOptValue_unique G hτ hc.fixedPoint_isFixedPt).symm
  let V_lo : S → ℝ := fun _ ↦ a0
  let V_hi : S → ℝ := fun _ ↦ 1 / (1 - G.γ) + b0
  have hV_lo : V_lo ≤ mgFABellmanOp G τ V_lo := fun s' ↦ by
    have hQ_Icc : ∀ a b, G.γ * a0 ≤ mgQMat G V_lo s' a b ∧
        mgQMat G V_lo s' a b ≤ 1 + G.γ * a0 := fun a b ↦ by
      rw [mgQMat_apply]
      have hsum : ∑ s'' : S, (G.trans s' a b s'').toReal * V_lo s'' = a0 := by
        simp only [V_lo, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hsum]
      exact ⟨by linarith only [G.reward_nonneg s' a b], by linarith only [G.reward_le_one s' a b]⟩
    have hP_Icc : ∀ a b, G.γ * a0 ≤ mgFAProjQ (mgQMat G V_lo s') a b ∧
        mgFAProjQ (mgQMat G V_lo s') a b ≤ 1 + G.γ * a0 := fun a b ↦
      mgFAProjQ_mem_Icc (fun a' b' ↦ (hQ_Icc a' b').1) (fun a' b' ↦ (hQ_Icc a' b').2) a b
    have hval := (entrRegMatrixValue_mem_Icc_het (mgFAProjQ (mgQMat G V_lo s')) hτ
      (fun a b ↦ (hP_Icc a b).1) (fun a b ↦ (hP_Icc a b).2)).1
    exact ha_step.trans hval
  have hV_hi : mgFABellmanOp G τ V_hi ≤ V_hi := fun s' ↦ by
    have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
    have hQ_Icc : ∀ a b, G.γ * (1 / (1 - G.γ) + b0) ≤ mgQMat G V_hi s' a b ∧
        mgQMat G V_hi s' a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦ by
      rw [mgQMat_apply]
      have hsum : ∑ s'' : S, (G.trans s' a b s'').toReal * V_hi s'' = 1 / (1 - G.γ) + b0 := by
        simp only [V_hi, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hsum]
      exact ⟨by linarith only [G.reward_nonneg s' a b],
        by linarith only [G.reward_le_one s' a b, h1_id]⟩
    have hP_Icc : ∀ a b, G.γ * (1 / (1 - G.γ) + b0) ≤ mgFAProjQ (mgQMat G V_hi s') a b ∧
        mgFAProjQ (mgQMat G V_hi s') a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦
      mgFAProjQ_mem_Icc (fun a' b' ↦ (hQ_Icc a' b').1) (fun a' b' ↦ (hQ_Icc a' b').2) a b
    have hval := (entrRegMatrixValue_mem_Icc_het (mgFAProjQ (mgQMat G V_hi s')) hτ
      (fun a b ↦ (hP_Icc a b).1) (fun a b ↦ (hP_Icc a b).2)).2
    exact hval.trans (by linarith only [hb_step])
  have hlo : a0 ≤ mgFAOptValue G τ s := by
    rw [hfp]; exact mgLe_fixedPoint_of_mono hc (mgFABellmanOp_mono G hτ) hV_lo s
  have hhi : mgFAOptValue G τ s ≤ 1 / (1 - G.γ) + b0 := by
    rw [hfp]; exact mgFixedPoint_le_of_mono hc (mgFABellmanOp_mono G hτ) hV_hi s
  have hadd : 1 / (1 - G.γ) + τ * Real.log (n : ℝ) / (1 - G.γ) =
      (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by ring
  exact ⟨hlo, hhi, ha_lo.trans hlo, hhi.trans (by linarith only [hb_hi, hadd])⟩

/-- Optimal regularized FA `Q`-matrix bounds for heterogeneous action spaces `D₁ ⊕ R₁` and
`D₂ ⊕ R₂` with `|D₁ ⊕ R₁| ≤ n` and `|D₂ ⊕ R₂| ≤ n`. -/
theorem mgFAOptQ_mem_Icc_het {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Nonempty R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    [Nonempty R₂] (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) (hA : Fintype.card (D₁ ⊕ R₁) ≤ n) (hB : Fintype.card (D₂ ⊕ R₂) ≤ n)
    (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    (∀ a b, G.γ * a0 ≤ mgFAOptQ G τ s a b ∧ mgFAOptQ G τ s a b ≤ 1 / (1 - G.γ) + G.γ * b0) ∧
      ‖mgFAOptQ G τ s‖ ≤ (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro shiftAB a0 b0
  have h1γ := G.one_sub_gamma_pos
  have hn1 : 1 ≤ n := (Nat.succ_le_of_lt (Fintype.card_pos (α := D₁ ⊕ R₁))).trans hA
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  obtain ⟨ha0, hb0, ha_lo, hb_hi, _, _, _⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ n hA hB
  have h1_id : 1 + G.γ * (1 / (1 - G.γ)) = 1 / (1 - G.γ) := by field_simp [h1γ.ne']; ring
  have hIcc : ∀ a b, G.γ * a0 ≤ mgFAOptQ G τ s a b ∧
      mgFAOptQ G τ s a b ≤ 1 / (1 - G.γ) + G.γ * b0 := fun a b ↦ by
    rw [mgFAOptQ_def, mgQMat_apply]
    have hlo_sum : a0 ≤ ∑ s' : S, (G.trans s a b s').toReal * mgFAOptValue G τ s' :=
      calc a0 = ∑ s' : S, (G.trans s a b s').toReal * a0 := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ ≤ ∑ s' : S, (G.trans s a b s').toReal * mgFAOptValue G τ s' :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (mgFAOptValue_mem_Icc_het G hτ n hA hB s').1 ENNReal.toReal_nonneg
    have hhi_sum : ∑ s' : S, (G.trans s a b s').toReal * mgFAOptValue G τ s' ≤
        1 / (1 - G.γ) + b0 :=
      calc ∑ s' : S, (G.trans s a b s').toReal * mgFAOptValue G τ s'
          ≤ ∑ s' : S, (G.trans s a b s').toReal * (1 / (1 - G.γ) + b0) :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (mgFAOptValue_mem_Icc_het G hτ n hA hB s').2.1 ENNReal.toReal_nonneg
        _ = 1 / (1 - G.γ) + b0 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hmul_lo := mul_le_mul_of_nonneg_left hlo_sum G.hγ_nonneg
    have hmul_hi := mul_le_mul_of_nonneg_left hhi_sum G.hγ_nonneg
    exact ⟨by linarith only [G.reward_nonneg s a b, hmul_lo],
      by linarith only [G.reward_le_one s a b, hmul_hi, h1_id]⟩
  refine ⟨hIcc, norm_matrix_le_of_Icc (by positivity) fun a b ↦ ?_⟩
  have hga : -(τ * Real.log (n : ℝ) / (1 - G.γ)) ≤ G.γ * a0 := by
    have h1 : a0 ≤ G.γ * a0 := by nlinarith only [ha0, G.hγ_lt_one]
    linarith only [ha_lo, h1]
  have hgb : G.γ * b0 ≤ τ * Real.log (n : ℝ) / (1 - G.γ) := by
    have h1 : G.γ * b0 ≤ b0 := by nlinarith only [hb0, G.hγ_lt_one]
    linarith only [hb_hi, h1]
  have h1pos : 0 ≤ 1 / (1 - G.γ) := div_nonneg zero_le_one h1γ.le
  have heq : 1 / (1 - G.γ) + τ * Real.log (n : ℝ) / (1 - G.γ) =
      (1 + τ * Real.log (n : ℝ)) / (1 - G.γ) := by ring
  exact ⟨by linarith only [(hIcc a b).1, hga, h1pos, heq],
    by linarith only [(hIcc a b).2, hgb, heq]⟩

/-- Outer-loop state `(Q, θ, ν, V)` of two-timescale FA ONPG for uniform-split Markov games. -/
structure FAMGONPGState (S D₁ R₁ D₂ R₂ : Type*) where
  /-- Current state-action Q-value matrix table `Q_t : S → Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ`. -/
  Q : S → Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ
  /-- Latest inner-loop Player 1 parameters `θ : S → D₁ → ℝ`. -/
  θ : S → D₁ → ℝ
  /-- Latest inner-loop Player 2 parameters `ν : S → D₂ → ℝ`. -/
  ν : S → D₂ → ℝ
  /-- Latest inner-loop state-value estimate `V : S → ℝ`. -/
  V : S → ℝ

/-- One outer iteration of uniform-split two-timescale FA ONPG: solve each state matrix `st.Q s`
with `T_inner` inner steps of Algorithm 2 (`onpgFAIter`) initialized at `(0, 0)`, evaluate
the regularized stage payoff `V' s`, and update `Q' = mgQMat G V'`. -/
@[expose] noncomputable def faMGONPGStep {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner : ℕ)
    (st : FAMGONPGState S D₁ R₁ D₂ R₂) : FAMGONPGState S D₁ R₁ D₂ R₂ :=
  let θ' : S → D₁ → ℝ :=
    fun s ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) (st.Q s) η τ 0 0 T_inner).θ
  let ν' : S → D₂ → ℝ :=
    fun s ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) (st.Q s) η τ 0 0 T_inner).ν
  let V' : S → ℝ := fun s ↦ entrRegMatrixPayoff (st.Q s) τ
    (logLinearPolicy (R := R₁) (M₁ s) (θ' s)) (logLinearPolicy (R := R₂) (M₂ s) (ν' s))
  ⟨mgQMat G V', θ', ν', V'⟩

/-- Definitional equality for `faMGONPGStep`. -/
theorem faMGONPGStep_def {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner : ℕ)
    (st : FAMGONPGState S D₁ R₁ D₂ R₂) :
    faMGONPGStep M₁ M₂ G τ η T_inner st =
      let θ' : S → D₁ → ℝ :=
        fun s ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) (st.Q s) η τ 0 0 T_inner).θ
      let ν' : S → D₂ → ℝ :=
        fun s ↦ (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) (st.Q s) η τ 0 0 T_inner).ν
      let V' : S → ℝ := fun s ↦ entrRegMatrixPayoff (st.Q s) τ
        (logLinearPolicy (R := R₁) (M₁ s) (θ' s)) (logLinearPolicy (R := R₂) (M₂ s) (ν' s))
      ⟨mgQMat G V', θ', ν', V'⟩ := rfl

/-- Outer-loop iterates of uniform-split two-timescale FA ONPG initialized at `Q_0 = 0`. -/
@[expose] noncomputable def faMGONPGIter {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner : ℕ) :
    ℕ → FAMGONPGState S D₁ R₁ D₂ R₂
  | 0 => ⟨0, 0, 0, 0⟩
  | t + 1 => faMGONPGStep M₁ M₂ G τ η T_inner (faMGONPGIter M₁ M₂ G τ η T_inner t)

/-- Player 1 parameter iterate output after `T_inner` inner FA ONPG steps on `Q_t`. -/
@[expose] noncomputable def faMGONPGTheta {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner t : ℕ) :
    S → D₁ → ℝ :=
  (faMGONPGIter M₁ M₂ G τ η T_inner (t + 1)).θ

/-- Player 2 parameter iterate output after `T_inner` inner FA ONPG steps on `Q_t`. -/
@[expose] noncomputable def faMGONPGNu {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner t : ℕ) :
    S → D₂ → ℝ :=
  (faMGONPGIter M₁ M₂ G τ η T_inner (t + 1)).ν

/-- Initial state of `faMGONPGIter`. -/
@[simp] theorem faMGONPGIter_zero {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner : ℕ) :
    faMGONPGIter M₁ M₂ G τ η T_inner 0 = ⟨0, 0, 0, 0⟩ := rfl

/-- Step relation for `faMGONPGIter`. -/
theorem faMGONPGIter_succ {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner k : ℕ) :
    faMGONPGIter M₁ M₂ G τ η T_inner (k + 1) =
      faMGONPGStep M₁ M₂ G τ η T_inner (faMGONPGIter M₁ M₂ G τ η T_inner k) := rfl

/-- Evaluation formula for `faMGONPGTheta`. -/
theorem faMGONPGTheta_apply {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner t : ℕ) (s : S) :
    faMGONPGTheta M₁ M₂ G τ η T_inner t s =
      (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s)
        ((faMGONPGIter M₁ M₂ G τ η T_inner t).Q s) η τ 0 0 T_inner).θ := rfl

/-- Evaluation formula for `faMGONPGNu`. -/
theorem faMGONPGNu_apply {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner t : ℕ) (s : S) :
    faMGONPGNu M₁ M₂ G τ η T_inner t s =
      (onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s)
        ((faMGONPGIter M₁ M₂ G τ η T_inner t).Q s) η τ 0 0 T_inner).ν := rfl

/-- Evaluation formula for the `V` field of `faMGONPGIter` at step `k + 1`. -/
theorem faMGONPGIter_succ_V {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner k : ℕ) (s : S) :
    (faMGONPGIter M₁ M₂ G τ η T_inner (k + 1)).V s =
      entrRegMatrixPayoff ((faMGONPGIter M₁ M₂ G τ η T_inner k).Q s) τ
        (logLinearPolicy (R := R₁) (M₁ s) (faMGONPGTheta M₁ M₂ G τ η T_inner k s))
        (logLinearPolicy (R := R₂) (M₂ s) (faMGONPGNu M₁ M₂ G τ η T_inner k s)) := rfl

/-- Evaluation formula for the `Q` field of `faMGONPGIter` at step `k + 1`. -/
theorem faMGONPGIter_succ_Q {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁] [DecidableEq D₁]
    [Fintype R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) (τ η : ℝ) (T_inner k : ℕ) :
    (faMGONPGIter M₁ M₂ G τ η T_inner (k + 1)).Q =
      mgQMat G (faMGONPGIter M₁ M₂ G τ η T_inner (k + 1)).V := rfl

/-- **Inductive Q-box invariant and contraction under linear FA**: if inner FA ONPG solves every
stage matrix in the shifted box `[γ * a₀ - δ, 1 / (1 - γ) + γ * b₀ + δ]` to value accuracy
`ε_v ≤ (1 - γ) * δ`, then every outer iterate `Q_t` remains in the shifted box and satisfies
`‖Q_t s - Q*_τ s‖ ≤ γ^t * U_opt + γ * ε_v / (1 - γ)`. -/
theorem faMGONPG_Q_bound_and_err {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Fintype D₁]
    [DecidableEq D₁] [Fintype R₁] [Nonempty R₁] [Fintype D₂] [DecidableEq D₂] [Fintype R₂]
    [Nonempty R₂] (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ η δ ε_v : ℝ} (hτ0 : 0 < τ)
    (hδ0 : 0 ≤ δ) (hεv0 : 0 ≤ ε_v) (hεv_le : ε_v ≤ (1 - G.γ) * δ)
    (n : ℕ) (hA : Fintype.card (D₁ ⊕ R₁) ≤ n) (hB : Fintype.card (D₂ ⊕ R₂) ≤ n) (T_inner : ℕ)
    (hinner : ∀ (s : S) (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ),
      let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
      let a0 := min 0 (shiftAB / (1 - G.γ))
      let b0 := max 0 (shiftAB / (1 - G.γ))
      (∀ a b, G.γ * a0 - δ ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ) →
      let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) Q η τ 0 0 T_inner
      |entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) (M₁ s) sT.θ)
          (logLinearPolicy (R := R₂) (M₂ s) sT.ν) -
        entrRegMatrixValue (mgFAProjQ Q) τ| ≤ ε_v)
    (t : ℕ) (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    let U_opt := (1 + τ * Real.log (n : ℝ)) / (1 - G.γ)
    (∀ a b, G.γ * a0 - δ ≤ (faMGONPGIter M₁ M₂ G τ η T_inner t).Q s a b ∧
        (faMGONPGIter M₁ M₂ G τ η T_inner t).Q s a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ) ∧
      ‖(faMGONPGIter M₁ M₂ G τ η T_inner t).Q s - mgFAOptQ G τ s‖ ≤
        G.γ ^ t * U_opt + G.γ * ε_v / (1 - G.γ) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro shiftAB a0 b0 U_opt
  have h1γ := G.one_sub_gamma_pos
  obtain ⟨ha0, hb0, _, _, ha_step, hb_step, _⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ0.le n hA hB
  suffices h : ∀ k : ℕ,
      (∀ s' a b, G.γ * a0 - δ ≤ (faMGONPGIter M₁ M₂ G τ η T_inner k).Q s' a b ∧
          (faMGONPGIter M₁ M₂ G τ η T_inner k).Q s' a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ) ∧
        (∀ s', ‖(faMGONPGIter M₁ M₂ G τ η T_inner k).Q s' - mgFAOptQ G τ s'‖ ≤
          G.γ ^ k * U_opt + G.γ * ε_v / (1 - G.γ)) from
    ⟨(h t).1 s, (h t).2 s⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun s' a b ↦ ?_, fun s' ↦ ?_⟩
    · simp only [faMGONPGIter_zero, Pi.zero_apply, Matrix.zero_apply]
      have hga0 : G.γ * a0 ≤ 0 := by nlinarith only [G.hγ_nonneg, ha0]
      have hgb0 : 0 ≤ G.γ * b0 := by nlinarith only [G.hγ_nonneg, hb0]
      exact ⟨by linarith only [hga0, hδ0],
        add_nonneg (add_nonneg (div_nonneg zero_le_one h1γ.le) hgb0) hδ0⟩
    · simp only [faMGONPGIter_zero, Pi.zero_apply, zero_sub, norm_neg, pow_zero, one_mul]
      have hQopt := (mgFAOptQ_mem_Icc_het G hτ0.le n hA hB s').2
      have hnn : 0 ≤ G.γ * ε_v / (1 - G.γ) := div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le
      linarith only [hQopt, hnn]
  | succ k ih =>
    obtain ⟨hQ_box, hQ_err⟩ := ih
    set st := faMGONPGIter M₁ M₂ G τ η T_inner k
    set V' : S → ℝ := (faMGONPGIter M₁ M₂ G τ η T_inner (k + 1)).V
    have hV'_err : ∀ s', |V' s' - entrRegMatrixValue (mgFAProjQ (st.Q s')) τ| ≤ ε_v :=
      fun s' ↦ hinner s' (st.Q s') (hQ_box s')
    have hV'_box : ∀ s', G.γ * a0 - δ + shiftAB - ε_v ≤ V' s' ∧
        V' s' ≤ 1 / (1 - G.γ) + G.γ * b0 + δ + shiftAB + ε_v := fun s' ↦ by
      have hP : ∀ a b, G.γ * a0 - δ ≤ mgFAProjQ (st.Q s') a b ∧
          mgFAProjQ (st.Q s') a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ := fun a b ↦
        mgFAProjQ_mem_Icc (fun a' b' ↦ (hQ_box s' a' b').1)
          (fun a' b' ↦ (hQ_box s' a' b').2) a b
      have hval := entrRegMatrixValue_mem_Icc_het (mgFAProjQ (st.Q s')) hτ0.le
        (fun a b ↦ (hP a b).1) (fun a b ↦ (hP a b).2)
      have habs := abs_le.mp (hV'_err s')
      exact ⟨by linarith only [hval.1, habs.1], by linarith only [hval.2, habs.2]⟩
    refine ⟨fun s' a b ↦ mgQMat_mem_shifted_box G hεv0 hεv_le ha_step hb_step hV'_box s' a b,
      fun s' ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := D₁ ⊕ R₁))).trans hA
    have hUopt_nn : 0 ≤ U_opt := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      dsimp only [U_opt]; positivity
    have hεQ_nn : 0 ≤ G.γ ^ k * U_opt + G.γ * ε_v / (1 - G.γ) :=
      add_nonneg (mul_nonneg (pow_nonneg G.hγ_nonneg k) hUopt_nn)
        (div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le)
    have hcon := norm_mgQMat_sub_mgFAOptQ_le G hτ0.le st.Q V' hεv0 hεQ_nn hV'_err hQ_err s'
    exact hcon.trans_eq (by rw [pow_succ]; field_simp [h1γ.ne']; ring)

/-- **FA parameter error decomposition (repaired `1 / τ²` and feature-inverse `F` scaling)**:
for any state `s`, the parameter error splits into the inner optimization error and the
feature-scaled `(F / τ²)`-Lipschitz equilibrium sensitivity term. -/
theorem thm_Markov_game_convergence_func_decomp {S D₁ R₁ D₂ R₂ : Type*}
    [Fintype S] [Fintype D₁] [DecidableEq D₁] [Fintype R₁] [Nonempty R₁]
    [Fintype D₂] [DecidableEq D₂] [Fintype R₂] [Nonempty R₂]
    (M₁ : S → Matrix D₁ D₁ ℝ) (M₂ : S → Matrix D₂ D₂ ℝ)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ F : ℝ} (hτ : 0 < τ)
    (hF₁ : ∀ s, matrixFrobSq (leftInvBlock (R := R₁) (M₁ s) * pTildeMatrix D₁ R₁) ≤ F)
    (hF₂ : ∀ s, matrixFrobSq (leftInvBlock (R := R₂) (M₂ s) * pTildeMatrix D₂ R₂) ≤ F)
    (Q : S → Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) (θ : S → D₁ → ℝ) (ν : S → D₂ → ℝ) (s : S) :
    let zS := entrRegMatrixSaddle (mgFAProjQ (Q s)) τ
    l2NormSq (θ s - mgFAOptTheta M₁ G τ s) ≤
        2 * l2NormSq (θ s - onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2) +
          (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) ∧
      l2NormSq (ν s - mgFAOptNu M₂ G τ s) ≤
        2 * l2NormSq (ν s - onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1) +
          (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) := by
  intro zS
  set zOpt := entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ
  let L₁ := leftInvBlock (R := R₁) (M₁ s) * pTildeMatrix D₁ R₁
  let L₂ := leftInvBlock (R := R₂) (M₂ s) * pTildeMatrix D₂ R₂
  have hF_nn : 0 ≤ F := (matrixFrobSq_nonneg L₁).trans (hF₁ s)
  obtain ⟨hsθ, hsν⟩ := l2NormSq_onpgFALimit_sub_le (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s)
    (Q s) (mgFAOptQ G τ s) hτ
  have hoptθ : mgFAOptTheta M₁ G τ s =
      onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (mgFAOptQ G τ s) τ zOpt.2 := by
    rw [mgFAOptTheta_def, (mgFAOptPolicy_eq_saddle G hτ s).2]
  have hoptν : mgFAOptNu M₂ G τ s =
      onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (mgFAOptQ G τ s) τ zOpt.1 := by
    rw [mgFAOptNu_def, (mgFAOptPolicy_eq_saddle G hτ s).1]
  have hL₁_diff : matrixFrobSq (L₁ * (Q s - mgFAOptQ G τ s)) ≤
      F * matrixFrobSq (Q s - mgFAOptQ G τ s) :=
    (matrixFrobSq_mul_le L₁ _).trans (mul_le_mul_of_nonneg_right (hF₁ s) (matrixFrobSq_nonneg _))
  have hL₁_opt : matrixFrobSq (L₁ * mgFAOptQ G τ s) ≤ F * matrixFrobSq (mgFAOptQ G τ s) :=
    (matrixFrobSq_mul_le L₁ _).trans (mul_le_mul_of_nonneg_right (hF₁ s) (matrixFrobSq_nonneg _))
  have hL₂_diff : matrixFrobSq (L₂ * (Q s - mgFAOptQ G τ s)ᵀ) ≤
      F * matrixFrobSq (Q s - mgFAOptQ G τ s) := by
    have h := (matrixFrobSq_mul_le L₂ (Q s - mgFAOptQ G τ s)ᵀ).trans
      (mul_le_mul_of_nonneg_right (hF₂ s) (matrixFrobSq_nonneg _))
    rwa [matrixFrobSq_transpose] at h
  have hL₂_opt : matrixFrobSq (L₂ * (mgFAOptQ G τ s)ᵀ) ≤ F * matrixFrobSq (mgFAOptQ G τ s) := by
    have h := (matrixFrobSq_mul_le L₂ (mgFAOptQ G τ s)ᵀ).trans
      (mul_le_mul_of_nonneg_right (hF₂ s) (matrixFrobSq_nonneg _))
    rwa [matrixFrobSq_transpose] at h
  have hsθ' : l2NormSq (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2 -
        mgFAOptTheta M₁ G τ s) ≤
      (2 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
        matrixFrobSq (Q s - mgFAOptQ G τ s) := by
    rw [hoptθ]
    refine hsθ.trans ?_
    have h1 : matrixFrobSq (L₁ * (Q s - mgFAOptQ G τ s)) +
          (4 / τ ^ 2) * matrixFrobSq (L₁ * mgFAOptQ G τ s) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) ≤
        F * matrixFrobSq (Q s - mgFAOptQ G τ s) +
          (4 / τ ^ 2) * (F * matrixFrobSq (mgFAOptQ G τ s)) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) :=
      add_le_add hL₁_diff (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL₁_opt (by positivity)) (matrixFrobSq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hsν' : l2NormSq (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1 -
        mgFAOptNu M₂ G τ s) ≤
      (2 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
        matrixFrobSq (Q s - mgFAOptQ G τ s) := by
    rw [hoptν]
    refine hsν.trans ?_
    have h1 : matrixFrobSq (L₂ * (Q s - mgFAOptQ G τ s)ᵀ) +
          (4 / τ ^ 2) * matrixFrobSq (L₂ * (mgFAOptQ G τ s)ᵀ) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) ≤
        F * matrixFrobSq (Q s - mgFAOptQ G τ s) +
          (4 / τ ^ 2) * (F * matrixFrobSq (mgFAOptQ G τ s)) *
            matrixFrobSq (Q s - mgFAOptQ G τ s) :=
      add_le_add hL₂_diff (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL₂_opt (by positivity)) (matrixFrobSq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have hsp : θ s - mgFAOptTheta M₁ G τ s =
        (θ s - onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2) +
          (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2 -
            mgFAOptTheta M₁ G τ s) := by abel
    rw [hsp]
    have htri := l2NormSq_add_le_two
      (θ s - onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2)
      (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2 - mgFAOptTheta M₁ G τ s)
    have hmul : 2 * l2NormSq (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) (Q s) τ zS.2 -
          mgFAOptTheta M₁ G τ s) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
          matrixFrobSq (Q s - mgFAOptQ G τ s) :=
      (mul_le_mul_of_nonneg_left hsθ' zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]
  · have hsp : ν s - mgFAOptNu M₂ G τ s =
        (ν s - onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1) +
          (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1 - mgFAOptNu M₂ G τ s) := by
      abel
    rw [hsp]
    have htri := l2NormSq_add_le_two
      (ν s - onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1)
      (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1 - mgFAOptNu M₂ G τ s)
    have hmul : 2 * l2NormSq (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) (Q s) τ zS.1 -
          mgFAOptNu M₂ G τ s) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
          matrixFrobSq (Q s - mgFAOptQ G τ s) :=
      (mul_le_mul_of_nonneg_left hsν' zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]

/-- **Uniform-split FA Markov game convergence (`thm:Markov_game_convergence_func`, uniform-action
form, `Appendix.tex` lines 1562–1576)**: under invertible per-state feature blocks `M₁ s`, `M₂ s`
with left-inverse squared Frobenius bound `max ‖[(M₁(s)ᵀ)⁻¹ | 0] P̃₁‖_F²
‖[(M₂(s)ᵀ)⁻¹ | 0] P̃₂‖_F² ≤ F` (`1 ≤ F`), `0 < τ ≤ 1`, `ε > 0`, and exact stepsize
`η = mgONPGStepsize G.γ τ n`, explicit logarithmic iteration thresholds `T_in` and `T_out`
yield `‖Q_{t_out} s - Q*_τ s‖ ≤ ε` for all `s`, global `ℓ²` parameter errors
`∑ s, ‖θ_{t_out} s - θ*_τ s‖₂² ≤ ε²` and `∑ s, ‖ν_{t_out} s - ν*_τ s‖₂² ≤ ε²`, and per-state
`max { l2Dist θ, l2Dist ν } ≤ ε`. -/
theorem thm_Markov_game_convergence_func_uniform {S D₁ R₁ D₂ R₂ : Type*} [Fintype S] [Nonempty S]
    [Fintype D₁] [DecidableEq D₁] [Fintype R₁] [Nonempty R₁]
    [Fintype D₂] [DecidableEq D₂] [Fintype R₂] [Nonempty R₂]
    {M₁ : S → Matrix D₁ D₁ ℝ} {M₂ : S → Matrix D₂ D₂ ℝ}
    (hM₁ : ∀ s, IsUnit (M₁ s).det) (hM₂ : ∀ s, IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂)) {τ F ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hF1 : 1 ≤ F) (hε : 0 < ε)
    (hF₁ : ∀ s, matrixFrobSq (leftInvBlock (R := R₁) (M₁ s) * pTildeMatrix D₁ R₁) ≤ F)
    (hF₂ : ∀ s, matrixFrobSq (leftInvBlock (R := R₂) (M₂ s) * pTildeMatrix D₂ R₂) ≤ F) :
    let n_card := max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂))
    let n : ℝ := (n_card : ℝ)
    let S_card : ℝ := (Fintype.card S : ℝ)
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))
    let B_val := U * (4 + 17 * L)
    let B_param := F * (Fintype.card (D₁ ⊕ R₁) : ℝ) * (Fintype.card (D₂ ⊕ R₂) : ℝ) *
      ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let M_sens := 3 * S_card * n * F / τ * (1 + 2 * n * U_opt / τ)
    let ε_Q := ε / M_sens
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (4 * S_card * B_param / ε ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (2 / (η * τ)) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        (∀ s, ‖(faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s - mgFAOptQ G τ s‖ ≤ ε) ∧
        (∑ s, l2NormSq (faMGONPGTheta M₁ M₂ G τ η t_in t_out s - mgFAOptTheta M₁ G τ s) ≤
          ε ^ 2) ∧
        (∑ s, l2NormSq (faMGONPGNu M₁ M₂ G τ η t_in t_out s - mgFAOptNu M₂ G τ s) ≤ ε ^ 2) ∧
        (∀ s, max (l2Dist (faMGONPGTheta M₁ M₂ G τ η t_in t_out s) (mgFAOptTheta M₁ G τ s))
            (l2Dist (faMGONPGNu M₁ M₂ G τ η t_in t_out s) (mgFAOptNu M₂ G τ s)) ≤ ε) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro n_card n S_card η U_opt U L B_val B_param M_sens ε_Q ε_v R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hA_le : Fintype.card (D₁ ⊕ R₁) ≤ n_card := le_max_left _ _
  have hB_le : Fintype.card (D₂ ⊕ R₂) ≤ n_card := le_max_right _ _
  have hn_card1 : 1 ≤ n_card := (Nat.succ_le_of_lt (Fintype.card_pos (α := D₁ ⊕ R₁))).trans hA_le
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_card1
  have hS1 : (1 : ℝ) ≤ S_card := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hUopt_nn : 0 ≤ U_opt := by dsimp only [U_opt]; positivity
  have hL_nn : 0 ≤ L := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₁ ⊕ R₁)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₂ ⊕ R₂)))
  have hBv_nn : 0 ≤ B_val := by dsimp only [B_val, U]; positivity
  have hF0 : 0 ≤ F := zero_le_one.trans hF1
  have hBp_nn : 0 ≤ B_param := by dsimp only [B_param, U]; positivity
  obtain ⟨hMs_ge1, hsens_raw⟩ := mgSens_term_le_fa hS1 hn1 hUopt_nn hτ0 hτ1 hF1 hε
  have hεQ_pos : 0 < ε_Q := div_pos hε (lt_of_lt_of_le zero_lt_one hMs_ge1)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  let M_half := 1 / (2 * (1 - G.γ)) + (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) + τ / 2
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + M_half) ≤ 1 ∧ 4 * η * M_half ≤ 1 :=
    mgONPGStepsize_valid_shift G.hγ_nonneg G.hγ_lt_one hτ0 hτ1 hn_card1 (half_pos hτ0).le le_rfl
  have hM_nn : 0 ≤ M_half := by dsimp only [M_half]; have := G.hγ_nonneg; positivity
  have hM_le_U : M_half ≤ U := by
    have h1 : 1 / (2 * (1 - G.γ)) ≤ 1 / (1 - G.γ) :=
      (div_le_div_iff₀ (by positivity) h1γ).mpr (by linarith only [h1γ])
    have h2 : (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) ≤ τ * Real.log n / (1 - G.γ) := by
      have hnn : 0 ≤ τ * Real.log n / (1 - G.γ) := by positivity
      have hle : G.γ / 2 ≤ 1 := by linarith only [G.hγ_lt_one]
      exact mul_le_of_le_one_left hnn hle
    have heq : 1 / (1 - G.γ) + τ * Real.log n / (1 - G.γ) + τ / 2 = U := by
      dsimp only [U, U_opt]; ring
    dsimp only [M_half]; linarith only [h1, h2, heq]
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by nlinarith only [hstep1, hM_nn, hη0]
  obtain ⟨_, _, _, _, _, _, hba_diff⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ0.le n_card hA_le hB_le
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1,
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  obtain ⟨ht_in1, hge_in⟩ := mgGe_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := mgGe_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := mgDecay_of_ge_max_log_left hητ_pos hητ_le (sq_nonneg B_val)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_param := mgDecay_of_ge_max_log_right hητ_pos hητ_le (by positivity)
    (sq_pos_of_pos hε) hge_in
  let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
  let a0 := min 0 (shiftAB / (1 - G.γ))
  let b0 := max 0 (shiftAB / (1 - G.γ))
  obtain ⟨ha0, hb0, ha_lo, hb_hi, _, _, _⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ0.le n_card hA_le hB_le
  have hhalf_le : (1 / (1 - G.γ) + G.γ * b0 + τ / 2 - (G.γ * a0 - τ / 2)) / 2 ≤ M_half := by
    have hmul : (G.γ / 2) * (b0 - a0) ≤ (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) :=
      mul_le_mul_of_nonneg_left hba_diff (div_nonneg G.hγ_nonneg zero_le_two)
    have heq : (1 / (1 - G.γ) + G.γ * b0 + τ / 2 - (G.γ * a0 - τ / 2)) / 2 =
        1 / (2 * (1 - G.γ)) + (G.γ / 2) * (b0 - a0) + τ / 2 := by
      field_simp [h1γ.ne']; ring
    dsimp only [M_half]
    have heq2 : 1 / (2 * (1 - G.γ)) + G.γ / 2 * (τ * Real.log n / (1 - G.γ)) + τ / 2 =
        1 / (2 * (1 - G.γ)) + (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) + τ / 2 := rfl
    linarith only [heq, hmul, heq2]
  have hbox_norm : ∀ Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ,
      (∀ a b, G.γ * a0 - τ / 2 ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2) →
      ‖Q‖ ≤ U := fun Q hQ ↦
    norm_matrix_le_of_Icc (hM_nn.trans hM_le_U) fun a b ↦ by
      have hga : -(τ * Real.log n / (1 - G.γ)) ≤ G.γ * a0 := by
        have : a0 ≤ G.γ * a0 := by nlinarith only [ha0, G.hγ_lt_one]
        linarith only [ha_lo, this]
      have hgb : G.γ * b0 ≤ τ * Real.log n / (1 - G.γ) := by
        have : G.γ * b0 ≤ b0 := by nlinarith only [hb0, G.hγ_lt_one]
        linarith only [hb_hi, this]
      have h1nn : 0 ≤ 1 / (1 - G.γ) := div_nonneg zero_le_one h1γ.le
      have heq : 1 / (1 - G.γ) + τ * Real.log n / (1 - G.γ) + τ / 2 = U := by
        dsimp only [U, U_opt]; ring
      exact ⟨by linarith only [(hQ a b).1, hga, h1nn, heq],
        by linarith only [(hQ a b).2, hgb, heq]⟩
  have hinner_val : ∀ (s : S) (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ),
      (∀ a b, G.γ * a0 - τ / 2 ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2) →
      let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) Q η τ 0 0 t_in
      |entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) (M₁ s) sT.θ)
          (logLinearPolicy (R := R₂) (M₂ s) sT.ν) -
        entrRegMatrixValue (mgFAProjQ Q) τ| ≤ ε_v := by
    intro s Q hQ
    have hu := (fa_inner_value_and_param_uniform_bound (hM₁ s) (hM₂ s) Q hτ0 hη0 hM_nn
      hM_le_U hF0 hQ hhalf_le (hbox_norm Q hQ) (hF₁ s) (hF₂ s) hstep1 hstep2 (t_in - 1)).1
    rw [ht_in_eq] at hu
    exact hu.trans (mgSqrt_mul_le_of_sq (pow_nonneg (by linarith only [hητ_le]) _) hBv_nn
      hεv_pos.le hdec_val)
  have hQ_all := fun s ↦ faMGONPG_Q_bound_and_err M₁ M₂ G hτ0 (half_pos hτ0).le hεv_pos.le
    (min_le_left _ _) n_card hA_le hB_le t_in hinner_val t_out s
  have hQ_err_εQ : ∀ s, ‖(faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s - mgFAOptQ G τ s‖ ≤ ε_Q :=
    fun s ↦ mgQErr_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hUopt_nn hεQ_pos hεv_pos
      (min_le_right _ _) hge_out (hQ_all s).2
  have hsens_state : ∀ s,
      (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) *
        matrixFrobSq ((faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s - mgFAOptQ G τ s) ≤
      ε ^ 2 / (2 * S_card) := fun s ↦ by
    have hQopt_norm := (mgFAOptQ_mem_Icc_het G hτ0.le n_card hA_le hB_le s).2
    have hA_real : (Fintype.card (D₁ ⊕ R₁) : ℝ) ≤ n := by
      simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hA_le
    have hB_real : (Fintype.card (D₂ ⊕ R₂) : ℝ) ≤ n := by
      simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hB_le
    have hcard_mul : (Fintype.card (D₁ ⊕ R₁) : ℝ) * (Fintype.card (D₂ ⊕ R₂) : ℝ) ≤ n ^ 2 := by
      have := mul_le_mul hA_real hB_real (Nat.cast_nonneg _) (le_trans zero_le_one hn1)
      linarith only [this, show n * n = n ^ 2 by ring]
    have hFopt : matrixFrobSq (mgFAOptQ G τ s) ≤ n ^ 2 * U_opt ^ 2 :=
      (matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul hcard_mul
        (pow_le_pow_left₀ (norm_nonneg _) hQopt_norm 2) (sq_nonneg _) (sq_nonneg n))
    have hFdiff : matrixFrobSq ((faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s - mgFAOptQ G τ s) ≤
        n ^ 2 * ε_Q ^ 2 :=
      (matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul hcard_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hQ_err_εQ s) 2) (sq_nonneg _) (sq_nonneg n))
    have hfac : (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAOptQ G τ s)) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * (n ^ 2 * U_opt ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFopt (by positivity)))
        (by positivity)
    exact (mul_le_mul hfac hFdiff (matrixFrobSq_nonneg _) (by positivity)).trans hsens_raw
  have hinner_state : ∀ s,
      let zS := entrRegMatrixSaddle (mgFAProjQ ((faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s)) τ
      l2NormSq (faMGONPGTheta M₁ M₂ G τ η t_in t_out s -
          onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s)
            ((faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s) τ zS.2) ≤ ε ^ 2 / (4 * S_card) ∧
      l2NormSq (faMGONPGNu M₁ M₂ G τ η t_in t_out s -
          onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s)
            ((faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s) τ zS.1) ≤ ε ^ 2 / (4 * S_card) :=
    fun s ↦ by
      set Q := (faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s
      set zS := entrRegMatrixSaddle (mgFAProjQ Q) τ
      have hu := (fa_inner_value_and_param_uniform_bound (hM₁ s) (hM₂ s) Q hτ0 hη0 hM_nn
        hM_le_U hF0 (hQ_all s).1 hhalf_le (hbox_norm Q (hQ_all s).1) (hF₁ s) (hF₂ s)
        hstep1 hstep2 (t_in - 1)).2.2
      rw [ht_in_eq] at hu
      have hbd : (1 - η * τ / 2) ^ (t_in - 1) * B_param ≤ ε ^ 2 / (4 * S_card) :=
        (le_div_iff₀ (by positivity : 0 < 4 * S_card)).mpr (by linarith only [hdec_param])
      rw [faMGONPGTheta_apply, faMGONPGNu_apply]
      exact ⟨by linarith only [hu, hbd, l2NormSq_nonneg ((onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s)
          (M₂ s) Q η τ 0 0 t_in).ν - onpgFALimitNu (R₁ := R₁) (R₂ := R₂) (M₂ s) Q τ zS.1)],
        by linarith only [hu, hbd, l2NormSq_nonneg ((onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s)
          (M₂ s) Q η τ 0 0 t_in).θ - onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) (M₁ s) Q τ zS.2)]⟩
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := lt_of_lt_of_le zero_lt_one hS1
  have hsum_θ := sum_l2NormSq_le_of_decomp hS_pos
    (fun s ↦ (thm_Markov_game_convergence_func_decomp M₁ M₂ G hτ0 hF₁ hF₂
      (faMGONPGIter M₁ M₂ G τ η t_in t_out).Q
      (faMGONPGTheta M₁ M₂ G τ η t_in t_out) (faMGONPGNu M₁ M₂ G τ η t_in t_out) s).1)
    (fun s ↦ (hinner_state s).1) hsens_state
  have hsum_ν := sum_l2NormSq_le_of_decomp hS_pos
    (fun s ↦ (thm_Markov_game_convergence_func_decomp M₁ M₂ G hτ0 hF₁ hF₂
      (faMGONPGIter M₁ M₂ G τ η t_in t_out).Q
      (faMGONPGTheta M₁ M₂ G τ η t_in t_out) (faMGONPGNu M₁ M₂ G τ η t_in t_out) s).2)
    (fun s ↦ (hinner_state s).2) hsens_state
  exact ⟨fun s ↦ (hQ_err_εQ s).trans (div_le_self hε.le hMs_ge1), hsum_θ, hsum_ν,
    fun s ↦ max_le (l2Dist_le_of_sum_l2NormSq_le hε.le hsum_θ s)
      (l2Dist_le_of_sum_l2NormSq_le hε.le hsum_ν s)⟩

/-- **Unregularized `ε`-in-class NE corollary for uniform-split FA ONPG**: setting
`τ = min 1 ((1 - γ) * ε / (4 * log n))` and `η = mgONPGStepsize G.γ τ n` (`n = max |A| |B| ≥ 2`),
explicit logarithmic iteration thresholds guarantee `IsFAInClassEpsNashMG M₁ M₂ G 0 ε`. -/
theorem cor_MG_relation_unreg_func_uniform {S D₁ R₁ D₂ R₂ : Type*} [Fintype S]
    [Fintype D₁] [DecidableEq D₁] [Fintype R₁] [Nonempty R₁]
    [Fintype D₂] [DecidableEq D₂] [Fintype R₂] [Nonempty R₂]
    {M₁ : S → Matrix D₁ D₁ ℝ} {M₂ : S → Matrix D₂ D₂ ℝ}
    (hM₁ : ∀ s, IsUnit (M₁ s).det) (hM₂ : ∀ s, IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S (D₁ ⊕ R₁) (D₂ ⊕ R₂))
    (hcard : 2 ≤ max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂)))
    {ε : ℝ} (hε : 0 < ε) :
    let n_card := max (Fintype.card (D₁ ⊕ R₁)) (Fintype.card (D₂ ⊕ R₂))
    let n : ℝ := (n_card : ℝ)
    let τ := min 1 ((1 - G.γ) * ε / (4 * Real.log n))
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card (D₁ ⊕ R₁)) + Real.log (Fintype.card (D₂ ⊕ R₂))
    let ε_Q := τ * (1 - G.γ) ^ 2 * ε / 24
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let B_val := U * (4 + 17 * L)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (2 * L / ((1 - G.γ) ^ 2 * ε / 12) ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (4 / (1 - G.γ)) * (max 1 (4 * Real.log n / ((1 - G.γ) * ε)) +
        Real.log n + 1) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        IsFAInClassEpsNashMG M₁ M₂ G 0 ε
          (faMGONPGTheta M₁ M₂ G τ η t_in t_out) (faMGONPGNu M₁ M₂ G τ η t_in t_out) := by
  have : Nonempty (D₁ ⊕ R₁) := ⟨Sum.inr (Classical.arbitrary R₁)⟩
  have : Nonempty (D₂ ⊕ R₂) := ⟨Sum.inr (Classical.arbitrary R₂)⟩
  intro n_card n τ η U_opt U L ε_Q ε_v B_val R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hA_le : Fintype.card (D₁ ⊕ R₁) ≤ n_card := le_max_left _ _
  have hB_le : Fintype.card (D₂ ⊕ R₂) ≤ n_card := le_max_right _ _
  have hn_gt1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hcard)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hτ0 : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hUopt_nn : 0 ≤ U_opt := by dsimp only [U_opt]; positivity
  have hL_nn : 0 ≤ L := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₁ ⊕ R₁)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := D₂ ⊕ R₂)))
  have hBv_nn : 0 ≤ B_val := by dsimp only [B_val, U]; positivity
  have hεQ_pos : 0 < ε_Q := by dsimp only [ε_Q]; positivity
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  let M_half := 1 / (2 * (1 - G.γ)) + (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) + τ / 2
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + M_half) ≤ 1 ∧ 4 * η * M_half ≤ 1 :=
    mgONPGStepsize_valid_shift G.hγ_nonneg G.hγ_lt_one hτ0 hτ1
      ((Nat.succ_le_of_lt (Fintype.card_pos (α := D₁ ⊕ R₁))).trans hA_le) (half_pos hτ0).le le_rfl
  have hM_nn : 0 ≤ M_half := by dsimp only [M_half]; have := G.hγ_nonneg; positivity
  have hM_le_U : M_half ≤ U := by
    have h1 : 1 / (2 * (1 - G.γ)) ≤ 1 / (1 - G.γ) :=
      (div_le_div_iff₀ (by positivity) h1γ).mpr (by linarith only [h1γ])
    have h2 : (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) ≤ τ * Real.log n / (1 - G.γ) := by
      exact mul_le_of_le_one_left (by positivity) (by linarith only [G.hγ_lt_one])
    have heq : 1 / (1 - G.γ) + τ * Real.log n / (1 - G.γ) + τ / 2 = U := by
      dsimp only [U, U_opt]; ring
    dsimp only [M_half]; linarith only [h1, h2, heq]
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by nlinarith only [hstep1, hM_nn, hη0]
  have h2_div := two_div_mgONPGStepsize_mul_tau_le G.hγ_nonneg G.hγ_lt_one hε hcard
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1, ?_,
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  · have h1 := mgNatCeil_add_one_le (mul_nonneg (by positivity)
      (Real.log_nonneg (le_max_left (1 : ℝ) R_in)) : 0 ≤ x_in)
    have h2 := mul_le_mul_of_nonneg_right h2_div (Real.log_nonneg (le_max_left (1 : ℝ) R_in))
    linarith only [h1, h2]
  obtain ⟨ht_in1, hge_in⟩ := mgGe_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := mgGe_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := mgDecay_of_ge_max_log_left hητ_pos hητ_le (sq_nonneg B_val)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_kl := mgDecay_of_ge_max_log_right hητ_pos hητ_le (by positivity) (by positivity) hge_in
  let shiftAB := τ * (Real.log (Fintype.card (D₂ ⊕ R₂)) - Real.log (Fintype.card (D₁ ⊕ R₁)))
  let a0 := min 0 (shiftAB / (1 - G.γ))
  let b0 := max 0 (shiftAB / (1 - G.γ))
  obtain ⟨ha0, hb0, ha_lo, hb_hi, _, _, hba_diff⟩ :=
    mgHetShift_bounds (A := D₁ ⊕ R₁) (B := D₂ ⊕ R₂) G.hγ_lt_one hτ0.le n_card hA_le hB_le
  have hhalf_le : (1 / (1 - G.γ) + G.γ * b0 + τ / 2 - (G.γ * a0 - τ / 2)) / 2 ≤ M_half := by
    have hmul : (G.γ / 2) * (b0 - a0) ≤ (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) :=
      mul_le_mul_of_nonneg_left hba_diff (div_nonneg G.hγ_nonneg zero_le_two)
    have heq : (1 / (1 - G.γ) + G.γ * b0 + τ / 2 - (G.γ * a0 - τ / 2)) / 2 =
        1 / (2 * (1 - G.γ)) + (G.γ / 2) * (b0 - a0) + τ / 2 := by
      field_simp [h1γ.ne']; ring
    dsimp only [M_half]; linarith only [heq, hmul]
  have hbox_norm : ∀ Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ,
      (∀ a b, G.γ * a0 - τ / 2 ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2) →
      ‖Q‖ ≤ U := fun Q hQ ↦
    norm_matrix_le_of_Icc (hM_nn.trans hM_le_U) fun a b ↦ by
      have hga : -(τ * Real.log n / (1 - G.γ)) ≤ G.γ * a0 := by
        have : a0 ≤ G.γ * a0 := by nlinarith only [ha0, G.hγ_lt_one]
        linarith only [ha_lo, this]
      have hgb : G.γ * b0 ≤ τ * Real.log n / (1 - G.γ) := by
        have : G.γ * b0 ≤ b0 := by nlinarith only [hb0, G.hγ_lt_one]
        linarith only [hb_hi, this]
      have h1nn : 0 ≤ 1 / (1 - G.γ) := div_nonneg zero_le_one h1γ.le
      have heq : 1 / (1 - G.γ) + τ * Real.log n / (1 - G.γ) + τ / 2 = U := by
        dsimp only [U, U_opt]; ring
      exact ⟨by linarith only [(hQ a b).1, hga, h1nn, heq],
        by linarith only [(hQ a b).2, hgb, heq]⟩
  have hinner_val : ∀ (s : S) (Q : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ),
      (∀ a b, G.γ * a0 - τ / 2 ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2) →
      let sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) Q η τ 0 0 t_in
      |entrRegMatrixPayoff Q τ (logLinearPolicy (R := R₁) (M₁ s) sT.θ)
          (logLinearPolicy (R := R₂) (M₂ s) sT.ν) -
        entrRegMatrixValue (mgFAProjQ Q) τ| ≤ ε_v := by
    intro s Q hQ
    let F_s := max (matrixFrobSq (leftInvBlock (R := R₁) (M₁ s) * pTildeMatrix D₁ R₁))
      (matrixFrobSq (leftInvBlock (R := R₂) (M₂ s) * pTildeMatrix D₂ R₂))
    have hFs_nn : 0 ≤ F_s := le_trans (matrixFrobSq_nonneg _) (le_max_left _ _)
    have hu := (fa_inner_value_and_param_uniform_bound (hM₁ s) (hM₂ s) Q hτ0 hη0 hM_nn
      hM_le_U hFs_nn hQ hhalf_le (hbox_norm Q hQ) (le_max_left _ _) (le_max_right _ _)
      hstep1 hstep2 (t_in - 1)).1
    rw [ht_in_eq] at hu
    exact hu.trans (mgSqrt_mul_le_of_sq (pow_nonneg (by linarith only [hητ_le]) _) hBv_nn
      hεv_pos.le hdec_val)
  have hQ_all := fun s ↦ faMGONPG_Q_bound_and_err M₁ M₂ G hτ0 (half_pos hτ0).le hεv_pos.le
    (min_le_left _ _) n_card hA_le hB_le t_in hinner_val t_out s
  have hQ_err : ∀ s, ‖(faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s - mgFAOptQ G τ s‖ ≤ ε_Q :=
    fun s ↦ mgQErr_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hUopt_nn hεQ_pos hεv_pos
      (min_le_right _ _) hge_out (hQ_all s).2
  have hl1_both : ∀ s,
      l1NormVec (logLinearPolicy (R := R₁) (M₁ s) (faMGONPGTheta M₁ M₂ G τ η t_in t_out s) -
          mgFAOptPolicyG G τ s) ≤ (1 - G.γ) ^ 2 * ε / 6 ∧
      l1NormVec (logLinearPolicy (R := R₂) (M₂ s) (faMGONPGNu M₁ M₂ G τ η t_in t_out s) -
          mgFAOptPolicyH G τ s) ≤ (1 - G.γ) ^ 2 * ε / 6 := fun s ↦ by
    set Q := (faMGONPGIter M₁ M₂ G τ η t_in t_out).Q s
    set zS := entrRegMatrixSaddle (mgFAProjQ Q) τ
    obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec (mgFAProjQ Q) hτ0.le
    let F_s := max (matrixFrobSq (leftInvBlock (R := R₁) (M₁ s) * pTildeMatrix D₁ R₁))
      (matrixFrobSq (leftInvBlock (R := R₂) (M₂ s) * pTildeMatrix D₂ R₂))
    have hFs_nn : 0 ≤ F_s := le_trans (matrixFrobSq_nonneg _) (le_max_left _ _)
    have hkl := (fa_inner_value_and_param_uniform_bound (hM₁ s) (hM₂ s) Q hτ0 hη0 hM_nn
      hM_le_U hFs_nn (hQ_all s).1 hhalf_le (hbox_norm Q (hQ_all s).1) (le_max_left _ _)
      (le_max_right _ _) hstep1 hstep2 (t_in - 1)).2.1
    rw [ht_in_eq] at hkl
    set sT := onpgFAIter (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) Q η τ 0 0 t_in
    have h2kl : 2 * pairKL zS (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) sT) ≤
        ((1 - G.γ) ^ 2 * ε / 12) ^ 2 := by
      have h1 : 2 * pairKL zS (onpgFAPolicy (R₁ := R₁) (R₂ := R₂) (M₁ s) (M₂ s) sT) ≤
          (1 - η * τ / 2) ^ (t_in - 1) * (2 * L) := by linarith only [hkl]
      exact h1.trans hdec_kl
    obtain ⟨hi1, hi2⟩ := l1_pair_le_of_pairKL (by positivity) hgS hhS
      (logLinearPolicy_mem_tildeDeltaPos (M₁ s) sT.θ).1.1
      (logLinearPolicy_mem_tildeDeltaPos (M₂ s) sT.ν).1.1
      (logLinearPolicy_mem_tildeDeltaPos (M₁ s) sT.θ).2
      (logLinearPolicy_mem_tildeDeltaPos (M₂ s) sT.ν).2 h2kl
    have hsm := (lemma_smooth_wrtQ_FA Q (mgFAOptQ G τ s) hτ0).1
    have hsm_le : (2 / τ) * ‖Q - mgFAOptQ G τ s‖ ≤ (1 - G.γ) ^ 2 * ε / 12 :=
      (mul_le_mul_of_nonneg_left (hQ_err s) (by positivity)).trans_eq
        (by dsimp only [ε_Q]; field_simp [hτ0.ne']; ring)
    have hs1 : l1NormVec (zS.1 - mgFAOptPolicyG G τ s) ≤ (1 - G.γ) ^ 2 * ε / 12 := by
      rw [(mgFAOptPolicy_eq_saddle G hτ0 s).1]
      linarith only [hsm, hsm_le,
        l1NormVec_nonneg (zS.2 - (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).2)]
    have hs2 : l1NormVec (zS.2 - mgFAOptPolicyH G τ s) ≤ (1 - G.γ) ^ 2 * ε / 12 := by
      rw [(mgFAOptPolicy_eq_saddle G hτ0 s).2]
      linarith only [hsm, hsm_le,
        l1NormVec_nonneg (zS.1 - (entrRegMatrixSaddle (mgFAProjQ (mgFAOptQ G τ s)) τ).1)]
    rw [faMGONPGTheta_apply, faMGONPGNu_apply]
    exact ⟨(l1_tri_le_twice hi1 hs1).trans_eq (by ring),
      (l1_tri_le_twice hi2 hs2).trans_eq (by ring)⟩
  obtain ⟨hb1, hb2⟩ := mgUnregEps_budget_le h1γ hlog_pos (ε := ε) (min_le_right 1 _)
  have hlogA_le : Real.log (Fintype.card (D₁ ⊕ R₁)) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hA_le)
  have hlogB_le : Real.log (Fintype.card (D₂ ⊕ R₂)) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hB_le)
  have hL_le : τ * L / (1 - G.γ) ≤ τ * (Real.log n + Real.log n) / (1 - G.γ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hlogA_le hlogB_le) hτ0.le) h1γ.le
  exact isFAInClassEpsNashMG_zero_of_l1_close G hτ0.le (by positivity) (by positivity) _ _
    (fun s ↦ (hl1_both s).1) (fun s ↦ (hl1_both s).2) (by linarith only [hb1, hL_le])
    (by linarith only [hb2, hL_le])

end UniformFAMG

end Papers.arxiv_2210_12812
