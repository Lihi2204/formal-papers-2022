module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Fisher, Anuradha M. Annaswamy,
   "Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners",
   arXiv:2204.12634, https://arxiv.org/abs/2204.12634. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12634.ClosedLoopStability

/-!
# High-Order Tuner Adaptive Control Stability (`arXiv:2204.12634`)

Formalization of Section 5 (`alg:high_order_tuner`, `eqn:nesterov`, `pro:ht_Lyapunov`,
`thm:ht_error_bounded`) and Appendices C–D of Fisher and Annaswamy, *Discrete-Time Adaptive
Control of a Class of Nonlinear Systems Using High-Order Tuners* (`arXiv:2204.12634`).

## Main declarations

- `htSeqStep_eq_htStep_normLossGrad`, `adaptiveControlLoop_ht_step`: equivalence between the
  causal High-Order Tuner adaptive law (`htAdaptStep`) and `Optimization.htStep` applied to the
  normalized regression gradient `normLossGrad`.
- `ht_nesterov_reduction_normLoss`, `ht_nesterov_unnormalized_counterexample`: exact reduction to
  Nesterov's accelerated method under constant regressors for the normalized gradient `∇f̄`, and a
  concrete counterexample (under all hypotheses of Proposition 3 and Theorem 2) showing that
  `eqn:nesterov` fails if read literally with the unnormalized gradient `∇L` when `N ≠ 1`.
- `htLyapunov`: Lyapunov function `V_k = ‖Ξ̂_k - Θ_*‖_F² + ‖Θ̂_k - Ξ̂_k‖_F²`
  (`eqn:ht_Lyapunov_function`).
- `htLyapunov_step_eq_base`: shared exact Lyapunov increment identity (`c_appendix.tex:86` and
  `e_appendix.tex:5`) reused by both `pro_ht_Lyapunov` and Appendix E (`Hyperparameters.lean`).
- `htLyapunov_step_le`: Proposition 3 Lyapunov descent bound (`eqn:ht_Lyapunov_increment`).
- `pro_ht_Lyapunov`: uniform boundedness of `Θ̃_k` and `Ξ̂_k` and monotone Lyapunov descent
  (`pro:ht_Lyapunov`).
- `thm_ht_error_bounded`: global boundedness of parameter error and plant state together with
  asymptotic state-error convergence `‖e_k‖ → 0` under the High-Order Tuner adaptive law
  (`thm:ht_error_bounded`).
- `ht_adaptive_control_witness`: concrete non-vacuity witness satisfying all hypotheses of
  `thm_ht_error_bounded` with `μ = 1, β = 2 / 3, γ = 1 / 2`.

## Source correspondence

- `alg:high_order_tuner`, `eqn:ht_Xi`–`eqn:ht_L_gradient_k+1` (`5_ht_adaptive_control.tex:24-56`):
  `htSeqStep_eq_htStep_normLossGrad`, `adaptiveControlLoop_ht_step`
- `eqn:nesterov`, `eqn:nesterov_gains` (`5_ht_adaptive_control.tex:57-64`):
  `ht_nesterov_reduction_normLoss`, `ht_nesterov_unnormalized_counterexample`
- `eqn:ht_Lyapunov_function` (`5_ht_adaptive_control.tex:102`): `htLyapunov`
- `eqn:ht_a_posteriori_prediction_error`, `eqn:ht_Lyapunov_increment` (`c_appendix.tex:86-193`):
  `htLyapunov_step_eq_base`, `htLyapunov_step_le`
- `pro:ht_Lyapunov` (`5_ht_adaptive_control.tex:99-109`): `pro_ht_Lyapunov`
- `eqn:ht_lim_goes_to_0`, `thm:ht_error_bounded` (`5_ht_adaptive_control.tex:122-127`,
  `d_appendix.tex:1-28`): `thm_ht_error_bounded`

## Formalization Notes

- `eqn:nesterov` (`5_ht_adaptive_control.tex:59`) writes the Nesterov gradient term using
  unnormalized `∇L` with `γ̄ = γ β`; for general regressors where `N_k = max {μ, ‖φ‖²} ≠ 1`,
  the exact identity holds for the normalized loss gradient `∇f̄ = (1 / N) ∇L` with `γ̄ = γ β`
  (proved in `ht_nesterov_reduction_normLoss`), while the unnormalized formula fails even under
  all Theorem 2 hypotheses (`ht_nesterov_unnormalized_counterexample`).
- `c_appendix.tex:184` writes `(Θ̄_k - Ξ̂_k)ᵀ φ_k` inside the completed-square norm in place of
  `(Θ̄_k - Ξ̂_k) φ_k`; the surrounding derivation and final bound `eqn:ht_Lyapunov_increment`
  (`c_appendix.tex:192`) remain valid.
- `d_appendix.tex:27` repeats the incomplete sequence dichotomy from `b_appendix.tex:65`,
  bypassed via `closedLoop_bounded_and_tendsto_zero` (`ClosedLoopStability.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Filter Matrix PaperLib Topology

section HighOrderTunerSteps

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- First component `Ξ̂_{k+1}` of `htSeqStep` in terms of its second component `Θ̂_{k+1}`. -/
theorem htSeqStep_fst {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    (htSeqStep mu beta gamma xi thetaHat phi eps).1 =
      xi - (gamma / normFactor mu phi) •
        causalLossGrad thetaHat phi eps
          (htSeqStep mu beta gamma xi thetaHat phi eps).2 := by
  rw [htSeqStep_def]
  exact Optimization.htStep_snd_eq (causalLossGrad thetaHat phi eps) (normFactor mu phi)
    beta gamma (thetaHat, xi)

/-- Second component `Θ̂_{k+1}` of `htSeqStep` in terms of `Θ̄_k` and `Ξ̂_k`. -/
theorem htSeqStep_snd {n p m : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m) :
    let thetaBar := thetaHat - (gamma * beta / normFactor mu phi) •
      Matrix.vecMulVec eps.ofLp phi.ofLp
    (htSeqStep mu beta gamma xi thetaHat phi eps).2 =
      thetaBar - beta • (thetaBar - xi) := by
  rw [htSeqStep_def]
  dsimp only
  rw [Optimization.htStep_fst, Optimization.htThetaBar_def, causalLossGrad_self]

/-- Equivalence between `htSeqStep` and `Optimization.htStep` on `normLossGrad` when
`ε = (Θ̂_k - Θ_*) φ_k` (`alg:high_order_tuner`, `eqn:ht_Xi`–`eqn:ht_Theta`). -/
theorem htSeqStep_eq_htStep_normLossGrad {n m p : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    htSeqStep mu beta gamma xi thetaHat phi eps =
      let s := Optimization.htStep (normLossGrad mu thetaStar phi) 1 beta gamma (thetaHat, xi)
      (s.2, s.1) := by
  have hg : causalLossGrad thetaHat phi eps = lossGrad thetaStar phi := by
    ext theta r c
    exact congrArg (fun M : Matrix m (n ⊕ p) ℝ ↦ M r c)
      (causalLossGrad_eq_lossGrad thetaStar thetaHat theta phi eps heps)
  rw [htSeqStep_def]
  dsimp only
  have h1 :
      (Optimization.htStep (causalLossGrad thetaHat phi eps) (normFactor mu phi)
        beta gamma (thetaHat, xi)).1 =
      (Optimization.htStep (normLossGrad mu thetaStar phi) 1 beta gamma (thetaHat, xi)).1 := by
    simp only [Optimization.htStep_fst, Optimization.htThetaBar_def, hg, normLossGrad_def,
      inv_one, one_mul, smul_smul, div_eq_mul_inv, mul_assoc]
  have h2 :
      (Optimization.htStep (causalLossGrad thetaHat phi eps) (normFactor mu phi)
        beta gamma (thetaHat, xi)).2 =
      (Optimization.htStep (normLossGrad mu thetaStar phi) 1 beta gamma (thetaHat, xi)).2 := by
    rw [Optimization.htStep_snd_eq, Optimization.htStep_snd_eq, h1, hg, normLossGrad_def, div_one,
      smul_smul, div_eq_mul_inv]
  exact Prod.ext h2 h1

/-- Along `adaptiveControlLoop` with `htAdaptStep`, setting `Ξ̂₀ = Θ̂₀` and `Ξ̂_k = s_k` for
`k ≥ 1` gives exact `htSeqStep` updates at every step `k : ℕ` (`alg:high_order_tuner`). -/
theorem adaptiveControlLoop_ht_step {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype p] (Ap : Matrix n n ℝ) (B : Matrix n m ℝ) (a : p → EuclideanSpace ℝ m)
    (f : p → EuclideanSpace ℝ n → ℝ) (Am : Matrix n n ℝ) (r : ℕ → EuclideanSpace ℝ m)
    (mu beta gamma : ℝ) (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ s₀ : Matrix m (n ⊕ p) ℝ)
    (k : ℕ) :
    let adapt := htAdaptStep mu beta gamma
    let xiHat : ℕ → Matrix m (n ⊕ p) ℝ := fun j ↦
      if j = 0 then theta₀ else adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ j
    (xiHat (k + 1), adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1)) =
      htSeqStep mu beta gamma (xiHat k)
        (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
        (adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) := by
  intro adapt xiHat
  dsimp only [xiHat]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    adaptiveAuxState_succ, adaptiveThetaHat_succ]
  cases k with
  | zero =>
    simp only [↓reduceIte, adaptiveAuxState_zero, adaptiveThetaHat_zero]
    dsimp only [adapt]
    rw [htAdaptStep_def]
    simp
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    dsimp only [adapt]
    rw [htAdaptStep_def]
    simp

/-- Reduction to Nesterov's accelerated method under a constant regressor `φ` (`eqn:nesterov`,
`eqn:nesterov_gains`, `5_ht_adaptive_control.tex:57-64`): using the normalized gradient
`∇f̄ = (1 / N) ∇L` with `β̄ = 1 - β` and `γ̄ = γ β`, two consecutive High-Order Tuner steps on
constant `φ` satisfy
`Θ̂_{k+1} = Θ̂_k + β̄ (Θ̂_k - Θ̂_{k-1}) - γ̄ ∇f̄(Θ̂_k + β̄ (Θ̂_k - Θ̂_{k-1}))`. -/
theorem ht_nesterov_reduction_normLoss {n m p : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (thetaStar xiPrev thetaPrev : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) :
    let epsPrev := WithLp.toLp 2 (thetaTilde thetaPrev thetaStar *ᵥ phi.ofLp)
    let step1 := htSeqStep mu beta gamma xiPrev thetaPrev phi epsPrev
    let xiCurr := step1.1
    let thetaCurr := step1.2
    let epsCurr := WithLp.toLp 2 (thetaTilde thetaCurr thetaStar *ᵥ phi.ofLp)
    let thetaNext := (htSeqStep mu beta gamma xiCurr thetaCurr phi epsCurr).2
    let betaBar := 1 - beta
    let gammaBar := gamma * beta
    let thetaExt := thetaCurr + betaBar • (thetaCurr - thetaPrev)
    thetaNext = thetaExt - gammaBar • normLossGrad mu thetaStar phi thetaExt := by
  intro epsPrev step1 xiCurr thetaCurr epsCurr thetaNext betaBar gammaBar thetaExt
  have hcur : thetaCurr =
      (thetaPrev - (gamma * beta / normFactor mu phi) •
        lossGrad thetaStar phi thetaPrev) -
      beta • ((thetaPrev - (gamma * beta / normFactor mu phi) •
        lossGrad thetaStar phi thetaPrev) - xiPrev) := by
    dsimp only [thetaCurr, step1]
    rw [htSeqStep_snd]
    have hg0 : Matrix.vecMulVec epsPrev.ofLp phi.ofLp = lossGrad thetaStar phi thetaPrev := by
      dsimp only [epsPrev]; rw [lossGrad_def, thetaTilde_def]
    rw [hg0]
  have hxi' : xiCurr = xiPrev - (gamma / normFactor mu phi) •
      lossGrad thetaStar phi thetaCurr := by
    dsimp only [xiCurr, step1]
    rw [htSeqStep_fst]
    exact congrArg (fun M ↦ xiPrev - (gamma / normFactor mu phi) • M)
      (causalLossGrad_eq_lossGrad thetaStar thetaPrev thetaCurr phi epsPrev rfl)
  have hnext : thetaNext =
      (thetaCurr - (gamma * beta / normFactor mu phi) •
        lossGrad thetaStar phi thetaCurr) -
      beta • ((thetaCurr - (gamma * beta / normFactor mu phi) •
        lossGrad thetaStar phi thetaCurr) - xiCurr) := by
    dsimp only [thetaNext]
    rw [htSeqStep_snd]
    have hg1 : Matrix.vecMulVec epsCurr.ofLp phi.ofLp = lossGrad thetaStar phi thetaCurr := by
      dsimp only [epsCurr]; rw [lossGrad_def, thetaTilde_def]
    rw [hg1]
  have hlossExt : normLossGrad mu thetaStar phi thetaExt =
      (normFactor mu phi)⁻¹ •
        (lossGrad thetaStar phi thetaCurr +
          betaBar • (lossGrad thetaStar phi thetaCurr - lossGrad thetaStar phi thetaPrev)) := by
    rw [normLossGrad_def]
    congr 1
    ext r c
    simp only [lossGrad_def, thetaExt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    have hsum : (∑ j, ((thetaCurr r j + betaBar * (thetaCurr r j - thetaPrev r j)) -
          thetaStar r j) * phi.ofLp j) =
        (∑ j, (thetaCurr r j - thetaStar r j) * phi.ofLp j) +
          betaBar * ((∑ j, (thetaCurr r j - thetaStar r j) * phi.ofLp j) -
            ∑ j, (thetaPrev r j - thetaStar r j) * phi.ofLp j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  ext r c
  have hc := congrArg (fun M : Matrix m (n ⊕ p) ℝ ↦ M r c) hcur
  have hx := congrArg (fun M : Matrix m (n ⊕ p) ℝ ↦ M r c) hxi'
  have hn := congrArg (fun M : Matrix m (n ⊕ p) ℝ ↦ M r c) hnext
  have hl := congrArg (fun M : Matrix m (n ⊕ p) ℝ ↦ M r c) hlossExt
  dsimp only [thetaExt, betaBar, gammaBar] at hl ⊢
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_mul_inv] at hc hx hn hl ⊢
  rw [hn, hx, hl]
  linear_combination -hc

/-- Counterexample showing that `eqn:nesterov` (`5_ht_adaptive_control.tex:59`) fails if read
literally with the unnormalized gradient `∇L` and `γ̄ = γ β` (`eqn:nesterov_gains`):
on a 1D controllable plant with `p = 1` nonlinearity (`a₀ ≠ 0`) satisfying Assumption 1, nonzero
Schur-stable `A_m = [1/2]`, the matching condition, bounded reference input, and all Theorem 2
hyperparameter constraints (`μ = 1, β = 2/3, γ = 1/2`), we have `φ₀ = φ₁` (`N = 4 ≠ 1`) and `Θ̂₂`
matches `ht_nesterov_reduction_normLoss` with `∇f̄`, whereas the unnormalized `∇L` formula differs
strictly (`19/54 ≠ -25/27`). -/
theorem ht_nesterov_unnormalized_counterexample :
    let Ap : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let KStar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1 / 2]]
    let Am : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 2]]
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ min (x.ofLp 0) 0
    let M : Fin 1 → NNReal := fun _ ↦ 1
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-2]
    let xp₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let xm₀ : EuclideanSpace ℝ (Fin 1) := 0
    let theta₀ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      thetaParam (Matrix.of ![![1]]) (fun _ ↦ 0)
    let mu : ℝ := 1
    let beta : ℝ := 2 / 3
    let gamma : ℝ := 1 / 2
    let adapt := htAdaptStep mu beta gamma
    let thetaHat := adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀
    let phi := adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀
    let thetaStar := thetaParam KStar a
    let thetaExt := thetaHat 1 + (1 - beta) • (thetaHat 1 - thetaHat 0)
    PlantAssumptions Ap B f M ∧
      Am.IsSchurStable ∧
      Am = Ap + B * KStar ∧
      (∀ k : ℕ, ‖r k‖ ≤ 2) ∧
      a 0 ≠ 0 ∧
      0 < mu ∧ 0 < beta ∧ beta < 2 ∧ 0 < gamma ∧
      gamma < Real.sqrt ((2 - beta) / beta) ∧
      0 < htAlpha beta gamma ∧
      phi 0 = phi 1 ∧
      thetaHat 2 = thetaExt - (gamma * beta) • normLossGrad mu thetaStar (phi 0) thetaExt ∧
      thetaHat 2 ≠ thetaExt - (gamma * beta) • lossGrad thetaStar (phi 0) thetaExt := by
  intro Ap B KStar Am a f M r xp₀ xm₀ theta₀ mu beta gamma adapt thetaHat phi thetaStar
    thetaExt
  have hAsn : PlantAssumptions Ap B f M := by
    rw [plantAssumptions_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro x
      have hb0 : (B *ᵥ ![1]) ∈ Matrix.reachableSubmodule Ap B := by
        simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule Ap B 0 ![1]
      have hb0_eq : B *ᵥ ![1] = ![1] := by
        ext i; fin_cases i; simp [B, Matrix.mulVec, dotProduct]
      rw [hb0_eq] at hb0
      have hx_eq : x = (x 0) • (![1] : Fin 1 → ℝ) := by
        ext i; fin_cases i; simp
      rw [hx_eq]
      exact (Matrix.reachableSubmodule Ap B).smul_mem (x 0) hb0
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      have h0 := congrFun hc 0
      simpa [B, Matrix.col] using h0
    · intro i
      refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, by simp [f]⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have hmin : ∀ u v : ℝ, min u 0 - min v 0 ≤ |u - v| := by
        intro u v
        have hle : u - v ≤ |u - v| := le_abs_self _
        rcases le_total v 0 with hv | hv
        · rw [min_eq_left hv]
          linarith [min_le_left u 0]
        · rw [min_eq_right hv, sub_zero]
          exact (min_le_right u 0).trans (abs_nonneg _)
      calc |min (x.ofLp 0) 0 - min (y.ofLp 0) 0|
          ≤ |x.ofLp 0 - y.ofLp 0| := abs_le.mpr
              ⟨by linarith [hmin (y.ofLp 0) (x.ofLp 0), abs_sub_comm (y.ofLp 0) (x.ofLp 0)],
               hmin (x.ofLp 0) (y.ofLp 0)⟩
        _ ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
        _ = dist x y := (dist_eq_norm x y).symm
  have hAm : Am.IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    have hpow : ∀ k : ℕ, Am ^ k = ((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : Am = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [Am]
        calc Am ^ (k + 1) = Am ^ k * Am := pow_succ _ _
          _ = (((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
                ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [ih, h1]
          _ = ((1 / 2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, pow_succ']; ring_nf
    have hlim0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        atTop (𝓝 0) := by
      have hsc := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
      simpa using hsc
    exact hlim0.congr fun k ↦ (hpow k).symm
  have hMatch : Am = Ap + B * KStar := by
    ext i j; fin_cases i; fin_cases j; norm_num [Am, Ap, B, KStar, Matrix.mul_apply]
  have hr : ∀ k : ℕ, ‖r k‖ ≤ 2 := by
    intro k
    have hn : ‖r k‖ = 2 := by
      refine le_antisymm ?_ ?_
      · refine le_of_sq_le_sq ?_ (by norm_num)
        rw [PiLp.norm_sq_eq_of_L2]; simp [r]
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [PiLp.norm_sq_eq_of_L2]; simp [r]
    exact hn.le
  have ha0 : a 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp [a] at h0
  have hB : LinearIndependent ℝ B.col := ((plantAssumptions_iff Ap B f M).mp hAsn).2.1
  have hphi0_eq : phi 0 = regressor f xp₀ := by
    dsimp only [phi]
    rw [adaptiveRegressor_def, adaptivePlantState_zero]
  have hxp1 : adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ 1 = xp₀ := by
    rw [adaptivePlantState_succ, plantStep_def, adaptivePlantState_zero, adaptiveControlInput_def,
      adaptiveThetaHat_zero, adaptiveRegressor_def, adaptivePlantState_zero]
    have hm : theta₀ *ᵥ (regressor f xp₀).ofLp = ![2] := by
      have h0 := thetaParam_mulVec_regressor (Matrix.of ![![1]]) (fun _ ↦ 0) f xp₀
      dsimp only [theta₀]
      rw [h0]
      ext j
      fin_cases j
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, xp₀,
        PiLp.zero_apply, smul_zero, Finset.sum_const_zero]
      norm_num
    rw [hm]
    apply PiLp.ext; intro i; fin_cases i
    simp only [Ap, B, r, xp₀, f, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.add_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  have hphi1_raw : adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ 1 = phi 0 := by
    rw [adaptiveRegressor_def, hxp1, ← hphi0_eq]
  have hphi1_eq : phi 0 = phi 1 := hphi1_raw.symm
  have hth1 : thetaHat 1 =
      (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
        (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).2 := by
    have hs0 := adaptiveControlLoop_ht_step Ap B a f Am r mu beta gamma xp₀ xm₀ theta₀ theta₀ 0
    have heps0 := adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ theta₀
      hB hMatch 0
    rw [adaptiveThetaHat_zero] at heps0
    dsimp only [thetaHat, phi, adapt, thetaStar] at heps0 ⊢
    simp only [↓reduceIte, adaptiveThetaHat_zero] at hs0
    rw [heps0] at hs0
    exact congrArg Prod.snd hs0
  have htheta2 :
      thetaHat 2 = thetaExt - (gamma * beta) • normLossGrad mu thetaStar (phi 0) thetaExt := by
    have hs1 := adaptiveControlLoop_ht_step Ap B a f Am r mu beta gamma xp₀ xm₀ theta₀ theta₀ 1
    have heps0 := adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ theta₀
      hB hMatch 0
    have heps1 := adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ theta₀
      hB hMatch 1
    have hs0 := adaptiveControlLoop_ht_step Ap B a f Am r mu beta gamma xp₀ xm₀ theta₀ theta₀ 0
    rw [adaptiveThetaHat_zero] at heps0
    dsimp only [adapt] at heps0 heps1 hphi1_raw
    simp only [↓reduceIte, adaptiveThetaHat_zero] at hs0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hs1
    rw [heps0] at hs0
    rw [heps1, hphi1_raw] at hs1
    have hxi1 :
        adaptiveAuxState Ap B a f Am r (htAdaptStep mu beta gamma) xp₀ xm₀ theta₀ theta₀ 1 =
        (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
          (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).1 := by
      have := congrArg Prod.fst hs0
      dsimp only [phi, thetaStar]
      simpa [phi, thetaStar] using this
    have hth1' :
        adaptiveThetaHat Ap B a f Am r (htAdaptStep mu beta gamma) xp₀ xm₀ theta₀ theta₀ 1 =
        (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
          (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).2 := hth1
    have hth2 : thetaHat 2 =
        (htSeqStep mu beta gamma
          (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
            (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).1
          (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
            (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).2
          (phi 0)
          (WithLp.toLp 2 (thetaTilde
            (htSeqStep mu beta gamma theta₀ theta₀ (phi 0)
              (WithLp.toLp 2 (thetaTilde theta₀ thetaStar *ᵥ (phi 0).ofLp))).2
            thetaStar *ᵥ (phi 0).ofLp))).2 := by
      have := congrArg Prod.snd hs1
      dsimp only [thetaHat, phi, thetaStar, adapt] at this ⊢
      rw [hxi1, hth1'] at this
      exact this
    rw [hth2]
    dsimp only [thetaExt]
    rw [hth1]
    dsimp only [thetaHat]
    rw [adaptiveThetaHat_zero]
    exact ht_nesterov_reduction_normLoss mu beta gamma thetaStar theta₀ theta₀ (phi 0)
  have hnormPhi0 : ‖phi 0‖ ^ 2 = 4 := by
    rw [hphi0_eq, norm_regressor_sq_eq, PiLp.norm_sq_eq_of_L2]
    simp [xp₀, f]; norm_num
  have hN0 : normFactor mu (phi 0) = 4 := by
    rw [normFactor_def, hnormPhi0]
    norm_num [mu]
  have hth0_val : thetaHat 0 0 (Sum.inl 0) = 1 := by
    dsimp only [thetaHat]
    rw [adaptiveThetaHat_zero]
    simp [theta₀, Matrix.of_apply]
  have hth1_val : thetaHat 1 0 (Sum.inl 0) = 5 / 6 := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ M 0 (Sum.inl 0)) hth1
    rw [htSeqStep_snd, hN0] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      thetaTilde_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, theta₀, thetaStar, thetaParam_inl,
      thetaParam_inr, KStar, hphi0_eq, regressor_inl, regressor_inr, xp₀, f, a,
        PiLp.zero_apply] at h
    norm_num [beta, gamma, Matrix.of_apply] at h
    exact h
  have hth2_val : thetaHat 2 0 (Sum.inl 0) = 19 / 54 := by
    rw [htheta2, normLossGrad_def, hN0]
    simp only [thetaExt, lossGrad_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hth1_val, hth0_val, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, thetaStar, thetaParam_inl, thetaParam_inr, KStar, hphi0_eq,
      regressor_inl, regressor_inr, xp₀, f, a]
    norm_num [beta, gamma, Matrix.of_apply]
  have hbad_val :
      (thetaExt - (gamma * beta) • lossGrad thetaStar (phi 0) thetaExt) 0 (Sum.inl 0) =
        -25 / 27 := by
    simp only [thetaExt, lossGrad_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hth1_val, hth0_val, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, thetaStar, thetaParam_inl, thetaParam_inr, KStar, hphi0_eq,
      regressor_inl, regressor_inr, xp₀, f, a]
    norm_num [beta, gamma, Matrix.of_apply]
  refine ⟨hAsn, hAm, hMatch, hr, ha0, one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_,
    hphi1_eq, htheta2, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num [beta, gamma]
  · rw [htAlpha_def]
    norm_num [beta, gamma]
  · intro heq
    have hc := congrArg (fun M : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ M 0 (Sum.inl 0)) heq
    rw [hth2_val, hbad_val] at hc
    norm_num at hc

end HighOrderTunerSteps

section HighOrderLyapunov

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Lyapunov function `V_k = ‖Ξ̂_k - Θ_*‖_F² + ‖Θ̂_k - Ξ̂_k‖_F²` for the High-Order Tuner
(`eqn:ht_Lyapunov_function`, `5_ht_adaptive_control.tex:102`). -/
def htLyapunov {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ) : ℝ :=
  ‖xi - thetaStar‖ ^ 2 + ‖thetaHat - xi‖ ^ 2

/-- Definitional unfolding of `htLyapunov`. -/
theorem htLyapunov_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ) :
    htLyapunov thetaStar xi thetaHat = ‖xi - thetaStar‖ ^ 2 + ‖thetaHat - xi‖ ^ 2 := (rfl)

theorem htLyapunov_nonneg {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ) :
    0 ≤ htLyapunov thetaStar xi thetaHat := by
  rw [htLyapunov_def]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma vecMulVec_mulVec_eq {a b : Type*} [Fintype b]
    (v : EuclideanSpace ℝ a) (w : EuclideanSpace ℝ b) :
    Matrix.vecMulVec v.ofLp w.ofLp *ᵥ w.ofLp = (‖w‖ ^ 2) • v.ofLp := by
  ext i
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, mul_assoc, ← sq]
  rw [← Finset.mul_sum]
  ring

/-- Shared exact one-step Lyapunov increment identity for the High-Order Tuner
(`c_appendix.tex:86-91` and `e_appendix.tex:5-16`). -/
theorem htLyapunov_step_eq_base {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu : ℝ} (hmu : 0 < mu) (beta gamma : ℝ)
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let step := htSeqStep mu beta gamma xi thetaHat phi eps
    let xiNext := step.1
    let thetaNext := step.2
    let N := normFactor mu phi
    let thetaBar := thetaHat - (gamma * beta / N) • Matrix.vecMulVec eps.ofLp phi.ofLp
    let thetaTildeNext := WithLp.toLp 2 (thetaTilde thetaNext thetaStar *ᵥ phi.ofLp)
    let diffPhi := WithLp.toLp 2 ((thetaBar - xi) *ᵥ phi.ofLp)
    htLyapunov thetaStar xiNext thetaNext - htLyapunov thetaStar xi thetaHat =
      -(2 * gamma / N) * (1 - gamma * (‖phi‖ ^ 2 / N)) * ‖thetaTildeNext‖ ^ 2 -
        (gamma ^ 2 * beta ^ 2 * ‖phi‖ ^ 2 / N ^ 2) * ‖eps‖ ^ 2 -
        (2 * gamma * beta / N) * ⟪diffPhi, eps⟫_ℝ -
        beta * (2 - beta) * ‖thetaBar - xi‖ ^ 2 +
        (4 * gamma * (1 - beta) / N) * ⟪diffPhi, thetaTildeNext⟫_ℝ := by
  intro step xiNext thetaNext N thetaBar thetaTildeNext diffPhi
  have hNpos : 0 < N := normFactor_pos hmu phi
  have hthetaNext : thetaNext = thetaBar - beta • (thetaBar - xi) :=
    htSeqStep_snd mu beta gamma xi thetaHat phi eps
  have hxiNext : xiNext = xi - (gamma / N) • causalLossGrad thetaHat phi eps thetaNext :=
    htSeqStep_fst mu beta gamma xi thetaHat phi eps
  have hg₀ : Matrix.vecMulVec eps.ofLp phi.ofLp = lossGrad thetaStar phi thetaHat := by
    rw [lossGrad_def, heps]
    dsimp only [WithLp.ofLp_toLp]
    rw [thetaTilde_def]
  have hg₁ : causalLossGrad thetaHat phi eps thetaNext =
      Matrix.vecMulVec thetaTildeNext.ofLp phi.ofLp := by
    rw [causalLossGrad_eq_lossGrad thetaStar thetaHat thetaNext phi eps heps, lossGrad_def]
    dsimp only [thetaTildeNext, WithLp.ofLp_toLp]
    rw [thetaTilde_def]
  set s := gamma / N
  set X := xi - thetaStar
  set D := thetaBar - xi
  set g₀ := Matrix.vecMulVec eps.ofLp phi.ofLp
  set g₁ := Matrix.vecMulVec thetaTildeNext.ofLp phi.ofLp
  have hD₀ : thetaHat - xi = D + (s * beta) • g₀ := by
    dsimp only [D, thetaBar, g₀, s]
    have hsb : (gamma / N) * beta = gamma * beta / N := by ring
    rw [hsb]
    abel
  have hX₁ : thetaNext - thetaStar = X + (1 - beta) • D := by
    rw [hthetaNext]
    ext r c
    simp only [X, D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hXNext : xiNext - thetaStar = X - s • g₁ := by
    rw [hxiNext, hg₁]
    dsimp only [X, s, g₁]
    abel
  have hdiffNext : thetaNext - xiNext = (1 - beta) • D + s • g₁ := by
    rw [hthetaNext, hxiNext, hg₁]
    ext r c
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s]
    ring
  have h1 : ‖xiNext - thetaStar‖ ^ 2 - ‖X‖ ^ 2 = s ^ 2 * ‖g₁‖ ^ 2 - 2 * s * ⟪X, g₁⟫_ℝ := by
    rw [hXNext, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    ring
  have h2 : ⟪X, g₁⟫_ℝ = ⟪thetaNext - thetaStar, g₁⟫_ℝ - (1 - beta) * ⟪D, g₁⟫_ℝ := by
    have hX_eq : X = (thetaNext - thetaStar) - (1 - beta) • D := by
      rw [hX₁]; abel
    rw [hX_eq, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial]
  have h3 : ‖thetaNext - xiNext‖ ^ 2 =
      (1 - beta) ^ 2 * ‖D‖ ^ 2 + 2 * s * (1 - beta) * ⟪D, g₁⟫_ℝ + s ^ 2 * ‖g₁‖ ^ 2 := by
    rw [hdiffNext, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, Matrix.frobenius_inner_smul_left, conj_trivial,
      real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    ring
  have h4 : ‖thetaHat - xi‖ ^ 2 =
      ‖D‖ ^ 2 + 2 * (s * beta) * ⟪D, g₀⟫_ℝ + (s * beta) ^ 2 * ‖g₀‖ ^ 2 := by
    rw [hD₀, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm,
      Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    ring
  have hid : htLyapunov thetaStar xiNext thetaNext - htLyapunov thetaStar xi thetaHat =
      2 * s ^ 2 * ‖g₁‖ ^ 2 - 2 * s * ⟪thetaNext - thetaStar, g₁⟫_ℝ - (s * beta) ^ 2 * ‖g₀‖ ^ 2 -
        2 * (s * beta) * ⟪D, g₀⟫_ℝ - beta * (2 - beta) * ‖D‖ ^ 2 +
        4 * s * (1 - beta) * ⟪D, g₁⟫_ℝ := by
    rw [htLyapunov_def, htLyapunov_def]
    have hX0 : ‖xi - thetaStar‖ ^ 2 = ‖X‖ ^ 2 := rfl
    rw [hX0]
    calc (‖xiNext - thetaStar‖ ^ 2 + ‖thetaNext - xiNext‖ ^ 2) - (‖X‖ ^ 2 + ‖thetaHat - xi‖ ^ 2)
        = (‖xiNext - thetaStar‖ ^ 2 - ‖X‖ ^ 2) + ‖thetaNext - xiNext‖ ^ 2 -
            ‖thetaHat - xi‖ ^ 2 := by ring
      _ = (s ^ 2 * ‖g₁‖ ^ 2 - 2 * s * (⟪thetaNext - thetaStar, g₁⟫_ℝ - (1 - beta) * ⟪D, g₁⟫_ℝ)) +
            ((1 - beta) ^ 2 * ‖D‖ ^ 2 + 2 * s * (1 - beta) * ⟪D, g₁⟫_ℝ + s ^ 2 * ‖g₁‖ ^ 2) -
            (‖D‖ ^ 2 + 2 * (s * beta) * ⟪D, g₀⟫_ℝ + (s * beta) ^ 2 * ‖g₀‖ ^ 2) := by
          rw [h1, h2, h3, h4]
      _ = _ := by ring
  have hnormG1 : ‖g₁‖ ^ 2 = ‖thetaTildeNext‖ ^ 2 * ‖phi‖ ^ 2 :=
    frobenius_norm_sq_vecMulVec_eq thetaTildeNext phi
  have hnormG0 : ‖g₀‖ ^ 2 = ‖eps‖ ^ 2 * ‖phi‖ ^ 2 :=
    frobenius_norm_sq_vecMulVec_eq eps phi
  have hinnerX1 : ⟪thetaNext - thetaStar, g₁⟫_ℝ = ‖thetaTildeNext‖ ^ 2 := by
    rw [real_inner_comm, frobenius_inner_vecMulVec_eq]
    have hEq : WithLp.toLp 2 ((thetaNext - thetaStar) *ᵥ phi.ofLp) = thetaTildeNext := by
      dsimp only [thetaTildeNext]; rw [thetaTilde_def]
    rw [hEq, real_inner_self_eq_norm_sq]
  have hinnerDg0 : ⟪D, g₀⟫_ℝ = ⟪diffPhi, eps⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_vecMulVec_eq, real_inner_comm]
  have hinnerDg1 : ⟪D, g₁⟫_ℝ = ⟪diffPhi, thetaTildeNext⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_vecMulVec_eq, real_inner_comm]
  rw [hid, hnormG1, hnormG0, hinnerX1, hinnerDg0, hinnerDg1]
  dsimp only [s]
  field_simp [hNpos.ne']
  ring

/-- A posteriori prediction-error identity for the High-Order Tuner
(`eqn:ht_a_posteriori_prediction_error`, `c_appendix.tex:154-160`). -/
theorem ht_a_posteriori_predictionError_eq {n m p : Type*} [Fintype n] [Fintype p]
    (mu beta gamma : ℝ) (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let thetaNext := (htSeqStep mu beta gamma xi thetaHat phi eps).2
    let N := normFactor mu phi
    let thetaBar := thetaHat - (gamma * beta / N) • Matrix.vecMulVec eps.ofLp phi.ofLp
    WithLp.toLp 2 (thetaTilde thetaNext thetaStar *ᵥ phi.ofLp) =
      (1 - gamma * beta * (‖phi‖ ^ 2 / N)) • eps -
        beta • WithLp.toLp 2 ((thetaBar - xi) *ᵥ phi.ofLp) := by
  intro thetaNext N thetaBar
  have hthetaNext : thetaNext = thetaBar - beta • (thetaBar - xi) :=
    htSeqStep_snd mu beta gamma xi thetaHat phi eps
  have hmat : thetaTilde thetaNext thetaStar =
      thetaTilde thetaHat thetaStar -
        (gamma * beta / N) • Matrix.vecMulVec eps.ofLp phi.ofLp -
        beta • (thetaBar - xi) := by
    rw [thetaTilde_def, hthetaNext]
    ext r c
    simp only [thetaBar, thetaTilde_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  apply PiLp.ext
  intro i
  rw [hmat, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_eq]
  have heps_i : (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp) i = eps.ofLp i := by
    simpa using (congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) heps).symm
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [heps_i]
  ring

private lemma ht_lyapunov_scalar_bound
    {N phiNorm epsNorm tNextNorm DNorm DPhiNorm cDE cDT wNormSq beta gamma dV : ℝ}
    (hN : 0 < N) (hphiN : phiNorm ^ 2 ≤ N) (hwNN : 0 ≤ wNormSq)
    (hDE : |cDE| ≤ DNorm * phiNorm * epsNorm)
    (hDT : |cDT| ≤ DNorm * phiNorm * tNextNorm)
    (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hgamma0 : 0 < gamma) (hgammaLt : gamma < Real.sqrt ((2 - beta) / beta))
    (halpha : 0 < htAlpha beta gamma)
    (hdV : dV =
      -(2 * gamma / N) * (1 - gamma * (phiNorm ^ 2 / N)) * tNextNorm ^ 2 -
        (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 -
        (2 * gamma * beta / N) * cDE -
        beta * (2 - beta) * DNorm ^ 2 +
        (4 * gamma * (1 - beta) / N) * cDT)
    (hcDE : cDE = cDT + beta * DPhiNorm ^ 2 + (gamma * beta * phiNorm ^ 2 / N) * cDE)
    (htNext : tNextNorm ^ 2 =
      (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 * epsNorm ^ 2 -
        2 * beta * (1 - gamma * beta * (phiNorm ^ 2 / N)) * cDE + beta ^ 2 * DPhiNorm ^ 2)
    (hw : wNormSq =
      (htAlpha beta gamma / (2 + htAlpha beta gamma) *
          (1 - gamma * beta * (phiNorm ^ 2 / N))) ^ 2 * epsNorm ^ 2 -
        2 * (htAlpha beta gamma / (2 + htAlpha beta gamma) *
            (1 - gamma * beta * (phiNorm ^ 2 / N))) * beta * cDE +
          beta ^ 2 * DPhiNorm ^ 2) :
    let alpha := htAlpha beta gamma
    let rate := gamma * alpha * (1 - gamma * beta) ^ 2 * (1 - alpha / (2 + alpha))
    dV ≤ -rate * (epsNorm ^ 2 / N) ∧ -rate * (epsNorm ^ 2 / N) ≤ 0 := by
  intro alpha rate
  have h2mb : 0 < 2 - beta := sub_pos.mpr hbeta2
  have hgammaSq : gamma ^ 2 < (2 - beta) / beta := by
    have hsq : gamma * gamma <
        Real.sqrt ((2 - beta) / beta) * Real.sqrt ((2 - beta) / beta) :=
      mul_self_lt_mul_self hgamma0.le hgammaLt
    rwa [← sq, Real.mul_self_sqrt (div_nonneg h2mb.le hbeta0.le)] at hsq
  have h2m1g : 0 < 2 - (1 + gamma ^ 2) * beta := by
    have hm := (lt_div_iff₀ hbeta0).mp hgammaSq
    linarith
  have hgb : gamma * beta < 1 := by
    have hsq : 0 ≤ (1 - gamma) ^ 2 * beta := mul_nonneg (sq_nonneg _) hbeta0.le
    linarith
  have hcPos : 0 < beta * (2 - (1 + gamma ^ 2) * beta) := mul_pos hbeta0 h2m1g
  set c := beta * (2 - (1 + gamma ^ 2) * beta)
  have hdV1 : dV =
      -(2 * gamma / N) * (1 - gamma * (phiNorm ^ 2 / N)) * tNextNorm ^ 2 -
        (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 -
        (2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * cDE -
        (2 * gamma * beta ^ 2 / N) * DPhiNorm ^ 2 -
        beta * (2 - beta) * DNorm ^ 2 +
        (2 * gamma * (2 - 3 * beta) / N) * cDT := by
    have hcDE' : (2 * gamma * beta / N) * cDE =
        (2 * gamma * beta / N) * cDT + (2 * gamma * beta ^ 2 / N) * DPhiNorm ^ 2 +
          (2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * cDE := by
      have hm := congrArg (fun z ↦ (2 * gamma * beta / N) * z) hcDE
      calc (2 * gamma * beta / N) * cDE
          = (2 * gamma * beta / N) *
              (cDT + beta * DPhiNorm ^ 2 + (gamma * beta * phiNorm ^ 2 / N) * cDE) := hm
        _ = (2 * gamma * beta / N) * cDT + (2 * gamma * beta ^ 2 / N) * DPhiNorm ^ 2 +
              (2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * cDE := by ring
    rw [hdV, hcDE']
    ring
  have hcDE_bd : -(2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * cDE ≤
      (2 * gamma ^ 2 * beta ^ 2 / N ^ 2) * phiNorm ^ 3 * DNorm * epsNorm := by
    have h1 : -cDE ≤ DNorm * phiNorm * epsNorm := (neg_le_abs cDE).trans hDE
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ 2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2)
    calc -(2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * cDE
        = (2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * (-cDE) := by ring
      _ ≤ (2 * gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * (DNorm * phiNorm * epsNorm) := hm
      _ = (2 * gamma ^ 2 * beta ^ 2 / N ^ 2) * phiNorm ^ 3 * DNorm * epsNorm := by ring
  have ham1 : 2 * phiNorm ^ 3 * DNorm * epsNorm ≤
      phiNorm ^ 2 * epsNorm ^ 2 + phiNorm ^ 4 * DNorm ^ 2 := by
    have hsq : 0 ≤ (phiNorm * epsNorm - phiNorm ^ 2 * DNorm) ^ 2 := sq_nonneg _
    linarith
  have hcs1 : (2 * gamma ^ 2 * beta ^ 2 / N ^ 2) * phiNorm ^ 3 * DNorm * epsNorm ≤
      (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 +
        (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N) * DNorm ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left ham1 (by positivity : 0 ≤ gamma ^ 2 * beta ^ 2 / N ^ 2)
    have hphi4 : (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 4 * DNorm ^ 2) ≤
        (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N) * DNorm ^ 2 := by
      have hdiv : phiNorm ^ 2 / N ≤ 1 := (div_le_one hN).mpr hphiN
      have hm2 := mul_le_mul_of_nonneg_left hdiv (by positivity :
        0 ≤ gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 * DNorm ^ 2 / N)
      have hlhs : (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 * DNorm ^ 2 / N) * (phiNorm ^ 2 / N) =
          (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 4 * DNorm ^ 2) := by ring
      have hrhs : (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 * DNorm ^ 2 / N) * 1 =
          (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N) * DNorm ^ 2 := by ring
      linarith
    have h2 : (gamma ^ 2 * beta ^ 2 / N ^ 2) * (2 * phiNorm ^ 3 * DNorm * epsNorm) =
        (2 * gamma ^ 2 * beta ^ 2 / N ^ 2) * phiNorm ^ 3 * DNorm * epsNorm := by ring
    have h3 :
        (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 2 * epsNorm ^ 2 + phiNorm ^ 4 * DNorm ^ 2) =
        (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 +
          (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 4 * DNorm ^ 2) := by ring
    calc (2 * gamma ^ 2 * beta ^ 2 / N ^ 2) * phiNorm ^ 3 * DNorm * epsNorm
        = (gamma ^ 2 * beta ^ 2 / N ^ 2) * (2 * phiNorm ^ 3 * DNorm * epsNorm) := h2.symm
      _ ≤ (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 2 * epsNorm ^ 2 + phiNorm ^ 4 * DNorm ^ 2) :=
          hm1
      _ = (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 +
            (gamma ^ 2 * beta ^ 2 / N ^ 2) * (phiNorm ^ 4 * DNorm ^ 2) := h3
      _ ≤ (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N ^ 2) * epsNorm ^ 2 +
            (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N) * DNorm ^ 2 := add_le_add le_rfl hphi4
  have hDbd : -beta * (2 - beta) * DNorm ^ 2 ≤
      -(beta * (2 - beta) * phiNorm ^ 2 / N) * DNorm ^ 2 := by
    have hdiv : phiNorm ^ 2 / N ≤ 1 := (div_le_one hN).mpr hphiN
    have hm := mul_le_mul_of_nonneg_left hdiv
      (mul_nonneg (mul_pos hbeta0 h2mb).le (sq_nonneg DNorm))
    calc -beta * (2 - beta) * DNorm ^ 2
        = -(beta * (2 - beta) * DNorm ^ 2 * 1) := by ring
      _ ≤ -(beta * (2 - beta) * DNorm ^ 2 * (phiNorm ^ 2 / N)) := neg_le_neg hm
      _ = -(beta * (2 - beta) * phiNorm ^ 2 / N) * DNorm ^ 2 := by ring
  have hlamLe : 1 - gamma ≤ 1 - gamma * (phiNorm ^ 2 / N) := by
    have hm := mul_le_mul_of_nonneg_left ((div_le_one hN).mpr hphiN) hgamma0.le
    linarith
  have htNextTerm : -(2 * gamma / N) * (1 - gamma * (phiNorm ^ 2 / N)) * tNextNorm ^ 2 ≤
      -(2 * gamma * (1 - gamma) / N) * tNextNorm ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hlamLe (by positivity : 0 ≤ 2 * gamma / N)
    have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg tNextNorm)
    calc -(2 * gamma / N) * (1 - gamma * (phiNorm ^ 2 / N)) * tNextNorm ^ 2
        = -(2 * gamma / N * (1 - gamma * (phiNorm ^ 2 / N)) * tNextNorm ^ 2) := by ring
      _ ≤ -(2 * gamma / N * (1 - gamma) * tNextNorm ^ 2) := neg_le_neg hm2
      _ = -(2 * gamma * (1 - gamma) / N) * tNextNorm ^ 2 := by ring
  have hcDT_bd : (2 * gamma * (2 - 3 * beta) / N) * cDT ≤
      (2 * gamma * |2 - 3 * beta| / N) * DNorm * phiNorm * tNextNorm := by
    have h1 : (2 - 3 * beta) * cDT ≤ |2 - 3 * beta| * (DNorm * phiNorm * tNextNorm) := by
      calc (2 - 3 * beta) * cDT ≤ |(2 - 3 * beta) * cDT| := le_abs_self _
        _ = |2 - 3 * beta| * |cDT| := abs_mul _ _
        _ ≤ |2 - 3 * beta| * (DNorm * phiNorm * tNextNorm) :=
            mul_le_mul_of_nonneg_left hDT (abs_nonneg _)
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * gamma / N)
    calc (2 * gamma * (2 - 3 * beta) / N) * cDT
        = (2 * gamma / N) * ((2 - 3 * beta) * cDT) := by ring
      _ ≤ (2 * gamma / N) * (|2 - 3 * beta| * (DNorm * phiNorm * tNextNorm)) := hm
      _ = (2 * gamma * |2 - 3 * beta| / N) * DNorm * phiNorm * tNextNorm := by ring
  have hsq2 : (2 * gamma * |2 - 3 * beta| / N) * DNorm * phiNorm * tNextNorm ≤
      (gamma ^ 2 * (2 - 3 * beta) ^ 2 / (c * N)) * tNextNorm ^ 2 +
        (c * phiNorm ^ 2 / N) * DNorm ^ 2 := by
    have hsq : 0 ≤ (gamma * |2 - 3 * beta| * tNextNorm - c * phiNorm * DNorm) ^ 2 := sq_nonneg _
    have hmul : 2 * (gamma * |2 - 3 * beta| * tNextNorm) * (c * phiNorm * DNorm) ≤
        (gamma * |2 - 3 * beta| * tNextNorm) ^ 2 + (c * phiNorm * DNorm) ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (c * N))
    have h1 : (1 / (c * N)) * (2 * (gamma * |2 - 3 * beta| * tNextNorm) * (c * phiNorm * DNorm)) =
        (2 * gamma * |2 - 3 * beta| / N) * DNorm * phiNorm * tNextNorm := by
      field_simp [hcPos.ne', hN.ne']
    have h2 : (1 / (c * N)) *
          ((gamma * |2 - 3 * beta| * tNextNorm) ^ 2 + (c * phiNorm * DNorm) ^ 2) =
        (gamma ^ 2 * (2 - 3 * beta) ^ 2 / (c * N)) * tNextNorm ^ 2 +
          (c * phiNorm ^ 2 / N) * DNorm ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      field_simp [hcPos.ne', hN.ne']
    linarith
  have hsplit_c :
      (gamma ^ 2 * beta ^ 2 * phiNorm ^ 2 / N) * DNorm ^ 2 -
        (beta * (2 - beta) * phiNorm ^ 2 / N) * DNorm ^ 2 =
      -(c * phiNorm ^ 2 / N) * DNorm ^ 2 := by
    dsimp only [c]; ring
  have hsplit_alpha :
      -(2 * gamma * (1 - gamma) / N) * tNextNorm ^ 2 +
        (gamma ^ 2 * (2 - 3 * beta) ^ 2 / (c * N)) * tNextNorm ^ 2 =
      -(gamma * alpha / N) * tNextNorm ^ 2 := by
    dsimp only [alpha, c]
    rw [htAlpha_def]
    field_simp [hcPos.ne', hN.ne']
    ring
  have hdV_inter : dV ≤
      -(gamma * alpha / N) * tNextNorm ^ 2 - (2 * gamma * beta ^ 2 / N) * DPhiNorm ^ 2 := by
    linarith
  have h2paPos : 0 < 2 + alpha := by linarith
  have hwMul : 0 ≤ (gamma * (2 + alpha) / N) * wNormSq := mul_nonneg (by positivity) hwNN
  have hidFinal :
      -(gamma * alpha / N) * tNextNorm ^ 2 - (2 * gamma * beta ^ 2 / N) * DPhiNorm ^ 2 +
        (gamma * (2 + alpha) / N) * wNormSq =
      -gamma * alpha * (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 *
          (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N) := by
    rw [htNext, hw]
    field_simp [hN.ne', h2paPos.ne']
    ring
  have hdV_lam : dV ≤
      -gamma * alpha * (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 *
        (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N) := by
    linarith
  have h1gb_nn : 0 ≤ 1 - gamma * beta := by linarith
  have h1gbl_le : 1 - gamma * beta ≤ 1 - gamma * beta * (phiNorm ^ 2 / N) := by
    have hm := mul_le_mul_of_nonneg_left ((div_le_one hN).mpr hphiN) (mul_pos hgamma0 hbeta0).le
    linarith
  have hsq_lam : (1 - gamma * beta) ^ 2 ≤ (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self h1gb_nn h1gbl_le
  have h1maPos : 0 < 1 - alpha / (2 + alpha) := by
    have : 1 - alpha / (2 + alpha) = 2 / (2 + alpha) := by
      field_simp [h2paPos.ne']; ring
    rw [this]; positivity
  have hfactor : 0 ≤ gamma * alpha * (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N) := by
    positivity
  have hcomp := mul_le_mul_of_nonneg_right hsq_lam hfactor
  have hlhs_eq : (1 - gamma * beta) ^ 2 *
        (gamma * alpha * (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N)) =
      rate * (epsNorm ^ 2 / N) := by
    dsimp only [rate]; ring
  have hrhs_eq : (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 *
        (gamma * alpha * (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N)) =
      gamma * alpha * (1 - gamma * beta * (phiNorm ^ 2 / N)) ^ 2 *
        (1 - alpha / (2 + alpha)) * (epsNorm ^ 2 / N) := by ring
  rw [hlhs_eq, hrhs_eq] at hcomp
  refine ⟨by linarith, ?_⟩
  have hrnn : 0 ≤ rate * (epsNorm ^ 2 / N) := by
    dsimp only [rate]; positivity
  linarith

/-- One-step Lyapunov inequality for the High-Order Tuner (`eqn:ht_Lyapunov_increment`,
`c_appendix.tex:192`): under `μ > 0`, `0 < β < 2`, `0 < γ < √((2 - β) / β)`, and `α > 0`,
`ΔV_k ≤ -γ α (1 - γ β)² (1 - α / (2 + α)) ‖ε_{k+1}‖² / N_k ≤ 0`. -/
theorem htLyapunov_step_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {mu beta gamma : ℝ} (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hgamma0 : 0 < gamma) (hgammaLt : gamma < Real.sqrt ((2 - beta) / beta))
    (halpha : 0 < htAlpha beta gamma)
    (thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ)
    (phi : EuclideanSpace ℝ (n ⊕ p)) (eps : EuclideanSpace ℝ m)
    (heps : eps = WithLp.toLp 2 (thetaTilde thetaHat thetaStar *ᵥ phi.ofLp)) :
    let step := htSeqStep mu beta gamma xi thetaHat phi eps
    let alpha := htAlpha beta gamma
    let rate := gamma * alpha * (1 - gamma * beta) ^ 2 * (1 - alpha / (2 + alpha))
    htLyapunov thetaStar step.1 step.2 - htLyapunov thetaStar xi thetaHat ≤
        -rate * (‖eps‖ ^ 2 / normFactor mu phi) ∧
      -rate * (‖eps‖ ^ 2 / normFactor mu phi) ≤ 0 := by
  intro step alpha rate
  set N := normFactor mu phi
  set thetaBar := thetaHat - (gamma * beta / N) • Matrix.vecMulVec eps.ofLp phi.ofLp
  set thetaTildeNext := WithLp.toLp 2 (thetaTilde step.2 thetaStar *ᵥ phi.ofLp)
  set diffPhi := WithLp.toLp 2 ((thetaBar - xi) *ᵥ phi.ofLp)
  set w := (alpha / (2 + alpha) * (1 - gamma * beta * (‖phi‖ ^ 2 / N))) • eps - beta • diffPhi
  have hNpos : 0 < N := normFactor_pos hmu phi
  have hphiN : ‖phi‖ ^ 2 ≤ N := normFactor_ge_norm_sq mu phi
  have hDPhi : ‖diffPhi‖ ≤ ‖thetaBar - xi‖ * ‖phi‖ :=
    norm_toLp_mulVec_le_frobenius (thetaBar - xi) phi
  have hDE : |⟪diffPhi, eps⟫_ℝ| ≤ ‖thetaBar - xi‖ * ‖phi‖ * ‖eps‖ :=
    (abs_real_inner_le_norm diffPhi eps).trans
      (mul_le_mul_of_nonneg_right hDPhi (norm_nonneg eps))
  have hDT : |⟪diffPhi, thetaTildeNext⟫_ℝ| ≤ ‖thetaBar - xi‖ * ‖phi‖ * ‖thetaTildeNext‖ :=
    (abs_real_inner_le_norm diffPhi thetaTildeNext).trans
      (mul_le_mul_of_nonneg_right hDPhi (norm_nonneg thetaTildeNext))
  have hdV := htLyapunov_step_eq_base hmu beta gamma thetaStar xi thetaHat phi eps heps
  dsimp only at hdV
  have hap := ht_a_posteriori_predictionError_eq mu beta gamma thetaStar xi thetaHat phi eps heps
  dsimp only at hap
  have hap' : thetaTildeNext =
      (1 - gamma * beta * (‖phi‖ ^ 2 / N)) • eps - beta • diffPhi := hap
  have heps_eq : eps = thetaTildeNext + beta • diffPhi +
      (gamma * beta * ‖phi‖ ^ 2 / N) • eps := by
    rw [hap']
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcDE : ⟪diffPhi, eps⟫_ℝ = ⟪diffPhi, thetaTildeNext⟫_ℝ + beta * ‖diffPhi‖ ^ 2 +
      (gamma * beta * ‖phi‖ ^ 2 / N) * ⟪diffPhi, eps⟫_ℝ := by
    conv_lhs => rw [heps_eq]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have htNextSq : ‖thetaTildeNext‖ ^ 2 =
      (1 - gamma * beta * (‖phi‖ ^ 2 / N)) ^ 2 * ‖eps‖ ^ 2 -
        2 * beta * (1 - gamma * beta * (‖phi‖ ^ 2 / N)) * ⟪diffPhi, eps⟫_ℝ +
        beta ^ 2 * ‖diffPhi‖ ^ 2 := by
    rw [hap', norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm eps diffPhi]
    ring
  have hwSq : ‖w‖ ^ 2 =
      (alpha / (2 + alpha) * (1 - gamma * beta * (‖phi‖ ^ 2 / N))) ^ 2 * ‖eps‖ ^ 2 -
        2 * (alpha / (2 + alpha) * (1 - gamma * beta * (‖phi‖ ^ 2 / N))) * beta *
          ⟪diffPhi, eps⟫_ℝ + beta ^ 2 * ‖diffPhi‖ ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm eps diffPhi]
    ring
  exact ht_lyapunov_scalar_bound hNpos hphiN (sq_nonneg ‖w‖) hDE hDT hbeta0 hbeta2 hgamma0 hgammaLt
    halpha hdV hcDE htNextSq hwSq

private lemma htLyapunov_bounds {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {thetaStar xi thetaHat : Matrix m (n ⊕ p) ℝ} {B : ℝ}
    (hB : htLyapunov thetaStar xi thetaHat ≤ B) :
    ‖thetaHat - thetaStar‖ ≤ 2 * Real.sqrt B ∧ ‖xi‖ ≤ ‖thetaStar‖ + Real.sqrt B := by
  rw [htLyapunov_def] at hB
  have hxi : ‖xi - thetaStar‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖thetaHat - xi‖])
  have hdiff : ‖thetaHat - xi‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖xi - thetaStar‖])
  refine ⟨?_, ?_⟩
  · have htri : thetaHat - thetaStar = (thetaHat - xi) + (xi - thetaStar) := by abel
    rw [htri]
    calc ‖(thetaHat - xi) + (xi - thetaStar)‖
        ≤ ‖thetaHat - xi‖ + ‖xi - thetaStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt B + Real.sqrt B := add_le_add hdiff hxi
      _ = 2 * Real.sqrt B := by ring
  · have htri : xi = (xi - thetaStar) + thetaStar := by abel
    rw [htri]
    calc ‖(xi - thetaStar) + thetaStar‖
        ≤ ‖xi - thetaStar‖ + ‖thetaStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt B + ‖thetaStar‖ := add_le_add hxi le_rfl
      _ = ‖thetaStar‖ + Real.sqrt B := add_comm _ _

/-- Proposition 3 (`pro:ht_Lyapunov`, `5_ht_adaptive_control.tex:99-109`):
Under `μ > 0`, `0 < β < 2`, `0 < γ < √((2 - β) / β)`, and `α > 0`,
`V_k = ‖Ξ̂_k - Θ_*‖_F² + ‖Θ̂_k - Ξ̂_k‖_F²` is a nonincreasing Lyapunov function for
Algorithm 2 (`htAdaptStep`), satisfying `eqn:ht_Lyapunov_increment` at every step and ensuring
uniform boundedness of `Θ̃_k`, `Ξ̂_k`, and the auxiliary state `s_k` for all `k`. -/
theorem pro_ht_Lyapunov
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    (hB : LinearIndependent ℝ B.col) (hMatch : Am = Ap + B * KStar)
    (a : p → EuclideanSpace ℝ m) (f : p → EuclideanSpace ℝ n → ℝ)
    (r : ℕ → EuclideanSpace ℝ m) {mu beta gamma : ℝ}
    (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hgamma0 : 0 < gamma) (hgammaLt : gamma < Real.sqrt ((2 - beta) / beta))
    (halpha : 0 < htAlpha beta gamma)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ s₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := htAdaptStep mu beta gamma
    let thetaStar := thetaParam KStar a
    let xiHat : ℕ → Matrix m (n ⊕ p) ℝ := fun k ↦
      if k = 0 then theta₀ else adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
    let V : ℕ → ℝ := fun k ↦
      htLyapunov thetaStar (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
    let epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
    let N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu
    let alpha := htAlpha beta gamma
    let rate := gamma * alpha * (1 - gamma * beta) ^ 2 * (1 - alpha / (2 + alpha))
    (∀ k : ℕ,
      V (k + 1) - V k ≤ -rate * (‖epsNext k‖ ^ 2 / N k) ∧
        -rate * (‖epsNext k‖ ^ 2 / N k) ≤ 0) ∧
      Antitone V ∧
      (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
        ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar‖ ≤ Bθ) ∧
      (∃ Bξ : ℝ, 0 ≤ Bξ ∧
        (∀ k : ℕ, ‖xiHat k‖ ≤ Bξ) ∧
        (∀ k : ℕ, ‖adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ≤ Bξ)) := by
  intro adapt thetaStar xiHat V epsNext N alpha rate
  have hinc : ∀ k : ℕ,
      V (k + 1) - V k ≤ -rate * (‖epsNext k‖ ^ 2 / N k) ∧
        -rate * (‖epsNext k‖ ^ 2 / N k) ≤ 0 := by
    intro k
    have hstep := adaptiveControlLoop_ht_step Ap B a f Am r mu beta gamma xp₀ xm₀ theta₀ s₀ k
    have heps : epsNext k =
        WithLp.toLp 2 (thetaTilde
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar *ᵥ
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k).ofLp) :=
      adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ s₀ hB hMatch k
    have hle := htLyapunov_step_le hmu hbeta0 hbeta2 hgamma0 hgammaLt halpha thetaStar
      (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
      (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k) heps
    have hfst : xiHat (k + 1) =
        (htSeqStep mu beta gamma (xiHat k)
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k)).1 :=
      congrArg Prod.fst hstep
    have hsnd : adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (k + 1) =
        (htSeqStep mu beta gamma (xiHat k)
          (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
          (adaptiveRegressor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) (epsNext k)).2 :=
      congrArg Prod.snd hstep
    dsimp only [V, N]
    rw [hfst, hsnd, adaptiveNormFactor_def]
    exact hle
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have ⟨h1, h2⟩ := hinc k
    linarith
  have hbd : ∀ k : ℕ,
      ‖adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k - thetaStar‖ ≤
          2 * Real.sqrt (V 0) ∧
        ‖xiHat k‖ ≤ ‖thetaStar‖ + Real.sqrt (V 0) :=
    fun k ↦ htLyapunov_bounds (hanti (Nat.zero_le k))
  refine ⟨hinc, hanti, ?_, ?_⟩
  · refine ⟨2 * Real.sqrt (V 0), by positivity, fun k ↦ ?_⟩
    rw [thetaTilde_def]
    exact (hbd k).1
  · refine ⟨max ‖s₀‖ (‖thetaStar‖ + Real.sqrt (V 0)),
        (norm_nonneg s₀).trans (le_max_left _ _), ?_, ?_⟩
    · intro k
      exact (hbd k).2.trans (le_max_right _ _)
    · intro k
      cases k with
      | zero =>
        rw [adaptiveAuxState_zero]
        exact le_max_left _ _
      | succ j =>
        have heq : adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ (j + 1) =
            xiHat (j + 1) := by
          dsimp only [xiHat]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [heq]
        exact (hbd (j + 1)).2.trans (le_max_right _ _)

/-- Theorem 2 (`thm:ht_error_bounded`, `5_ht_adaptive_control.tex:122-127`, `d_appendix.tex`):
Under Assumption 1 (`PlantAssumptions`), Schur stability of `A_m`, the matching condition
`A_m = A_p + B K_*`, bounded reference input `‖r_k‖ ≤ rmax`, `μ > 0`, `0 < β < 2`,
`0 < γ < √((2 - β) / β)`, and `α > 0`, Algorithm 1 with the High-Order Tuner adaptive law
(`htAdaptStep`) guarantees uniform boundedness of parameter error `Θ̃_k` and plant state `x_{pk}`,
and asymptotic state-error convergence `‖e_k‖ → 0` as `k → ∞`. -/
theorem thm_ht_error_bounded
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    {a : p → EuclideanSpace ℝ m} {f : p → EuclideanSpace ℝ n → ℝ} {M : p → NNReal}
    (hAsn : PlantAssumptions Ap B f M)
    (hAm : Am.IsSchurStable) (hMatch : Am = Ap + B * KStar)
    (r : ℕ → EuclideanSpace ℝ m) {rmax mu beta gamma : ℝ}
    (hr : ∀ k : ℕ, ‖r k‖ ≤ rmax)
    (hmu : 0 < mu) (hbeta0 : 0 < beta) (hbeta2 : beta < 2)
    (hgamma0 : 0 < gamma) (hgammaLt : gamma < Real.sqrt ((2 - beta) / beta))
    (halpha : 0 < htAlpha beta gamma)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ s₀ : Matrix m (n ⊕ p) ℝ) :
    let adapt := htAdaptStep mu beta gamma
    let thetaStar := thetaParam KStar a
    (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
      ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k) thetaStar‖ ≤ Bθ) ∧
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
      ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ≤ Bx) ∧
    Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖)
      atTop (𝓝 0) := by
  intro adapt thetaStar
  obtain ⟨hinc, _, hBθ, _⟩ := pro_ht_Lyapunov
    ((plantAssumptions_iff Ap B f M).mp hAsn).2.1 hMatch a f r hmu hbeta0 hbeta2
    hgamma0 hgammaLt halpha xp₀ xm₀ theta₀ s₀
  set xiHat : ℕ → Matrix m (n ⊕ p) ℝ := fun k ↦
    if k = 0 then theta₀ else adaptiveAuxState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k
  set V : ℕ → ℝ := fun k ↦
    htLyapunov thetaStar (xiHat k) (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k)
  set epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
  set N := adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu
  set alpha := htAlpha beta gamma
  set rate := gamma * alpha * (1 - gamma * beta) ^ 2 * (1 - alpha / (2 + alpha))
  have h2mb : 0 < 2 - beta := sub_pos.mpr hbeta2
  have hgammaSq : gamma ^ 2 < (2 - beta) / beta := by
    have hsq : gamma * gamma <
        Real.sqrt ((2 - beta) / beta) * Real.sqrt ((2 - beta) / beta) :=
      mul_self_lt_mul_self hgamma0.le hgammaLt
    rwa [← sq, Real.mul_self_sqrt (div_nonneg h2mb.le hbeta0.le)] at hsq
  have hgb : gamma * beta < 1 := by
    have h1 : gamma ^ 2 * beta < 2 - beta := (lt_div_iff₀ hbeta0).mp hgammaSq
    have hsq : 0 ≤ (1 - gamma) ^ 2 * beta := mul_nonneg (sq_nonneg _) hbeta0.le
    linarith
  have hratePos : 0 < rate := by
    have h1gb : 0 < 1 - gamma * beta := sub_pos.mpr hgb
    have h2pa : 0 < 2 + alpha := by linarith
    have h1ma : 0 < 1 - alpha / (2 + alpha) := by
      have : 1 - alpha / (2 + alpha) = 2 / (2 + alpha) := by
        field_simp [h2pa.ne']; ring
      rw [this]; positivity
    dsimp only [rate]
    positivity
  have hsum : ∀ K : ℕ, ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤ V 0 / rate := by
    intro K
    have hle : ∑ k ∈ Finset.range K, (‖epsNext k‖ ^ 2 / N k) ≤
        ∑ k ∈ Finset.range K, (V k - V (k + 1)) / rate := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := (hinc k).1
      exact (le_div_iff₀ hratePos).mpr (by linarith)
    rw [← Finset.sum_div, Finset.sum_range_sub' V K] at hle
    have hVK : 0 ≤ V K := htLyapunov_nonneg _ _ _
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hratePos.le)
  have hlim : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2 / N k) atTop (𝓝 0) := by
    have hpos : ∀ k : ℕ, 0 ≤ ‖epsNext k‖ ^ 2 / N k := fun k ↦ by
      dsimp only [N]
      rw [adaptiveNormFactor_def]
      exact div_nonneg (sq_nonneg _) (normFactor_pos hmu _).le
    exact (summable_of_sum_range_le hpos hsum).tendsto_atTop_zero
  obtain ⟨hBx, heLim⟩ :=
    closedLoop_bounded_and_tendsto_zero hAsn hAm hMatch r hmu hr adapt xp₀ xm₀ theta₀ s₀ hlim
  exact ⟨hBθ, hBx, heLim⟩

/-- Concrete non-vacuity witness instantiating `thm_ht_error_bounded` with
`μ = 1, β = 2 / 3, γ = 1 / 2` on a nontrivial 2-state nonlinear controllable plant with nonzero
initial tracking error. -/
theorem ht_adaptive_control_witness :
    let Ap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let KStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -1 / 2]]
    let Am : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 1 / 2]]
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Real.sin (x.ofLp 0)
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let adapt := htAdaptStep (n := Fin 2) (p := Fin 1) (m := Fin 1) 1 (2 / 3) (1 / 2)
    let xp₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xm₀ : EuclideanSpace ℝ (Fin 2) := 0
    let theta₀ : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 0
    (∃ Bθ : ℝ, 0 ≤ Bθ ∧ ∀ k : ℕ,
      ‖thetaTilde (adaptiveThetaHat Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k)
        (thetaParam KStar a)‖ ≤ Bθ) ∧
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ,
      ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k‖ ≤ Bx) ∧
    Tendsto (fun k : ℕ ↦ ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ theta₀ k‖)
      atTop (𝓝 0) := by
  intro Ap B KStar Am a f r adapt xp₀ xm₀ theta₀
  obtain ⟨hAsn, hAm, hMatch, hr, _⟩ := concretePlant_assumptions_witness
  have hgammaLt : (1 / 2 : ℝ) < Real.sqrt ((2 - (2 / 3 : ℝ)) / (2 / 3 : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have halpha : 0 < htAlpha (2 / 3) (1 / 2) := by
    rw [htAlpha_def]
    norm_num
  exact thm_ht_error_bounded hAsn hAm hMatch r hr one_pos (by norm_num) (by norm_num)
    (by norm_num) hgammaLt halpha xp₀ xm₀ theta₀ theta₀

end HighOrderLyapunov

end Papers.arxiv_2204_12634
