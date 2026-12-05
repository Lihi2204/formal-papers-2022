module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2211_16300.FlexibleDualMPC

/-!
# Flexible Dual Adaptive MPC: Remark 3 Cumulative Dual Relaxation Theorems

This module exports the Remark 3 cumulative non-recursive dual approximation (Equations (44)–(45),
`main_ESM.tex:531–578`) of **Theorem 1 (Flexible Tubes)** for Problem (43) in Anilkumar Parsi,
Diyou Liu, Andrea Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact set-membership
reformulation"* (`arXiv:2211.16300v1`).

## Main declarations

* `IsFeasibleFTOptProblemApprox`, `isFeasibleFTOptProblemApprox_def`: constraint feasibility for
  Problem (43) under the Remark 3 cumulative dual approximation (Equations (44)–(45)).
* `ftApproxAppliedControl_mem_constraints_of_feasible`: one-step safety and successor tube
  inclusion under `IsFeasibleFTOptProblemApprox`.
* `isFeasibleFTOptProblemApprox_congr_hist`, `isFeasibleFTOptProblemApprox_causalHistory_iff`:
  causal history agreement and truncation invariance for `IsFeasibleFTOptProblemApprox`.
* `ft_approx_step_recursive_feasibility`: single-step shifted recursive feasibility for the
  Remark 3 cumulative dual relaxation.
* `FTApproxCand`: decision variable bundle for the Remark 3 flexible tube MPC problem.
* `FTApproxClosedLoopStep`: closed-loop step invariant bundle at time step $k$ for Problem (43)
  under the Remark 3 approximation (Equations (44)–(45), `IsFeasibleFTOptProblemApprox`) and
  `IsFTClosedLoopCommon`.
* `ft_approx_dual_adaptive_mpc_recursive_feasibility_and_safety`: **Theorem 1** for the Remark 3
  cumulative dual relaxation — recursive feasibility, **Lemma 1** set-membership consistency,
  projected LMS parameter updates (Equation (10)), Assumptions 1–2 preservation, and closed-loop
  safety $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$.
* `ft_approx_dual_adaptive_mpc_of_rightInverse`: right-inverse corollary of **Theorem 1** for
  the Remark 3 relaxation via `exists_setpointSubspace_of_rightInverse` (Equation (12)).
* `ft_approx_mpc_controller_recursive_feasibility_and_safety`,
  `ft_approx_mpc_controller_of_rightInverse`: closed-loop controller formulations for arbitrary
  online causal solvers `mpcStep` returning feasible Remark 3 candidates.

## Formalization notes

See `Papers.arxiv_2211_16300.FlexibleDualMPC` for Equations (43) and (46) formalization notes.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

section FTApproxFeas

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
  (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
  (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
  (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
  (h_θ_k : Fin n_θ → ℝ) (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
  (Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
  (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
  (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ) (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
  (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ) (k : ℕ)
  (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
  (h_x h_x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_bar v : Fin (N + 1) → Fin m → ℝ)
  (Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
  (ΨΔTilde : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ)
  (hθHat : Fin (N + 1) → Fin n_θ → ℝ)
  (xHat : Fin (N_p + 1) → Fin n → ℝ) (uHat : Fin N_p → Fin m → ℝ)

/-- Constraint feasibility predicate for Problem (43) under the Remark 3 cumulative non-recursive
dual approximation (Equations (44)–(45), `main_ESM.tex:531–548`). -/
def IsFeasibleFTOptProblemApprox : Prop :=
  let x_comb := combinedPredState x_hist (extendFinState xHat) (k : ℤ)
  let u_comb := combinedPredInput u_hist (extendFinInput uHat) (k : ℤ)
  SatisfiesSetpointSubspace sys θ_bar_k N k r u_bar ∧
  SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
    h_x (fun l : Fin N ↦ v l.castSucc) ∧
  SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁_N Λ₂_N
    (r (k + N)) (h_x (Fin.last N)) (v (Fin.last N)) ∧
  SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
    (fun l : Fin N_p ↦ v ⟨l.val, by omega⟩) xHat uHat ∧
  hθHat 0 = h_θ_k ∧
  (∀ l : Fin N_p, SatisfiesEPPSDualApproxStep H_θ h_θ_k
    (predictedDeltaMatrix sys H_w x_comb u_comb (τ + (l.val + 1)) ((l.val : ℤ) + 1))
    (predictedDeltaRHS sys H_w h_w x_comb u_comb (τ + (l.val + 1)) ((l.val : ℤ) + 1))
    (Ψθ l) (ΨΔTilde l) (hθHat ⟨l.val + 1, by omega⟩)) ∧
  (∀ l : Fin (N + 1), N_p ≤ l.val → hθHat l = hθHat ⟨N_p, Nat.lt_succ_of_le hNp⟩) ∧
  SatisfiesFTPSTConstraints sys K H_x w_bar
    (fun l : Fin N ↦ vertexMap (hθHat l.castSucc)) Λ₂ k x_k r
    h_x_hat (fun l : Fin N ↦ v l.castSucc)

theorem isFeasibleFTOptProblemApprox_def :
    IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r
      h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat ↔
      let x_comb := combinedPredState x_hist (extendFinState xHat) (k : ℤ)
      let u_comb := combinedPredInput u_hist (extendFinInput uHat) (k : ℤ)
      SatisfiesSetpointSubspace sys θ_bar_k N k r u_bar ∧
      SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
        h_x (fun l : Fin N ↦ v l.castSucc) ∧
      SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁_N Λ₂_N
        (r (k + N)) (h_x (Fin.last N)) (v (Fin.last N)) ∧
      SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
        (fun l : Fin N_p ↦ v ⟨l.val, by omega⟩) xHat uHat ∧
      hθHat 0 = h_θ_k ∧
      (∀ l : Fin N_p, SatisfiesEPPSDualApproxStep H_θ h_θ_k
        (predictedDeltaMatrix sys H_w x_comb u_comb (τ + (l.val + 1)) ((l.val : ℤ) + 1))
        (predictedDeltaRHS sys H_w h_w x_comb u_comb (τ + (l.val + 1)) ((l.val : ℤ) + 1))
        (Ψθ l) (ΨΔTilde l) (hθHat ⟨l.val + 1, by omega⟩)) ∧
      (∀ l : Fin (N + 1), N_p ≤ l.val → hθHat l = hθHat ⟨N_p, Nat.lt_succ_of_le hNp⟩) ∧
      SatisfiesFTPSTConstraints sys K H_x w_bar
        (fun l : Fin N ↦ vertexMap (hθHat l.castSucc)) Λ₂ k x_k r
        h_x_hat (fun l : Fin N ↦ v l.castSucc) := by rfl

end FTApproxFeas

/-- One-step constraint satisfaction and successor tube inclusion for the Remark 3 cumulative
dual relaxation (`IsFeasibleFTOptProblemApprox`). -/
theorem ftApproxAppliedControl_mem_constraints_of_feasible
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ_k : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {h_x h_x_hat : Fin (N + 1) → Fin n_x → ℝ} {u_bar v : Fin (N + 1) → Fin m → ℝ}
    {Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ}
    {ΨΔTilde : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ}
    {hθHat : Fin (N + 1) → Fin n_θ → ℝ}
    {xHat : Fin (N_p + 1) → Fin n → ℝ} {uHat : Fin N_p → Fin m → ℝ}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hΛ₁ : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁ l))
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ_k) i (Λ₂ l i))
    (hΘ_hull : H_θ.halfspacePolyhedron h_θ_k ⊆ convexHull ℝ (Set.range (vertexMap h_θ_k)))
    (hFeas : IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r
      h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat) :
    (x_k, tubeControlLaw K (r k) (v 0) x_k) ∈ Z.carrier ∧
      ∀ θ_star ∈ H_θ.halfspacePolyhedron h_θ_k, ∀ w_k ∈ H_w.halfspacePolyhedron h_w,
        sys.step θ_star x_k (tubeControlLaw K (r k) (v 0) x_k) w_k ∈
          flexibleTubeSet H_x (r (k + 1)) (h_x ⟨1, by omega⟩) :=
  ft_rst_one_step_of_constraints hN hw_bar hΛ₁ hΛ₂ hΘ_hull hFeas.2.1

section FTApproxHist

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} {hNp : N_p ≤ N}
  {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
  {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
  {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
  {h_θ_k : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
  {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
  {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {θ_bar_k : Fin p → ℝ} {x_hist x_hist' : ℤ → Fin n → ℝ} {u_hist u_hist' : ℤ → Fin m → ℝ}
  {k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
  {h_x h_x_hat : Fin (N + 1) → Fin n_x → ℝ} {u_bar v : Fin (N + 1) → Fin m → ℝ}
  {Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ}
  {ΨΔTilde : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ}
  {hθHat : Fin (N + 1) → Fin n_θ → ℝ}
  {xHat : Fin (N_p + 1) → Fin n → ℝ} {uHat : Fin N_p → Fin m → ℝ}

/-- Transport of `IsFeasibleFTOptProblemApprox` along any history agreement strictly before time
$k$. -/
theorem isFeasibleFTOptProblemApprox_congr_hist
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r
        h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat ↔
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist' u_hist' k x_k r
        h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat := by
  have hx_eq := combinedPredState_eq_of_lt (extendFinState xHat) k hx
  have hu_eq := combinedPredInput_eq_of_lt (extendFinInput uHat) k hu
  simp only [isFeasibleFTOptProblemApprox_def, hx_eq, hu_eq]

/-- Evaluating `IsFeasibleFTOptProblemApprox` on `causalHistory` truncated at $k$ is equivalent to
evaluating it on the untruncated history `(x_hist, u_hist)`. -/
theorem isFeasibleFTOptProblemApprox_causalHistory_iff :
    IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k (causalHistory x_hist k) (causalHistory u_hist k) k x_k r
        h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat ↔
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r
        h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat :=
  isFeasibleFTOptProblemApprox_congr_hist
    (fun _ ht ↦ causalHistory_of_lt x_hist k ht) (fun _ ht ↦ causalHistory_of_lt u_hist k ht)

end FTApproxHist

/-- **Single-Step Recursive Feasibility for the Remark 3 Flexible Tube Relaxation** (Equations
(44)–(46), Section 5.1, `main_ESM.tex:531–578`): if `IsFeasibleFTOptProblemApprox` holds at step
$k$ and $x_{k+1} \in \mathbb{X}_{1|k}^F$, then the shifted Remark 3 candidate with identity
cumulative dual multipliers $(\tilde{\Psi}_\theta, \tilde{\Psi}_\Delta) = (I, 0)$ is feasible at
step $k + 1$. -/
theorem ft_approx_step_recursive_feasibility
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ_k h_θ_next : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k θ_bar_next : Fin p → ℝ} {x_hist x_hist_next : ℤ → Fin n → ℝ}
    {u_hist u_hist_next : ℤ → Fin m → ℝ} {k : ℕ} {x_k x_next : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {h_x h_x_hat : Fin (N + 1) → Fin n_x → ℝ}
    {u_bar v : Fin (N + 1) → Fin m → ℝ} {Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ}
    {ΨΔTilde : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ}
    {hθHat : Fin (N + 1) → Fin n_θ → ℝ}
    {xHat : Fin (N_p + 1) → Fin n → ℝ} {uHat : Fin N_p → Fin m → ℝ}
    (u_bar_next : Fin (N + 1) → Fin m → ℝ)
    (hFeas : IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r
      h_x h_x_hat u_bar v Ψθ ΨΔTilde hθHat xHat uHat)
    (hx_next : x_next ∈ flexibleTubeSet H_x (r (k + 1)) (h_x ⟨1, by omega⟩))
    (hVert_sub : ∀ j : Fin q_θ,
      vertexMap h_θ_next j ∈ convexHull ℝ (Set.range (vertexMap h_θ_k)))
    (hu_bar_next : SatisfiesSetpointSubspace sys θ_bar_next N (k + 1) r u_bar_next) :
    let h_x_next : Fin (N + 1) → Fin n_x → ℝ := fun l ↦
      if h : l.val < N then h_x ⟨l.val + 1, by omega⟩
      else ftTerminalRHSShift H_x (h_x (Fin.last N)) (r (k + N)) (r (k + 1 + N))
    let v_next : Fin (N + 1) → Fin m → ℝ := fun l ↦
      if h : l.val < N then v ⟨l.val + 1, by omega⟩
      else v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N))
    let v_pred : Fin N_p → Fin m → ℝ := fun l ↦ v_next ⟨l.val, by omega⟩
    IsFeasibleFTOptProblemApprox (τ := τ) hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_next vertexMap
      (shiftFTLambda1 Λ₁ Λ₁_N) (shiftFTLambda2 Λ₂ Λ₂_N) Λ₁_N Λ₂_N
      θ_bar_next x_hist_next u_hist_next (k + 1) x_next r
      h_x_next h_x_next u_bar_next v_next (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ h_θ_next)
      (predictedStateRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred)
      (predictedInputRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred) := by
  rw [isFeasibleFTOptProblemApprox_def] at hFeas
  rcases hFeas with ⟨_, hRST, hTerm, _, _, _, _, _⟩
  rcases ft_shifted_rst_terminal_pst hN hRST hTerm hx_next hVert_sub with ⟨hRST', hTerm', hPST'⟩
  rw [shiftFTStateRHS_def, shiftFTFeedforward_def] at hRST' hTerm' hPST'
  rw [isFeasibleFTOptProblemApprox_def]
  exact ⟨hu_bar_next, hRST', hTerm',
    satisfiesPredictedMeasurements_rollout sys K θ_bar_next N_p (k + 1) x_next r _, rfl,
    fun l ↦ by rw [satisfiesEPPSDualApproxStep_def]; exact satisfiesEPPSDualStep_identity _ _ _ _,
    fun _ _ ↦ rfl, hPST'⟩

/-- Closed-loop step invariant predicate at time $k$ for Problem (43) under the Remark 3
cumulative dual relaxation (Equations (44)–(45) and Theorem 1). -/
structure FTApproxClosedLoopStep {n m p n_c n_x n_θ q_θ n_w N N_p : ℕ} (τ : ℕ) (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
    (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
    (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ) (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (μ_lms lam_c : ℝ) (θ_star : Fin p → ℝ) (w_seq : ℕ → Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (x_full : ℤ → Fin n → ℝ) (u_full : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_bar_seq : ℕ → Fin p → ℝ)
    (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (hx_seq hxHat_seq : ℕ → Fin (N + 1) → Fin n_x → ℝ)
    (uBar_seq v_seq : ℕ → Fin (N + 1) → Fin m → ℝ)
    (Ψθ_seq : ℕ → Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
    (ΨΔTilde_seq : ℕ → ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ)
    (hθHat_seq : ℕ → Fin (N + 1) → Fin n_θ → ℝ) (xHat_seq : ℕ → Fin (N_p + 1) → Fin n → ℝ)
    (uHat_seq : ℕ → Fin N_p → Fin m → ℝ) (k : ℕ) : Prop where
  u_eq : u_seq k = tubeControlLaw K (r k) (v_seq k 0) (x_seq k)
  approx_feas :
    IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ (h_θ_seq k) vertexMap
      (Λ₁_seq k) (Λ₂_seq k) Λ₁_N Λ₂_N (θ_bar_seq k) x_full u_full k (x_seq k) r
      (hx_seq k) (hxHat_seq k) (uBar_seq k) (v_seq k)
      (Ψθ_seq k) (ΨΔTilde_seq k) (hθHat_seq k) (xHat_seq k) (uHat_seq k)
  common :
    IsFTClosedLoopCommon τ sys Z H_w h_w K H_x H_θ vertexMap Λ₂_N μ_lms lam_c θ_star w_seq
      x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq k

/-- Decision variable bundle for Problem (43) under the Remark 3 cumulative non-recursive dual
approximation (Equations (44)–(45), `main_ESM.tex:531–548`). -/
@[ext]
structure FTApproxCand (n m n_x n_θ τ n_w N N_p : ℕ) where
  /-- Robust state tube hyperplane offset vectors $\{h_{x_{l|k}}\}_{l=0}^N$. -/
  hx : Fin (N + 1) → Fin n_x → ℝ
  /-- Predicted state tube hyperplane offset vectors $\{\hat{h}_{x_{l|k}}\}_{l=0}^N$. -/
  hxHat : Fin (N + 1) → Fin n_x → ℝ
  /-- Estimated reference-tracking input setpoints $\{\bar{u}_{l|k}\}_{l=0}^N$. -/
  uBar : Fin (N + 1) → Fin m → ℝ
  /-- Feedforward control offsets $\{v_{l|k}\}_{l=0}^N$ (including terminal $v_{N|k}$). -/
  v : Fin (N + 1) → Fin m → ℝ
  /-- Cumulative dual set-membership prior block multipliers
  $\{\tilde{\Psi}_{\theta, l|k}\}_{l=1}^{N_p}$. -/
  Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ
  /-- Cumulative dual set-membership measurement block multipliers
  $\{\tilde{\Psi}_{\Delta, l|k}\}_{l=1}^{N_p}$ (Equation (44)). -/
  ΨΔTilde : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ
  /-- Predicted parameter uncertainty right-hand side bounds
  $\{\hat{h}_{\theta_{l|k}}\}_{l=0}^N$. -/
  hθHat : Fin (N + 1) → Fin n_θ → ℝ
  /-- Predicted nominal state measurements $\{\hat{x}_{l|k}\}_{l=0}^{N_p}$. -/
  xHat : Fin (N_p + 1) → Fin n → ℝ
  /-- Predicted nominal control inputs $\{\hat{u}_{l|k}\}_{l=0}^{N_p-1}$. -/
  uHat : Fin N_p → Fin m → ℝ

private def ftApproxShiftCand {n m p n_x n_θ τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (r : ℕ → Fin n → ℝ) (k : ℕ) (x_next : Fin n → ℝ)
    (θ_bar' : Fin p → ℝ) (h_θ' : Fin n_θ → ℝ) (u_bar' : Fin (N + 1) → Fin m → ℝ)
    (c : FTApproxCand n m n_x n_θ τ n_w N N_p) : FTApproxCand n m n_x n_θ τ n_w N N_p :=
  let hx_next : Fin (N + 1) → Fin n_x → ℝ := fun l ↦
    if h : l.val < N then c.hx ⟨l.val + 1, by omega⟩
    else ftTerminalRHSShift H_x (c.hx (Fin.last N)) (r (k + N)) (r (k + 1 + N))
  let v_next : Fin (N + 1) → Fin m → ℝ := fun l ↦
    if h : l.val < N then c.v ⟨l.val + 1, by omega⟩
    else c.v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N))
  let v_pred : Fin N_p → Fin m → ℝ := fun l ↦ v_next ⟨l.val, by omega⟩
  ⟨hx_next, hx_next, u_bar', v_next, (fun _ ↦ 1), (fun _ ↦ 0), (fun _ ↦ h_θ'),
    predictedStateRollout sys K θ_bar' N_p (k + 1) x_next r v_pred,
    predictedInputRollout sys K θ_bar' N_p (k + 1) x_next r v_pred⟩

/-- **Theorem 1 (Flexible Tubes, Remark 3 Cumulative Dual Relaxation)**
(Section 5, Remark 3, Equations (44)–(45), and Theorem 1, `main_ESM.tex:531–578`). -/
theorem ft_approx_dual_adaptive_mpc_recursive_feasibility_and_safety
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
      H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
    {Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hΛ₁_0 : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_0 l))
    (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
    (hΛ₂_0 : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_0 l i))
    (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_N i))
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    {hx₀ hxHat₀ : Fin (N + 1) → Fin n_x → ℝ} {uBar₀ v₀ : Fin (N + 1) → Fin m → ℝ}
    {Ψθ₀ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ}
    {ΨΔTilde₀ : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ}
    {hθHat₀ : Fin (N + 1) → Fin n_θ → ℝ}
    {xHat₀ : Fin (N_p + 1) → Fin n → ℝ} {uHat₀ : Fin N_p → Fin m → ℝ}
    (hFeas₀ : IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
      Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r
      hx₀ hxHat₀ uBar₀ v₀ Ψθ₀ ΨΔTilde₀ hθHat₀ xHat₀ uHat₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (hx_seq hxHat_seq : ℕ → Fin (N + 1) → Fin n_x → ℝ)
      (uBar_seq v_seq : ℕ → Fin (N + 1) → Fin m → ℝ)
      (Ψθ_seq : ℕ → Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
      (ΨΔTilde_seq : ℕ → ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ)
      (hθHat_seq : ℕ → Fin (N + 1) → Fin n_θ → ℝ)
      (xHat_seq : ℕ → Fin (N_p + 1) → Fin n → ℝ) (uHat_seq : ℕ → Fin N_p → Fin m → ℝ),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ hx_seq 0 = hx₀ ∧ hxHat_seq 0 = hxHat₀ ∧
      uBar_seq 0 = uBar₀ ∧ v_seq 0 = v₀ ∧ Ψθ_seq 0 = Ψθ₀ ∧ ΨΔTilde_seq 0 = ΨΔTilde₀ ∧
      hθHat_seq 0 = hθHat₀ ∧ xHat_seq 0 = xHat₀ ∧ uHat_seq 0 = uHat₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ, FTApproxClosedLoopStep τ hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N
        μ_lms lam_c θ_star w_seq r x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq
        hx_seq hxHat_seq uBar_seq v_seq Ψθ_seq ΨΔTilde_seq hθHat_seq xHat_seq uHat_seq k) := by
  let c₀ : FTApproxCand n m n_x n_θ τ n_w N N_p :=
    ⟨hx₀, hxHat₀, uBar₀, v₀, Ψθ₀, ΨΔTilde₀, hθHat₀, xHat₀, uHat₀⟩
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    hx0_eq, hh0, htb0, hL10, hL20, hc0, hSMSeq, hAll⟩ :=
    ft_closedLoop_general hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms
      hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint
      (fun c : FTApproxCand n m n_x n_θ τ n_w N N_p ↦ c.hx ⟨1, by omega⟩) (fun c ↦ c.v 0)
      (fun h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c ↦ IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K
        H_x w_bar H_θ h_θ vertexMap Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_h u_h k x_k r c.hx c.hxHat c.uBar
        c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat)
      (ftApproxShiftCand hNp sys K H_x r)
      (fun hx hu ↦ isFeasibleFTOptProblemApprox_congr_hist hx hu)
      (fun hΛ₁ hΛ₂ hHull hFeas ↦
        ftApproxAppliedControl_mem_constraints_of_feasible hN hNp hw_bar hΛ₁ hΛ₂ hHull hFeas)
      (fun hFeas hx_next hVert hu_bar ↦
        ft_approx_step_recursive_feasibility hN hNp _ hFeas hx_next hVert hu_bar)
      (c₀ := c₀) hFeas₀
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq,
    fun k ↦ (c_seq k).hx, fun k ↦ (c_seq k).hxHat, fun k ↦ (c_seq k).uBar,
    fun k ↦ (c_seq k).v, fun k ↦ (c_seq k).Ψθ, fun k ↦ (c_seq k).ΨΔTilde,
    fun k ↦ (c_seq k).hθHat, fun k ↦ (c_seq k).xHat, fun k ↦ (c_seq k).uHat,
    hx0_eq, hh0, htb0, hL10, hL20, congrArg FTApproxCand.hx hc0, congrArg FTApproxCand.hxHat hc0,
    congrArg FTApproxCand.uBar hc0, congrArg FTApproxCand.v hc0, congrArg FTApproxCand.Ψθ hc0,
    congrArg FTApproxCand.ΨΔTilde hc0, congrArg FTApproxCand.hθHat hc0,
    congrArg FTApproxCand.xHat hc0, congrArg FTApproxCand.uHat hc0, hSMSeq,
    fun k ↦ ⟨(hAll k).1, (hAll k).2.1, (hAll k).2.2⟩⟩

/-- Right-inverse corollary of **Theorem 1 (Flexible Tubes, Remark 3 Relaxation)** deriving
setpoint subspace feasibility (Equation (12)) on all $\theta \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ft_approx_dual_adaptive_mpc_of_rightInverse
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
      H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
    {Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hΛ₁_0 : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_0 l))
    (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
    (hΛ₂_0 : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_0 l i))
    (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_N i))
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (hB_right : ∀ θ ∈ H_θ.halfspacePolyhedron h_θ₀,
      ∃ B_right : Matrix (Fin m) (Fin n) ℝ, sys.systemB θ * B_right = 1)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} {hx₀ hxHat₀ : Fin (N + 1) → Fin n_x → ℝ}
    {uBar₀ v₀ : Fin (N + 1) → Fin m → ℝ} {Ψθ₀ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ}
    {ΨΔTilde₀ : ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ}
    {hθHat₀ : Fin (N + 1) → Fin n_θ → ℝ}
    {xHat₀ : Fin (N_p + 1) → Fin n → ℝ} {uHat₀ : Fin N_p → Fin m → ℝ}
    (hFeas₀ : IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
      Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r
      hx₀ hxHat₀ uBar₀ v₀ Ψθ₀ ΨΔTilde₀ hθHat₀ xHat₀ uHat₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (hx_seq hxHat_seq : ℕ → Fin (N + 1) → Fin n_x → ℝ)
      (uBar_seq v_seq : ℕ → Fin (N + 1) → Fin m → ℝ)
      (Ψθ_seq : ℕ → Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ)
      (ΨΔTilde_seq : ℕ → ∀ l : Fin N_p, Matrix (Fin n_θ) (Fin ((τ + (l.val + 1)) * n_w)) ℝ)
      (hθHat_seq : ℕ → Fin (N + 1) → Fin n_θ → ℝ)
      (xHat_seq : ℕ → Fin (N_p + 1) → Fin n → ℝ) (uHat_seq : ℕ → Fin N_p → Fin m → ℝ),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ hx_seq 0 = hx₀ ∧ hxHat_seq 0 = hxHat₀ ∧
      uBar_seq 0 = uBar₀ ∧ v_seq 0 = v₀ ∧ Ψθ_seq 0 = Ψθ₀ ∧ ΨΔTilde_seq 0 = ΨΔTilde₀ ∧
      hθHat_seq 0 = hθHat₀ ∧ xHat_seq 0 = xHat₀ ∧ uHat_seq 0 = uHat₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ, FTApproxClosedLoopStep τ hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N
        μ_lms lam_c θ_star w_seq r x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq
        hx_seq hxHat_seq uBar_seq v_seq Ψθ_seq ΨΔTilde_seq hθHat_seq xHat_seq uHat_seq k) :=
  ft_approx_dual_adaptive_mpc_recursive_feasibility_and_safety hN hNp hw_bar hVertexHull
    hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀

section FTApproxController

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
  {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
  {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
  {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
  {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
  (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
  (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
    H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
  {Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
  {Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  (hΛ₁_0 : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_0 l))
  (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
  (hΛ₂_0 : ∀ (l : Fin N) (i : Fin n_x),
    IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_0 l i))
  (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_N i))
  (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
  (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
  (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
  (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
  (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
  (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
  (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
    (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
  {r : ℕ → Fin n → ℝ}

include hN hw_bar hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 hθ₀ hθ_bar₀ hw_mem hdyn_pre

/-- **Theorem 1 (Flexible Tubes, Remark 3 Cumulative Dual Relaxation, Controller Formulation)**
(Section 5, Remark 3, Equations (44)–(46), and Theorem 1, `main_ESM.tex:531–578`): for any online
causal solver `mpcStep` returning a feasible `FTApproxCand` for Problem (43) under Remark 3
whenever one exists, initial feasibility at $k = 0$ yields a closed-loop trajectory with
`IsFTClosedLoopPrefix` and `FTApproxClosedLoopStep` for all $k \ge 0$. -/
theorem ft_approx_mpc_controller_recursive_feasibility_and_safety
    (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    (hFeas₀ : ∃ c₀ : FTApproxCand n m n_x n_θ τ n_w N N_p,
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
        Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r
        c₀.hx c₀.hxHat c₀.uBar c₀.v c₀.Ψθ c₀.ΨΔTilde c₀.hθHat c₀.xHat c₀.uHat)
    (mpcStep : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) →
      FTApproxCand n m n_x n_θ τ n_w N N_p)
    (hMpc : ∀ h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k,
      (∃ c : FTApproxCand n m n_x n_θ τ n_w N N_p,
        IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
          Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
          c.hx c.hxHat c.uBar c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat) →
      let c := mpcStep h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
        c.hx c.hxHat c.uBar c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (c_seq : ℕ → FTApproxCand n m n_x n_θ τ n_w N N_p),
      IsFTClosedLoopPrefix τ sys H_w h_w H_θ h_θ₀ x₀ θ_bar₀ Λ₁_0 Λ₂_0
        x_pre u_pre x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq ∧
      (∀ k : ℕ,
        c_seq k = mpcStep (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k)
          (causalHistory (closedLoopStateTrajectory x_pre x_seq) k)
          (causalHistory (closedLoopInputTrajectory u_pre u_seq) k) k (x_seq k) ∧
        FTApproxClosedLoopStep τ hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N
          μ_lms lam_c θ_star w_seq r (closedLoopStateTrajectory x_pre x_seq)
          (closedLoopInputTrajectory u_pre u_seq) x_seq u_seq h_θ_seq θ_bar_seq
          Λ₁_seq Λ₂_seq (fun j ↦ (c_seq j).hx) (fun j ↦ (c_seq j).hxHat)
          (fun j ↦ (c_seq j).uBar) (fun j ↦ (c_seq j).v) (fun j ↦ (c_seq j).Ψθ)
          (fun j ↦ (c_seq j).ΨΔTilde) (fun j ↦ (c_seq j).hθHat)
          (fun j ↦ (c_seq j).xHat) (fun j ↦ (c_seq j).uHat) k) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    hx0, hh0, htb0, hL10, hL20, hSMSeq, hAll⟩ :=
    ft_closedLoop_controller_general hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms
      hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint
      (fun c : FTApproxCand n m n_x n_θ τ n_w N N_p ↦ c.hx ⟨1, by omega⟩) (fun c ↦ c.v 0)
      (fun h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c ↦ IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K
        H_x w_bar H_θ h_θ vertexMap Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_h u_h k x_k r c.hx c.hxHat c.uBar
        c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat)
      (ftApproxShiftCand hNp sys K H_x r)
      (fun hx hu ↦ isFeasibleFTOptProblemApprox_congr_hist hx hu)
      (fun hΛ₁ hΛ₂ hHull hFeas ↦
        ftApproxAppliedControl_mem_constraints_of_feasible hN hNp hw_bar hΛ₁ hΛ₂ hHull hFeas)
      (fun hFeas hx_next hVert hu_bar ↦
        ft_approx_step_recursive_feasibility hN hNp _ hFeas hx_next hVert hu_bar)
      hFeas₀ mpcStep hMpc
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    ⟨hx0, hh0, htb0, hL10, hL20, hSMSeq⟩,
    fun k ↦ ⟨(hAll k).1, ⟨(hAll k).2.1, (hAll k).2.2.1, (hAll k).2.2.2⟩⟩⟩

/-- Right-inverse corollary of the closed-loop controller **Theorem 1 (Flexible Tubes, Remark 3
Relaxation)** deriving setpoint subspace feasibility (Equation (12)) on all $\theta \in \Theta_0$
via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ft_approx_mpc_controller_of_rightInverse
    (hB_right : ∀ θ ∈ H_θ.halfspacePolyhedron h_θ₀,
      ∃ B_right : Matrix (Fin m) (Fin n) ℝ, sys.systemB θ * B_right = 1)
    (hFeas₀ : ∃ c₀ : FTApproxCand n m n_x n_θ τ n_w N N_p,
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
        Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r
        c₀.hx c₀.hxHat c₀.uBar c₀.v c₀.Ψθ c₀.ΨΔTilde c₀.hθHat c₀.xHat c₀.uHat)
    (mpcStep : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) →
      FTApproxCand n m n_x n_θ τ n_w N N_p)
    (hMpc : ∀ h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k,
      (∃ c : FTApproxCand n m n_x n_θ τ n_w N N_p,
        IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
          Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
          c.hx c.hxHat c.uBar c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat) →
      let c := mpcStep h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k
      IsFeasibleFTOptProblemApprox hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
        c.hx c.hxHat c.uBar c.v c.Ψθ c.ΨΔTilde c.hθHat c.xHat c.uHat) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (c_seq : ℕ → FTApproxCand n m n_x n_θ τ n_w N N_p),
      IsFTClosedLoopPrefix τ sys H_w h_w H_θ h_θ₀ x₀ θ_bar₀ Λ₁_0 Λ₂_0
        x_pre u_pre x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq ∧
      (∀ k : ℕ,
        c_seq k = mpcStep (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k)
          (causalHistory (closedLoopStateTrajectory x_pre x_seq) k)
          (causalHistory (closedLoopInputTrajectory u_pre u_seq) k) k (x_seq k) ∧
        FTApproxClosedLoopStep τ hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N
          μ_lms lam_c θ_star w_seq r (closedLoopStateTrajectory x_pre x_seq)
          (closedLoopInputTrajectory u_pre u_seq) x_seq u_seq h_θ_seq θ_bar_seq
          Λ₁_seq Λ₂_seq (fun j ↦ (c_seq j).hx) (fun j ↦ (c_seq j).hxHat)
          (fun j ↦ (c_seq j).uBar) (fun j ↦ (c_seq j).v) (fun j ↦ (c_seq j).Ψθ)
          (fun j ↦ (c_seq j).ΨΔTilde) (fun j ↦ (c_seq j).hθHat)
          (fun j ↦ (c_seq j).xHat) (fun j ↦ (c_seq j).uHat) k) :=
  ft_approx_mpc_controller_recursive_feasibility_and_safety hN hNp hw_bar hVertexHull
    hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀ mpcStep hMpc

end FTApproxController

end Papers.arxiv_2211_16300
