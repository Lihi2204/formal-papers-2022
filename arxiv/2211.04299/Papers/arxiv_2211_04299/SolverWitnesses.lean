module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Dominic Liao-McPherson, Andrea Zanelli, and John Lygeros, "Inexact GMRES Policy
Iteration for Large-Scale Markov Decision Processes", arXiv:2211.04299 (v1),
https://arxiv.org/abs/2211.04299v1. Original paper copyright (c) 2022 Matilde Gargiani, Dominic
Liao-McPherson, Andrea Zanelli, and John Lygeros, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04299.GMRESPolicyIteration
public import Papers.arxiv_2211_04299.LocalContraction

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Concrete Solver Trajectory Contraction and Intended-Domain MDP Witness

Instantiation of the local Q-linear and Q-superlinear contraction theory (`arXiv:2211.04299v1`,
Section 3.2, Theorem 4) onto concrete iterative linear-solver Policy Iteration trajectories and a
non-degenerate two-state, two-action Markov decision process:

- **Trajectory Contraction Specification
  (`Papers.arxiv_2211_04299.IsLocalContractionTrajectory`)**: packages single-step Q-linear
  contraction at rate $q$, geometric error decay $q^k \|V_0 - V^*\|_\infty$, convergence
  $V_k \to V^*$, and Q-superlinear convergence when $\alpha_k \to 0$ (both via a division-free
  vanishing multiplier sequence $c_k \to 0$ and via the consecutive error ratio limit).
- **Concrete Solver Contraction Corollaries
  (`Papers.arxiv_2211_04299.local_contraction_iGMRESPolicySeq`,
  `Papers.arxiv_2211_04299.local_contraction_viInexactPISeq`,
  `Papers.arxiv_2211_04299.local_contraction_restartedGMRESPolicySeq_of_card_le`,
  `Papers.arxiv_2211_04299.local_contraction_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one`)**:
  instantiates Theorem 4 directly on unrestarted `iGMRESPolicySeq`, adaptive-horizon Value
  Iteration / OPI `viInexactPISeq`, and restarted $\mathrm{GMRES}(W)$ `restartedGMRESPolicySeq` in
  both the full-window ($|S| \le W$) and small-discount ($\gamma \sqrt{|S|} < 1$) regimes.
- **Intended-Domain Joint Witness (`Papers.arxiv_2211_04299.exists_fin2_mdp_joint_witness`)**:
  constructs a concrete non-symmetric `Fin 2` MDP with $\gamma = 1/2$, $\alpha = 1/6$, and
  $\alpha_k = \frac{1}{6(k+1)} \to 0$, jointly certifying non-spuriousness, Clarke Jacobian
  membership, complex eigenvalue clustering, and local Q-linear and Q-superlinear contraction for
  both unrestarted `iGMRESPolicySeq` and restarted `restartedGMRESPolicySeq` ($W = 1$).

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec:TA}`, lines 479–511,
combining Theorem 4 `\label{th:local_contraction}` with the solver instantiations of Sections 2.2
and 3.1):
- `IsLocalContractionTrajectory`, `local_contraction_iGMRESPolicySeq`,
  `local_contraction_viInexactPISeq`, `local_contraction_restartedGMRESPolicySeq_of_card_le`,
  `local_contraction_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one`,
  `exists_fin2_mdp_joint_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open Filter Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Concrete Solver Trajectory Instantiations -/

section SolverContraction
variable {S A : Type*} [Fintype S]

/-- Local Q-linear and Q-superlinear convergence specification for an iterate trajectory
$V : \mathbb{N} \to S \to \mathbb{R}$ around a target vector $V^* \in \mathbb{R}^S$ at contraction
factor $q$ under forcing sequence $\alpha_{\mathrm{seq}}$, bundling both a division-free
vanishing multiplier sequence $c_k \to 0$ and the consecutive error ratio limit when
$\alpha_{\mathrm{seq}} \to 0$. -/
def IsLocalContractionTrajectory (Vstar : S → ℝ) (q : ℝ) (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) : Prop :=
  (∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
    (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
    Tendsto V atTop (𝓝 Vstar) ∧
    (Tendsto α_seq atTop (𝓝 0) →
      (∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖) ∧
      Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0))

/-- Definitional unfolding of `IsLocalContractionTrajectory`. -/
lemma isLocalContractionTrajectory_def (Vstar : S → ℝ) (q : ℝ) (α_seq : ℕ → ℝ)
    (V : ℕ → S → ℝ) :
    IsLocalContractionTrajectory Vstar q α_seq V =
      ((∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
        (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
        Tendsto V atTop (𝓝 Vstar) ∧
        (Tendsto α_seq atTop (𝓝 0) →
          (∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ Tendsto c atTop (𝓝 0) ∧
            ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖) ∧
          Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0))) := (rfl)

@[simp, grind =]
lemma isLocalContractionTrajectory_iff {Vstar : S → ℝ} {q : ℝ} {α_seq : ℕ → ℝ}
    {V : ℕ → S → ℝ} :
    IsLocalContractionTrajectory Vstar q α_seq V ↔
      (∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
        (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
        Tendsto V atTop (𝓝 Vstar) ∧
        (Tendsto α_seq atTop (𝓝 0) →
          (∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ Tendsto c atTop (𝓝 0) ∧
            ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖) ∧
          Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0)) := Iff.rfl

private lemma local_contraction_of_solver_seq (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α < (1 - γ) / (1 + γ)) (P_α : ℝ → Prop) (hP_α : ∀ t, P_α t → 0 ≤ t ∧ t ≤ α)
    (seq : (ℕ → ℝ) → (S → ℝ) → ℕ → S → ℝ) (sel : (S → ℝ) → (S → A))
    (hzero : ∀ α_seq V₀, seq α_seq V₀ 0 = V₀)
    (hseq : ∀ α_seq V₀, (∀ k, P_α (α_seq k)) →
      IsInexactPISeq P g adm γ α_seq (seq α_seq V₀) (fun k ↦ sel (seq α_seq V₀ k))) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V₀ : S → ℝ),
        (∀ k, P_α (α_seq k)) → V₀ ∈ U →
        IsLocalContractionTrajectory Vstar q α_seq (seq α_seq V₀) := by
  intro Vstar q
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hfac_nn : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) h1m.le
  obtain ⟨hq1, U, hU_nhds, hU_open, hU_lin⟩ :=
    local_qLinear_contraction P g adm hγ₀ hγ₁ hα₀ hα₁
  refine ⟨hq1, U, hU_nhds, hU_open, fun α_seq V₀ hα V₀_in ↦ ?_⟩
  have hα_bd : ∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α := fun k ↦ hP_α (α_seq k) (hα k)
  obtain ⟨_, hstep_k, hstepq, hpow, htend⟩ :=
    hU_lin α_seq (seq α_seq V₀) (fun k ↦ sel (seq α_seq V₀ k)) hα_bd
      (hseq α_seq V₀ hα) ((hzero α_seq V₀).symm ▸ V₀_in)
  refine ⟨hstepq, hpow, htend, fun hα_tend ↦ ?_⟩
  let c : ℕ → ℝ := fun k ↦ (1 + γ) / (1 - γ) * α_seq k
  exact ⟨⟨c, fun k ↦ mul_nonneg hfac_nn (hα_bd k).1,
    by simpa [c] using hα_tend.const_mul ((1 + γ) / (1 - γ)), hstep_k⟩,
    tendsto_ratio_zero_of_step_le hγ₀ hγ₁ (fun k ↦ (hα_bd k).1) hα_tend hstep_k⟩

/-- Local Q-linear and Q-superlinear contraction instantiated directly on unrestarted
`iGMRESPolicySeq` trajectories. -/
theorem local_contraction_iGMRESPolicySeq [DecidableEq S] (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α < (1 - γ) / (1 + γ)) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V₀ : S → ℝ),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) → V₀ ∈ U →
        IsLocalContractionTrajectory Vstar q α_seq (iGMRESPolicySeq P g γ α_seq sel V₀) := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  exact local_contraction_of_solver_seq P g adm hγ₀ hγ₁ hα₀ hα₁
    (fun t ↦ 0 ≤ t ∧ t ≤ α) (fun _ h ↦ h)
    (fun α_seq V₀ ↦ iGMRESPolicySeq P g γ α_seq sel V₀) sel
    (fun α_seq V₀ ↦ by rw [iGMRESPolicySeq_def, inexactPISeqOfSolver_zero])
    (fun _ V₀ hα ↦ isInexactPISeq_iGMRESPolicySeq hγ (fun k ↦ (hα k).1) hsel V₀)

/-- Local Q-linear and Q-superlinear contraction instantiated on `viInexactPISeq` (adaptive-horizon
Optimistic Policy Iteration). -/
theorem local_contraction_viInexactPISeq (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α < (1 - γ) / (1 + γ)) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V₀ : S → ℝ),
        (∀ k, 0 < α_seq k ∧ α_seq k ≤ α) → V₀ ∈ U →
        IsLocalContractionTrajectory Vstar q α_seq (viInexactPISeq P g γ α_seq sel V₀) := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  exact local_contraction_of_solver_seq P g adm hγ₀ hγ₁ hα₀ hα₁
    (fun t ↦ 0 < t ∧ t ≤ α) (fun _ h ↦ ⟨h.1.le, h.2⟩)
    (fun α_seq V₀ ↦ viInexactPISeq P g γ α_seq sel V₀) sel
    (fun α_seq V₀ ↦ by rw [viInexactPISeq_def, inexactPISeqOfSolver_zero])
    (fun _ V₀ hα ↦ isInexactPISeq_viInexactPISeq hγ (fun k ↦ (hα k).1) hsel V₀)

/-- Local Q-linear and Q-superlinear contraction instantiated on restarted `restartedGMRESPolicySeq`
when $|S| \le W$. -/
theorem local_contraction_restartedGMRESPolicySeq_of_card_le [DecidableEq S]
    (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < (1 - γ) / (1 + γ))
    {W : ℕ} (hW : Fintype.card S ≤ W) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V₀ : S → ℝ),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) → V₀ ∈ U →
        IsLocalContractionTrajectory Vstar q α_seq
          (restartedGMRESPolicySeq P g γ α_seq W sel V₀) := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  exact local_contraction_of_solver_seq P g adm hγ₀ hγ₁ hα₀ hα₁
    (fun t ↦ 0 ≤ t ∧ t ≤ α) (fun _ h ↦ h)
    (fun α_seq V₀ ↦ restartedGMRESPolicySeq P g γ α_seq W sel V₀) sel
    (fun α_seq V₀ ↦ by rw [restartedGMRESPolicySeq_def, inexactPISeqOfSolver_zero])
    (fun _ V₀ hα ↦ isInexactPISeq_restartedGMRESPolicySeq_of_card_le hγ
      (fun k ↦ (hα k).1) hW hsel V₀)

/-- Local Q-linear and Q-superlinear contraction instantiated on restarted `restartedGMRESPolicySeq`
for any $W \ge 1$ in the identity-perturbation regime $\gamma \sqrt{|S|} < 1$. -/
theorem local_contraction_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one [DecidableEq S]
    (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) {γ α : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ_sqrt : γ * Real.sqrt (Fintype.card S) < 1)
    (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < (1 - γ) / (1 + γ))
    {W : ℕ} (hW : 1 ≤ W) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V₀ : S → ℝ),
        (∀ k, 0 < α_seq k ∧ α_seq k ≤ α) → V₀ ∈ U →
        IsLocalContractionTrajectory Vstar q α_seq
          (restartedGMRESPolicySeq P g γ α_seq W sel V₀) := by
  have hγ_norm_sqrt : ‖γ‖ * Real.sqrt (Fintype.card S) < 1 := by
    rwa [Real.norm_of_nonneg hγ₀]
  exact local_contraction_of_solver_seq P g adm hγ₀ hγ₁ hα₀ hα₁
    (fun t ↦ 0 < t ∧ t ≤ α) (fun _ h ↦ ⟨h.1.le, h.2⟩)
    (fun α_seq V₀ ↦ restartedGMRESPolicySeq P g γ α_seq W sel V₀) sel
    (fun α_seq V₀ ↦ by rw [restartedGMRESPolicySeq_def, inexactPISeqOfSolver_zero])
    (fun _ V₀ hα ↦ isInexactPISeq_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one hγ_norm_sqrt
      (fun k ↦ (hα k).1) hW hsel V₀)

end SolverContraction

/-! ### 2. Intended-Domain Multi-Action `Fin 2` MDP Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

private def witnessPMF00 : PMF (Fin 2) :=
  PMF.ofFintype
    (fun s : Fin 2 ↦ match s with | 0 => ((3 / 4 : ℝ≥0) : ℝ≥0∞) | 1 => ((1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fin.sum_univ_two, ← ENNReal.coe_add]
      exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) + 1 / 4 = 1))

private def witnessTransition (s : Fin 2) (a : Fin 2) : PMF (Fin 2) :=
  match s, a with
  | 0, 0 => witnessPMF00
  | 0, 1 => PMF.pure 1
  | 1, 0 => PMF.pure 1
  | 1, 1 => PMF.pure 0

private def witnessStageCost (s : Fin 2) (a : Fin 2) : ℝ :=
  match s, a with
  | 0, 0 => -1 / 4
  | 0, 1 => 2
  | 1, 0 => 1
  | 1, 1 => 3

private def witnessAdm (_ : Fin 2) : Finset (Fin 2) := Finset.univ

private lemma witness_hadm (s : Fin 2) : (witnessAdm s).Nonempty := Finset.univ_nonempty

private lemma actionBellmanVal_witness_00 (V : Fin 2 → ℝ) :
    actionBellmanVal witnessTransition witnessStageCost (1 / 2) V 0 0 =
      -1 / 4 + (3 / 8) * V 0 + (1 / 8) * V 1 := by
  simp [actionBellmanVal_def, witnessTransition, witnessPMF00, witnessStageCost, Fin.sum_univ_two]
  ring

private lemma actionBellmanVal_witness_01 (V : Fin 2 → ℝ) :
    actionBellmanVal witnessTransition witnessStageCost (1 / 2) V 0 1 = 2 + (1 / 2) * V 1 := by
  simp [actionBellmanVal_def, witnessTransition, witnessStageCost, Fin.sum_univ_two]

private lemma actionBellmanVal_witness_10 (V : Fin 2 → ℝ) :
    actionBellmanVal witnessTransition witnessStageCost (1 / 2) V 1 0 = 1 + (1 / 2) * V 1 := by
  simp [actionBellmanVal_def, witnessTransition, witnessStageCost, Fin.sum_univ_two]

private lemma actionBellmanVal_witness_11 (V : Fin 2 → ℝ) :
    actionBellmanVal witnessTransition witnessStageCost (1 / 2) V 1 1 = 3 + (1 / 2) * V 0 := by
  simp [actionBellmanVal_def, witnessTransition, witnessStageCost, Fin.sum_univ_two]

private lemma optCost_witness :
    optCost witnessTransition witnessStageCost witnessAdm (1 / 2) = ![0, 2] := by
  symm
  refine optCost_unique witnessTransition witnessStageCost witness_hadm
    (by norm_num) (by norm_num) ?_
  ext s
  rw [bellmanOp_apply_eq_inf' _ _ witness_hadm]
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, witnessAdm]
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
      rw [actionBellmanVal_witness_00]; norm_num
    · refine Finset.le_inf' _ _ fun a _ ↦ ?_
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [actionBellmanVal_witness_00]; norm_num
      · rw [actionBellmanVal_witness_01]; norm_num
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
      rw [actionBellmanVal_witness_10]; norm_num
    · refine Finset.le_inf' _ _ fun a _ ↦ ?_
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [actionBellmanVal_witness_10]; norm_num
      · rw [actionBellmanVal_witness_11]; norm_num

private lemma isGreedyPolicy_witness_zero_of_ball {V : Fin 2 → ℝ} (hV : ‖V - ![0, 2]‖ < 1) :
    IsGreedyPolicy witnessTransition witnessStageCost witnessAdm (1 / 2) V (fun _ ↦ 0) := by
  have h0 : |V 0 - 0| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (V - ![0, 2]) 0).trans_lt hV
  have h1 : |V 1 - 2| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (V - ![0, 2]) 1).trans_lt hV
  rw [isGreedyPolicy_iff, mem_policySet_iff]
  refine ⟨fun _ ↦ Finset.mem_univ _, fun s a _ ↦ ?_⟩
  fin_cases s <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact le_rfl
  · rw [actionBellmanVal_witness_00, actionBellmanVal_witness_01]
    linarith [abs_lt.mp h0, abs_lt.mp h1]
  · exact le_rfl
  · rw [actionBellmanVal_witness_10, actionBellmanVal_witness_11]
    linarith [abs_lt.mp h0, abs_lt.mp h1]

private lemma eq_zero_of_isGreedyPolicy_witness_ball {V : Fin 2 → ℝ} (hV : ‖V - ![0, 2]‖ < 1)
    {π : Fin 2 → Fin 2}
    (hπ : IsGreedyPolicy witnessTransition witnessStageCost witnessAdm (1 / 2) V π) :
    π = fun _ ↦ 0 := by
  have h0 : |V 0 - 0| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (V - ![0, 2]) 0).trans_lt hV
  have h1 : |V 1 - 2| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (V - ![0, 2]) 1).trans_lt hV
  have hmin := (isGreedyPolicy_iff.mp hπ).2
  funext s
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · by_cases hs : π 0 = 0
    · exact hs
    · have hπ0 : π 0 = 1 := by omega
      have hle := hmin 0 0 (Finset.mem_univ 0)
      rw [hπ0, actionBellmanVal_witness_01, actionBellmanVal_witness_00] at hle
      linarith [abs_lt.mp h0, abs_lt.mp h1]
  · by_cases hs : π 1 = 0
    · exact hs
    · have hπ1 : π 1 = 1 := by omega
      have hle := hmin 1 0 (Finset.mem_univ 0)
      rw [hπ1, actionBellmanVal_witness_11, actionBellmanVal_witness_10] at hle
      linarith [abs_lt.mp h0, abs_lt.mp h1]

private lemma isNonSpuriousGreedyPolicy_witness_of_ball {V : Fin 2 → ℝ} (hV : ‖V - ![0, 2]‖ < 1)
    {π : Fin 2 → Fin 2}
    (hπ : IsGreedyPolicy witnessTransition witnessStageCost witnessAdm (1 / 2) V π) :
    IsNonSpuriousGreedyPolicy witnessTransition witnessStageCost witnessAdm (1 / 2) V π := by
  have hπ_eq := eq_zero_of_isGreedyPolicy_witness_ball hV hπ
  subst hπ_eq
  refine isNonSpuriousGreedyPolicy_iff.mpr ⟨hπ, ⟨V, ?_⟩⟩
  have hball_mem : Metric.ball (![0, 2] : Fin 2 → ℝ) 1 ⊆
      {W : Fin 2 → ℝ | bellmanResidual witnessTransition witnessStageCost witnessAdm (1 / 2) W =
        policyResidual witnessTransition witnessStageCost (1 / 2) (fun _ ↦ 0) W} := by
    intro W hW
    rw [Metric.mem_ball, dist_eq_norm] at hW
    exact bellmanResidual_eq_policyResidual_of_isGreedyPolicy
      (isGreedyPolicy_witness_zero_of_ball hW)
  exact interior_maximal hball_mem Metric.isOpen_ball
    (by simpa [Metric.mem_ball, dist_eq_norm] using hV)

/-- Joint intended-domain non-vacuity witness: there exists a concrete two-state, two-action
Markov decision process (`Fin 2`, `Fin 2`) with $\gamma = 1/2$, non-symmetric policy Jacobian
matrix $I - \gamma P^{\pi^*}$, forcing bound $\alpha = 1/6 \in (0, \frac{1-\gamma}{1+\gamma})$,
decaying forcing sequence $\alpha_k = \frac{1}{6(k+1)} \to 0$, and non-equilibrium initial vector
$V_0 \ne V^*$ inside the local contraction neighborhood such that BOTH the unrestarted
`iGMRESPolicySeq` trajectory and the restarted `restartedGMRESPolicySeq` ($W = 1$) trajectory
simultaneously satisfy non-spuriousness at every step, Clarke Jacobian membership, Q-linear
contraction at rate $1/2 < 1$, and Q-superlinear contraction (including a division-free vanishing
multiplier sequence $c_k \to 0$ and the consecutive error ratio limit). -/
theorem exists_fin2_mdp_joint_witness :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (g : Fin 2 → Fin 2 → ℝ) (adm : Fin 2 → Finset (Fin 2))
      (hadm : ∀ s, (adm s).Nonempty) (γ α : ℝ) (α_seq : ℕ → ℝ) (V₀ : Fin 2 → ℝ),
      let sel := greedyPolicy P g adm hadm γ
      let V := iGMRESPolicySeq P g γ α_seq sel V₀
      let V_rs := restartedGMRESPolicySeq P g γ α_seq 1 sel V₀
      let Vstar := optCost P g adm γ
      let q := (1 + γ) / (1 - γ) * α
      0 < γ ∧ γ < 1 ∧ γ * Real.sqrt (Fintype.card (Fin 2)) < 1 ∧
      0 < α ∧ α < (1 - γ) / (1 + γ) ∧ q < 1 ∧
      (∀ k, 0 < α_seq k ∧ α_seq k ≤ α) ∧
      Tendsto α_seq atTop (𝓝 0) ∧
      V₀ ≠ Vstar ∧
      ¬ (policyJacobianMatrix P γ (sel Vstar)).IsSymm ∧
      spectrum ℂ ((policyJacobianMatrix P γ (sel Vstar)).map Complex.ofReal) ⊆
        Metric.closedBall (1 : ℂ) γ ∧
      IsInexactPISeq P g adm γ α_seq V (fun k ↦ sel (V k)) ∧
      (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (sel (V k))) ∧
      (∀ k, policyJacobianCLM P γ (sel (V k)) ∈
        VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) (V k)) ∧
      IsLocalContractionTrajectory Vstar q α_seq V ∧
      IsInexactPISeq P g adm γ α_seq V_rs (fun k ↦ sel (V_rs k)) ∧
      (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V_rs k) (sel (V_rs k))) ∧
      (∀ k, policyJacobianCLM P γ (sel (V_rs k)) ∈
        VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) (V_rs k)) ∧
      IsLocalContractionTrajectory Vstar q α_seq V_rs := by
  let P := witnessTransition
  let g := witnessStageCost
  let adm := witnessAdm
  let hadm := witness_hadm
  let γ : ℝ := 1 / 2
  let α : ℝ := 1 / 6
  let α_seq : ℕ → ℝ := fun k ↦ (1 / 6 : ℝ) * ((k : ℝ) + 1)⁻¹
  let sel := greedyPolicy P g adm hadm γ
  have hγ₀ : 0 < γ := by norm_num [γ]
  have hγ₁ : γ < 1 := by norm_num [γ]
  have hγ_sqrt : γ * Real.sqrt (Fintype.card (Fin 2)) < 1 := by
    rw [Fintype.card_fin]
    have hsqrt2 : Real.sqrt (2 : ℝ) < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp [γ]
    linarith
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < (1 - γ) / (1 + γ) := by norm_num [α, γ]
  obtain ⟨hq1, U, hU_nhds, hU_open, hU_lin⟩ :=
    local_qLinear_contraction P g adm hγ₀.le hγ₁ hα₀ hα₁
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let ε : ℝ := min (min (r / 2) (1 / 2)) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  let Vstar := optCost P g adm γ
  let V₀ : Fin 2 → ℝ := Vstar + Function.const (Fin 2) ε
  have hVstar_eq : Vstar = ![0, 2] := optCost_witness
  have hV₀_dist : ‖V₀ - Vstar‖ = ε := by
    rw [show V₀ - Vstar = Function.const (Fin 2) ε by simp [V₀]]
    refine le_antisymm (pi_norm_le_iff_of_nonneg hε_pos.le |>.mpr fun _ ↦ ?_) ?_
    · simp [Real.norm_of_nonneg hε_pos.le]
    · simpa [Real.norm_of_nonneg hε_pos.le] using norm_le_pi_norm (Function.const (Fin 2) ε) 0
  have hε_lt_r : ε < r := by
    have : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_lt_one : ε < 1 := by
    have : ε ≤ 1 / 2 := min_le_right _ _
    linarith
  have hV₀_in_U : V₀ ∈ U := hr_sub (by rw [Metric.mem_ball, dist_eq_norm, hV₀_dist]; exact hε_lt_r)
  have hV₀_ne : V₀ ≠ Vstar := fun heq ↦ by
    have : ‖V₀ - Vstar‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith [hV₀_dist]
  have hα_bounds : ∀ k, 0 < α_seq k ∧ α_seq k ≤ α := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [show α = 1 / 6 from rfl, show α_seq k = (1 / 6 : ℝ) * ((k : ℝ) + 1)⁻¹ from rfl]
  have hα_tend : Tendsto α_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [α_seq] using h1.const_mul (1 / 6 : ℝ)
  let V := iGMRESPolicySeq P g γ α_seq sel V₀
  let V_rs := restartedGMRESPolicySeq P g γ α_seq 1 sel V₀
  have hγ_norm : ‖γ‖ < 1 := by norm_num [γ]
  have hγ_norm_sqrt : ‖γ‖ * Real.sqrt (Fintype.card (Fin 2)) < 1 := by
    rwa [Real.norm_of_nonneg hγ₀.le]
  have hsel : ∀ W, IsGreedyPolicy P g adm γ W (sel W) :=
    isGreedyPolicy_greedyPolicy P g adm hadm γ
  have hseq : IsInexactPISeq P g adm γ α_seq V (fun k ↦ sel (V k)) :=
    isInexactPISeq_iGMRESPolicySeq hγ_norm (fun k ↦ (hα_bounds k).1.le) hsel V₀
  have hseq_rs : IsInexactPISeq P g adm γ α_seq V_rs (fun k ↦ sel (V_rs k)) :=
    isInexactPISeq_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one hγ_norm_sqrt
      (fun k ↦ (hα_bounds k).1) le_rfl hsel V₀
  have hV0_eq : V 0 = V₀ := by
    change iGMRESPolicySeq P g γ α_seq sel V₀ 0 = V₀
    rw [iGMRESPolicySeq_def, inexactPISeqOfSolver_zero]
  have hV0_rs_eq : V_rs 0 = V₀ := by
    change restartedGMRESPolicySeq P g γ α_seq 1 sel V₀ 0 = V₀
    rw [restartedGMRESPolicySeq_def, inexactPISeqOfSolver_zero]
  obtain ⟨_, hstep_k, hstepq, hpow, htend⟩ :=
    hU_lin α_seq V (fun k ↦ sel (V k)) (fun k ↦ ⟨(hα_bounds k).1.le, (hα_bounds k).2⟩)
      hseq (hV0_eq ▸ hV₀_in_U)
  obtain ⟨_, hstep_rs_k, hstepq_rs, hpow_rs, htend_rs⟩ :=
    hU_lin α_seq V_rs (fun k ↦ sel (V_rs k)) (fun k ↦ ⟨(hα_bounds k).1.le, (hα_bounds k).2⟩)
      hseq_rs (hV0_rs_eq ▸ hV₀_in_U)
  have hVk_ball1 : ∀ k, ‖V k - ![0, 2]‖ < 1 := fun k ↦ by
    rw [← hVstar_eq]
    have hqk_le : ((1 + γ) / (1 - γ) * α) ^ k ≤ 1 := pow_le_one₀ (by positivity) hq1.le
    calc
      ‖V k - Vstar‖ ≤ ((1 + γ) / (1 - γ) * α) ^ k * ‖V 0 - Vstar‖ := hpow k
      _ ≤ 1 * ‖V₀ - Vstar‖ := by
            rw [hV0_eq]
            exact mul_le_mul_of_nonneg_right hqk_le (norm_nonneg _)
      _ = ε := by rw [one_mul, hV₀_dist]
      _ < 1 := hε_lt_one
  have hVk_rs_ball1 : ∀ k, ‖V_rs k - ![0, 2]‖ < 1 := fun k ↦ by
    rw [← hVstar_eq]
    have hqk_le : ((1 + γ) / (1 - γ) * α) ^ k ≤ 1 := pow_le_one₀ (by positivity) hq1.le
    calc
      ‖V_rs k - Vstar‖ ≤ ((1 + γ) / (1 - γ) * α) ^ k * ‖V_rs 0 - Vstar‖ := hpow_rs k
      _ ≤ 1 * ‖V₀ - Vstar‖ := by
            rw [hV0_rs_eq]
            exact mul_le_mul_of_nonneg_right hqk_le (norm_nonneg _)
      _ = ε := by rw [one_mul, hV₀_dist]
      _ < 1 := hε_lt_one
  have hns : ∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (sel (V k)) := fun k ↦
    isNonSpuriousGreedyPolicy_witness_of_ball (hVk_ball1 k) (hsel (V k))
  have hns_rs : ∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V_rs k) (sel (V_rs k)) := fun k ↦
    isNonSpuriousGreedyPolicy_witness_of_ball (hVk_rs_ball1 k) (hsel (V_rs k))
  have hsel_star : sel Vstar = fun _ ↦ 0 :=
    eq_zero_of_isGreedyPolicy_witness_ball (by rw [hVstar_eq, sub_self, norm_zero]; norm_num)
      (hsel Vstar)
  have hnot_symm : ¬ (policyJacobianMatrix P γ (sel Vstar)).IsSymm := by
    rw [hsel_star]
    intro hsymm
    have h01 := congr_fun (congr_fun hsymm 0) 1
    simp [Matrix.transpose_apply, policyJacobianMatrix_apply, P, witnessTransition,
      witnessPMF00, γ] at h01
  have hfac_nn : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) (sub_pos.mpr hγ₁).le
  let c : ℕ → ℝ := fun k ↦ (1 + γ) / (1 - γ) * α_seq k
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ mul_nonneg hfac_nn (hα_bounds k).1.le
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    simpa [c] using hα_tend.const_mul ((1 + γ) / (1 - γ))
  have htraj : IsLocalContractionTrajectory (optCost P g adm γ) ((1 + γ) / (1 - γ) * α) α_seq V :=
    ⟨hstepq, hpow, htend, fun hα_t ↦
      ⟨⟨c, hc_nn, hc_tend, hstep_k⟩,
        tendsto_ratio_zero_of_step_le hγ₀.le hγ₁ (fun k ↦ (hα_bounds k).1.le) hα_t hstep_k⟩⟩
  have htraj_rs :
      IsLocalContractionTrajectory (optCost P g adm γ) ((1 + γ) / (1 - γ) * α) α_seq V_rs :=
    ⟨hstepq_rs, hpow_rs, htend_rs, fun hα_t ↦
      ⟨⟨c, hc_nn, hc_tend, hstep_rs_k⟩,
        tendsto_ratio_zero_of_step_le hγ₀.le hγ₁ (fun k ↦ (hα_bounds k).1.le) hα_t hstep_rs_k⟩⟩
  exact ⟨P, g, adm, hadm, γ, α, α_seq, V₀, hγ₀, hγ₁, hγ_sqrt, hα₀, hα₁, hq1, hα_bounds, hα_tend,
    hV₀_ne, hnot_symm, spectrum_complex_policyJacobianMatrix_subset_closedBall P hγ₀.le (sel Vstar),
    hseq, hns, fun k ↦ (hns k).mem_clarkeJacobian, htraj,
    hseq_rs, hns_rs, fun k ↦ (hns_rs k).mem_clarkeJacobian, htraj_rs⟩

end JointNonVacuityWitness

end Papers.arxiv_2211_04299

end
end
