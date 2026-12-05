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

public import Papers.arxiv_2211_04299.InexactPI
public import Papers.arxiv_2211_04299.NonsmoothRegularity

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Local Q-Linear and Q-Superlinear Contraction of Inexact Policy Iteration

Local convergence analysis of Inexact Policy Iteration and Inexact GMRES Policy Iteration
around the optimal cost vector $V^*$ for finite-state infinite-horizon discounted Markov decision
processes (`arXiv:2211.04299v1`, Section 3.2, Theorem 4):

- **Single-Step Inexact Semismooth Newton Inequality
  (`Papers.arxiv_2211_04299.IsInexactPIStep.norm_sub_optCost_le`)**: bounds
  $\|V_{k+1} - V^*\|_\infty$ in terms of the Bellman residual linearization defect and the
  relative residual tolerance $\alpha_k \|V_k - V^*\|_\infty$.
- **Zero-Linearization-Error Neighborhood
  (`Papers.arxiv_2211_04299.exists_ball_optCost_isGreedyPolicy`)**: exhibits an open ball
  $B(V^*, \delta)$ on which every greedy policy at $V$ is already greedy at $V^*$, annihilating the
  linearization defect $r(V) - r(V^*) - J^\pi(V - V^*)$.
- **Local Q-Linear and Q-Superlinear Contraction
  (`Papers.arxiv_2211_04299.local_qLinear_contraction`,
  `Papers.arxiv_2211_04299.local_qSuperlinear_contraction`,
  `Papers.arxiv_2211_04299.local_qLinear_contraction_of_nonSpurious`,
  `Papers.arxiv_2211_04299.local_qSuperlinear_contraction_of_nonSpurious`,
  `Papers.arxiv_2211_04299.local_qLinear_contraction_via_semismoothness`,
  `Papers.arxiv_2211_04299.local_qSuperlinear_contraction_via_semismoothness`)**: establishes
  local Q-linear contraction at rate $\frac{1 + \gamma}{1 - \gamma}\alpha < 1$ when
  $\alpha_k \in [0, \alpha]$ with $\alpha \in (0, \frac{1 - \gamma}{1 + \gamma})$, and local
  Q-superlinear convergence when $\alpha_k \to 0$, both via piecewise-affine neighborhood
  exactness and directly via strong semismoothness of `bellmanResidual`.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec:TA}`, lines 479–511):
- `\label{th:local_contraction}` (lines 479–508): `IsInexactPIStep.norm_sub_optCost_le`,
  `exists_ball_optCost_isGreedyPolicy`, `IsInexactPIStep.norm_sub_optCost_le_of_linearization_zero`,
  `local_qLinear_contraction`, `tendsto_ratio_zero_of_mul_le`, `tendsto_ratio_zero_of_step_le`,
  `local_qSuperlinear_contraction`, `local_qLinear_contraction_of_nonSpurious`,
  `local_qSuperlinear_contraction_of_nonSpurious`, `local_qLinear_contraction_via_semismoothness`,
  `local_qSuperlinear_contraction_via_semismoothness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open Filter Set
open scoped Topology

/-! ### Local Q-Linear and Q-Superlinear Contraction (Theorem 4) -/

section LocalContraction
variable {S A : Type*} [Fintype S]

/-- Single-step inexact semismooth Newton error inequality around $V^*$: for every step satisfying
`IsInexactPIStep P g adm γ α_k V_k π_k V_next` with $\gamma \in [0, 1)$ and $\alpha_k \ge 0$,
$\|V_{\mathrm{next}} - V^*\|_\infty \le \frac{1}{1 - \gamma} \bigl(\|r(V_k) - r(V^*) -
J^{\pi_k}(V_k - V^*)\|_\infty + (1 + \gamma) \alpha_k \|V_k - V^*\|_\infty\bigr)$. -/
theorem IsInexactPIStep.norm_sub_optCost_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α_k : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα : 0 ≤ α_k)
    {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (hstep : IsInexactPIStep P g adm γ α_k V_k π_k V_next) :
    let Vstar := optCost P g adm γ
    ‖V_next - Vstar‖ ≤
      (1 / (1 - γ)) *
        (‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π_k (V_k - Vstar)‖ +
          (1 + γ) * α_k * ‖V_k - Vstar‖) := by
  intro Vstar
  have hadm : ∀ s, (adm s).Nonempty := fun s ↦ ⟨π_k s, mem_policySet_iff.mp hstep.mem_policySet s⟩
  have h1γ : 0 ≤ 1 / (1 - γ) := div_nonneg zero_le_one (sub_pos.mpr hγ₁).le
  have hdecomp :
      policyJacobianCLM P γ π_k (V_next - Vstar) =
        (bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)) -
          (bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π_k (V_k - Vstar)) := by
    rw [bellmanResidual_optCost P g hadm hγ₀ hγ₁, sub_zero, map_sub, map_sub, map_sub]
    abel
  have hstop :
      ‖bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)‖ ≤
        (1 + γ) * α_k * ‖V_k - Vstar‖ := by
    calc
      ‖bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)‖
        ≤ α_k * ‖bellmanResidual P g adm γ V_k‖ := hstep.norm_bellmanResidual_add_le
      _ = α_k * ‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar‖ := by
            rw [bellmanResidual_optCost P g hadm hγ₀ hγ₁, sub_zero]
      _ ≤ α_k * ((1 + γ) * ‖V_k - Vstar‖) :=
            mul_le_mul_of_nonneg_left (norm_bellmanResidual_sub_le P g hadm hγ₀ V_k Vstar) hα
      _ = (1 + γ) * α_k * ‖V_k - Vstar‖ := by ring
  have hJ :
      ‖policyJacobianCLM P γ π_k (V_next - Vstar)‖ ≤
        ‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π_k (V_k - Vstar)‖ +
          (1 + γ) * α_k * ‖V_k - Vstar‖ := by
    rw [hdecomp]
    calc
      ‖(bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)) -
          (bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π_k (V_k - Vstar))‖
        ≤ ‖bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)‖ +
            ‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
              policyJacobianCLM P γ π_k (V_k - Vstar)‖ := norm_sub_le _ _
      _ ≤ (1 + γ) * α_k * ‖V_k - Vstar‖ +
            ‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
              policyJacobianCLM P γ π_k (V_k - Vstar)‖ := add_le_add hstop le_rfl
      _ = ‖bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π_k (V_k - Vstar)‖ +
          (1 + γ) * α_k * ‖V_k - Vstar‖ := add_comm _ _
  exact (norm_sub_le_of_norm_policyJacobianCLM P hγ₀ hγ₁ π_k (V_next - Vstar)).trans
    (mul_le_mul_of_nonneg_left hJ h1γ)

/-- Exact zero-linearization-error neighborhood around $V^*$: because `policySet adm` is finite and
each `greedyRegion` is closed, there exists $\delta > 0$ such that every policy $\pi$ greedy at any
$V \in B(V^*, \delta)$ is also greedy at $V^*$, and therefore satisfies
$r(V) - r(V^*) - J^\pi(V - V^*) = 0$. -/
theorem exists_ball_optCost_isGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) (γ : ℝ) :
    let Vstar := optCost P g adm γ
    ∃ δ > (0 : ℝ), ∀ V ∈ Metric.ball Vstar δ, ∀ π : S → A,
      IsGreedyPolicy P g adm γ V π →
        IsGreedyPolicy P g adm γ Vstar π ∧
          bellmanResidual P g adm γ V - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ π (V - Vstar) = 0 := by
  intro Vstar
  let S_subopt : Set (S → A) := {π ∈ policySet adm | ¬ IsGreedyPolicy P g adm γ Vstar π}
  have hsub_fin : S_subopt.Finite := (finite_policySet adm).subset fun _ h ↦ h.1
  have hclosed : IsClosed (⋃ π ∈ S_subopt, greedyRegion P g adm γ π) :=
    hsub_fin.isClosed_biUnion fun π _ ↦ isClosed_greedyRegion P g adm γ π
  have hVstar_mem : Vstar ∈ (⋃ π ∈ S_subopt, greedyRegion P g adm γ π)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_greedyRegion_iff, S_subopt,
      Set.mem_ofPred_eq, not_exists, not_and]
    intro π ⟨_, hnot⟩ hyes
    exact hnot hyes
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hVstar_mem)
  refine ⟨δ, hδ, fun V hV π hπ ↦ ?_⟩
  have hπ_star : IsGreedyPolicy P g adm γ Vstar π := by
    by_contra hnot
    exact hball hV (mem_iUnion₂.mpr ⟨π, ⟨hπ.mem_policySet, hnot⟩, mem_greedyRegion_iff.mpr hπ⟩)
  refine ⟨hπ_star, ?_⟩
  rw [bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ,
    bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ_star,
    policyResidual_eq_policyJacobianCLM_sub, policyResidual_eq_policyJacobianCLM_sub, map_sub]
  abel

private lemma mul_div_lt_one_of_lt_div {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα : α < (1 - γ) / (1 + γ)) :
    (1 + γ) / (1 - γ) * α < 1 := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1p : 0 < 1 + γ := by linarith
  have hmul : (1 + γ) * α < 1 - γ := by linarith [(lt_div_iff₀ h1p).mp hα]
  rw [div_mul_eq_mul_div, div_lt_one h1m]
  exact hmul

/-- Single-step local contraction in $B(V^*, \delta)$: if every policy greedy at $V_k$ is greedy at
$V^*$, then any `IsInexactPIStep` with $\gamma \in [0, 1)$ and $\alpha_k \ge 0$ satisfies
$\|V_{\mathrm{next}} - V^*\|_\infty \le
\frac{1 + \gamma}{1 - \gamma} \alpha_k \|V_k - V^*\|_\infty$. -/
theorem IsInexactPIStep.norm_sub_optCost_le_of_linearization_zero {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ α_k : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα : 0 ≤ α_k)
    {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (hstep : IsInexactPIStep P g adm γ α_k V_k π_k V_next)
    (hlin : bellmanResidual P g adm γ V_k - bellmanResidual P g adm γ (optCost P g adm γ) -
      policyJacobianCLM P γ π_k (V_k - optCost P g adm γ) = 0) :
    ‖V_next - optCost P g adm γ‖ ≤
      ((1 + γ) / (1 - γ) * α_k) * ‖V_k - optCost P g adm γ‖ := by
  have h := hstep.norm_sub_optCost_le hγ₀ hγ₁ hα
  dsimp only at h
  rw [hlin, norm_zero, zero_add] at h
  exact h.trans_eq (by ring)

/-- Local Q-linear contraction of Inexact Policy Iteration (generalizing Theorem 4 to arbitrary
greedy policies without requiring non-spuriousness): for $\gamma \in [0, 1)$ and
$\alpha \in (0, \frac{1 - \gamma}{1 + \gamma})$, there exists an open neighborhood $U \in
\mathcal{N}(V^*)$ such that every `IsInexactPISeq` trajectory starting in $U$ with
$\alpha_k \in [0, \alpha]$ remains in $U$ and contracts Q-linearly to $V^*$ at rate
$\frac{1 + \gamma}{1 - \gamma} \alpha < 1$. -/
theorem local_qLinear_contraction (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < (1 - γ) / (1 + γ)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        (∀ k, V k ∈ U) ∧
          (∀ k, ‖V (k + 1) - Vstar‖ ≤ ((1 + γ) / (1 - γ) * α_seq k) * ‖V k - Vstar‖) ∧
          (∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
          (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
          Tendsto V atTop (𝓝 Vstar) := by
  intro Vstar q
  have hq1 : q < 1 := mul_div_lt_one_of_lt_div hγ₀ hγ₁ hα₁
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hq0 : 0 ≤ q := mul_nonneg (div_nonneg (by linarith) h1m.le) hα₀.le
  obtain ⟨δ, hδ, hball⟩ := exists_ball_optCost_isGreedyPolicy P g adm γ
  refine ⟨hq1, Metric.ball Vstar δ, Metric.ball_mem_nhds Vstar hδ, Metric.isOpen_ball,
    fun α_seq V π hα_seq hseq hV0 ↦ ?_⟩
  have hsteps := isInexactPISeq_iff.mp hseq
  have hin_and_step : ∀ k, V k ∈ Metric.ball Vstar δ ∧
      ‖V (k + 1) - Vstar‖ ≤ ((1 + γ) / (1 - γ) * α_seq k) * ‖V k - Vstar‖ ∧
      ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖ := by
    intro k
    induction k with
    | zero =>
      have hlin := (hball (V 0) hV0 (π 0) (hsteps 0).isGreedyPolicy).2
      have hstep0 :=
        (hsteps 0).norm_sub_optCost_le_of_linearization_zero hγ₀ hγ₁ (hα_seq 0).1 hlin
      have hstepq : ‖V 1 - Vstar‖ ≤ q * ‖V 0 - Vstar‖ :=
        hstep0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hα_seq 0).2 (div_nonneg (by linarith) h1m.le))
          (norm_nonneg _))
      exact ⟨hV0, hstep0, hstepq⟩
    | succ k ih =>
      have hVk1_mem : V (k + 1) ∈ Metric.ball Vstar δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hVk_lt : ‖V k - Vstar‖ < δ := by
          simpa only [Metric.mem_ball, dist_eq_norm] using ih.1
        calc
          ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖ := ih.2.2
          _ ≤ 1 * ‖V k - Vstar‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
          _ = ‖V k - Vstar‖ := one_mul _
          _ < δ := hVk_lt
      have hlin := (hball (V (k + 1)) hVk1_mem (π (k + 1)) (hsteps (k + 1)).isGreedyPolicy).2
      have hstepk := (hsteps (k + 1)).norm_sub_optCost_le_of_linearization_zero hγ₀ hγ₁
        (hα_seq (k + 1)).1 hlin
      have hstepq : ‖V (k + 2) - Vstar‖ ≤ q * ‖V (k + 1) - Vstar‖ :=
        hstepk.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hα_seq (k + 1)).2 (div_nonneg (by linarith) h1m.le))
          (norm_nonneg _))
      exact ⟨hVk1_mem, hstepk, hstepq⟩
  have hpow : ∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hin_and_step k).2.2.trans (mul_le_mul_of_nonneg_left ih hq0)
  have htend : Tendsto V atTop (𝓝 Vstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖V 0 - Vstar‖
  exact ⟨fun k ↦ (hin_and_step k).1, fun k ↦ (hin_and_step k).2.1,
    fun k ↦ (hin_and_step k).2.2, hpow, htend⟩

/-- If $\|V_{k+1} - V^*\|_\infty \le c_k \|V_k - V^*\|_\infty$ for a nonnegative multiplier
sequence $c_k \to 0$, then the consecutive error ratio
$\|V_{k+1} - V^*\|_\infty / \|V_k - V^*\|_\infty \to 0$ (using Lean's standard convention
`x / 0 = 0` at exact convergence). -/
theorem tendsto_ratio_zero_of_mul_le {Vstar : S → ℝ} {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    (hc_tend : Tendsto c atTop (𝓝 0)) {V : ℕ → S → ℝ}
    (hstep : ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖) :
    Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k ↦ ?_) hc_tend
  rcases eq_or_ne ‖V k - Vstar‖ 0 with h0 | hne
  · rw [h0, div_zero]
    exact hc_nn k
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))).mpr (hstep k)

/-- Specialization of `tendsto_ratio_zero_of_mul_le` to the linear-step bound
$\|V_{k+1} - V^*\|_\infty \le \frac{1 + \gamma}{1 - \gamma} \alpha_k \|V_k - V^*\|_\infty$. -/
theorem tendsto_ratio_zero_of_step_le {Vstar : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α_seq : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α_seq k) (hα_tend : Tendsto α_seq atTop (𝓝 0))
    {V : ℕ → S → ℝ}
    (hstep : ∀ k, ‖V (k + 1) - Vstar‖ ≤ ((1 + γ) / (1 - γ) * α_seq k) * ‖V k - Vstar‖) :
    Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0) := by
  have hfac_nn : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) (sub_pos.mpr hγ₁).le
  exact tendsto_ratio_zero_of_mul_le (fun k ↦ mul_nonneg hfac_nn (hα_nn k))
    (by simpa using hα_tend.const_mul ((1 + γ) / (1 - γ))) hstep

/-- Q-superlinear convergence predicate around `Vstar` under forcing sequence `α_seq`:
`V k → Vstar`, there exists a nonnegative vanishing multiplier sequence `c k → 0` with
`‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖`, and the consecutive error ratio tends to `0`. -/
def IsQSuperlinearTrajectory (Vstar : S → ℝ) (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) : Prop :=
  Tendsto α_seq atTop (𝓝 0) →
    Tendsto V atTop (𝓝 Vstar) ∧
      (∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ Tendsto c atTop (𝓝 0) ∧
        ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖) ∧
      Tendsto (fun k ↦ ‖V (k + 1) - Vstar‖ / ‖V k - Vstar‖) atTop (𝓝 0)

/-- Local Q-superlinear contraction of Inexact Policy Iteration when $\alpha_k \to 0$: inside the
neighborhood $U \in \mathcal{N}(V^*)$, the contraction multiplier sequence
$c_k = \frac{1 + \gamma}{1 - \gamma} \alpha_k \ge 0$ satisfies $c_k \to 0$ and
$\|V_{k+1} - V^*\|_\infty \le c_k \|V_k - V^*\|_\infty$ (and hence
$\|V_{k+1} - V^*\|_\infty / \|V_k - V^*\|_\infty \to 0$). -/
theorem local_qSuperlinear_contraction (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < (1 - γ) / (1 + γ)) :
    let Vstar := optCost P g adm γ
    ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        IsQSuperlinearTrajectory Vstar α_seq V :=
  let ⟨_, U, hU_nhds, hU_open, hU_spec⟩ :=
    local_qLinear_contraction P g adm hγ₀ hγ₁ hα₀ hα₁
  let hfac_nn : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) (sub_pos.mpr hγ₁).le
  ⟨U, hU_nhds, hU_open, fun α_seq V π hα_seq hseq hV0 hα_tend ↦
    let ⟨_, hstep_k, _, _, htend⟩ := hU_spec α_seq V π hα_seq hseq hV0
    let c : ℕ → ℝ := fun k ↦ (1 + γ) / (1 - γ) * α_seq k
    ⟨htend, ⟨c, fun k ↦ mul_nonneg hfac_nn (hα_seq k).1,
      by simpa [c] using hα_tend.const_mul ((1 + γ) / (1 - γ)), hstep_k⟩,
      tendsto_ratio_zero_of_step_le hγ₀ hγ₁ (fun k ↦ (hα_seq k).1) hα_tend hstep_k⟩⟩

/-- Source-form Theorem 4: local Q-linear contraction at rate
$\frac{1 + \gamma}{1 - \gamma} \alpha < 1$ under $\gamma \in (0, 1)$, non-spurious greedy policy
selection $\pi_k$, and forcing sequence $\alpha_k \in [0, \alpha]$ with
$\alpha \in (0, \frac{1 - \gamma}{1 + \gamma})$, additionally certifying that each
$J^{\pi_k} = I - \gamma P^{\pi_k}$ lies in Clarke's generalized Jacobian of $r$ at $V_k$. -/
theorem local_qLinear_contraction_of_nonSpurious (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) {γ α : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α < (1 - γ) / (1 + γ)) :
    let Vstar := optCost P g adm γ
    let q := (1 + γ) / (1 - γ) * α
    q < 1 ∧ ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (π k)) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        (∀ k, policyJacobianCLM P γ (π k) ∈
            VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) (V k)) ∧
          (∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
          (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
          Tendsto V atTop (𝓝 Vstar) := by
  intro Vstar q
  obtain ⟨hq1, U, hU_nhds, hU_open, hU_spec⟩ :=
    local_qLinear_contraction P g adm hγ₀.le hγ₁ hα₀ hα₁
  refine ⟨hq1, U, hU_nhds, hU_open, fun α_seq V π hα_seq hns hseq hV0 ↦ ?_⟩
  obtain ⟨_, _, hstepq, hpow, htend⟩ := hU_spec α_seq V π hα_seq hseq hV0
  exact ⟨fun k ↦ (hns k).mem_clarkeJacobian, hstepq, hpow, htend⟩

/-- Source-form Theorem 4 Q-superlinear conclusion: under
$\gamma \in (0, 1)$, non-spurious greedy policy selection $\pi_k$, $\alpha_k \in [0, \alpha]$ with
$\alpha \in (0, \frac{1 - \gamma}{1 + \gamma})$, and $\lim_{k \to \infty} \alpha_k = 0$, the
inexact policy iteration trajectory enjoys local Q-superlinear convergence to $V^*$. -/
theorem local_qSuperlinear_contraction_of_nonSpurious (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) {γ α : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α < (1 - γ) / (1 + γ)) :
    ∃ U ∈ 𝓝 (optCost P g adm γ), IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (π k)) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        (∀ k, policyJacobianCLM P γ (π k) ∈
            VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) (V k)) ∧
          IsQSuperlinearTrajectory (optCost P g adm γ) α_seq V :=
  let ⟨U, hU_nhds, hU_open, hU_spec⟩ :=
    local_qSuperlinear_contraction P g adm hγ₀.le hγ₁ hα₀ hα₁
  ⟨U, hU_nhds, hU_open, fun α_seq V π hα_seq hns hseq hV0 ↦
    ⟨fun k ↦ (hns k).mem_clarkeJacobian, hU_spec α_seq V π hα_seq hseq hV0⟩⟩

private lemma ball_contraction_of_step {Vstar : S → ℝ} {δ q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {V : ℕ → S → ℝ} (hV₀ : V 0 ∈ Metric.ball Vstar δ)
    (hstep : ∀ W ∈ Metric.ball Vstar δ, ∀ k, W = V k → ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) :
    (∀ k, V k ∈ Metric.ball Vstar δ) ∧
      (∀ k, ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖) ∧
      (∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖) ∧
      Tendsto V atTop (𝓝 Vstar) := by
  have hin_and_step : ∀ k, V k ∈ Metric.ball Vstar δ ∧
      ‖V (k + 1) - Vstar‖ ≤ q * ‖V k - Vstar‖ := fun k ↦ by
    induction k with
    | zero => exact ⟨hV₀, hstep (V 0) hV₀ 0 rfl⟩
    | succ k ih =>
      have hmem : V (k + 1) ∈ Metric.ball Vstar δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hlt : ‖V k - Vstar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ih.1
        exact (ih.2.trans (mul_le_of_le_one_left (norm_nonneg _) hq₁.le)).trans_lt hlt
      exact ⟨hmem, hstep (V (k + 1)) hmem (k + 1) rfl⟩
  have hpow : ∀ k, ‖V k - Vstar‖ ≤ q ^ k * ‖V 0 - Vstar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hin_and_step k).2.trans (mul_le_mul_of_nonneg_left ih hq₀)
  refine ⟨fun k ↦ (hin_and_step k).1, fun k ↦ (hin_and_step k).2, hpow, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const ‖V 0 - Vstar‖

/-- Explicit strong-semismoothness derivation of local Q-linear contraction (matching lines
503–507 of `arXiv:2211.04299v1` directly via `isStronglySemismoothWrtAt_bellmanResidual` and
Clarke's generalized Jacobian): using only the $O(\|V_k - V^*\|_\infty^2)$ strong-semismoothness
estimate on `bellmanResidual` at $V^*$ and $J^{\pi_k} \in \partial_C r(V_k)$, for every
$\tilde{q} \in (\frac{1+\gamma}{1-\gamma}\alpha, 1)$ there exists an open neighborhood $U \in
\mathcal{N}(V^*)$ on which every non-spurious `IsInexactPISeq` contracts at rate $\tilde{q}$. -/
theorem local_qLinear_contraction_via_semismoothness (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) {γ α q' : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hq'₀ : (1 + γ) / (1 - γ) * α < q') (hq'₁ : q' < 1) :
    let Vstar := optCost P g adm γ
    ∃ U ∈ 𝓝 Vstar, IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (π k)) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        (∀ k, ‖V (k + 1) - Vstar‖ ≤ q' * ‖V k - Vstar‖) ∧
          Tendsto V atTop (𝓝 Vstar) := by
  intro Vstar
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hq'_nn : 0 ≤ q' := (mul_nonneg (div_nonneg (by linarith) h1m.le) hα₀.le).trans hq'₀.le
  obtain ⟨_, _, _, C, hC, hquad⟩ :=
    isStronglySemismoothWrtAt_bellmanResidual P g hadm hγ₀.le Vstar
  obtain ⟨r₀, hr₀, hr₀_quad⟩ := Metric.mem_nhds_iff.mp hquad
  let gap : ℝ := q' - (1 + γ) / (1 - γ) * α
  have hgap : 0 < gap := sub_pos.mpr hq'₀
  let δ : ℝ := min r₀ (((1 - γ) * gap) / (C + 1))
  have hδ : 0 < δ := lt_min hr₀ (div_pos (mul_pos h1m hgap) (by linarith))
  refine ⟨Metric.ball Vstar δ, Metric.ball_mem_nhds Vstar hδ, Metric.isOpen_ball,
    fun α_seq V π hα_seq hns hseq hV0 ↦ ?_⟩
  obtain ⟨_, hstep, _, htend⟩ := ball_contraction_of_step hq'_nn hq'₁ hV0 fun W hW k hW_eq ↦ by
    subst hW_eq
    have hVk_lt_δ : ‖V k - Vstar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hW
    have hh_ball : V k - Vstar ∈ Metric.ball (0 : S → ℝ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hVk_lt_δ.trans_le (min_le_left _ _)
    have hM : policyJacobianCLM P γ (π k) ∈
        VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ)
          (Vstar + (V k - Vstar)) := by
      rw [add_sub_cancel]
      exact (hns k).mem_clarkeJacobian
    have hss := hr₀_quad hh_ball (policyJacobianCLM P γ (π k)) hM
    rw [add_sub_cancel] at hss
    have hraw := ((isInexactPISeq_iff.mp hseq) k).norm_sub_optCost_le hγ₀.le hγ₁ (hα_seq k).1
    dsimp only at hraw
    have hC_lt : C * ‖V k - Vstar‖ ≤ (1 - γ) * gap := by
      have hle_div : ‖V k - Vstar‖ ≤ ((1 - γ) * gap) / (C + 1) :=
        hVk_lt_δ.le.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hle_div hC
      rw [mul_div_assoc'] at hmul
      exact hmul.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    have hquad_lin :
        ‖bellmanResidual P g adm γ (V k) - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ (π k) (V k - Vstar)‖ ≤
          ((1 - γ) * gap) * ‖V k - Vstar‖ := by
      calc
        ‖bellmanResidual P g adm γ (V k) - bellmanResidual P g adm γ Vstar -
            policyJacobianCLM P γ (π k) (V k - Vstar)‖
          ≤ C * ‖V k - Vstar‖ ^ 2 := hss
        _ = (C * ‖V k - Vstar‖) * ‖V k - Vstar‖ := by ring
        _ ≤ ((1 - γ) * gap) * ‖V k - Vstar‖ :=
            mul_le_mul_of_nonneg_right hC_lt (norm_nonneg _)
    have hα_le : (1 + γ) * α_seq k * ‖V k - Vstar‖ ≤ (1 + γ) * α * ‖V k - Vstar‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hα_seq k).2 (by linarith)) (norm_nonneg _)
    calc
      ‖V (k + 1) - Vstar‖
        ≤ (1 / (1 - γ)) * (((1 - γ) * gap) * ‖V k - Vstar‖ +
            (1 + γ) * α * ‖V k - Vstar‖) :=
          hraw.trans (mul_le_mul_of_nonneg_left (add_le_add hquad_lin hα_le)
            (div_nonneg zero_le_one h1m.le))
      _ = q' * ‖V k - Vstar‖ := by
          simp only [gap]
          field_simp [h1m.ne']
          ring
  exact ⟨hstep, htend⟩

/-- Explicit strong-semismoothness derivation of local Q-superlinear contraction (matching lines
503–507 of `arXiv:2211.04299v1` directly via `isStronglySemismoothWrtAt_bellmanResidual` and
Clarke's generalized Jacobian): using the $O(\|V_k - V^*\|_\infty^2)$ strong-semismoothness
estimate on `bellmanResidual` at $V^*$, we obtain the explicit vanishing multiplier sequence
$c_k = \frac{1}{1 - \gamma}(C \|V_k - V^*\|_\infty + (1 + \gamma)\alpha_k) \to 0$ with
$\|V_{k+1} - V^*\|_\infty \le c_k \|V_k - V^*\|_\infty$. -/
theorem local_qSuperlinear_contraction_via_semismoothness (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) {γ α : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < (1 - γ) / (1 + γ)) :
    ∃ U ∈ 𝓝 (optCost P g adm γ), IsOpen U ∧
      ∀ (α_seq : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A),
        (∀ k, 0 ≤ α_seq k ∧ α_seq k ≤ α) →
        (∀ k, IsNonSpuriousGreedyPolicy P g adm γ (V k) (π k)) →
        IsInexactPISeq P g adm γ α_seq V π →
        V 0 ∈ U →
        IsQSuperlinearTrajectory (optCost P g adm γ) α_seq V := by
  let Vstar := optCost P g adm γ
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hq_lt : (1 + γ) / (1 - γ) * α < 1 := mul_div_lt_one_of_lt_div hγ₀.le hγ₁ hα₁
  let q' : ℝ := ((1 + γ) / (1 - γ) * α + 1) / 2
  have hq'₀ : (1 + γ) / (1 - γ) * α < q' := by dsimp [q']; linarith
  have hq'₁ : q' < 1 := by dsimp [q']; linarith
  have hq'_nn : 0 ≤ q' := (mul_nonneg (div_nonneg (by linarith) h1m.le) hα₀.le).trans hq'₀.le
  obtain ⟨U₀, hU₀_nhds, hU₀_open, hU₀_spec⟩ :=
    local_qLinear_contraction_via_semismoothness P g hadm hγ₀ hγ₁ hα₀ hq'₀ hq'₁
  obtain ⟨_, _, _, C, hC, hquad⟩ :=
    isStronglySemismoothWrtAt_bellmanResidual P g hadm hγ₀.le Vstar
  obtain ⟨r₀, hr₀, hr₀_quad⟩ := Metric.mem_nhds_iff.mp hquad
  refine ⟨U₀ ∩ Metric.ball Vstar r₀,
    Filter.inter_mem hU₀_nhds (Metric.ball_mem_nhds Vstar hr₀),
    hU₀_open.inter Metric.isOpen_ball,
    fun α_seq V π hα_seq hns hseq hV0 hα_tend ↦ ?_⟩
  obtain ⟨hstep_q', htend⟩ := hU₀_spec α_seq V π hα_seq hns hseq hV0.1
  have hVk_ball : ∀ k, V k - Vstar ∈ Metric.ball (0 : S → ℝ) r₀ := fun k ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hV0_lt : ‖V 0 - Vstar‖ < r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hV0.2
    induction k with
    | zero => exact hV0_lt
    | succ k ih =>
      exact (hstep_q' k).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) hq'₁.le).trans_lt ih)
  let c : ℕ → ℝ := fun k ↦ (1 / (1 - γ)) * (C * ‖V k - Vstar‖ + (1 + γ) * α_seq k)
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦
    mul_nonneg (div_nonneg zero_le_one h1m.le)
      (add_nonneg (mul_nonneg hC (norm_nonneg _))
        (mul_nonneg (by linarith) (hα_seq k).1))
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun k ↦ ‖V k - Vstar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    have hsum_tend :
        Tendsto (fun k ↦ C * ‖V k - Vstar‖ + (1 + γ) * α_seq k) atTop (𝓝 0) := by
      simpa using (hnorm_tend.const_mul C).add (hα_tend.const_mul (1 + γ))
    simpa [c] using hsum_tend.const_mul (1 / (1 - γ))
  have hstep_c : ∀ k, ‖V (k + 1) - Vstar‖ ≤ c k * ‖V k - Vstar‖ := fun k ↦ by
    have hM : policyJacobianCLM P γ (π k) ∈
        VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ)
          (Vstar + (V k - Vstar)) := by
      rw [add_sub_cancel]
      exact (hns k).mem_clarkeJacobian
    have hss := hr₀_quad (hVk_ball k) (policyJacobianCLM P γ (π k)) hM
    rw [add_sub_cancel] at hss
    have hraw := ((isInexactPISeq_iff.mp hseq) k).norm_sub_optCost_le hγ₀.le hγ₁ (hα_seq k).1
    dsimp only at hraw
    calc
      ‖V (k + 1) - Vstar‖
        ≤ (1 / (1 - γ)) *
            (‖bellmanResidual P g adm γ (V k) - bellmanResidual P g adm γ Vstar -
                policyJacobianCLM P γ (π k) (V k - Vstar)‖ +
              (1 + γ) * α_seq k * ‖V k - Vstar‖) := hraw
      _ ≤ (1 / (1 - γ)) *
            (C * ‖V k - Vstar‖ ^ 2 + (1 + γ) * α_seq k * ‖V k - Vstar‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hss le_rfl) (div_nonneg zero_le_one h1m.le)
      _ = c k * ‖V k - Vstar‖ := by
          dsimp [c]
          ring
  exact ⟨htend, ⟨c, hc_nn, hc_tend, hstep_c⟩, tendsto_ratio_zero_of_mul_le hc_nn hc_tend hstep_c⟩

end LocalContraction

end Papers.arxiv_2211_04299

end
end
