module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_09631.BundleConvergence
public import Papers.arxiv_2204_09631.ConsistencyRestoration

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence Analysis of Consistency Restoration and Combined Bundle Trajectories

Global convergence of the combined simplified bundle and consistency-restoration method on
`BoxEqProblem` from `arXiv:2204.09631v1` (`Sections_journal/Algorithm2.tex`), formalized under
standard Lean axioms: proximal stabilization, halving termination of penalty line search, exact
$\ell_1$ penalty merit decrease, mixed trial-point LICQ multiplier and penalty boundedness,
finiteness of violated restoration steps, step vanishing via summation by parts on `activePenalty`,
and Clarke KKT accumulation.

## Main declarations
- **Stabilization**: `IsCombinedBundleRun.add_d_mem_zeroBox`, `IsCombinedBundleRun.monotone_α`,
  `IsCombinedBundleRun.α_zero_le`, `IsCombinedBundleRun.isSerious_and_α_eq_of_two_mul_lt`,
  `IsCombinedBundleRun.finite_rejectedSteps`, `IsCombinedBundleRun.exists_eventually_const_α`,
  `IsCombinedBundleRun.exists_upperBound_α`.
- **Penalty line search**: `vecL1Norm_sub_vecL1Norm_ge_of_penaltyKKT`,
  `sum_lam_inner_grad_ge_of_penaltyKKT`, `vecL1Norm_sub_add_div_sum_ge_of_penaltyKKT`,
  `isPenaltyLineSearchStep_of_le_threshold`, `exists_minimal_halving_penaltyLineSearchStep`.
- **Penalty merit decrease**: `IsPenaltySubproblemKKT.le_bundleStepPredChange`,
  `IsCombinedBundleRun.restoration_merit_sub_ge_of_isSerious`,
  `IsCombinedBundleRun.restoration_merit_sub_gt_of_two_mul_lt_isSerious`,
  `IsCombinedBundleRun.restoration_merit_lt_of_isSerious`,
  `IsCombinedBundleRun.activeMerit_sub_ge_of_isSerious`,
  `IsCombinedBundleRun.exists_lowerBound_β_of_bdd_π`,
  `IsCombinedBundleRun.exists_lowerBound_β_of_stabilized_π`,
  `IsCombinedBundleRun.exists_restoration_merit_decrease_rate_of_bdd_π`,
  `IsCombinedBundleRun.exists_restoration_merit_decrease_rate_of_stabilized_π`,
  `IsCombinedBundleRun.exists_activeMerit_decrease_rate_of_bdd_π`,
  `IsCombinedBundleRun.exists_activeMerit_decrease_rate_of_stabilized_π`.
- **Penalty boundedness & Clarke KKT**:
  `IsCombinedBundleRun.tendsto_π_atTop_of_strictTrigger_infinite`,
  `IsCombinedBundleRun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ`,
  `IsCombinedBundleRun.finite_restoration_of_strictTrigger`,
  `IsCombinedBundleRun.tendsto_norm_d_zero_of_bdd_π`,
  `IsCombinedBundleRun.eventually_residual_and_slacks_eq_zero_of_bdd_π`,
  `IsCombinedBundleRun.exists_mapClusterPt_x`,
  `IsCombinedBundleRun.isClarkeKKTPoint_of_bdd_π_hasLICQ`,
  `IsCombinedBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ`,
  `IsCombinedBundleRun.isClarkeKKTPoint_of_finite_restoration`,
  `IsCombinedBundleRun.isClarkeKKTPoint_of_infinite_restoration`,
  `IsCombinedBundleRun.isClarkeKKTPoint_of_strictTrigger`.

## Source correspondence
Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (under standard Lean axioms):
Lemma 3.11, Lemma 3.12, Lemma 3.13, Lemma 3.14, Theorem 3.15, and Theorem 3.16.

## Formalization note
In `arXiv:2204.09631v1` (`Sections_journal/Algorithm2.tex`), two repairs are incorporated in
Lemma 3.14, Theorem 3.15, and Theorem 3.16:
1. Subproblem bound complementarity is active at the trial point `x_k + d_k` rather than `x_k`, so
   `HasLICQ` solely at accumulation points of `tr.x` does not prevent diverging multipliers when
   `‖d_k‖` fails to vanish (`Counterexamples.lean`). Imposing `BoxEqProblem.HasMixedTrialLICQ` at
   accumulation pairs of `(tr.x k, tr.x k + tr.d k)` — or bounded `tr.π` with `HasLICQ` at
   accumulation points of `tr.x` — yields multiplier and penalty boundedness, `‖d_k‖ → 0`, and
   Clarke KKT accumulation.
2. Under bounded multipliers, the monotone sequences `tr.π` and `tr.θ` are bounded above and
   converge in `ℝ` rather than necessarily becoming eventually constant
   (`StabilizationCounterexamples.lean`); summation by parts on `activePenalty tr` establishes
   `‖d_k‖ → 0` directly. See `README.md#formalization-notes`.
-/

public section
open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631
open Optimization VariationalAnalysis NonsmoothOptimization

variable {n m : ℕ} {P : BoxEqProblem n m} {cfg : CombinedBundleThresholds}
  {tr : CombinedBundleTrajectory n m} {C Hc : ℝ} {L : NNReal}
  {xk gk dk zetaL zetaU : EuclideanSpace ℝ (Fin n)} {vk wk lam p q : Fin m → ℝ} {αk πk : ℝ}

private lemma tendsto_sum_finset {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma mapClusterPt_of_strictMono_tendsto {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (u ∘ φ) atTop (𝓝 x)) :
    MapClusterPt x atTop u := by
  refine MapClusterPt.of_comp hφ.tendsto_atTop ?_
  rw [MapClusterPt, ClusterPt, inf_of_le_right ht]; exact Filter.map_neBot

private lemma eq_zero_of_tendsto_eventually_zero {E : Type*} [TopologicalSpace E] [T2Space E]
    [Zero E] {u : ℕ → E} {v : E} (ht : Tendsto u atTop (𝓝 v)) (hz : ∀ᶠ k in atTop, u k = 0) :
    v = 0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hz.mono fun _ h ↦ h.symm))

private lemma tendsto_coord {u : ℕ → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hu : Tendsto u atTop (𝓝 x)) (i : Fin n) : Tendsto (fun k ↦ u k i) atTop (𝓝 (x i)) :=
  ((PiLp.continuous_apply 2 _ i).tendsto x).comp hu

private lemma half_pow_mem_Ioc (j : ℕ) : (1 / 2 : ℝ) ^ j ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma exists_subseq_of_norm_le {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {u : ℕ → E} {R : ℝ} (hu : ∀ k, ‖u k‖ ≤ R) :
    ∃ x : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu k
  exact ⟨x, φ, hφ, ht⟩

private lemma norm_le_sum_xUpper_of_mem_zeroBox {xUpper x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ zeroBox xUpper) : ‖x‖ ≤ ∑ i : Fin n, |xUpper i| := by
  have hx_eq : x = ∑ i : Fin n, EuclideanSpace.single i (x i) := by ext j; simp [Finset.sum_apply]
  refine (hx_eq ▸ norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
  exact (hx i).2.trans (le_abs_self (xUpper i))

private lemma add_mem_zeroBox_of_penaltyKKT
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) :
    xk + dk ∈ zeroBox P.xUpper := mem_zeroBox_iff.2 fun i ↦ by
  have hbox := ((isPenaltySubproblemFeasible_iff P xk dk vk wk).1 hkkt.feasible).2.1 i
  simp only [PiLp.add_apply]; exact ⟨by linarith [hbox.1], by linarith [hbox.2]⟩

private lemma combined_step_α (hrun : IsCombinedBundleRun P cfg tr) (k : ℕ) :
    0 < tr.α k ∧ tr.d k ≠ 0 ∧
      (tr.isSerious k = true →
        tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
      (tr.isSerious k = false →
        tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.base.ηα * tr.α k) := by
  obtain ⟨_, hα_pos, hdk, _, hnorm, hrest⟩ :=
    (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  refine ⟨hα_pos, hdk, ?_, ?_⟩ <;> cases hmode : tr.inRestoration k
  · exact fun hs ↦ ⟨((hnorm hmode).2.2.2.2.1 hs).2.2.1, ((hnorm hmode).2.2.2.2.1 hs).2.2.2⟩
  · exact fun hs ↦ ⟨((hrest hmode).2.2.2.2.1 hs).2.2.1, ((hrest hmode).2.2.2.2.1 hs).2.2.2⟩
  · exact fun hs ↦ ((hnorm hmode).2.2.2.2.2 hs).2
  · exact fun hs ↦ ((hrest hmode).2.2.2.2.2 hs).2

private lemma bdd_π_of_stabilized_π (hrun : IsCombinedBundleRun P cfg tr)
    (hstab : ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.π t = tr.π k₀) : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar := by
  obtain ⟨k₀, hk₀⟩ := hstab
  exact ⟨tr.π k₀, hrun.π_pos k₀, fun k ↦
    (le_or_gt k k₀).elim (fun hle ↦ hrun.monotone_π hle) fun hgt ↦ (hk₀ k hgt.le).le⟩

/-! ### 1. Finite Rejected Steps and Proximal Stabilization -/

/-- At every iteration of a valid combined run, `tr.x k + tr.d k ∈ zeroBox P.xUpper`. -/
theorem IsCombinedBundleRun.add_d_mem_zeroBox (hrun : IsCombinedBundleRun P cfg tr) (k : ℕ) :
    tr.x k + tr.d k ∈ zeroBox P.xUpper := by
  obtain ⟨_, _, _, _, hnorm, hrest⟩ := (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  cases hmode : tr.inRestoration k
  · exact ((isBundleSubproblemFeasible_iff_add_mem_zeroBox P (tr.x k) (tr.d k)).1
      (hnorm hmode).1.feasible).2
  · exact add_mem_zeroBox_of_penaltyKKT (hrest hmode).1

/-- Monotonicity of the proximal parameter sequence `tr.α` along any valid combined run. -/
theorem IsCombinedBundleRun.monotone_α (hrun : IsCombinedBundleRun P cfg tr) : Monotone tr.α :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨hα_pos, _, hpos, hneg⟩ := combined_step_α hrun k; cases hser : tr.isSerious k
    · rw [(hneg hser).2]; nlinarith [cfg.base.ηα_gt_one]
    · rw [(hpos hser).2]

/-- Initial proximal lower bound `tr.α 0 ≤ tr.α k` at every iteration `k`. -/
theorem IsCombinedBundleRun.α_zero_le (hrun : IsCombinedBundleRun P cfg tr) (k : ℕ) :
    tr.α 0 ≤ tr.α k := hrun.monotone_α (Nat.zero_le k)

/-- Once `2 * C < tr.α k` holds under `IsUpperC2OnBox`, every step `t ≥ k` of a combined run is
serious with `tr.α t = tr.α k`. -/
theorem IsCombinedBundleRun.isSerious_and_α_eq_of_two_mul_lt (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) {k : ℕ} (hαk : 2 * C < tr.α k) :
    ∀ t ≥ k, tr.isSerious t = true ∧ tr.α t = tr.α k := by
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  have hstep : ∀ t : ℕ, 2 * C < tr.α t → tr.isSerious t = true ∧ tr.α (t + 1) = tr.α t := by
    intro t hαt; obtain ⟨hgt, _, hdt, _, hnorm, hrest⟩ := hrun'.2.2.2.2.2 t
    have hkill : ∀ {ηlp ηlm ηgp ηgm}, ηlp ≤ 1 → 1 ≤ ηlm → ηgp ≤ 1 → 1 ≤ ηgm →
        (0 < bundleRatio P.r (tr.x t) (tr.g t) (tr.d t) (tr.α t) ηlp ηlm →
          ∃ j : ℕ, tr.β t = (1 / 2 : ℝ) ^ j) →
        (tr.isSerious t = true → tr.α (t + 1) = tr.α t) →
        (tr.isSerious t = false →
          bundleRatio P.r (tr.x t) (tr.g t) (tr.d t) (tr.α t) ηlp ηlm ≤ 0 ∨
            0 < bundleRatio P.r (tr.x t) (tr.g t) (tr.d t) (tr.α t) ηlp ηlm ∧
              bundleStepRatio P.r (tr.x t) (tr.g t) (tr.d t) (tr.α t) (tr.β t) ηgp ηgm < 0) →
        tr.isSerious t = true ∧ tr.α (t + 1) = tr.α t := by
      intro ηlp ηlm ηgp ηgm h1 h2 h3 h4 hls hpos hneg
      have hrho := bundleRatio_pos_of_two_mul_lt huc2 (hrun.x_mem_zeroBox t)
        (hrun.add_d_mem_zeroBox t) hgt hdt hαt h1 h2
      obtain ⟨j, hβ_eq⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
      have hrhoβ := bundleStepRatio_pos_of_two_mul_lt huc2 (hrun.x_mem_zeroBox t)
        (hrun.add_d_mem_zeroBox t) hgt hdt hαt hβ.1 hβ.2 h3 h4
      cases hser : tr.isSerious t
      · exfalso; rcases hneg hser with hle | ⟨_, hlt⟩ <;> linarith
      · exact ⟨rfl, hpos hser⟩
    cases hmode : tr.inRestoration t
    · obtain ⟨_, _, _, hls, hpos, hneg⟩ := hnorm hmode
      exact hkill cfg.base.ηlp_le_one cfg.base.ηlm_ge_one cfg.base.ηgp_le_one cfg.base.ηgm_ge_one
        (fun h ↦ let ⟨j, hβ, _⟩ := hls h; ⟨j, hβ⟩) (fun h ↦ (hpos h).2.2.2) (fun h ↦ (hneg h).1)
    · obtain ⟨_, _, _, hls, hpos, hneg⟩ := hrest hmode
      exact hkill le_rfl le_rfl le_rfl le_rfl (fun h ↦ let ⟨j, hβ, _⟩ := hls h; ⟨j, hβ⟩)
        (fun h ↦ (hpos h).2.2.2) (fun h ↦ (hneg h).1)
  intro t htk; have hαt : tr.α t = tr.α k :=
    Nat.le_induction rfl (fun s _ ih ↦ ((hstep s (ih ▸ hαk)).2).trans ih) t htk
  exact ⟨(hstep t (hαt ▸ hαk)).1, hαt⟩

private lemma combined_α_eq_ηα_pow_rejected_card (hrun : IsCombinedBundleRun P cfg tr) : ∀ K : ℕ,
    tr.α K = cfg.base.ηα ^ ((Finset.range K).filter (tr.isSerious · = false)).card * tr.α 0
  | 0 => by simp
  | K + 1 => by
      have ih := combined_α_eq_ηα_pow_rejected_card hrun K
      obtain ⟨_, _, hpos, hneg⟩ := combined_step_α hrun K
      rw [Finset.range_add_one, Finset.filter_insert]; cases hser : tr.isSerious K
      · rw [(hneg hser).2, ite_eq_left_iff.2 fun h ↦ absurd rfl h,
          Finset.card_insert_of_notMem (by simp), pow_succ', ih]; ring
      · rw [(hpos hser).2, ite_eq_right_iff.2 fun h ↦ Bool.noConfusion h, ih]

/-- Under `IsUpperC2OnBox`, any valid combined run produces at most finitely many rejected steps. -/
theorem IsCombinedBundleRun.finite_rejectedSteps (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) : {k : ℕ | tr.isSerious k = false}.Finite := by
  have hα0 : 0 < tr.α 0 := (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).1
  by_contra hinf; change Set.Infinite {k : ℕ | tr.isSerious k = false} at hinf
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt cfg.base.ηα_gt_one).atTop_mul_const
    hα0).eventually_gt_atTop (2 * C)).exists
  obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N; let K : ℕ := F.sup id + 1
  have hF_filt : F ⊆ (Finset.range K).filter (tr.isSerious · = false) := fun t ht ↦
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)),
      hF_sub ht⟩
  have hαK_gt : 2 * C < tr.α K := (combined_α_eq_ηα_pow_rejected_card hrun K).symm ▸ hN.trans_le
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ cfg.base.ηα_gt_one.le (hF_card ▸ Finset.card_le_card hF_filt)) hα0.le)
  have hall := hrun.isSerious_and_α_eq_of_two_mul_lt huc2 hαK_gt
  refine hinf ((Set.finite_Iio K).subset fun t ht ↦ Set.mem_Iio.2 (not_le.1 fun hge ↦ ?_))
  exact Bool.noConfusion (Eq.trans (ht : tr.isSerious t = false).symm (hall t hge).1)

/-- Under `IsUpperC2OnBox`, `tr.α` eventually stabilizes and all steps from `k₀` onward are
serious steps. -/
theorem IsCombinedBundleRun.exists_eventually_const_α (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.α t = tr.α k₀ ∧ tr.isSerious t = true := by
  classical
  have hfin := hrun.finite_rejectedSteps huc2; let k₀ : ℕ := hfin.toFinset.sup (· + 1)
  have hser_ge : ∀ t ≥ k₀, tr.isSerious t = true := fun t ht ↦
    Bool.eq_true_of_not_eq_false fun h ↦ absurd
      (Finset.le_sup (f := (· + 1)) (hfin.mem_toFinset.2 h)) (by dsimp [k₀] at ht; omega)
  exact ⟨k₀, fun t ht ↦ ⟨Nat.le_induction rfl
    (fun s hsk ih ↦ (((combined_step_α hrun s).2.2.1 (hser_ge s hsk)).2).trans ih) t ht,
    hser_ge t ht⟩⟩

/-- Under `IsUpperC2OnBox`, `tr.α` admits a positive uniform upper bound `αBar`. -/
theorem IsCombinedBundleRun.exists_upperBound_α (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ αBar > 0, ∀ k : ℕ, tr.α 0 ≤ tr.α k ∧ tr.α k ≤ αBar := by
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α huc2
  exact ⟨tr.α k₀, (combined_step_α hrun k₀).1, fun k ↦ ⟨hrun.α_zero_le k,
    (le_or_gt k k₀).elim (fun hle ↦ hrun.monotone_α hle) fun hgt ↦ (hk₀ k hgt.le).1.le⟩⟩

/-! ### 2. Well-Definedness of Penalty Backtracking Line Search -/

/-- Decomposed $\ell_1$ constraint-violation reduction lower bound across `penaltyActiveSet` and
`penaltyViolatedSet` along a penalty-subproblem KKT step `dk` for `β ∈ [0, 1]`. -/
theorem vecL1Norm_sub_vecL1Norm_ge_of_penaltyKKT (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper)
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    PaperLib.Matrix.vecL1Norm (P.c xk) - PaperLib.Matrix.vecL1Norm (P.c (xk + β • dk)) ≥
      β * (∑ j ∈ penaltyActiveSet P xk dk, |P.c xk j|) -
        β * (∑ j ∈ penaltyViolatedSet P xk dk,
          penaltySign P xk dk j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) -
        (m : ℝ) * β ^ 2 * Hc * ‖dk‖ ^ 2 := by
  have hxd := add_mem_zeroBox_of_penaltyKKT hkkt
  have hcoord : ∀ j : Fin m, |P.c (xk + β • dk) j| ≤ (1 - β) * |P.c xk j| +
      β * (penaltySign P xk dk j * linConstraintResidual P xk dk j) + β ^ 2 * Hc * ‖dk‖ ^ 2 := by
    intro j; have hrem := hHc.abs_c_add_smul_sub_le hxk hxd hβ.1 hβ.2 j
    rw [show P.c xk j + β * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ =
        (1 - β) * P.c xk j + β * linConstraintResidual P xk dk j by
      rw [linConstraintResidual_apply]; ring] at hrem
    have h1 := abs_add_le (P.c (xk + β • dk) j -
      ((1 - β) * P.c xk j + β * linConstraintResidual P xk dk j))
      ((1 - β) * P.c xk j + β * linConstraintResidual P xk dk j)
    have h2 := abs_add_le ((1 - β) * P.c xk j) (β * linConstraintResidual P xk dk j)
    rw [sub_add_cancel] at h1
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hβ.2), abs_mul, abs_of_nonneg hβ.1,
      ← penaltySign_mul_linConstraintResidual P xk dk j] at h2; linarith
  have hact : ∑ j ∈ penaltyActiveSet P xk dk, (β * |P.c xk j| - β ^ 2 * Hc * ‖dk‖ ^ 2) ≤
      ∑ j ∈ penaltyActiveSet P xk dk, (|P.c xk j| - |P.c (xk + β • dk) j|) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hc := hcoord j; rw [mem_penaltyActiveSet_iff.1 hj, mul_zero, mul_zero] at hc; linarith
  have hviol : ∑ j ∈ penaltyViolatedSet P xk dk,
      (-(β * (penaltySign P xk dk j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ)) - β ^ 2 * Hc * ‖dk‖ ^ 2) ≤
      ∑ j ∈ penaltyViolatedSet P xk dk, (|P.c xk j| - |P.c (xk + β • dk) j|) :=
    Finset.sum_le_sum fun j _ ↦ by
      have hc := hcoord j; rw [linConstraintResidual_apply, mul_add] at hc
      linarith [mul_le_mul_of_nonneg_left (penaltySign_mul_le_abs P xk dk j (P.c xk j)) hβ.1]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hact hviol
  have hcard : ((penaltyActiveSet P xk dk).card : ℝ) + ((penaltyViolatedSet P xk dk).card : ℝ) =
      (m : ℝ) := by exact_mod_cast card_penaltyActiveSet_add_card_penaltyViolatedSet P xk dk
  have hcardQ : ((penaltyActiveSet P xk dk).card : ℝ) * (β ^ 2 * Hc * ‖dk‖ ^ 2) +
      ((penaltyViolatedSet P xk dk).card : ℝ) * (β ^ 2 * Hc * ‖dk‖ ^ 2) =
      (m : ℝ) * β ^ 2 * Hc * ‖dk‖ ^ 2 := by rw [← add_mul, hcard]; ring
  rw [PaperLib.Matrix.vecL1Norm_def, PaperLib.Matrix.vecL1Norm_def, ← Finset.sum_sub_distrib,
    ← sum_penaltyActiveSet_add_sum_penaltyViolatedSet P xk dk]
  simp only [Finset.sum_sub_distrib]; linarith [hact, hviol, hcardQ]

/-- Multiplier-weighted linearized constraint directional-derivative lower bound from
`IsPenaltySubproblemKKT`. -/
theorem sum_lam_inner_grad_ge_of_penaltyKKT
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) :
    ∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ ≥
      (∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * πk * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) -
        πk * ∑ j ∈ penaltyActiveSet P xk dk, |P.c xk j| := by
  have hviol : ∑ j ∈ penaltyViolatedSet P xk dk, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ =
      ∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * πk * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hkkt.lam_eq_penaltySign_mul_of_mem_violatedSet hj]
  have hact : -πk * ∑ j ∈ penaltyActiveSet P xk dk, |P.c xk j| ≤
      ∑ j ∈ penaltyActiveSet P xk dk, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ := by
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hres : P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = 0 := by
      simpa [linConstraintResidual_apply] using mem_penaltyActiveSet_iff.1 hj
    have hprod : lam j * P.c xk j ≤ πk * |P.c xk j| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 (hkkt.lam_mem_Icc j)) (abs_nonneg _)
    rw [show ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = -P.c xk j by linarith]; linarith
  rw [← sum_penaltyActiveSet_add_sum_penaltyViolatedSet P xk dk, hviol]; linarith

/-- Combined $\ell_1$ violation and multiplier directional-derivative quadratic lower bound for
`0 < πk` and `β ∈ [0, 1]`. -/
theorem vecL1Norm_sub_add_div_sum_ge_of_penaltyKKT (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper)
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) (hπ : 0 < πk)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    PaperLib.Matrix.vecL1Norm (P.c xk) - PaperLib.Matrix.vecL1Norm (P.c (xk + β • dk)) +
      (β / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≥
      -(m : ℝ) * β ^ 2 * Hc * ‖dk‖ ^ 2 := by
  have h1 := vecL1Norm_sub_vecL1Norm_ge_of_penaltyKKT hHc hxk hkkt hβ
  have h2 := mul_le_mul_of_nonneg_left (sum_lam_inner_grad_ge_of_penaltyKKT hkkt)
    (div_nonneg hβ.1 hπ.le)
  rw [show ∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * πk * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ =
      πk * ∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at h2
  have hcancel : (β / πk) * (πk * (∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) -
      πk * ∑ j ∈ penaltyActiveSet P xk dk, |P.c xk j|) =
      β * (∑ j ∈ penaltyViolatedSet P xk dk,
        penaltySign P xk dk j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) -
      β * ∑ j ∈ penaltyActiveSet P xk dk, |P.c xk j| := by
    have hne := hπ.ne'; field_simp [hne]
  linarith

/-- Division-free step-size threshold sufficiency for `IsPenaltyLineSearchStep`, guarded against
degenerate `m = 0` or `Hc = 0`. -/
theorem isPenaltyLineSearchStep_of_le_threshold (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper)
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) (hπ : 0 < πk)
    {β ηβ : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (hβ_le : 2 * (m : ℝ) * Hc * πk * β ≤ ηβ * αk) :
    IsPenaltyLineSearchStep P xk dk lam πk αk β ηβ := by
  have hβ0 : 0 < β := hβ.1
  have hcomb := mul_le_mul_of_nonneg_left
    (vecL1Norm_sub_add_div_sum_ge_of_penaltyKKT hHc hxk hkkt hπ ⟨hβ0.le, hβ.2⟩) hπ.le
  have hpi_cancel : πk * (PaperLib.Matrix.vecL1Norm (P.c xk) -
      PaperLib.Matrix.vecL1Norm (P.c (xk + β • dk)) +
      (β / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ)) =
      πk * PaperLib.Matrix.vecL1Norm (P.c xk) - πk * PaperLib.Matrix.vecL1Norm (P.c (xk + β • dk)) +
        β * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) := by
    have hne := hπ.ne'; field_simp [hne]
  have hquad := mul_le_mul_of_nonneg_right hβ_le
    (by positivity : 0 ≤ (1 / 2 : ℝ) * β * ‖dk‖ ^ 2)
  rw [isPenaltyLineSearchStep_iff_mul_of_pos P xk dk lam hπ]; linarith

/-- Per-iteration finite termination of the restoration halving line search at minimal exponent
`j` whenever `0 < πk`, `0 < αk`, and `0 < ηβ`. -/
theorem exists_minimal_halving_penaltyLineSearchStep (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper)
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) (hπ : 0 < πk)
    (hα : 0 < αk) {ηβ : ℝ} (hηβ : 0 < ηβ) :
    ∃ j : ℕ, IsPenaltyLineSearchStep P xk dk lam πk αk ((1 / 2 : ℝ) ^ j) ηβ ∧
      ∀ i < j, ¬ IsPenaltyLineSearchStep P xk dk lam πk αk ((1 / 2 : ℝ) ^ i) ηβ := by
  classical
  have htend : Tendsto (fun j : ℕ ↦ 2 * (m : ℝ) * Hc * πk * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (m : ℝ) * Hc * πk)
  obtain ⟨j₀, hj₀⟩ := (htend.eventually (Iio_mem_nhds (mul_pos hηβ hα))).exists
  have hex : ∃ j, IsPenaltyLineSearchStep P xk dk lam πk αk ((1 / 2 : ℝ) ^ j) ηβ :=
    ⟨j₀, isPenaltyLineSearchStep_of_le_threshold hHc hxk hkkt hπ (half_pow_mem_Ioc j₀) hj₀.le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩

/-! ### 3. Penalty Merit Function Sufficient Decrease -/

/-- Damped predicted-change lower bound from `IsPenaltySubproblemKKT` for `βk ∈ (0, 1]`. -/
theorem IsPenaltySubproblemKKT.le_bundleStepPredChange {βk : ℝ}
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (hxk : xk ∈ zeroBox P.xUpper) (hα : 0 ≤ αk) (hβ : βk ∈ Ioc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2 +
      βk * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≤
      bundleStepPredChange gk αk βk dk := by
  have hmul := mul_le_mul_of_nonneg_left (hkkt.sum_lam_inner_grad_le hxk) hβ.1.le
  rw [bundleStepPredChange_eq_of_nonneg gk αk hβ.1.le dk]
  linarith [mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2] : βk ^ 2 ≤ βk)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2)]

/-- Sufficient decrease of `bundleL1Merit P (tr.π k)` on every consistency-restoration serious
step (`tr.inRestoration k = true`, `tr.isSerious k = true`). -/
theorem IsCombinedBundleRun.restoration_merit_sub_ge_of_isSerious
    (hrun : IsCombinedBundleRun P cfg tr) {k : ℕ} (hrest : tr.inRestoration k = true)
    (hser : tr.isSerious k = true) :
    (1 - cfg.base.ηβ) * (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2 ≤
      bundleL1Merit P (tr.π k) (tr.x k) - bundleL1Merit P (tr.π k) (tr.x (k + 1)) := by
  obtain ⟨_, hα_pos, _, _, _, hrest_k⟩ :=
    (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  obtain ⟨hkkt, _, _, hls, hser_pos, _⟩ := hrest_k hrest
  obtain ⟨hrho, hrhoβ, hx_next, _⟩ := hser_pos hser
  obtain ⟨j, hβ_eq, hpls, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
  have hpred := hkkt.le_bundleStepPredChange (hrun.x_mem_zeroBox k) hα_pos.le hβ
  have hls_mul := (isPenaltyLineSearchStep_iff_mul_of_pos P (tr.x k) (tr.d k) (tr.lam k)
    (hrun.π_pos k) (tr.α k) (tr.β k) cfg.base.ηβ).1 hpls
  rw [bundleStepRatio_def] at hrhoβ; dsimp only at hrhoβ
  rw [hx_next, bundleL1Merit_apply, bundleL1Merit_apply]; split_ifs at hrhoβ <;> linarith

/-- Strict penalty merit decrease above
`(1 - cfg.base.ηβ) * (1 / 2) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2`
on any restoration serious step when `2 * C < tr.α k` under `IsUpperC2OnBox`. -/
theorem IsCombinedBundleRun.restoration_merit_sub_gt_of_two_mul_lt_isSerious
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r) {k : ℕ}
    (hαk : 2 * C < tr.α k) (hrest : tr.inRestoration k = true) (hser : tr.isSerious k = true) :
    (1 - cfg.base.ηβ) * (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2 <
      bundleL1Merit P (tr.π k) (tr.x k) - bundleL1Merit P (tr.π k) (tr.x (k + 1)) := by
  obtain ⟨hgk, hα_pos, hdk, _, _, hrest_k⟩ :=
    (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  obtain ⟨hkkt, _, _, hls, hser_pos, _⟩ := hrest_k hrest
  obtain ⟨hrho, _, hx_next, _⟩ := hser_pos hser
  obtain ⟨j, hβ_eq, hpls, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
  have hobj := sub_lt_bundleStepPredChange_of_two_mul_lt huc2 (hrun.x_mem_zeroBox k)
    (hrun.add_d_mem_zeroBox k) hgk hdk hαk hβ.1 hβ.2
  have hpred := hkkt.le_bundleStepPredChange (hrun.x_mem_zeroBox k) hα_pos.le hβ
  have hls_mul := (isPenaltyLineSearchStep_iff_mul_of_pos P (tr.x k) (tr.d k) (tr.lam k)
    (hrun.π_pos k) (tr.α k) (tr.β k) cfg.base.ηβ).1 hpls
  rw [hx_next, bundleL1Merit_apply, bundleL1Merit_apply]; linarith

/-- Strict descent of `bundleL1Merit P (tr.π k)` across every restoration serious step. -/
theorem IsCombinedBundleRun.restoration_merit_lt_of_isSerious
    (hrun : IsCombinedBundleRun P cfg tr) {k : ℕ} (hrest : tr.inRestoration k = true)
    (hser : tr.isSerious k = true) :
    bundleL1Merit P (tr.π k) (tr.x (k + 1)) < bundleL1Merit P (tr.π k) (tr.x k) := by
  obtain ⟨_, hα_pos, hdk, _, _, hrest_k⟩ :=
    (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  obtain ⟨j, hβ_eq, _, _⟩ := (hrest_k hrest).2.2.2.1 ((hrest_k hrest).2.2.2.2.1 hser).1
  have h1m : 0 < 1 - cfg.base.ηβ := by linarith [cfg.base.ηβ_lt_ηgp, cfg.base.ηgp_le_one]
  linarith [hrun.restoration_merit_sub_ge_of_isSerious hrest hser, mul_pos (mul_pos (mul_pos
    (mul_pos h1m (by norm_num : (0 : ℝ) < 1 / 2)) hα_pos)
    (hβ_eq ▸ half_pow_mem_Ioc j).1) (sq_pos_of_pos (norm_pos_iff.2 hdk))]

/-- Unified `activePenalty` merit decrease across both normal and restoration serious steps. -/
theorem IsCombinedBundleRun.activeMerit_sub_ge_of_isSerious (hrun : IsCombinedBundleRun P cfg tr)
    {k : ℕ} (hser : tr.isSerious k = true) :
    (cfg.base.ηgp - cfg.base.ηβ) * (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2 ≤
      bundleL1Merit P (activePenalty tr k) (tr.x k) -
        bundleL1Merit P (activePenalty tr k) (tr.x (k + 1)) := by
  have hstep := (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  rw [activePenalty_apply]; cases hmode : tr.inRestoration k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hα_pos, _, _, hnorm, _⟩ := hstep
    obtain ⟨hkkt, _, _, hls, hser_pos, _⟩ := hnorm hmode
    obtain ⟨hrho, hrhoβ, hx_next, _⟩ := hser_pos hser
    obtain ⟨j, hβ_eq, halt, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
    have hβ0 : 0 ≤ tr.β k := hβ.1.le
    have hηgp_pos : 0 < cfg.base.ηgp := cfg.base.ηβ_pos.trans cfg.base.ηβ_lt_ηgp
    have hpred := hkkt.le_bundleStepPredChange (hrun.x_mem_zeroBox k) hα_pos.le hβ
    have hls_all := isBundleLineSearchStep_def P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1))
      (tr.α k) (tr.β k) cfg.base.ηgp cfg.base.ηgm cfg.base.ηβ ▸
      isBundleLineSearchStep_of_alt hβ0 hηgp_pos cfg.base.ηgp_le_one cfg.base.ηgm_ge_one halt
    rw [bundleStepRatio_def] at hrhoβ; dsimp only at hrhoβ
    rw [hx_next, bundleL1Merit_apply, bundleL1Merit_apply]; split_ifs at hrhoβ
    · linarith [mul_le_mul_of_nonneg_left hpred hηgp_pos.le, hls_all.2.1]
    · linarith [mul_le_mul_of_nonneg_left hpred
          (by linarith [cfg.base.ηgm_ge_one] : 0 ≤ cfg.base.ηgm),
        mul_le_mul_of_nonneg_right (cfg.base.ηgp_le_one.trans cfg.base.ηgm_ge_one)
          (by positivity : 0 ≤ (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2), hls_all.2.2]
  · simp only [↓reduceIte]
    obtain ⟨_, hα_pos, _, _, _, hrest⟩ := hstep
    obtain ⟨j, hβ_eq, _, _⟩ := (hrest hmode).2.2.2.1 (((hrest hmode).2.2.2.2.1 hser).1)
    have hβ0 : 0 ≤ tr.β k := (hβ_eq ▸ half_pow_mem_Ioc j).1.le
    have hle := mul_le_mul_of_nonneg_right
      (by linarith [cfg.base.ηgp_le_one] : cfg.base.ηgp - cfg.base.ηβ ≤ 1 - cfg.base.ηβ)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2)
    linarith [hrun.restoration_merit_sub_ge_of_isSerious hmode hser]

/-- Uniform backtracking step-size lower bound `βBar ≤ tr.β k` across both modes under
`HasBoundedConstraintHessian` and bounded `tr.π`. -/
theorem IsCombinedBundleRun.exists_lowerBound_β_of_bdd_π (hrun : IsCombinedBundleRun P cfg tr)
    (hHc : P.HasBoundedConstraintHessian Hc) (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) :
    ∃ βBar > 0, ∀ k : ℕ,
      (tr.inRestoration k = true →
        0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 → βBar ≤ tr.β k) ∧
      (tr.inRestoration k = false →
        0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm →
          βBar ≤ tr.β k) := by
  obtain ⟨πBar, hπBar_pos, hπ_le⟩ := hπ
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun; have hα0 : 0 < tr.α 0 := hrun'.1
  have hHc0 : 0 ≤ Hc := ((BoxEqProblem.hasBoundedConstraintHessian_iff P Hc).1 hHc).1
  let D : ℝ := 4 * Hc * πBar * (m : ℝ) + 1; have hD_pos : 0 < D := by dsimp [D]; positivity
  have hhalve : ∀ (k : ℕ) (pen : ℝ) (hpen : pen ≤ πBar) (j : ℕ) (hβ_eq : tr.β k = (1 / 2 : ℝ) ^ j)
      (hprev : j ≠ 0 → cfg.base.ηβ * tr.α k < 2 * (m : ℝ) * Hc * pen * (1 / 2 : ℝ) ^ (j - 1)),
      min 1 ((cfg.base.ηβ * tr.α 0) / D) ≤ tr.β k := by
    intro k pen hpen j hβ_eq hprev; rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [hβ_eq, pow_zero]; exact min_le_left 1 _
    · have hgt := hprev hj_pos.ne'
      have hpow_rel : (1 / 2 : ℝ) ^ (j - 1) = 2 * tr.β k := by
        have h := hβ_eq; rw [← Nat.sub_add_cancel hj_pos, pow_succ] at h; linarith
      have hβ_pos : 0 < tr.β k := (hβ_eq ▸ half_pow_mem_Ioc j).1
      have hpen_bd := mul_le_mul_of_nonneg_left hpen (by positivity : 0 ≤ 4 * Hc * (m : ℝ) * tr.β k)
      rw [hpow_rel] at hgt; exact (min_le_right 1 _).trans ((div_le_iff₀ hD_pos).2
        (by dsimp [D]; linarith [mul_le_mul_of_nonneg_left (hrun.α_zero_le k) cfg.base.ηβ_pos.le]))
  refine ⟨min 1 ((cfg.base.ηβ * tr.α 0) / D),
    lt_min zero_lt_one (div_pos (mul_pos cfg.base.ηβ_pos hα0) hD_pos), fun k ↦ ⟨?_, ?_⟩⟩
  · intro hrest hrho; obtain ⟨hkkt, _, _, hls, _, _⟩ := (hrun'.2.2.2.2.2 k).2.2.2.2.2 hrest
    obtain ⟨j, hβ_eq, _, hmin⟩ := hls hrho
    exact hhalve k (tr.π k) (hπ_le k) j hβ_eq fun hj0 ↦ by
      by_contra hle; exact hmin (j - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
        (isPenaltyLineSearchStep_of_le_threshold hHc (hrun.x_mem_zeroBox k) hkkt (hrun.π_pos k)
          (half_pow_mem_Ioc (j - 1)) (not_lt.1 hle))
  · intro hnorm hrho; obtain ⟨hkkt, hθ_eq, _, hls, _, _⟩ := (hrun'.2.2.2.2.2 k).2.2.2.2.1 hnorm
    obtain ⟨j, hβ_eq, _, hmin⟩ := hls hrho
    exact hhalve k (tr.θ (k + 1)) ((hrun.θ_le_π (k + 1)).trans (hπ_le (k + 1))) j hβ_eq fun hj0 ↦ by
      by_contra hle; exact hmin (j - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
        (isAltBundleLineSearchStep_of_le_threshold hHc (hrun.x_mem_zeroBox k) hkkt.feasible
          (half_pow_mem_Ioc (j - 1)) (by linarith [cfg.base.ηgm_ge_one]) cfg.base.γ_pos.le
          (hθ_eq ▸ le_max_right _ _) (by linarith [not_lt.1 hle]))

/-- Stabilized-`tr.π` corollary for the uniform backtracking step-size lower bound `βBar`. -/
theorem IsCombinedBundleRun.exists_lowerBound_β_of_stabilized_π
    (hrun : IsCombinedBundleRun P cfg tr) (hHc : P.HasBoundedConstraintHessian Hc)
    (hstab : ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.π t = tr.π k₀) :
    ∃ βBar > 0, ∀ k : ℕ,
      (tr.inRestoration k = true →
        0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 → βBar ≤ tr.β k) ∧
      (tr.inRestoration k = false →
        0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm →
          βBar ≤ tr.β k) :=
  hrun.exists_lowerBound_β_of_bdd_π hHc (bdd_π_of_stabilized_π hrun hstab)

private lemma merit_rate_scale {k' : ℕ} {c gap αk βk nd Δ : ℝ} (hc_pos : 0 < c) (hnd : 0 < nd)
    (hc_eq : c = gap * (1 / 4 : ℝ) * (tr.α 0) * βk) (hgap : 0 < gap) (hα0 : 0 < tr.α 0)
    (hβ_pos : 0 < βk) (hα_ge : tr.α 0 ≤ αk) (hβ_ge : βk ≤ tr.β k')
    (hdec : gap * (1 / 2 : ℝ) * αk * tr.β k' * nd ^ 2 ≤ Δ) : c * nd ^ 2 < Δ := by
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hα_ge hβ_ge hβ_pos.le (hα0.le.trans hα_ge))
    (mul_nonneg (mul_nonneg hgap.le (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg nd))
  have hpos : 0 < c * nd ^ 2 := mul_pos hc_pos (sq_pos_of_pos hnd)
  rw [hc_eq] at hpos ⊢; linarith

/-- Uniform quadratic decrease rate `cϕπ > 0` for `bundleL1Merit P (tr.π k)` on restoration serious
steps under `HasBoundedConstraintHessian` and bounded `tr.π`. -/
theorem IsCombinedBundleRun.exists_restoration_merit_decrease_rate_of_bdd_π
    (hrun : IsCombinedBundleRun P cfg tr) (hHc : P.HasBoundedConstraintHessian Hc)
    (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) :
    ∃ cϕπ > 0, ∀ k : ℕ, tr.inRestoration k = true → tr.isSerious k = true →
      cϕπ * ‖tr.d k‖ ^ 2 <
        bundleL1Merit P (tr.π k) (tr.x k) - bundleL1Merit P (tr.π k) (tr.x (k + 1)) := by
  obtain ⟨βBar, hβBar_pos, hβ_lb⟩ := hrun.exists_lowerBound_β_of_bdd_π hHc hπ
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun; have hα0 : 0 < tr.α 0 := hrun'.1
  have h1m : 0 < 1 - cfg.base.ηβ := by linarith [cfg.base.ηβ_lt_ηgp, cfg.base.ηgp_le_one]
  let cϕπ : ℝ := (1 - cfg.base.ηβ) * (1 / 4 : ℝ) * tr.α 0 * βBar
  have hc_pos : 0 < cϕπ := mul_pos (mul_pos (mul_pos h1m (by norm_num)) hα0) hβBar_pos
  refine ⟨cϕπ, hc_pos, fun k hrest hser ↦ ?_⟩
  obtain ⟨_, _, hdk, _, _, hrest_k⟩ := hrun'.2.2.2.2.2 k
  exact merit_rate_scale hc_pos (norm_pos_iff.2 hdk) rfl h1m hα0 hβBar_pos (hrun.α_zero_le k)
    ((hβ_lb k).1 hrest ((hrest_k hrest).2.2.2.2.1 hser).1)
    (hrun.restoration_merit_sub_ge_of_isSerious hrest hser)

/-- Stabilized-`tr.π` corollary: if `∃ k₀, ∀ t ≥ k₀, tr.π t = tr.π k₀`, restoration serious steps
achieve strict quadratic merit decrease with rate `cϕπ > 0`. -/
theorem IsCombinedBundleRun.exists_restoration_merit_decrease_rate_of_stabilized_π
    (hrun : IsCombinedBundleRun P cfg tr) (hHc : P.HasBoundedConstraintHessian Hc)
    (hstab : ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.π t = tr.π k₀) :
    ∃ cϕπ > 0, ∀ k : ℕ, tr.inRestoration k = true → tr.isSerious k = true →
      cϕπ * ‖tr.d k‖ ^ 2 <
        bundleL1Merit P (tr.π k) (tr.x k) - bundleL1Merit P (tr.π k) (tr.x (k + 1)) :=
  hrun.exists_restoration_merit_decrease_rate_of_bdd_π hHc (bdd_π_of_stabilized_π hrun hstab)

/-- Unified strict quadratic decrease rate `cϕ > 0` for `bundleL1Merit P (activePenalty tr k)`
across all serious steps (both normal and restoration modes) under bounded `tr.π`. -/
theorem IsCombinedBundleRun.exists_activeMerit_decrease_rate_of_bdd_π
    (hrun : IsCombinedBundleRun P cfg tr) (hHc : P.HasBoundedConstraintHessian Hc)
    (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) :
    ∃ cϕ > 0, ∀ k : ℕ, tr.isSerious k = true →
      cϕ * ‖tr.d k‖ ^ 2 < bundleL1Merit P (activePenalty tr k) (tr.x k) -
        bundleL1Merit P (activePenalty tr k) (tr.x (k + 1)) := by
  obtain ⟨βBar, hβBar_pos, hβ_lb⟩ := hrun.exists_lowerBound_β_of_bdd_π hHc hπ
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun; have hα0 : 0 < tr.α 0 := hrun'.1
  have hgap : 0 < cfg.base.ηgp - cfg.base.ηβ := sub_pos.2 cfg.base.ηβ_lt_ηgp
  let cϕ : ℝ := (cfg.base.ηgp - cfg.base.ηβ) * (1 / 4 : ℝ) * tr.α 0 * βBar
  have hc_pos : 0 < cϕ := mul_pos (mul_pos (mul_pos hgap (by norm_num)) hα0) hβBar_pos
  refine ⟨cϕ, hc_pos, fun k hser ↦ ?_⟩
  obtain ⟨_, _, hdk, _, hnorm, hrest⟩ := hrun'.2.2.2.2.2 k
  have hβ_ge : βBar ≤ tr.β k := by
    cases hmode : tr.inRestoration k
    · exact (hβ_lb k).2 hmode (((hnorm hmode).2.2.2.2.1 hser).1)
    · exact (hβ_lb k).1 hmode (((hrest hmode).2.2.2.2.1 hser).1)
  exact merit_rate_scale hc_pos (norm_pos_iff.2 hdk) rfl hgap hα0 hβBar_pos
    (hrun.α_zero_le k) hβ_ge (hrun.activeMerit_sub_ge_of_isSerious hser)

/-- Stabilized-`tr.π` corollary for the unified `activePenalty` serious-step decrease rate `cϕ`. -/
theorem IsCombinedBundleRun.exists_activeMerit_decrease_rate_of_stabilized_π
    (hrun : IsCombinedBundleRun P cfg tr) (hHc : P.HasBoundedConstraintHessian Hc)
    (hstab : ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.π t = tr.π k₀) :
    ∃ cϕ > 0, ∀ k : ℕ, tr.isSerious k = true →
      cϕ * ‖tr.d k‖ ^ 2 < bundleL1Merit P (activePenalty tr k) (tr.x k) -
        bundleL1Merit P (activePenalty tr k) (tr.x (k + 1)) :=
  hrun.exists_activeMerit_decrease_rate_of_bdd_π hHc (bdd_π_of_stabilized_π hrun hstab)

/-! ### 4. Penalty Boundedness, Strict-Trigger Finiteness, and Global KKT Convergence -/

private lemma π_add_γf_le_of_violated (hrun : IsCombinedBundleRun P cfg tr) {k : ℕ}
    (hrest : tr.inRestoration k = true)
    (hne : (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty) :
    tr.π k + cfg.γf ≤ tr.π (k + 1) := by
  obtain ⟨hkkt, hπ_eq, _, _, _, _⟩ :=
    ((Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k).2.2.2.2.2 hrest
  obtain ⟨j₀, hj₀⟩ := hne; have hne₀ := mem_penaltyViolatedSet_iff.1 hj₀
  have habs_sign : |penaltySign P (tr.x k) (tr.d k) j₀| = 1 := by
    rw [penaltySign_def]; by_cases hlt : linConstraintResidual P (tr.x k) (tr.d k) j₀ < 0
    · simp only [hlt, ↓reduceIte]; norm_num
    · simp only [hlt, hne₀, ↓reduceIte, abs_one]
  have heq : ‖tr.lam k j₀‖ = tr.π k := by
    rw [Real.norm_eq_abs, hkkt.lam_eq_penaltySign_mul_of_mem_violatedSet hj₀, abs_mul,
      habs_sign, one_mul, abs_of_pos (hrun.π_pos k)]
  have hnorm₀ : tr.π k ≤ ‖tr.lam k‖ := heq ▸ norm_le_pi_norm (tr.lam k) j₀
  rw [hπ_eq]; exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))

private lemma π_ge_add_card_violated (hrun : IsCombinedBundleRun P cfg tr) : ∀ K : ℕ,
    tr.π 0 + (@Finset.filter ℕ (fun k ↦ tr.inRestoration k = true ∧
      (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty) (Classical.decPred _)
        (Finset.range K)).card * cfg.γf ≤ tr.π K
  | 0 => by simp
  | K + 1 => by
      let p : ℕ → Prop := fun k ↦ tr.inRestoration k = true ∧
        (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty
      let _ : DecidablePred p := Classical.decPred p
      have ih : tr.π 0 + ((Finset.range K).filter p).card * cfg.γf ≤ tr.π K :=
        π_ge_add_card_violated hrun K
      change tr.π 0 + ((Finset.range (K + 1)).filter p).card * cfg.γf ≤ tr.π (K + 1)
      rw [Finset.range_add_one, Finset.filter_insert]; by_cases hp : p K
      · rw [ite_eq_left_iff.2 fun h ↦ absurd hp h, Finset.card_insert_of_notMem (by simp)]
        push_cast; linarith [π_add_γf_le_of_violated hrun hp.1 hp.2]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hp]
        exact ih.trans (hrun.monotone_π (Nat.le_succ K))

private lemma tendsto_π_atTop_of_violated_infinite (hrun : IsCombinedBundleRun P cfg tr)
    (hinf : {k : ℕ | tr.inRestoration k = true ∧
      (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty}.Infinite) :
    Tendsto tr.π atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - tr.π 0) / cfg.γf)
  obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N; let K : ℕ := F.sup id + 1
  let p : ℕ → Prop := fun k ↦ tr.inRestoration k = true ∧
    (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty
  let _ : DecidablePred p := Classical.decPred p
  have hF_filt : F ⊆ (Finset.range K).filter p := fun t ht ↦
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)),
      hF_sub ht⟩
  have hN_le : (N : ℝ) ≤ (((Finset.range K).filter p).card : ℝ) := by
    exact_mod_cast (hF_card ▸ Finset.card_le_card hF_filt)
  have hB_lt : B - tr.π 0 < (N : ℝ) * cfg.γf := (div_lt_iff₀ cfg.γf_pos).1 hN
  refine eventually_atTop.2 ⟨K, fun t ht ↦ ?_⟩
  have hK_le := (π_ge_add_card_violated hrun K).trans (hrun.monotone_π ht)
  change tr.π 0 + (((Finset.range K).filter p).card : ℝ) * cfg.γf ≤ tr.π t at hK_le
  linarith [mul_le_mul_of_nonneg_right hN_le cfg.γf_pos.le]

private lemma mem_violated_of_inconsistent (hrun : IsCombinedBundleRun P cfg tr) {k : ℕ}
    (hinc : ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) :
    tr.inRestoration k = true ∧ (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty := by
  obtain ⟨_, _, _, htrig, _, hrest⟩ := (Eq.mp (isCombinedBundleRun_def P cfg tr) hrun).2.2.2.2.2 k
  have hr := htrig hinc
  exact ⟨hr, ((hrest hr).1.violatedSet_nonempty_and_norm_lam_eq_of_inconsistent
    (hrun.π_pos k) hinc).1⟩

/-- Under `UsesStrictInconsistencyTrigger`, infinitely many consistency-restoration steps force
`tr.π k → +∞`. -/
theorem IsCombinedBundleRun.tendsto_π_atTop_of_strictTrigger_infinite
    (hrun : IsCombinedBundleRun P cfg tr) (htrig : UsesStrictInconsistencyTrigger P tr)
    (hinf : {k : ℕ | tr.inRestoration k = true}.Infinite) : Tendsto tr.π atTop atTop :=
  tendsto_π_atTop_of_violated_infinite hrun (hinf.mono fun k hk ↦
    mem_violated_of_inconsistent hrun (((usesStrictInconsistencyTrigger_iff P tr).1 htrig k).1 hk))

private lemma finite_violated_and_inconsistent_of_bdd_π (hrun : IsCombinedBundleRun P cfg tr)
    (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) :
    {k : ℕ | tr.inRestoration k = true ∧
      (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty}.Finite ∧
      {k : ℕ | ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d}.Finite := by
  obtain ⟨πBar, _, hπ_le⟩ := hπ
  have hfin : {k : ℕ | tr.inRestoration k = true ∧
      (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty}.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := ((tendsto_π_atTop_of_violated_infinite hrun hinf).eventually_gt_atTop
      πBar).exists
    linarith [hπ_le k]
  exact ⟨hfin, hfin.subset fun k hk ↦ mem_violated_of_inconsistent hrun hk⟩

private noncomputable def combinedSignedLam (tr : CombinedBundleTrajectory n m) (k : ℕ) :
    Fin m → ℝ := if tr.inRestoration k then tr.lam k else -tr.lam k

private lemma combinedRun_kkt_bound_data (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ G : ℝ, ∀ k : ℕ, ‖tr.g k + tr.α k • tr.d k‖ ≤ G ∧
      ‖combinedSignedLam tr k‖ = ‖tr.lam k‖ ∧
      (∀ i, (tr.x k + tr.d k) i ≠ 0 → tr.zetaL k i = 0) ∧
      (∀ i, P.xUpper i - (tr.x k + tr.d k) i ≠ 0 → tr.zetaU k i = 0) ∧
      (∀ i, tr.zetaU k i * (tr.d k i - (P.xUpper i - tr.x k i)) = 0) ∧
      (∀ i, tr.zetaL k i * (tr.d k i - (-tr.x k i)) = 0) ∧
      (∀ i, 0 ≤ tr.zetaL k i ∧ 0 ≤ tr.zetaU k i) ∧
      tr.g k + tr.α k • tr.d k +
        (∑ j : Fin m, combinedSignedLam tr k j • ∇ (fun z ↦ P.c z j) (tr.x k)) -
        tr.zetaL k + tr.zetaU k = 0 := by
  obtain ⟨αBar, hαBar_pos, hα_bdd⟩ := hrun.exists_upperBound_α huc2
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  have hloc := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.2.1
  let R := ∑ i : Fin n, |P.xUpper i|; refine ⟨(L : ℝ) + αBar * (2 * R), fun k ↦ ?_⟩
  obtain ⟨hgk, hα_pos, _, _, hnorm, hrest⟩ := hrun'.2.2.2.2.2 k
  have hdk_le : ‖tr.d k‖ ≤ 2 * R := by
    have hsub := norm_sub_le (tr.x k + tr.d k) (tr.x k); rw [add_sub_cancel_left] at hsub
    linarith [norm_le_sum_xUpper_of_mem_zeroBox (hrun.add_d_mem_zeroBox k),
      norm_le_sum_xUpper_of_mem_zeroBox (hrun.x_mem_zeroBox k)]
  have hg_le : ‖tr.g k + tr.α k • tr.d k‖ ≤ (L : ℝ) + αBar * (2 * R) := (norm_add_le _ _).trans
    (add_le_add ((hloc (tr.x k) (hrun.x_mem_zeroBox k)).norm_le_of_mem_clarkeGradSubdiff hgk)
      (by rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact mul_le_mul (hα_bdd k).2 hdk_le (norm_nonneg _) hαBar_pos.le))
  have hnorm_eq : ‖combinedSignedLam tr k‖ = ‖tr.lam k‖ := by
    dsimp [combinedSignedLam]; cases tr.inRestoration k <;> simp
  refine ⟨hg_le, hnorm_eq, ?_⟩; cases hmode : tr.inRestoration k
  · obtain ⟨hstat, hU, hL, _, hnn, _⟩ := (isBundleSubproblemKKT_iff P (tr.x k) (tr.g k) (tr.d k)
      (tr.α k) (tr.lam k) (tr.zetaL k) (tr.zetaU k)).1 (hnorm hmode).1
    refine ⟨fun i hi ↦ (mul_eq_zero.1 (hL i)).resolve_right fun h0 ↦
        hi (by rw [PiLp.add_apply]; linarith),
      fun i hi ↦ (mul_eq_zero.1 (hU i)).resolve_right fun h0 ↦
        hi (by rw [PiLp.add_apply]; linarith),
      hU, hL, fun i ↦ ⟨(hnn i).1, (hnn i).2.1⟩, ?_⟩
    simp only [combinedSignedLam, hmode, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]; exact hstat
  · obtain ⟨hstat, _, _, hU, hL, hnn, _⟩ := (isPenaltySubproblemKKT_iff P (tr.x k) (tr.g k)
      (tr.d k) (tr.v k) (tr.w k) (tr.α k) (tr.π k) (tr.lam k) (tr.zetaL k) (tr.zetaU k)
      (tr.pSlack k) (tr.qSlack k)).1 (hrest hmode).1
    refine ⟨fun i hi ↦ (mul_eq_zero.1 (hL i)).resolve_right fun h0 ↦
        hi (by rw [PiLp.add_apply]; linarith),
      fun i hi ↦ (mul_eq_zero.1 (hU i)).resolve_right fun h0 ↦
        hi (by rw [PiLp.add_apply]; linarith),
      hU, hL, fun i ↦ ⟨(hnn i).2.1, (hnn i).1⟩, ?_⟩
    simpa [combinedSignedLam, hmode] using hstat

/-- Uniform multiplier boundedness, finiteness of violated restoration and inconsistent iterations,
and uniform boundedness and monotone convergence of `tr.π`, `tr.θ`, and `activePenalty tr` under
`HasMixedTrialLICQ` at accumulation pairs of `(tr.x k, tr.x k + tr.d k)`. -/
theorem IsCombinedBundleRun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    (∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ ∧ ‖tr.zetaL k‖ ≤ Λ ∧ ‖tr.zetaU k‖ ≤ Λ) ∧
      {k : ℕ | tr.inRestoration k = true ∧
        (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty}.Finite ∧
      {k : ℕ | ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d}.Finite ∧
      (∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar ∧ tr.θ k ≤ πBar ∧ activePenalty tr k ≤ πBar) ∧
      ∃ πLim θLim : ℝ, Tendsto tr.π atTop (𝓝 πLim) ∧ Tendsto tr.θ atTop (𝓝 θLim) := by
  obtain ⟨G, hdata⟩ := combinedRun_kkt_bound_data hrun huc2
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_multiplier_bound_of_hasMixedTrialLICQ
    (lam := combinedSignedLam tr) (sign := fun _ ↦ -1) hrun.x_mem_zeroBox hrun.add_d_mem_zeroBox
    (fun k ↦ (hdata k).1) (fun _ ↦ by simp) (fun k i ↦ (hdata k).2.2.1 i)
    (fun k i ↦ (hdata k).2.2.2.1 i)
    (fun k ↦ by rw [neg_one_smul, ← sub_eq_zero, ← (hdata k).2.2.2.2.2.2.2]; abel)
    hHc.continuous_gradient.1 hlicq
  have hlam_le : ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ := fun k ↦ (hdata k).2.1 ▸ (hΛ k).1
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  let πBar : ℝ := max (tr.π 0) (max (cfg.base.ηgm * Λ + cfg.base.γ) (Λ + cfg.γf))
  have hπBar_pos : 0 < πBar := hrun'.2.2.1.trans_le (le_max_left _ _)
  have hηgm0 : 0 ≤ cfg.base.ηgm := by linarith [cfg.base.ηgm_ge_one]
  have h1_le : cfg.base.ηgm * Λ + cfg.base.γ ≤ πBar :=
    (le_max_left _ _).trans (le_max_right (tr.π 0) _)
  have h2_le : Λ + cfg.γf ≤ πBar := (le_max_right _ _).trans (le_max_right (tr.π 0) _)
  have hπ_le : ∀ k : ℕ, tr.π k ≤ πBar := Nat.rec (le_max_left _ _) fun k ih ↦ by
    obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun'.2.2.2.2.2 k; cases hmode : tr.inRestoration k
    · obtain ⟨_, hθ_eq, hπ_eq, _⟩ := hnorm hmode; rw [hπ_eq, hθ_eq]
      refine max_le ih (max_le ?_ (by linarith [mul_le_mul_of_nonneg_left (hlam_le k) hηgm0]))
      split_ifs; exacts [ih, (hrun.θ_le_π k).trans ih]
    · rw [(hrest hmode).2.1]
      exact max_le ih (max_le ((hrun.θ_le_π k).trans ih) (by linarith [hlam_le k]))
  have hall_le : ∀ k : ℕ, tr.π k ≤ πBar ∧ tr.θ k ≤ πBar ∧ activePenalty tr k ≤ πBar := fun k ↦ by
    refine ⟨hπ_le k, (hrun.θ_le_π k).trans (hπ_le k), ?_⟩
    rw [activePenalty_apply]; split_ifs
    exacts [hπ_le k, (hrun.θ_le_π (k + 1)).trans (hπ_le (k + 1))]
  obtain ⟨hfin_v, hfin_inc⟩ :=
    finite_violated_and_inconsistent_of_bdd_π hrun ⟨πBar, hπBar_pos, hπ_le⟩
  exact ⟨⟨Λ, hΛ0, fun k ↦ ⟨hlam_le k, (hΛ k).2.1, (hΛ k).2.2⟩⟩, hfin_v, hfin_inc,
    ⟨πBar, hπBar_pos, hall_le⟩, ⨆ k, tr.π k, ⨆ k, tr.θ k,
    tendsto_atTop_ciSup hrun.monotone_π ⟨πBar, by rintro _ ⟨k, rfl⟩; exact hπ_le k⟩,
    tendsto_atTop_ciSup hrun.monotone_θ ⟨πBar, by rintro _ ⟨k, rfl⟩; exact (hall_le k).2.1⟩⟩

/-- Under `UsesStrictInconsistencyTrigger` and `HasMixedTrialLICQ`, consistency restoration is
entered at most finitely many times. -/
theorem IsCombinedBundleRun.finite_restoration_of_strictTrigger
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc) (htrig : UsesStrictInconsistencyTrigger P tr)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) : {k : ℕ | tr.inRestoration k = true}.Finite :=
  (hrun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ huc2 hHc hlicq).2.2.1.subset
    fun k hk ↦ ((usesStrictInconsistencyTrigger_iff P tr).1 htrig k).1 hk

/-- Step-norm vanishing via summation by parts on `activePenalty tr`: under `IsUpperC2OnBox`,
`HasBoundedConstraintHessian`, and bounded `tr.π`, `‖tr.d k‖ → 0` as `k → ∞`. -/
theorem IsCombinedBundleRun.tendsto_norm_d_zero_of_bdd_π (hrun : IsCombinedBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) (hHc : P.HasBoundedConstraintHessian Hc)
    (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) : Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 0) := by
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α huc2
  obtain ⟨cϕ, hcϕ_pos, hcϕ⟩ := hrun.exists_activeMerit_decrease_rate_of_bdd_π hHc hπ
  obtain ⟨πBar, _, hπ_le⟩ := hπ; have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  have hx0 : tr.x 0 ∈ zeroBox P.xUpper := hrun'.2.2.2.2.1
  have hcont_c : Continuous fun x ↦ PaperLib.Matrix.vecL1Norm (P.c x) := by
    rw [funext PaperLib.Matrix.vecL1Norm_def]; have := hHc.continuous_gradient.2; fun_prop
  obtain ⟨xMax, _, hc_max⟩ := (isCompact_zeroBox P.xUpper).exists_isMaxOn ⟨tr.x 0, hx0⟩
    hcont_c.continuousOn
  let Cc := PaperLib.Matrix.vecL1Norm (P.c xMax); let R := ∑ i : Fin n, |P.xUpper i|
  let rLow := P.r (tr.x 0) - (L : ℝ) * (2 * R)
  have hCc_ub : ∀ k, PaperLib.Matrix.vecL1Norm (P.c (tr.x k)) ≤ Cc := fun k ↦
    hc_max (hrun.x_mem_zeroBox k)
  have hact_nn : ∀ k, 0 ≤ activePenalty tr k := fun k ↦ by
    rw [activePenalty_apply]; split_ifs
    exacts [(hrun.π_pos k).le, hrun'.2.1.trans (hrun.monotone_θ (Nat.zero_le (k + 1)))]
  have hact_ub : ∀ k, activePenalty tr k ≤ πBar := fun k ↦ by
    rw [activePenalty_apply]; split_ifs
    exacts [hπ_le k, (hrun.θ_le_π (k + 1)).trans (hπ_le (k + 1))]
  let Φ : ℕ → ℝ := fun k ↦
    P.r (tr.x k) + activePenalty tr k * PaperLib.Matrix.vecL1Norm (P.c (tr.x k))
  have hΦ_lb : ∀ k, rLow ≤ Φ k := fun k ↦ by
    have hd := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.1.dist_le_mul
      (tr.x k) (hrun.x_mem_zeroBox k) (tr.x 0) hx0; rw [Real.dist_eq, dist_eq_norm] at hd
    have hmul := mul_le_mul_of_nonneg_left ((norm_sub_le (tr.x k) (tr.x 0)).trans (by
      linarith [norm_le_sum_xUpper_of_mem_zeroBox (hrun.x_mem_zeroBox k),
        norm_le_sum_xUpper_of_mem_zeroBox hx0] : ‖tr.x k‖ + ‖tr.x 0‖ ≤ 2 * R))
      (NNReal.coe_nonneg L)
    dsimp only [rLow, Φ]
    linarith [(abs_le.1 hd).1,
      mul_nonneg (hact_nn k) (PaperLib.Matrix.vecL1Norm_nonneg (P.c (tr.x k)))]
  have hstep_le : ∀ i, cϕ * ‖tr.d (k₀ + i)‖ ^ 2 ≤ (Φ (k₀ + i) - Φ (k₀ + (i + 1))) +
      (activePenalty tr (k₀ + (i + 1)) - activePenalty tr (k₀ + i)) * Cc := fun i ↦ by
    have hdec := (hcϕ (k₀ + i) (hk₀ (k₀ + i) (Nat.le_add_right k₀ i)).2).le
    have hpen_le := mul_le_mul_of_nonneg_left (hCc_ub (k₀ + i + 1))
      (sub_nonneg.2 (hrun.monotone_activePenalty (by omega : k₀ + i ≤ k₀ + (i + 1))))
    rw [bundleL1Merit_apply, bundleL1Merit_apply] at hdec
    dsimp only [Φ] at *; simp only [Nat.add_assoc] at *; linarith
  let B := (Φ k₀ - rLow) + (πBar - activePenalty tr k₀) * Cc
  have hsum_bdd : ∀ N, ∑ i ∈ Finset.range N, ‖tr.d (k₀ + i)‖ ^ 2 ≤ B / cϕ := fun N ↦ by
    have htel : ∑ i ∈ Finset.range N, ((Φ (k₀ + i) - Φ (k₀ + (i + 1))) +
        (activePenalty tr (k₀ + (i + 1)) - activePenalty tr (k₀ + i)) * Cc) =
        (Φ k₀ - Φ (k₀ + N)) + (activePenalty tr (k₀ + N) - activePenalty tr k₀) * Cc :=
      Nat.rec (by simp) (fun N ih ↦ by rw [Finset.sum_range_succ, ih]; ring) N
    rw [le_div_iff₀ hcϕ_pos, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ hstep_le i).trans (htel.le.trans (by
      dsimp [B]; linarith [hΦ_lb (k₀ + N), mul_le_mul_of_nonneg_right
        (sub_le_sub_right (hact_ub (k₀ + N)) (activePenalty tr k₀))
        ((PaperLib.Matrix.vecL1Norm_nonneg (P.c (tr.x 0))).trans (hCc_ub 0))]))
  have hsq0 : Tendsto (fun k ↦ ‖tr.d k‖ ^ 2) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat k₀).1
    (by simpa [Nat.add_comm] using
      (summable_of_sum_range_le (fun i ↦ sq_nonneg _) hsum_bdd).tendsto_atTop_zero)
  simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq0).congr
    fun k ↦ Real.sqrt_sq (norm_nonneg (tr.d k))

/-- Under bounded `tr.π`, eventually the linearized equality residual vanishes and (on restoration
steps) both slack vectors `tr.v k` and `tr.w k` vanish. -/
theorem IsCombinedBundleRun.eventually_residual_and_slacks_eq_zero_of_bdd_π
    (hrun : IsCombinedBundleRun P cfg tr) (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar) :
    ∀ᶠ k in atTop, linConstraintResidual P (tr.x k) (tr.d k) = 0 ∧
      (tr.inRestoration k = true → tr.v k = 0 ∧ tr.w k = 0) := by
  classical
  have hfin := (finite_violated_and_inconsistent_of_bdd_π hrun hπ).1
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  let k₀ : ℕ := hfin.toFinset.sup (· + 1); refine eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩
  have hk_not : ¬ (tr.inRestoration k = true ∧
      (penaltyViolatedSet P (tr.x k) (tr.d k)).Nonempty) := fun hm ↦
    absurd (Finset.le_sup (f := (· + 1)) (hfin.mem_toFinset.2 hm)) (by dsimp [k₀] at hk; omega)
  obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun'.2.2.2.2.2 k
  cases hmode : tr.inRestoration k
  · refine ⟨funext fun j ↦ ?_, fun h ↦ Bool.noConfusion h⟩; rw [linConstraintResidual_apply]
    exact ((isBundleSubproblemKKT_iff P (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.lam k)
      (tr.zetaL k) (tr.zetaU k)).1 (hnorm hmode).1).2.2.2.2.2 j
  · have hemp : penaltyViolatedSet P (tr.x k) (tr.d k) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun hne ↦ hk_not ⟨hmode, hne⟩
    have hres0 : ∀ j : Fin m, linConstraintResidual P (tr.x k) (tr.d k) j = 0 := fun j ↦ by
      by_contra hj; exact Finset.notMem_empty j (hemp ▸ mem_penaltyViolatedSet_iff.2 hj)
    have hkkt := (hrest hmode).1
    have hfeas := (isPenaltySubproblemFeasible_iff P (tr.x k) (tr.d k) (tr.v k) (tr.w k)).1
      hkkt.feasible
    have hvw0 : ∀ j : Fin m, tr.v k j = 0 ∧ tr.w k j = 0 := fun j ↦ by
      have hsub : tr.v k j = tr.w k j := by linarith [hfeas.1 j, hres0 j]
      have hw0 : tr.w k j = 0 := mul_self_eq_zero.1 (hsub ▸ hkkt.vk_mul_wk_eq_zero (hrun.π_pos k) j)
      exact ⟨hsub.trans hw0, hw0⟩
    exact ⟨funext hres0, fun _ ↦ ⟨funext fun j ↦ (hvw0 j).1, funext fun j ↦ (hvw0 j).2⟩⟩

/-- Existence of at least one accumulation point `xBar ∈ zeroBox P.xUpper` of `tr.x`. -/
theorem IsCombinedBundleRun.exists_mapClusterPt_x (hrun : IsCombinedBundleRun P cfg tr) :
    ∃ xBar ∈ zeroBox P.xUpper, MapClusterPt xBar atTop tr.x := by
  obtain ⟨xBar, hxBar_mem, φ, hφ_strict, htend⟩ :=
    (isCompact_zeroBox P.xUpper).tendsto_subseq hrun.x_mem_zeroBox
  exact ⟨xBar, hxBar_mem, mapClusterPt_of_strictMono_tendsto hφ_strict htend⟩

/-- Global Clarke KKT convergence of a combined bundle-restoration run under bounded `tr.π` and
accumulation-point `HasLICQ`. -/
theorem IsCombinedBundleRun.isClarkeKKTPoint_of_bdd_π_hasLICQ
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc) (hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar)
    (hlicq : ∀ xBar, MapClusterPt xBar atTop tr.x → P.toNonlinearProgram.HasLICQ xBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
      P.IsClarkeKKTPoint xBar ∧
        ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
            P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  obtain ⟨x₀, _, hx₀⟩ := hrun.exists_mapClusterPt_x
  have hd_zero := hrun.tendsto_norm_d_zero_of_bdd_π huc2 hHc hπ
  have hev_res := hrun.eventually_residual_and_slacks_eq_zero_of_bdd_π hπ
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  refine ⟨⟨x₀, hx₀⟩, fun xBar hxcl ↦ ?_⟩; obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hxcl.tendsto_subseq
  have hd_φ₀ := (tendsto_zero_iff_norm_tendsto_zero.2 hd_zero).comp hφ₀_strict.tendsto_atTop
  have hxy0 : Tendsto (fun s ↦ (tr.x (φ₀ s), tr.x (φ₀ s) + tr.d (φ₀ s)))
      atTop (𝓝 (xBar, xBar)) := by simpa using hx_φ₀.prodMk_nhds (hx_φ₀.add hd_φ₀)
  obtain ⟨G, hdata⟩ := combinedRun_kkt_bound_data hrun huc2
  have hlicq_sub : ∀ x' y',
      MapClusterPt (x', y') atTop (fun s ↦ (tr.x (φ₀ s), tr.x (φ₀ s) + tr.d (φ₀ s))) →
        P.HasMixedTrialLICQ x' y' := fun x' y' hcl' ↦ by
    obtain ⟨hx', hy'⟩ := Prod.mk.inj (eq_of_nhds_neBot (NeBot.mono hcl' (inf_le_inf_left _ hxy0)))
    exact hx' ▸ hy' ▸ (P.hasMixedTrialLICQ_self_iff xBar).2 (hlicq xBar hxcl)
  obtain ⟨M, _, hM⟩ := exists_multiplier_bound_of_hasMixedTrialLICQ
    (lam := fun s ↦ combinedSignedLam tr (φ₀ s)) (sign := fun _ ↦ -1)
    (fun s ↦ hrun.x_mem_zeroBox (φ₀ s)) (fun s ↦ hrun.add_d_mem_zeroBox (φ₀ s))
    (fun s ↦ (hdata (φ₀ s)).1) (fun _ ↦ by simp) (fun s i ↦ (hdata (φ₀ s)).2.2.1 i)
    (fun s i ↦ (hdata (φ₀ s)).2.2.2.1 i)
    (fun s ↦ by rw [neg_one_smul, ← sub_eq_zero, ← (hdata (φ₀ s)).2.2.2.2.2.2.2]; abel)
    hHc.continuous_gradient.1 hlicq_sub
  have hloc := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.2.1
  obtain ⟨⟨gBar, lamBar, zetaLBar, zetaUBar⟩, ψ, hψ_strict, htup⟩ := exists_subseq_of_norm_le
    (u := fun s ↦ (tr.g (φ₀ s), combinedSignedLam tr (φ₀ s), tr.zetaL (φ₀ s), tr.zetaU (φ₀ s)))
    (R := max (L : ℝ) M) fun s ↦ by
      simp only [Prod.norm_def, max_le_iff]
      exact ⟨((hloc _ (hrun.x_mem_zeroBox (φ₀ s))).norm_le_of_mem_clarkeGradSubdiff
        (hrun'.2.2.2.2.2 (φ₀ s)).1).trans (le_max_left _ _), (hM s).1.trans (le_max_right _ _),
        (hM s).2.1.trans (le_max_right _ _), (hM s).2.2.trans (le_max_right _ _)⟩
  simp only [Function.comp_def, Prod.tendsto_iff] at htup
  rcases htup with ⟨hg_φ, hlam_φ, hzL_φ, hzU_φ⟩
  let φ : ℕ → ℕ := φ₀ ∘ ψ; have hφ_strict : StrictMono φ := hφ₀_strict.comp hψ_strict
  have hx_φ : Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) := hx_φ₀.comp hψ_strict.tendsto_atTop
  have hd_φ : Tendsto (tr.d ∘ φ) atTop (𝓝 0) := hd_φ₀.comp hψ_strict.tendsto_atTop
  have hxBar_mem : xBar ∈ zeroBox P.xUpper := (isClosed_zeroBox P.xUpper).mem_of_tendsto hx_φ
    (Filter.Eventually.of_forall fun s ↦ hrun.x_mem_zeroBox (φ s))
  have hgBar_mem : gBar ∈ clarkeGradSubdiff P.r xBar := mem_clarkeGradSubdiff_of_tendsto
    ⟨(L : ℝ), hloc xBar hxBar_mem⟩ hx_φ hg_φ
    (Filter.Eventually.of_forall fun s ↦ (hrun'.2.2.2.2.2 (φ s)).1)
  obtain ⟨αBar, _, hα_bdd⟩ := hrun.exists_upperBound_α huc2
  have h0_αd : Tendsto (fun s ↦ αBar * ‖tr.d (φ s)‖) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hd_φ).const_mul αBar
  have hαd_zero : Tendsto (fun s ↦ tr.α (φ s) • tr.d (φ s)) atTop (𝓝 0) := squeeze_zero_norm
    (fun s ↦ by rw [norm_smul, Real.norm_of_nonneg (hrun'.2.2.2.2.2 (φ s)).2.1.le]
                exact mul_le_mul_of_nonneg_right (hα_bdd (φ s)).2 (norm_nonneg _)) h0_αd
  have hc_zero : ∀ j : Fin m, P.c xBar j = 0 := fun j ↦ by
    have hev_j : ∀ᶠ s in atTop,
        P.c (tr.x (φ s)) j + ⟪∇ (fun z ↦ P.c z j) (tr.x (φ s)), tr.d (φ s)⟫_ℝ = 0 :=
      (hφ_strict.tendsto_atTop.eventually hev_res).mono fun s hs ↦ by
        have h := congr_fun hs.1 j; rwa [linConstraintResidual_apply] at h
    simpa using eq_zero_of_tendsto_eventually_zero
      (((hHc.continuous_gradient.2 j).tendsto xBar |>.comp hx_φ).add
        (((hHc.continuous_gradient.1 j).tendsto xBar |>.comp hx_φ).inner hd_φ)) hev_j
  have hkkt_bar : P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
    rw [BoxEqProblem.isClarkeKKTAt_iff]; refine ⟨⟨gBar, hgBar_mem, ?_⟩, fun i ↦ ?_, fun i ↦ ?_,
      hc_zero, fun j ↦ by simp [hc_zero j], fun i ↦ ?_⟩
    · have hlhs_t := (((hg_φ.add hαd_zero).add (tendsto_sum_finset Finset.univ fun j _ ↦
        (((continuous_apply j).tendsto _).comp hlam_φ).smul
          ((hHc.continuous_gradient.1 j).tendsto _ |>.comp hx_φ))).sub hzL_φ).add hzU_φ
      simpa using eq_zero_of_tendsto_eventually_zero hlhs_t
        (Filter.Eventually.of_forall fun s ↦ (hdata (φ s)).2.2.2.2.2.2.2)
    · simpa [sub_neg_eq_add, sub_eq_add_neg, add_comm] using eq_zero_of_tendsto_eventually_zero
        ((tendsto_coord hzU_φ i).mul ((tendsto_coord hd_φ i).sub
          ((tendsto_const_nhds (x := P.xUpper i)).sub (tendsto_coord hx_φ i))))
        (Filter.Eventually.of_forall fun s ↦ (hdata (φ s)).2.2.2.2.1 i)
    · simpa using eq_zero_of_tendsto_eventually_zero ((tendsto_coord hzL_φ i).mul
        ((tendsto_coord hd_φ i).sub (tendsto_coord hx_φ i).neg))
        (Filter.Eventually.of_forall fun s ↦ (hdata (φ s)).2.2.2.2.2.1 i)
    · exact ⟨ge_of_tendsto' (tendsto_coord hzL_φ i) fun s ↦ ((hdata (φ s)).2.2.2.2.2.2.1 i).1,
        ge_of_tendsto' (tendsto_coord hzU_φ i) fun s ↦ ((hdata (φ s)).2.2.2.2.2.2.1 i).2,
        sub_nonneg.2 (hxBar_mem i).2, (hxBar_mem i).1⟩
  exact ⟨(P.isClarkeKKTPoint_iff xBar).2 ⟨lamBar, zetaLBar, zetaUBar, hkkt_bar⟩, φ, lamBar,
    zetaLBar, zetaUBar, hφ_strict, hx_φ, hkkt_bar⟩

/-- Unified global Clarke KKT convergence of a combined bundle-restoration run under
`HasMixedTrialLICQ` at every accumulation pair of `(tr.x k, tr.x k + tr.d k)`. -/
theorem IsCombinedBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
      P.IsClarkeKKTPoint xBar ∧
        ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
            P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  obtain ⟨_, _, _, ⟨πBar, hπBar_pos, hall⟩, _⟩ :=
    hrun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ huc2 hHc hlicq
  have hπ : ∃ πBar > 0, ∀ k : ℕ, tr.π k ≤ πBar := ⟨πBar, hπBar_pos, fun k ↦ (hall k).1⟩
  have hd_zero := hrun.tendsto_norm_d_zero_of_bdd_π huc2 hHc hπ
  refine hrun.isClarkeKKTPoint_of_bdd_π_hasLICQ huc2 hHc hπ fun xBar hxcl ↦ ?_
  obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hxcl.tendsto_subseq
  have hd_φ₀ := (tendsto_zero_iff_norm_tendsto_zero.2 hd_zero).comp hφ₀_strict.tendsto_atTop
  have hxy_φ₀ : Tendsto ((fun k ↦ (tr.x k, tr.x k + tr.d k)) ∘ φ₀) atTop (𝓝 (xBar, xBar)) := by
    simpa [Function.comp_def] using hx_φ₀.prodMk_nhds (hx_φ₀.add hd_φ₀)
  exact (P.hasMixedTrialLICQ_self_iff xBar).1
    (hlicq xBar xBar (mapClusterPt_of_strictMono_tendsto hφ₀_strict hxy_φ₀))

/-- Finite-restoration Clarke KKT convergence: when `{k | tr.inRestoration k = true}.Finite`,
normal consistent bundle iterations prevail eventually (`activePenalty tr` shares the limit of
`tr.θ`), and every accumulation point of `tr.x` is a Clarke KKT point. -/
theorem IsCombinedBundleRun.isClarkeKKTPoint_of_finite_restoration
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar)
    (hfin : {k : ℕ | tr.inRestoration k = true}.Finite) :
    (∀ᶠ k in atTop, tr.inRestoration k = false ∧ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) ∧
      (∃ θLim : ℝ, Tendsto tr.θ atTop (𝓝 θLim) ∧ Tendsto (activePenalty tr) atTop (𝓝 θLim)) ∧
      (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
        P.IsClarkeKKTPoint xBar ∧
          ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
            StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
              P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  classical
  have hrun' := Eq.mp (isCombinedBundleRun_def P cfg tr) hrun
  let k₀ : ℕ := hfin.toFinset.sup (· + 1)
  have hfalse : ∀ k ≥ k₀, tr.inRestoration k = false := fun k hk ↦
    Bool.eq_false_iff.2 fun h ↦ absurd
      (Finset.le_sup (f := (· + 1)) (hfin.mem_toFinset.2 h)) (by dsimp [k₀] at hk; omega)
  obtain ⟨_, _, _, _, _, θLim, _, hθ_tend⟩ :=
    hrun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ huc2 hHc hlicq
  have hact_tend : Tendsto (activePenalty tr) atTop (𝓝 θLim) :=
    ((tendsto_add_atTop_iff_nat 1).2 hθ_tend).congr' (eventually_atTop.2 ⟨k₀, fun k hk ↦ by
      rw [activePenalty_apply, hfalse k hk]; simp⟩)
  have hev_cons : ∀ᶠ k in atTop,
      tr.inRestoration k = false ∧ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d :=
    eventually_atTop.2 ⟨k₀, fun k hk ↦ ⟨hfalse k hk, tr.d k,
      ((hrun'.2.2.2.2.2 k).2.2.2.2.1 (hfalse k hk)).1.feasible⟩⟩
  have hkkt := hrun.isClarkeKKTPoint_of_hasMixedTrialLICQ huc2 hHc hlicq
  exact ⟨hev_cons, ⟨θLim, hθ_tend, hact_tend⟩, hkkt.1, hkkt.2⟩

/-- Infinite-restoration Clarke KKT convergence: when `{k | tr.inRestoration k = true}.Infinite`,
`activePenalty tr` and `tr.π` converge to a common finite limit `πLim`, slack-free restoration
steps (`tr.v k = 0 ∧ tr.w k = 0`) occur infinitely often, and every accumulation point of `tr.x`
is a Clarke KKT point. -/
theorem IsCombinedBundleRun.isClarkeKKTPoint_of_infinite_restoration
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar)
    (hinf : {k : ℕ | tr.inRestoration k = true}.Infinite) :
    (∃ πLim : ℝ, Tendsto tr.π atTop (𝓝 πLim) ∧ Tendsto (activePenalty tr) atTop (𝓝 πLim)) ∧
      {k : ℕ | tr.inRestoration k = true ∧ tr.v k = 0 ∧ tr.w k = 0}.Infinite ∧
      (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
        P.IsClarkeKKTPoint xBar ∧
          ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
            StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
              P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  obtain ⟨_, _, _, ⟨πBar, hπBar_pos, hall⟩, πLim, _, hπ_tend, _⟩ :=
    hrun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ huc2 hHc hlicq
  let aLim : ℝ := ⨆ k, activePenalty tr k
  have ha_tend : Tendsto (activePenalty tr) atTop (𝓝 aLim) :=
    tendsto_atTop_ciSup hrun.monotone_activePenalty
      ⟨πBar, by rintro _ ⟨k, rfl⟩; exact (hall k).2.2⟩
  have hπ_le_lim : ∀ k : ℕ, tr.π k ≤ πLim := fun k ↦
    ge_of_tendsto hπ_tend (eventually_atTop.2 ⟨k, fun t ht ↦ hrun.monotone_π ht⟩)
  have ha_le_lim : ∀ k : ℕ, activePenalty tr k ≤ aLim := fun k ↦
    ge_of_tendsto ha_tend (eventually_atTop.2 ⟨k, fun t ht ↦ hrun.monotone_activePenalty ht⟩)
  have ha_le_π : aLim ≤ πLim := le_of_tendsto' ha_tend fun k ↦ by
    rw [activePenalty_apply]; split_ifs
    exacts [hπ_le_lim k, (hrun.θ_le_π (k + 1)).trans (hπ_le_lim (k + 1))]
  have hπ_le_a : πLim ≤ aLim := le_of_tendsto' hπ_tend fun k ↦ by
    have hex : ∃ t ≥ k, tr.inRestoration t = true := by
      by_contra! hno; exact hinf ((Set.finite_Iio k).subset fun t ht ↦
        Set.mem_Iio.2 (not_le.1 fun hge ↦ hno t hge ht))
    obtain ⟨t, hkt, ht_mem⟩ := hex
    have ht_eq : activePenalty tr t = tr.π t := by rw [activePenalty_apply, ht_mem]; simp
    exact (hrun.monotone_π hkt).trans (ht_eq ▸ ha_le_lim t)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrun.eventually_residual_and_slacks_eq_zero_of_bdd_π
    ⟨πBar, hπBar_pos, fun k ↦ (hall k).1⟩)
  have hinf_vw : {k : ℕ | tr.inRestoration k = true ∧ tr.v k = 0 ∧ tr.w k = 0}.Infinite :=
    fun hfin_vw ↦ hinf ((hfin_vw.union (Set.finite_Iio N)).subset fun k hk ↦
      if hlt : k < N then Or.inr hlt else Or.inl ⟨hk, (hN k (not_lt.1 hlt)).2 hk⟩)
  have hkkt := hrun.isClarkeKKTPoint_of_hasMixedTrialLICQ huc2 hHc hlicq
  exact ⟨⟨πLim, hπ_tend, le_antisymm ha_le_π hπ_le_a ▸ ha_tend⟩, hinf_vw, hkkt.1, hkkt.2⟩

/-- Unconditional strict-trigger Clarke KKT convergence: when `UsesStrictInconsistencyTrigger P tr`
holds under `HasMixedTrialLICQ`, consistency restoration is invoked only finitely many times and
every accumulation point of `tr.x` is a Clarke KKT point. -/
theorem IsCombinedBundleRun.isClarkeKKTPoint_of_strictTrigger
    (hrun : IsCombinedBundleRun P cfg tr) (huc2 : IsUpperC2OnBox P.xUpper C L P.r)
    (hHc : P.HasBoundedConstraintHessian Hc) (htrig : UsesStrictInconsistencyTrigger P tr)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    {k : ℕ | tr.inRestoration k = true}.Finite ∧
      (∀ᶠ k in atTop, tr.inRestoration k = false ∧ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) ∧
      (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
        P.IsClarkeKKTPoint xBar ∧
          ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
            StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
              P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  have hfin := hrun.finite_restoration_of_strictTrigger huc2 hHc htrig hlicq
  obtain ⟨hev, _, hex, hall⟩ := hrun.isClarkeKKTPoint_of_finite_restoration huc2 hHc hlicq hfin
  exact ⟨hfin, hev, hex, hall⟩

end Papers.arxiv_2204_09631
