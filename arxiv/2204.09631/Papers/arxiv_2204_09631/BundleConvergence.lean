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

public import Papers.arxiv_2204_09631.Problem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence Analysis of the Simplified Bundle Method (`arXiv:2204.09631v1`)

Global convergence of the simplified bundle method on `BoxEqProblem` from `arXiv:2204.09631v1`
(`Sections_journal/Algorithm2.tex`), formalized under standard Lean axioms: proximal
stabilization, halving line-search termination, exact $\ell_1$ merit decrease, mixed trial-point
LICQ multiplier boundedness, step vanishing via summation by parts, and Clarke KKT accumulation.

## Main declarations
- **Stabilization**: `bundleRatio_pos_of_two_mul_lt`, `bundleStepRatio_pos_of_two_mul_lt`,
  `IsBundleRun.isSerious_and_α_eq_of_two_mul_lt`, `IsBundleRun.finite_rejectedSteps`,
  `IsBundleRun.exists_eventually_const_α`, `IsBundleRun.exists_upperBound_α`.
- **Line search & penalty**: `BoxEqProblem.HasBoundedConstraintHessian.vecL1Norm_c_add_smul_le`,
  `isAltBundleLineSearchStep_of_le_threshold`, `exists_minimal_halving_altBundleLineSearchStep`,
  `IsBundleRun.monotone_θ`, `IsBundleRun.exists_upperBound_and_tendsto_θ`,
  `IsBundleRun.exists_lowerBound_β_of_bdd_lam`.
- **Merit decrease**: `IsBundleSubproblemKKT.dotProduct_lam_c_le`,
  `IsBundleSubproblemKKT.le_bundleStepPredChange`, `IsBundleRun.merit_sub_ge_of_isSerious`,
  `IsBundleRun.merit_lt_of_isSerious`, `IsBundleRun.exists_merit_decrease_rate_of_bdd_lam`.
- **Mixed LICQ & KKT**: `BoxEqProblem.HasMixedTrialLICQ`,
  `exists_multiplier_bound_of_hasMixedTrialLICQ`, `IsBundleRun.tendsto_norm_d_zero_of_bdd_lam`,
  `IsBundleRun.bounded_multipliers_of_hasMixedTrialLICQ`,
  `IsBundleRun.isClarkeKKTPoint_of_bdd_lam_hasLICQ`,
  `IsBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ`.

## Source correspondence
Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (under standard Lean axioms):
Lemma 3.3, Lemma 3.4, Lemma 3.6, Lemma 3.7, and Theorem 3.8.

## Formalization note
In `arXiv:2204.09631v1` (`Sections_journal/Algorithm2.tex`), subproblem bound complementarity is
active at `x_k + d_k` rather than `x_k`, so LICQ solely at accumulation points `\bar{x}` of `x_k`
does not rule out diverging multipliers when `‖d_k‖` fails to vanish (`Counterexamples.lean`).
Imposing `BoxEqProblem.HasMixedTrialLICQ` at accumulation pairs of `(x_k, x_k + d_k)` — or bounded
`tr.lam` with `HasLICQ` at accumulation points of `tr.x` — yields multiplier boundedness,
`‖d_k‖ → 0`, and Clarke KKT convergence. Moreover, bounded `‖λ^{k+1}‖` makes `θ_k` monotone and
bounded above (hence convergent) rather than eventually constant
(`StabilizationCounterexamples.lean`); summation by parts proves `‖d_k‖ → 0` directly. See
`README.md#formalization-notes`.
-/

public section
open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631
open Optimization VariationalAnalysis

variable {n m : ℕ} {P : BoxEqProblem n m} {cfg : BundleThresholds} {tr : BundleTrajectory n m}
  {C Hc : ℝ} {L : NNReal} {xk gk dk zetaL zetaU : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}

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

/-! ### 1. Finite Rejected Steps and Proximal Stabilization -/

section RatioBounds
variable {xUpper : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Strict quadratic model underestimate whenever `dk ≠ 0` and `2 * C < αk`. -/
theorem sub_lt_bundlePredChange_of_two_mul_lt (huc2 : IsUpperC2OnBox xUpper C L r)
    (hxk : xk ∈ zeroBox xUpper) (hxd : xk + dk ∈ zeroBox xUpper)
    (hgk : gk ∈ clarkeGradSubdiff r xk) (hdk : dk ≠ 0) {αk : ℝ} (hα : 2 * C < αk) :
    bundlePredChange gk αk dk < r xk - r (xk + dk) := by
  have hmaj := ((isUpperC2OnBox_iff xUpper C L r).1 huc2).2.2.2 xk hxk (xk + dk) hxd gk hgk
  have hq := mul_lt_mul_of_pos_right (by linarith : C < (1 / 2 : ℝ) * αk)
    (sq_pos_of_pos (norm_pos_iff.2 hdk))
  rw [add_sub_cancel_left] at hmaj; rw [bundlePredChange_apply]; linarith

/-- Damped strict model underestimate whenever `2 * C < αk`, `dk ≠ 0`, and `βk ∈ (0, 1]`. -/
theorem sub_lt_bundleStepPredChange_of_two_mul_lt (huc2 : IsUpperC2OnBox xUpper C L r)
    (hxk : xk ∈ zeroBox xUpper) (hxd : xk + dk ∈ zeroBox xUpper)
    (hgk : gk ∈ clarkeGradSubdiff r xk) (hdk : dk ≠ 0) {αk βk : ℝ} (hα : 2 * C < αk)
    (hβ0 : 0 < βk) (hβ1 : βk ≤ 1) :
    bundleStepPredChange gk αk βk dk < r xk - r (xk + βk • dk) := by
  have hc : (1 - βk) • xk + βk • (xk + dk) = xk + βk • dk := by
    rw [sub_smul, one_smul, smul_add]; abel
  rw [bundleStepPredChange_def]; exact sub_lt_bundlePredChange_of_two_mul_lt huc2 hxk
    (hc ▸ convex_zeroBox xUpper hxk hxd (sub_nonneg.2 hβ1) hβ0.le (sub_add_cancel 1 βk)) hgk
    (smul_ne_zero hβ0.ne' hdk) hα

/-- Positivity of `bundleRatio` whenever `2 * C < αk`, `dk ≠ 0`, `ηlp ≤ 1`, and `1 ≤ ηlm`. -/
theorem bundleRatio_pos_of_two_mul_lt (huc2 : IsUpperC2OnBox xUpper C L r)
    (hxk : xk ∈ zeroBox xUpper) (hxd : xk + dk ∈ zeroBox xUpper)
    (hgk : gk ∈ clarkeGradSubdiff r xk) (hdk : dk ≠ 0) {αk ηlp ηlm : ℝ} (hα : 2 * C < αk)
    (hηlp1 : ηlp ≤ 1) (hηlm1 : 1 ≤ ηlm) : 0 < bundleRatio r xk gk dk αk ηlp ηlm := by
  have hlt := sub_lt_bundlePredChange_of_two_mul_lt huc2 hxk hxd hgk hdk hα
  rw [bundleRatio_def]; dsimp only; split_ifs with hδ <;> nlinarith

/-- Positivity of `bundleStepRatio` whenever `2 * C < αk`, `dk ≠ 0`, and `βk ∈ (0, 1]`. -/
theorem bundleStepRatio_pos_of_two_mul_lt (huc2 : IsUpperC2OnBox xUpper C L r)
    (hxk : xk ∈ zeroBox xUpper) (hxd : xk + dk ∈ zeroBox xUpper)
    (hgk : gk ∈ clarkeGradSubdiff r xk) (hdk : dk ≠ 0) {αk βk ηgp ηgm : ℝ} (hα : 2 * C < αk)
    (hβ0 : 0 < βk) (hβ1 : βk ≤ 1) (hηgp1 : ηgp ≤ 1) (hηgm1 : 1 ≤ ηgm) :
    0 < bundleStepRatio r xk gk dk αk βk ηgp ηgm := by
  have hlt := sub_lt_bundleStepPredChange_of_two_mul_lt huc2 hxk hxd hgk hdk hα hβ0 hβ1
  rw [bundleStepRatio_def]; dsimp only; split_ifs with hδ <;> nlinarith
end RatioBounds

/-- At every iteration of a valid bundle run, `tr.x k + tr.d k ∈ zeroBox P.xUpper`. -/
theorem IsBundleRun.add_d_mem_zeroBox (hrun : IsBundleRun P cfg tr) (k : ℕ) :
    tr.x k + tr.d k ∈ zeroBox P.xUpper := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  exact ((isBundleSubproblemFeasible_iff_add_mem_zeroBox P (tr.x k) (tr.d k)).1
    ((hstep k).2.2.2.1).feasible).2

/-- Monotonicity of the proximal parameter sequence `tr.α` along any valid bundle run. -/
theorem IsBundleRun.monotone_α (hrun : IsBundleRun P cfg tr) : Monotone tr.α :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
    obtain ⟨_, hα_pos, _, _, _, _, hpos, hneg⟩ := hstep k; cases hser : tr.isSerious k
    · rw [(hneg hser).2.2]; nlinarith [cfg.ηα_gt_one]
    · rw [(hpos hser).2.2.2]

/-- Initial proximal lower bound `tr.α 0 ≤ tr.α k` at every iteration `k`. -/
theorem IsBundleRun.α_zero_le (hrun : IsBundleRun P cfg tr) (k : ℕ) : tr.α 0 ≤ tr.α k :=
  hrun.monotone_α (Nat.zero_le k)

/-- Once `2 * C < tr.α k` holds under `IsUpperC2OnBox`, every step `t ≥ k` is serious with
`tr.α t = tr.α k`. -/
theorem IsBundleRun.isSerious_and_α_eq_of_two_mul_lt (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) {k : ℕ} (hαk : 2 * C < tr.α k) :
    ∀ t ≥ k, tr.isSerious t = true ∧ tr.α t = tr.α k := by
  obtain ⟨_, _, _, hrun_step⟩ := isBundleRun_def P cfg tr ▸ hrun
  have hstep : ∀ t : ℕ, 2 * C < tr.α t → tr.isSerious t = true ∧ tr.α (t + 1) = tr.α t := by
    intro t hαt; obtain ⟨hgt, _, hdt, _, _, hls, hpos, hneg⟩ := hrun_step t
    have hrho := bundleRatio_pos_of_two_mul_lt huc2 (hrun.x_mem_zeroBox t)
      (hrun.add_d_mem_zeroBox t) hgt hdt hαt cfg.ηlp_le_one cfg.ηlm_ge_one
    obtain ⟨j, hβ_eq, _, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
    have hrhoβ := bundleStepRatio_pos_of_two_mul_lt huc2 (hrun.x_mem_zeroBox t)
      (hrun.add_d_mem_zeroBox t) hgt hdt hαt hβ.1 hβ.2 cfg.ηgp_le_one cfg.ηgm_ge_one
    cases hser : tr.isSerious t
    · exfalso; rcases (hneg hser).1 with hle | ⟨_, hlt⟩ <;> linarith
    · exact ⟨rfl, (hpos hser).2.2.2⟩
  intro t htk; have hαt : tr.α t = tr.α k :=
    Nat.le_induction rfl (fun s _ ih ↦ ((hstep s (ih ▸ hαk)).2).trans ih) t htk
  exact ⟨(hstep t (hαt ▸ hαk)).1, hαt⟩

private lemma α_eq_ηα_pow_rejected_card (hrun : IsBundleRun P cfg tr) : ∀ K : ℕ,
    tr.α K = cfg.ηα ^ ((Finset.range K).filter (tr.isSerious · = false)).card * tr.α 0
  | 0 => by simp
  | K + 1 => by
      have ih := α_eq_ηα_pow_rejected_card hrun K
      obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
      obtain ⟨_, _, _, _, _, _, hpos, hneg⟩ := hstep K
      rw [Finset.range_add_one, Finset.filter_insert]; cases hser : tr.isSerious K
      · rw [(hneg hser).2.2, ite_eq_left_iff.2 fun h ↦ absurd rfl h,
          Finset.card_insert_of_notMem (by simp), pow_succ', ih]; ring
      · rw [(hpos hser).2.2.2, ite_eq_right_iff.2 fun h ↦ Bool.noConfusion h, ih]

/-- Under `IsUpperC2OnBox`, any valid bundle run produces at most finitely many rejected steps. -/
theorem IsBundleRun.finite_rejectedSteps (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) : {k : ℕ | tr.isSerious k = false}.Finite := by
  by_contra hinf; change Set.Infinite {k : ℕ | tr.isSerious k = false} at hinf
  obtain ⟨hα0, _, _, _⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt cfg.ηα_gt_one).atTop_mul_const
    hα0).eventually_gt_atTop (2 * C)).exists
  obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N; let K : ℕ := F.sup id + 1
  have hF_filt : F ⊆ (Finset.range K).filter (tr.isSerious · = false) := fun t ht ↦
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)),
      hF_sub ht⟩
  have hαK_gt : 2 * C < tr.α K := (α_eq_ηα_pow_rejected_card hrun K).symm ▸ hN.trans_le
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ cfg.ηα_gt_one.le (hF_card ▸ Finset.card_le_card hF_filt)) hα0.le)
  have hall := hrun.isSerious_and_α_eq_of_two_mul_lt huc2 hαK_gt
  refine hinf ((Set.finite_Iio K).subset fun t ht ↦ Set.mem_Iio.2 (not_le.1 fun hge ↦ ?_))
  exact Bool.noConfusion (Eq.trans (ht : tr.isSerious t = false).symm (hall t hge).1)

/-- Under `IsUpperC2OnBox`, `tr.α` eventually stabilizes and all steps from `k₀` onward are
serious. -/
theorem IsBundleRun.exists_eventually_const_α (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ k₀ : ℕ, ∀ t ≥ k₀, tr.α t = tr.α k₀ ∧ tr.isSerious t = true := by
  classical
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  have hfin := hrun.finite_rejectedSteps huc2; let k₀ : ℕ := hfin.toFinset.sup (· + 1)
  have hser_ge : ∀ t ≥ k₀, tr.isSerious t = true := fun t ht ↦
    Bool.eq_true_of_not_eq_false fun h ↦ absurd
      (Finset.le_sup (f := (· + 1)) (hfin.mem_toFinset.2 h)) (by dsimp [k₀] at ht; omega)
  exact ⟨k₀, fun t ht ↦ ⟨Nat.le_induction rfl
    (fun s hsk ih ↦ (((hstep s).2.2.2.2.2.2.1 (hser_ge s hsk)).2.2.2).trans ih) t ht,
    hser_ge t ht⟩⟩

/-- Under `IsUpperC2OnBox`, `tr.α` admits a positive uniform upper bound `αBar`. -/
theorem IsBundleRun.exists_upperBound_α (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ αBar > 0, ∀ k : ℕ, tr.α 0 ≤ tr.α k ∧ tr.α k ≤ αBar := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α huc2
  exact ⟨tr.α k₀, (hstep k₀).2.1, fun k ↦ ⟨hrun.α_zero_le k,
    (le_or_gt k k₀).elim (fun hle ↦ hrun.monotone_α hle) fun hgt ↦ (hk₀ k hgt.le).1.le⟩⟩

/-! ### 2. Backtracking Line Search Well-Definedness and Penalty Monotonicity -/

/-- Coordinate $\ell_1$ Taylor bound along a subproblem-feasible step `dk` for `β ∈ [0, 1]`. -/
theorem BoxEqProblem.HasBoundedConstraintHessian.vecL1Norm_c_add_smul_le
    (hHc : P.HasBoundedConstraintHessian Hc) (hxk : xk ∈ zeroBox P.xUpper)
    (hfeas : IsBundleSubproblemFeasible P xk dk) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    PaperLib.Matrix.vecL1Norm (P.c (xk + β • dk)) ≤
      (1 - β) * PaperLib.Matrix.vecL1Norm (P.c xk) + (m : ℝ) * β ^ 2 * Hc * ‖dk‖ ^ 2 := by
  obtain ⟨hlin, hxd⟩ := (isBundleSubproblemFeasible_iff_add_mem_zeroBox P xk dk).1 hfeas
  rw [PaperLib.Matrix.vecL1Norm_def]; refine (Finset.sum_le_sum
    (g := fun j ↦ (1 - β) * |P.c xk j| + β ^ 2 * Hc * ‖dk‖ ^ 2) fun j _ ↦ ?_).trans_eq ?_
  · have hrem := hHc.abs_c_add_smul_sub_le hxk hxd hβ.1 hβ.2 j
    rw [show P.c xk j + β * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = (1 - β) * P.c xk j by
      rw [eq_neg_of_add_eq_zero_right (hlin j)]; ring] at hrem
    have htri := abs_add_le (P.c (xk + β • dk) j - (1 - β) * P.c xk j) ((1 - β) * P.c xk j)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sub_nonneg.2 hβ.2)] at htri; linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, PaperLib.Matrix.vecL1Norm_def]; ring

/-- Division-free step-size threshold sufficiency for `IsAltBundleLineSearchStep`. -/
theorem isAltBundleLineSearchStep_of_le_threshold (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper) (hfeas : IsBundleSubproblemFeasible P xk dk)
    {θ αk β ηgm ηβ γ : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (hηgm : 0 ≤ ηgm) (hγ : 0 ≤ γ)
    (hθ : ηgm * ‖lam‖ + γ ≤ θ) (hβ_le : 2 * Hc * θ * (m : ℝ) * β ≤ ηβ * αk) :
    IsAltBundleLineSearchStep P xk dk lam θ αk β ηgm ηβ := by
  have hβ0 : 0 < β := hβ.1; have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ ηgm * ‖lam‖ + γ).trans hθ
  have hθt := mul_le_mul_of_nonneg_left (hHc.vecL1Norm_c_add_smul_le hxk hfeas ⟨hβ0.le, hβ.2⟩) hθ0
  have hdot := mul_le_mul_of_nonneg_left (abs_dotProduct_le_norm_mul_vecL1Norm lam (P.c xk))
    (mul_nonneg hηgm hβ0.le)
  have hpen := mul_nonneg (mul_nonneg hβ0.le (by linarith : 0 ≤ θ - ηgm * ‖lam‖))
    (PaperLib.Matrix.vecL1Norm_nonneg (P.c xk))
  rw [isAltBundleLineSearchStep_iff]
  linarith [mul_le_mul_of_nonneg_right hβ_le (by positivity : 0 ≤ (1 / 2 : ℝ) * β * ‖dk‖ ^ 2)]

/-- Per-iteration finite termination of halving line search at minimal exponent `j`. -/
theorem exists_minimal_halving_altBundleLineSearchStep (hHc : P.HasBoundedConstraintHessian Hc)
    (hxk : xk ∈ zeroBox P.xUpper) (hfeas : IsBundleSubproblemFeasible P xk dk)
    {θ αk ηgm ηβ γ : ℝ} (hα : 0 < αk) (hηβ : 0 < ηβ) (hηgm : 0 ≤ ηgm) (hγ : 0 ≤ γ)
    (hθ : ηgm * ‖lam‖ + γ ≤ θ) :
    ∃ j : ℕ, IsAltBundleLineSearchStep P xk dk lam θ αk ((1 / 2 : ℝ) ^ j) ηgm ηβ ∧
      ∀ i < j, ¬ IsAltBundleLineSearchStep P xk dk lam θ αk ((1 / 2 : ℝ) ^ i) ηgm ηβ := by
  classical
  have htend : Tendsto (fun j : ℕ ↦ 2 * Hc * θ * (m : ℝ) * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * Hc * θ * (m : ℝ))
  obtain ⟨j₀, hj₀⟩ := (htend.eventually (Iio_mem_nhds (mul_pos hηβ hα))).exists
  have hex : ∃ j, IsAltBundleLineSearchStep P xk dk lam θ αk ((1 / 2 : ℝ) ^ j) ηgm ηβ :=
    ⟨j₀, isAltBundleLineSearchStep_of_le_threshold hHc hxk hfeas (half_pow_mem_Ioc j₀) hηgm hγ hθ
      hj₀.le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩

/-- Monotonicity of the exact $\ell_1$ penalty sequence `tr.θ` along any valid bundle run. -/
theorem IsBundleRun.monotone_θ (hrun : IsBundleRun P cfg tr) : Monotone tr.θ :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
    rw [(hstep k).2.2.2.2.1]; exact le_max_left _ _

/-- Under bounded `tr.lam`, `tr.θ` is bounded above by `θBar > 0` and converges monotonically. -/
theorem IsBundleRun.exists_upperBound_and_tendsto_θ (hrun : IsBundleRun P cfg tr)
    (hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ) :
    ∃ θBar > 0, (∀ k : ℕ, tr.θ k ≤ θBar) ∧ ∃ θLim : ℝ, Tendsto tr.θ atTop (𝓝 θLim) := by
  obtain ⟨Λ, hΛ0, hΛ_bdd⟩ := hΛ; let θBar : ℝ := max (tr.θ 0) (cfg.ηgm * Λ + cfg.γ)
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  have hηgm0 : 0 ≤ cfg.ηgm := by linarith [cfg.ηgm_ge_one]
  have hθ_le : ∀ k : ℕ, tr.θ k ≤ θBar := Nat.rec (le_max_left _ _) fun k ih ↦ by
    rw [(hstep k).2.2.2.2.1]; exact max_le ih (by
      linarith [mul_le_mul_of_nonneg_left (hΛ_bdd k) hηgm0,
        le_max_right (tr.θ 0) (cfg.ηgm * Λ + cfg.γ)])
  exact ⟨θBar, lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg hηgm0 hΛ0) cfg.γ_pos)
    (le_max_right _ _), hθ_le, ⨆ k, tr.θ k,
    tendsto_atTop_ciSup hrun.monotone_θ ⟨θBar, by rintro _ ⟨k, rfl⟩; exact hθ_le k⟩⟩

/-- Uniform backtracking step-size lower bound `βBar ≤ tr.β k` under `HasBoundedConstraintHessian`
and bounded `tr.lam`. -/
theorem IsBundleRun.exists_lowerBound_β_of_bdd_lam (hrun : IsBundleRun P cfg tr)
    (hHc : P.HasBoundedConstraintHessian Hc) (hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ) :
    ∃ βBar > 0, ∀ k, 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm →
      βBar ≤ tr.β k := by
  obtain ⟨hα0, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨θBar, hθBar_pos, hθ_le, _⟩ := hrun.exists_upperBound_and_tendsto_θ hΛ
  have hHc0 : 0 ≤ Hc := ((BoxEqProblem.hasBoundedConstraintHessian_iff P Hc).1 hHc).1
  let D : ℝ := 4 * Hc * θBar * (m : ℝ) + 1; have hD_pos : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 ((cfg.ηβ * tr.α 0) / D),
    lt_min zero_lt_one (div_pos (mul_pos cfg.ηβ_pos hα0) hD_pos), fun k hrho ↦ ?_⟩
  obtain ⟨_, _, _, hkkt, hθ_eq, hls, _, _⟩ := hstep k; obtain ⟨j, hβ_eq, _, hmin⟩ := hls hrho
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [hβ_eq, pow_zero]; exact min_le_left 1 _
  · have hgt : cfg.ηβ * tr.α k < 2 * Hc * tr.θ (k + 1) * (m : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
      by_contra hle; exact hmin (j - 1) (Nat.sub_lt hj_pos zero_lt_one)
        (isAltBundleLineSearchStep_of_le_threshold hHc (hrun.x_mem_zeroBox k) hkkt.feasible
          (half_pow_mem_Ioc (j - 1)) (by linarith [cfg.ηgm_ge_one]) cfg.γ_pos.le
          (hθ_eq ▸ le_max_right _ _) (not_lt.1 hle))
    have hpow_rel : (1 / 2 : ℝ) ^ (j - 1) = 2 * tr.β k := by
      have h := hβ_eq; rw [← Nat.sub_add_cancel hj_pos, pow_succ] at h; linarith
    have hβ_pos : 0 < tr.β k := (hβ_eq ▸ half_pow_mem_Ioc j).1
    have hθ_bd := mul_le_mul_of_nonneg_left (hθ_le (k + 1))
      (by positivity : 0 ≤ 4 * Hc * (m : ℝ) * tr.β k)
    rw [hpow_rel] at hgt; exact (min_le_right 1 _).trans ((div_le_iff₀ hD_pos).2
      (by dsimp [D]; linarith [mul_le_mul_of_nonneg_left (hrun.α_zero_le k) cfg.ηβ_pos.le]))

/-! ### 3. Exact $\ell_1$ Merit Function Sufficient Decrease -/

/-- Subproblem KKT inner-product lower bound `lam ⬝ᵥ P.c xk ≤ -⟪gk, dk⟫_ℝ - αk * ‖dk‖ ^ 2`. -/
theorem IsBundleSubproblemKKT.dotProduct_lam_c_le {αk : ℝ}
    (hkkt : IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU) (hxk : xk ∈ zeroBox P.xUpper) :
    lam ⬝ᵥ P.c xk ≤ -⟪gk, dk⟫_ℝ - αk * ‖dk‖ ^ 2 := by
  obtain ⟨hstat, hU, hL, _, hnn, hlin⟩ :=
    (isBundleSubproblemKKT_iff P xk gk dk αk lam zetaL zetaU).1 hkkt
  have hseq : gk + αk • dk = (∑ j, lam j • ∇ (fun z ↦ P.c z j) xk) + zetaL - zetaU := by
    rw [← sub_eq_zero, ← hstat]; abel
  have hlhs : ⟪gk + αk • dk, dk⟫_ℝ = ⟪gk, dk⟫_ℝ + αk * ‖dk‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hgrad_sum : ⟪∑ j, lam j • ∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = -(lam ⬝ᵥ P.c xk) := by
    rw [sum_inner, dotProduct, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, eq_neg_of_add_eq_zero_right (hlin j)]; ring
  have hzL_le : ⟪zetaL, dk⟫_ℝ ≤ 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_nonpos fun i _ ↦ by linarith [hL i, mul_nonneg (hnn i).1 (hxk i).1]
  have hzU_ge : 0 ≤ ⟪zetaU, dk⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ by
      linarith [hU i, mul_nonneg (hnn i).2.1 (sub_nonneg.2 (hxk i).2)]
  rw [hseq, inner_sub_left, inner_add_left, hgrad_sum] at hlhs; linarith

/-- Damped predicted-change lower bound from `IsBundleSubproblemKKT` for `βk ∈ (0, 1]`. -/
theorem IsBundleSubproblemKKT.le_bundleStepPredChange {αk βk : ℝ}
    (hkkt : IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU) (hxk : xk ∈ zeroBox P.xUpper)
    (hα : 0 ≤ αk) (hβ : βk ∈ Ioc (0 : ℝ) 1) :
    (1 / 2) * αk * βk * ‖dk‖ ^ 2 + βk * (lam ⬝ᵥ P.c xk) ≤ bundleStepPredChange gk αk βk dk := by
  have hmul := mul_le_mul_of_nonneg_left (hkkt.dotProduct_lam_c_le hxk) hβ.1.le
  rw [bundleStepPredChange_eq_of_nonneg gk αk hβ.1.le dk]
  linarith [mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2] : βk ^ 2 ≤ βk)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2)]

/-- Strict merit decrease above `(1 - cfg.ηβ) * (1 / 2) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2` when
`2 * C < tr.α k`. -/
theorem IsBundleRun.merit_sub_gt_of_two_mul_lt_isSerious (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) {k : ℕ} (hαk : 2 * C < tr.α k)
    (hser : tr.isSerious k = true) : (1 - cfg.ηβ) * (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2 <
    bundleL1Merit P (tr.θ (k + 1)) (tr.x k) - bundleL1Merit P (tr.θ (k + 1)) (tr.x (k + 1)) := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨hgk, hα_pos, hdk, hkkt, _, hls, hser_pos, _⟩ := hstep k
  obtain ⟨hrho, _, hx_next, _⟩ := hser_pos hser
  obtain ⟨j, hβ_eq, halt, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
  have hobj := sub_lt_bundleStepPredChange_of_two_mul_lt huc2 (hrun.x_mem_zeroBox k)
    (hrun.add_d_mem_zeroBox k) hgk hdk hαk hβ.1 hβ.2
  have hpred := hkkt.le_bundleStepPredChange (hrun.x_mem_zeroBox k) hα_pos.le hβ
  have hls1 := (isBundleLineSearchStep_def P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1)) (tr.α k)
    (tr.β k) cfg.ηgp cfg.ηgm cfg.ηβ ▸ isBundleLineSearchStep_of_alt hβ.1.le
    (cfg.ηβ_pos.trans cfg.ηβ_lt_ηgp) cfg.ηgp_le_one cfg.ηgm_ge_one halt).1
  rw [hx_next, bundleL1Merit_apply, bundleL1Merit_apply]; linarith

/-- Exact $\ell_1$ merit decrease lower bound on every serious step `tr.isSerious k = true`. -/
theorem IsBundleRun.merit_sub_ge_of_isSerious (hrun : IsBundleRun P cfg tr) {k : ℕ}
    (hser : tr.isSerious k = true) :
    (cfg.ηgp - cfg.ηβ) * (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2 ≤
    bundleL1Merit P (tr.θ (k + 1)) (tr.x k) - bundleL1Merit P (tr.θ (k + 1)) (tr.x (k + 1)) := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨_, hα_pos, _, hkkt, _, hls, hser_pos, _⟩ := hstep k
  obtain ⟨hrho, hrhoβ, hx_next, _⟩ := hser_pos hser
  obtain ⟨j, hβ_eq, halt, _⟩ := hls hrho; have hβ := hβ_eq ▸ half_pow_mem_Ioc j
  have hβ0 : 0 < tr.β k := hβ.1; have hηgp_pos : 0 < cfg.ηgp := cfg.ηβ_pos.trans cfg.ηβ_lt_ηgp
  have hpred := hkkt.le_bundleStepPredChange (hrun.x_mem_zeroBox k) hα_pos.le hβ
  have hls_all := isBundleLineSearchStep_def P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1))
    (tr.α k) (tr.β k) cfg.ηgp cfg.ηgm cfg.ηβ ▸
    isBundleLineSearchStep_of_alt hβ0.le hηgp_pos cfg.ηgp_le_one cfg.ηgm_ge_one halt
  rw [bundleStepRatio_def] at hrhoβ; dsimp only at hrhoβ
  rw [hx_next, bundleL1Merit_apply, bundleL1Merit_apply]; split_ifs at hrhoβ with hδ
  · linarith [mul_le_mul_of_nonneg_left hpred hηgp_pos.le, hls_all.2.1]
  · linarith [mul_le_mul_of_nonneg_left hpred (by linarith [cfg.ηgm_ge_one] : 0 ≤ cfg.ηgm),
      mul_le_mul_of_nonneg_right (cfg.ηgp_le_one.trans cfg.ηgm_ge_one)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * tr.α k * tr.β k * ‖tr.d k‖ ^ 2), hls_all.2.2]

/-- Strict descent of `bundleL1Merit P (tr.θ (k + 1))` across every serious step. -/
theorem IsBundleRun.merit_lt_of_isSerious (hrun : IsBundleRun P cfg tr) {k : ℕ}
    (hser : tr.isSerious k = true) :
    bundleL1Merit P (tr.θ (k + 1)) (tr.x (k + 1)) < bundleL1Merit P (tr.θ (k + 1)) (tr.x k) := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨_, hα_pos, hdk, _, _, hls, hser_pos, _⟩ := hstep k
  obtain ⟨j, hβ_eq, _, _⟩ := hls (hser_pos hser).1
  linarith [hrun.merit_sub_ge_of_isSerious hser, mul_pos (mul_pos (mul_pos (mul_pos
    (sub_pos.2 cfg.ηβ_lt_ηgp) (by norm_num : (0 : ℝ) < 1 / 2)) hα_pos)
    (hβ_eq ▸ half_pow_mem_Ioc j).1) (sq_pos_of_pos (norm_pos_iff.2 hdk))]

/-- Uniform strict quadratic merit decrease rate `cϕ > 0` under bounded `tr.lam`. -/
theorem IsBundleRun.exists_merit_decrease_rate_of_bdd_lam (hrun : IsBundleRun P cfg tr)
    (hHc : P.HasBoundedConstraintHessian Hc) (hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ) :
    ∃ cϕ > 0, ∀ k : ℕ, tr.isSerious k = true → cϕ * ‖tr.d k‖ ^ 2 <
    bundleL1Merit P (tr.θ (k + 1)) (tr.x k) - bundleL1Merit P (tr.θ (k + 1)) (tr.x (k + 1)) := by
  obtain ⟨hα0, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨βBar, hβBar_pos, hβ_lb⟩ := hrun.exists_lowerBound_β_of_bdd_lam hHc hΛ
  have hgap : 0 < cfg.ηgp - cfg.ηβ := sub_pos.2 cfg.ηβ_lt_ηgp
  let cϕ : ℝ := (cfg.ηgp - cfg.ηβ) * (1 / 4 : ℝ) * tr.α 0 * βBar
  have hcϕ_pos : 0 < cϕ := mul_pos (mul_pos (mul_pos hgap (by norm_num)) hα0) hβBar_pos
  refine ⟨cϕ, hcϕ_pos, fun k hser ↦ ?_⟩
  obtain ⟨_, _, hdk, _, _, _, hser_pos, _⟩ := hstep k; have hα_ge := hrun.α_zero_le k
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul hα_ge (hβ_lb k (hser_pos hser).1) hβBar_pos.le (hα0.le.trans hα_ge))
    (mul_nonneg (mul_nonneg hgap.le (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg ‖tr.d k‖))
  have hpos_term : 0 < cϕ * ‖tr.d k‖ ^ 2 := mul_pos hcϕ_pos (sq_pos_of_pos (norm_pos_iff.2 hdk))
  dsimp only [cϕ] at hpos_term ⊢; linarith [hrun.merit_sub_ge_of_isSerious hser]

/-! ### 4. Mixed Trial-Point LICQ, Multiplier Boundedness, and Global Clarke KKT Convergence -/

/-- Mixed primal/trial-point LICQ for `P : BoxEqProblem n m` at `(xBar, yBar)`: equality gradients
at `xBar` together with bound normals active at `yBar` are linearly independent. -/
def BoxEqProblem.HasMixedTrialLICQ (P : BoxEqProblem n m)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
    (∀ i, yBar i ≠ 0 → zetaL i = 0) → (∀ i, P.xUpper i - yBar i ≠ 0 → zetaU i = 0) →
    (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) + zetaL - zetaU = 0 →
    lam = 0 ∧ zetaL = 0 ∧ zetaU = 0

/-- Definitional unfolding of `BoxEqProblem.HasMixedTrialLICQ`. -/
theorem BoxEqProblem.hasMixedTrialLICQ_def (P : BoxEqProblem n m)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) : P.HasMixedTrialLICQ xBar yBar =
      (∀ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        (∀ i, yBar i ≠ 0 → zetaL i = 0) → (∀ i, P.xUpper i - yBar i ≠ 0 → zetaU i = 0) →
        (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) + zetaL - zetaU = 0 →
        lam = 0 ∧ zetaL = 0 ∧ zetaU = 0) := by rfl

/-- Characterization of `BoxEqProblem.HasMixedTrialLICQ`. -/
@[grind =]
theorem BoxEqProblem.hasMixedTrialLICQ_iff (P : BoxEqProblem n m)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) : P.HasMixedTrialLICQ xBar yBar ↔
      ∀ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        (∀ i, yBar i ≠ 0 → zetaL i = 0) → (∀ i, P.xUpper i - yBar i ≠ 0 → zetaU i = 0) →
        (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) + zetaL - zetaU = 0 →
        lam = 0 ∧ zetaL = 0 ∧ zetaU = 0 := by rfl

/-- On the diagonal `yBar = xBar`, `P.HasMixedTrialLICQ xBar xBar` coincides with `HasLICQ`. -/
@[simp, grind =]
theorem BoxEqProblem.hasMixedTrialLICQ_self_iff (P : BoxEqProblem n m)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.HasMixedTrialLICQ xBar xBar ↔ P.toNonlinearProgram.HasLICQ xBar :=
  (P.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero xBar).symm

/-- Global continuity of equality constraints and their gradients under
`HasBoundedConstraintHessian`. -/
theorem BoxEqProblem.HasBoundedConstraintHessian.continuous_gradient
    (hHc : P.HasBoundedConstraintHessian Hc) :
    (∀ j : Fin m, Continuous (fun x ↦ ∇ (fun z ↦ P.c z j) x)) ∧
      (∀ j : Fin m, Continuous (fun x ↦ P.c x j)) := by
  obtain ⟨_, hdiff1, hdiff2, _⟩ := (BoxEqProblem.hasBoundedConstraintHessian_iff P Hc).1 hHc
  refine ⟨fun j ↦ ?_, fun j ↦ (hdiff1 j).continuous⟩
  refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hdiff2 j).continuous).congr fun x ↦ ?_
  exact (LinearIsometryEquiv.symm_apply_eq _).2 (hdiff1 j x).hasGradientAt.hasFDerivAt.fderiv

/-- Finite-dimensional multiplier-boundedness compactness theorem under `HasMixedTrialLICQ` at
accumulation pairs of `(x k, y k)`. -/
theorem exists_multiplier_bound_of_hasMixedTrialLICQ {x y g : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → Fin m → ℝ} {zetaL zetaU : ℕ → EuclideanSpace ℝ (Fin n)} {sign : ℕ → ℝ} {G : ℝ}
    (hx : ∀ k, x k ∈ zeroBox P.xUpper) (hy : ∀ k, y k ∈ zeroBox P.xUpper) (hg : ∀ k, ‖g k‖ ≤ G)
    (hsign : ∀ k, |sign k| = 1) (hL : ∀ k i, y k i ≠ 0 → zetaL k i = 0)
    (hU : ∀ k i, P.xUpper i - y k i ≠ 0 → zetaU k i = 0)
    (hstat : ∀ k, g k = sign k • (∑ j : Fin m, lam k j • ∇ (fun z ↦ P.c z j) (x k)) +
      zetaL k - zetaU k) (hgrad : ∀ j : Fin m, Continuous (fun z ↦ ∇ (fun w ↦ P.c w j) z))
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (x k, y k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    ∃ M ≥ 0, ∀ k : ℕ, ‖lam k‖ ≤ M ∧ ‖zetaL k‖ ≤ M ∧ ‖zetaU k‖ ≤ M := by
  classical
  let μ : ℕ → ℝ := fun k ↦ ‖lam k‖ + ‖zetaL k‖ + ‖zetaU k‖
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k ↦ by dsimp [μ]; positivity
  by_contra hnot_bdd
  obtain ⟨φ, hφ_strict, hμ_φ_ge⟩ := extraction_forall_of_frequently
    (P := fun r k ↦ (r : ℝ) + 1 ≤ μ k) fun r ↦ frequently_atTop.2 fun N ↦ by
      by_contra hno; push Not at hno; let B : ℝ := (∑ j ∈ Finset.range N, μ j) + (r : ℝ) + 1
      have hall : ∀ k, μ k ≤ B := fun k ↦ if hk : k < N then
        (Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_range.2 hk)).trans
          (by dsimp [B]; linarith)
        else (hno k (not_lt.1 hk)).le.trans
          (by dsimp [B]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) ↦ hμ_nn j])
      exact hnot_bdd ⟨B, by dsimp [B]; positivity, fun k ↦ by
        have hk := hall k; dsimp [μ] at hk
        exact ⟨by linarith [norm_nonneg (zetaL k), norm_nonneg (zetaU k)],
          by linarith [norm_nonneg (lam k), norm_nonneg (zetaU k)],
          by linarith [norm_nonneg (lam k), norm_nonneg (zetaL k)]⟩⟩
  have hμ_φ_pos : ∀ r : ℕ, 0 < μ (φ r) := fun r ↦ by linarith [hμ_φ_ge r]
  let lamN : ℕ → Fin m → ℝ := fun r ↦ (μ (φ r))⁻¹ • (sign (φ r) • lam (φ r))
  let zLN : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ (μ (φ r))⁻¹ • zetaL (φ r)
  let zUN : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ (μ (φ r))⁻¹ • zetaU (φ r)
  have hnorm1 : ∀ r : ℕ, ‖lamN r‖ + ‖zLN r‖ + ‖zUN r‖ = 1 := fun r ↦ by
    simp only [lamN, zLN, zUN, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hμ_φ_pos r),
      hsign (φ r), one_mul, ← mul_add]; exact inv_mul_cancel₀ (hμ_φ_pos r).ne'
  let R : ℝ := max (∑ i : Fin n, |P.xUpper i|) 1
  obtain ⟨⟨xBar, yBar, lamBar, zLBar, zUBar⟩, ψ, hψ_strict, htend⟩ := exists_subseq_of_norm_le
    (u := fun r ↦ (x (φ r), y (φ r), lamN r, zLN r, zUN r)) (R := R) fun r ↦ by
      simp only [Prod.norm_def, max_le_iff]; have hR1 : 1 ≤ R := le_max_right _ 1
      exact ⟨(norm_le_sum_xUpper_of_mem_zeroBox (hx (φ r))).trans (le_max_left _ 1),
        (norm_le_sum_xUpper_of_mem_zeroBox (hy (φ r))).trans (le_max_left _ 1),
        by linarith [hnorm1 r, norm_nonneg (zLN r), norm_nonneg (zUN r)],
        by linarith [hnorm1 r, norm_nonneg (lamN r), norm_nonneg (zUN r)],
        by linarith [hnorm1 r, norm_nonneg (lamN r), norm_nonneg (zLN r)]⟩
  simp only [Function.comp_def, Prod.tendsto_iff] at htend
  rcases htend with ⟨hx_t, hy_t, hlam_t, hzL_t, hzU_t⟩
  have hxy_cl := mapClusterPt_of_strictMono_tendsto (hφ_strict.comp hψ_strict)
    (show Tendsto ((fun k ↦ (x k, y k)) ∘ (φ ∘ ψ)) atTop (𝓝 (xBar, yBar)) from
      hx_t.prodMk_nhds hy_t)
  have hnorm_lim : ‖lamBar‖ + ‖zLBar‖ + ‖zUBar‖ = 1 := tendsto_nhds_unique
    (((hlam_t.norm.add hzL_t.norm).add hzU_t.norm).congr fun s ↦ hnorm1 (ψ s)) tendsto_const_nhds
  have hzL_supp : ∀ i, yBar i ≠ 0 → zLBar i = 0 := fun i hyi ↦ eq_zero_of_tendsto_eventually_zero
    (tendsto_coord hzL_t i) (((tendsto_coord hy_t i).eventually_ne hyi).mono
      fun s hs ↦ by simp [zLN, hL (φ (ψ s)) i hs])
  have hzU_supp : ∀ i, P.xUpper i - yBar i ≠ 0 → zUBar i = 0 := fun i hyi ↦
    eq_zero_of_tendsto_eventually_zero (tendsto_coord hzU_t i)
      ((((tendsto_const_nhds (x := P.xUpper i)).sub (tendsto_coord hy_t i)).eventually_ne
        hyi).mono fun s hs ↦ by simp [zUN, hU (φ (ψ s)) i hs])
  have hμ_τ : Tendsto (fun s ↦ μ (φ (ψ s))) atTop atTop := tendsto_atTop_mono
    (fun s ↦ by dsimp [Function.comp_def]; linarith [hμ_φ_ge (ψ s)])
    (tendsto_natCast_atTop_atTop.comp hψ_strict.tendsto_atTop)
  have h0_g : Tendsto (fun s ↦ (μ (φ (ψ s)))⁻¹ * max G 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hμ_τ).mul_const (max G 0)
  have hg_zero : Tendsto (fun s ↦ (μ (φ (ψ s)))⁻¹ • g (φ (ψ s))) atTop (𝓝 0) := squeeze_zero_norm
    (fun s ↦ by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hμ_φ_pos (ψ s))]
                exact mul_le_mul_of_nonneg_left ((hg (φ (ψ s))).trans (le_max_left G 0))
                  (inv_nonneg.2 (hμ_φ_pos (ψ s)).le)) h0_g
  have hrhs_t := ((tendsto_sum_finset Finset.univ fun j _ ↦
    (((continuous_apply j).tendsto _).comp hlam_t).smul
      ((hgrad j).tendsto _ |>.comp hx_t)).add hzL_t).sub hzU_t
  have hscaled : ∀ s, (μ (φ (ψ s)))⁻¹ • g (φ (ψ s)) =
      (∑ j, lamN (ψ s) j • ∇ (fun z ↦ P.c z j) (x (φ (ψ s)))) + zLN (ψ s) - zUN (ψ s) := by
    intro s; rw [hstat (φ (ψ s)), smul_sub, smul_add, smul_smul, Finset.smul_sum]
    simp only [lamN, zLN, zUN, Pi.smul_apply, smul_eq_mul, smul_smul]
  obtain ⟨rfl, rfl, rfl⟩ := (hlicq xBar yBar hxy_cl) lamBar zLBar zUBar hzL_supp hzU_supp
    (tendsto_nhds_unique (hrhs_t.congr fun s ↦ (hscaled s).symm) hg_zero); simp at hnorm_lim

private lemma bundleRun_kkt_bound_data (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) :
    ∃ G : ℝ, ∀ k : ℕ, ‖tr.g k + tr.α k • tr.d k‖ ≤ G ∧
      (∀ i, (tr.x k + tr.d k) i ≠ 0 → tr.zetaL k i = 0) ∧
      (∀ i, P.xUpper i - (tr.x k + tr.d k) i ≠ 0 → tr.zetaU k i = 0) ∧
      tr.g k + tr.α k • tr.d k = (1 : ℝ) • ∑ j, tr.lam k j • ∇ (fun z ↦ P.c z j) (tr.x k)
        + tr.zetaL k - tr.zetaU k := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨αBar, hαBar_pos, hα_bdd⟩ := hrun.exists_upperBound_α huc2
  have hloc := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.2.1
  let R := ∑ i : Fin n, |P.xUpper i|; refine ⟨(L : ℝ) + αBar * (2 * R), fun k ↦ ?_⟩
  obtain ⟨hgk, hα_pos, _, hkkt, _, _, _, _⟩ := hstep k
  rw [isBundleSubproblemKKT_iff] at hkkt
  have hdk_le : ‖tr.d k‖ ≤ 2 * R := by
    have hsub := norm_sub_le (tr.x k + tr.d k) (tr.x k); rw [add_sub_cancel_left] at hsub
    linarith [norm_le_sum_xUpper_of_mem_zeroBox (hrun.add_d_mem_zeroBox k),
      norm_le_sum_xUpper_of_mem_zeroBox (hrun.x_mem_zeroBox k)]
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, by rw [one_smul, ← sub_eq_zero, ← hkkt.1]; abel⟩
  · exact (norm_add_le _ _).trans (add_le_add
      ((hloc (tr.x k) (hrun.x_mem_zeroBox k)).norm_le_of_mem_clarkeGradSubdiff hgk)
      (by rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact mul_le_mul (hα_bdd k).2 hdk_le (norm_nonneg _) hαBar_pos.le))
  · exact (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right fun h0 ↦
      hi (by rw [PiLp.add_apply]; linarith)
  · exact (mul_eq_zero.1 (hkkt.2.1 i)).resolve_right fun h0 ↦
      hi (by rw [PiLp.add_apply]; linarith)

/-- Uniform multiplier and penalty boundedness and convergence of `tr.θ` under `HasMixedTrialLICQ`
at every accumulation pair of `(tr.x k, tr.x k + tr.d k)`. -/
theorem IsBundleRun.bounded_multipliers_of_hasMixedTrialLICQ (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    ∃ (Λ ζLBar ζUBar θBar : ℝ), 0 ≤ Λ ∧ 0 ≤ ζLBar ∧ 0 ≤ ζUBar ∧ 0 < θBar ∧
      (∀ k : ℕ, ‖tr.lam k‖ ≤ Λ ∧ ‖tr.zetaL k‖ ≤ ζLBar ∧ ‖tr.zetaU k‖ ≤ ζUBar ∧ tr.θ k ≤ θBar) ∧
      ∃ θLim : ℝ, Tendsto tr.θ atTop (𝓝 θLim) := by
  obtain ⟨G, hdata⟩ := bundleRun_kkt_bound_data hrun huc2
  obtain ⟨M, hM0, hM⟩ := exists_multiplier_bound_of_hasMixedTrialLICQ hrun.x_mem_zeroBox
    hrun.add_d_mem_zeroBox (fun k ↦ (hdata k).1) (fun _ ↦ by simp) (fun k i ↦ (hdata k).2.1 i)
    (fun k i ↦ (hdata k).2.2.1 i) (fun k ↦ (hdata k).2.2.2) hHc.continuous_gradient.1 hlicq
  obtain ⟨θBar, hθBar_pos, hθ_le, θLim, hθ_tend⟩ :=
    hrun.exists_upperBound_and_tendsto_θ ⟨M, hM0, fun k ↦ (hM k).1⟩
  exact ⟨M, M, M, θBar, hM0, hM0, hM0, hθBar_pos,
    fun k ↦ ⟨(hM k).1, (hM k).2.1, (hM k).2.2, hθ_le k⟩, θLim, hθ_tend⟩

/-- Step-norm vanishing via summation by parts: under `IsUpperC2OnBox`,
`HasBoundedConstraintHessian`, and bounded `tr.lam`, `‖tr.d k‖ → 0` as `k → ∞`. -/
theorem IsBundleRun.tendsto_norm_d_zero_of_bdd_lam (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) (hHc : P.HasBoundedConstraintHessian Hc)
    (hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ) : Tendsto (fun k ↦ ‖tr.d k‖) atTop (𝓝 0) := by
  obtain ⟨_, hθ0, hx0, _⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨k₀, hk₀⟩ := hrun.exists_eventually_const_α huc2
  obtain ⟨cϕ, hcϕ_pos, hcϕ⟩ := hrun.exists_merit_decrease_rate_of_bdd_lam hHc hΛ
  obtain ⟨θBar, _, hθ_le, _⟩ := hrun.exists_upperBound_and_tendsto_θ hΛ
  have hcont_c : Continuous fun x ↦ PaperLib.Matrix.vecL1Norm (P.c x) := by
    rw [funext PaperLib.Matrix.vecL1Norm_def]; have := hHc.continuous_gradient.2; fun_prop
  obtain ⟨xMax, _, hc_max⟩ := (isCompact_zeroBox P.xUpper).exists_isMaxOn ⟨tr.x 0, hx0⟩
    hcont_c.continuousOn
  let Cc := PaperLib.Matrix.vecL1Norm (P.c xMax); let R := ∑ i : Fin n, |P.xUpper i|
  let rLow := P.r (tr.x 0) - (L : ℝ) * (2 * R)
  have hCc_ub : ∀ k, PaperLib.Matrix.vecL1Norm (P.c (tr.x k)) ≤ Cc := fun k ↦
    hc_max (hrun.x_mem_zeroBox k)
  let Φ : ℕ → ℝ := fun k ↦ P.r (tr.x k) + tr.θ (k + 1) * PaperLib.Matrix.vecL1Norm (P.c (tr.x k))
  have hΦ_lb : ∀ k, rLow ≤ Φ k := fun k ↦ by
    have hd := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.1.dist_le_mul
      (tr.x k) (hrun.x_mem_zeroBox k) (tr.x 0) hx0; rw [Real.dist_eq, dist_eq_norm] at hd
    have hmul := mul_le_mul_of_nonneg_left ((norm_sub_le (tr.x k) (tr.x 0)).trans (by
      linarith [norm_le_sum_xUpper_of_mem_zeroBox (hrun.x_mem_zeroBox k),
        norm_le_sum_xUpper_of_mem_zeroBox hx0] : ‖tr.x k‖ + ‖tr.x 0‖ ≤ 2 * R))
      (NNReal.coe_nonneg L)
    dsimp only [rLow, Φ]; linarith [(abs_le.1 hd).1,
      mul_nonneg (hθ0.trans (hrun.monotone_θ (Nat.zero_le (k + 1))))
        (PaperLib.Matrix.vecL1Norm_nonneg (P.c (tr.x k)))]
  have hstep_le : ∀ i, cϕ * ‖tr.d (k₀ + i)‖ ^ 2 ≤ (Φ (k₀ + i) - Φ (k₀ + (i + 1))) +
      (tr.θ (k₀ + (i + 1) + 1) - tr.θ (k₀ + i + 1)) * Cc := fun i ↦ by
    have hdec := (hcϕ (k₀ + i) (hk₀ (k₀ + i) (Nat.le_add_right k₀ i)).2).le
    have hpen_le := mul_le_mul_of_nonneg_left (hCc_ub (k₀ + i + 1))
      (sub_nonneg.2 (hrun.monotone_θ (by omega : k₀ + i + 1 ≤ k₀ + (i + 1) + 1)))
    rw [bundleL1Merit_apply, bundleL1Merit_apply] at hdec
    dsimp only [Φ] at *; simp only [Nat.add_assoc] at *; linarith
  let B := (Φ k₀ - rLow) + (θBar - tr.θ (k₀ + 1)) * Cc
  have hsum_bdd : ∀ N, ∑ i ∈ Finset.range N, ‖tr.d (k₀ + i)‖ ^ 2 ≤ B / cϕ := fun N ↦ by
    have htel : ∑ i ∈ Finset.range N, ((Φ (k₀ + i) - Φ (k₀ + (i + 1))) +
        (tr.θ (k₀ + (i + 1) + 1) - tr.θ (k₀ + i + 1)) * Cc) =
        (Φ k₀ - Φ (k₀ + N)) + (tr.θ (k₀ + N + 1) - tr.θ (k₀ + 1)) * Cc := Nat.rec (by simp)
      (fun N ih ↦ by rw [Finset.sum_range_succ, ih]; simp only [Nat.add_assoc]; ring) N
    rw [le_div_iff₀ hcϕ_pos, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ hstep_le i).trans (htel.le.trans (by
      dsimp [B]; linarith [hΦ_lb (k₀ + N), mul_le_mul_of_nonneg_right
        (sub_le_sub_right (hθ_le (k₀ + N + 1)) (tr.θ (k₀ + 1)))
        ((PaperLib.Matrix.vecL1Norm_nonneg (P.c (tr.x 0))).trans (hCc_ub 0))]))
  have hsq0 : Tendsto (fun k ↦ ‖tr.d k‖ ^ 2) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat k₀).1
    (by simpa [Nat.add_comm] using
      (summable_of_sum_range_le (fun i ↦ sq_nonneg _) hsum_bdd).tendsto_atTop_zero)
  simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq0).congr
    fun k ↦ Real.sqrt_sq (norm_nonneg (tr.d k))

/-- Existence of at least one accumulation point `xBar ∈ zeroBox P.xUpper` of `tr.x`. -/
theorem IsBundleRun.exists_mapClusterPt_x (hrun : IsBundleRun P cfg tr) :
    ∃ xBar ∈ zeroBox P.xUpper, MapClusterPt xBar atTop tr.x := by
  obtain ⟨xBar, hxBar_mem, φ, hφ_strict, htend⟩ :=
    (isCompact_zeroBox P.xUpper).tendsto_subseq hrun.x_mem_zeroBox
  exact ⟨xBar, hxBar_mem, mapClusterPt_of_strictMono_tendsto hφ_strict htend⟩

/-- Global Clarke KKT convergence under bounded `tr.lam` and ordinary `HasLICQ` at accumulation
points of `tr.x`. -/
theorem IsBundleRun.isClarkeKKTPoint_of_bdd_lam_hasLICQ (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) (hHc : P.HasBoundedConstraintHessian Hc)
    (hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ)
    (hlicq : ∀ xBar, MapClusterPt xBar atTop tr.x → P.toNonlinearProgram.HasLICQ xBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
      P.IsClarkeKKTPoint xBar ∧
        ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
            P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  obtain ⟨_, _, _, hstep⟩ := isBundleRun_def P cfg tr ▸ hrun
  obtain ⟨x₀, _, hx₀⟩ := hrun.exists_mapClusterPt_x
  have hd_zero := hrun.tendsto_norm_d_zero_of_bdd_lam huc2 hHc hΛ
  refine ⟨⟨x₀, hx₀⟩, fun xBar hxcl ↦ ?_⟩; obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hxcl.tendsto_subseq
  have hd_φ₀ := (tendsto_zero_iff_norm_tendsto_zero.2 hd_zero).comp hφ₀_strict.tendsto_atTop
  have hxy0 : Tendsto (fun s ↦ (tr.x (φ₀ s), tr.x (φ₀ s) + tr.d (φ₀ s)))
      atTop (𝓝 (xBar, xBar)) := by simpa using hx_φ₀.prodMk_nhds (hx_φ₀.add hd_φ₀)
  obtain ⟨G, hdata⟩ := bundleRun_kkt_bound_data hrun huc2
  have hlicq_sub : ∀ x' y',
      MapClusterPt (x', y') atTop (fun s ↦ (tr.x (φ₀ s), tr.x (φ₀ s) + tr.d (φ₀ s))) →
        P.HasMixedTrialLICQ x' y' := fun x' y' hcl' ↦ by
    obtain ⟨hx', hy'⟩ := Prod.mk.inj (eq_of_nhds_neBot (NeBot.mono hcl' (inf_le_inf_left _ hxy0)))
    exact hx' ▸ hy' ▸ (P.hasMixedTrialLICQ_self_iff xBar).2 (hlicq xBar hxcl)
  obtain ⟨M, _, hM⟩ := exists_multiplier_bound_of_hasMixedTrialLICQ
    (fun s ↦ hrun.x_mem_zeroBox (φ₀ s)) (fun s ↦ hrun.add_d_mem_zeroBox (φ₀ s))
    (fun s ↦ (hdata (φ₀ s)).1) (fun _ ↦ by simp) (fun s i ↦ (hdata (φ₀ s)).2.1 i)
    (fun s i ↦ (hdata (φ₀ s)).2.2.1 i) (fun s ↦ (hdata (φ₀ s)).2.2.2)
    hHc.continuous_gradient.1 hlicq_sub
  have hloc := ((isUpperC2OnBox_iff P.xUpper C L P.r).1 huc2).2.2.1
  obtain ⟨⟨gBar, lamLim, zetaLBar, zetaUBar⟩, ψ, hψ_strict, htup⟩ := exists_subseq_of_norm_le
    (u := fun s ↦ (tr.g (φ₀ s), tr.lam (φ₀ s), tr.zetaL (φ₀ s), tr.zetaU (φ₀ s)))
    (R := max (L : ℝ) M) fun s ↦ by
      simp only [Prod.norm_def, max_le_iff]
      exact ⟨((hloc _ (hrun.x_mem_zeroBox (φ₀ s))).norm_le_of_mem_clarkeGradSubdiff
        (hstep (φ₀ s)).1).trans (le_max_left _ _), (hM s).1.trans (le_max_right _ _),
        (hM s).2.1.trans (le_max_right _ _), (hM s).2.2.trans (le_max_right _ _)⟩
  simp only [Function.comp_def, Prod.tendsto_iff] at htup
  rcases htup with ⟨hg_φ, hlam_φ, hzL_φ, hzU_φ⟩
  let φ : ℕ → ℕ := φ₀ ∘ ψ
  have hkkt_s := fun s ↦ (isBundleSubproblemKKT_iff P _ _ _ _ _ _ _).1 (hstep (φ s)).2.2.2.1
  have hx_φ : Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) := hx_φ₀.comp hψ_strict.tendsto_atTop
  have hd_φ : Tendsto (tr.d ∘ φ) atTop (𝓝 0) := hd_φ₀.comp hψ_strict.tendsto_atTop
  have hxBar_mem : xBar ∈ zeroBox P.xUpper := (isClosed_zeroBox P.xUpper).mem_of_tendsto hx_φ
    (Eventually.of_forall fun s ↦ hrun.x_mem_zeroBox (φ s))
  have hgBar_mem : gBar ∈ clarkeGradSubdiff P.r xBar := mem_clarkeGradSubdiff_of_tendsto
    ⟨(L : ℝ), hloc xBar hxBar_mem⟩ hx_φ hg_φ (Eventually.of_forall fun s ↦ (hstep (φ s)).1)
  obtain ⟨αBar, _, hα_bdd⟩ := hrun.exists_upperBound_α huc2
  have h0_αd : Tendsto (fun s ↦ αBar * ‖tr.d (φ s)‖) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hd_φ).const_mul αBar
  have hαd_zero : Tendsto (fun s ↦ tr.α (φ s) • tr.d (φ s)) atTop (𝓝 0) := squeeze_zero_norm
    (fun s ↦ by rw [norm_smul, Real.norm_of_nonneg (hstep (φ s)).2.1.le]
                exact mul_le_mul_of_nonneg_right (hα_bdd (φ s)).2 (norm_nonneg _)) h0_αd
  have hc_zero : ∀ j : Fin m, P.c xBar j = 0 := fun j ↦ by
    simpa using eq_zero_of_tendsto_eventually_zero
      (((hHc.continuous_gradient.2 j).tendsto _ |>.comp hx_φ).add
        (((hHc.continuous_gradient.1 j).tendsto _ |>.comp hx_φ).inner hd_φ))
      (Eventually.of_forall fun s ↦ (hkkt_s s).2.2.2.2.2 j)
  have hkkt_bar : P.IsClarkeKKTAt xBar (-lamLim) zetaLBar zetaUBar := by
    rw [BoxEqProblem.isClarkeKKTAt_iff]; refine ⟨⟨gBar, hgBar_mem, ?_⟩, fun i ↦ ?_, fun i ↦ ?_,
      hc_zero, fun j ↦ by simp [hc_zero j], fun i ↦ ?_⟩
    · have hlhs_t := (((hg_φ.add hαd_zero).sub (tendsto_sum_finset Finset.univ fun j _ ↦
        (((continuous_apply j).tendsto _).comp hlam_φ).smul
          ((hHc.continuous_gradient.1 j).tendsto _ |>.comp hx_φ))).sub hzL_φ).add hzU_φ
      simpa [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc] using
        eq_zero_of_tendsto_eventually_zero hlhs_t (Eventually.of_forall fun s ↦ (hkkt_s s).1)
    · simpa [sub_neg_eq_add, sub_eq_add_neg, add_comm] using eq_zero_of_tendsto_eventually_zero
        ((tendsto_coord hzU_φ i).mul ((tendsto_coord hd_φ i).sub
          ((tendsto_const_nhds (x := P.xUpper i)).sub (tendsto_coord hx_φ i))))
        (Eventually.of_forall fun s ↦ (hkkt_s s).2.1 i)
    · simpa using eq_zero_of_tendsto_eventually_zero ((tendsto_coord hzL_φ i).mul
        ((tendsto_coord hd_φ i).sub (tendsto_coord hx_φ i).neg))
        (Eventually.of_forall fun s ↦ (hkkt_s s).2.2.1 i)
    · exact ⟨ge_of_tendsto' (tendsto_coord hzL_φ i) fun s ↦ ((hkkt_s s).2.2.2.2.1 i).1,
        ge_of_tendsto' (tendsto_coord hzU_φ i) fun s ↦ ((hkkt_s s).2.2.2.2.1 i).2.1,
        sub_nonneg.2 (hxBar_mem i).2, (hxBar_mem i).1⟩
  exact ⟨(P.isClarkeKKTPoint_iff xBar).2 ⟨-lamLim, zetaLBar, zetaUBar, hkkt_bar⟩, φ, -lamLim,
    zetaLBar, zetaUBar, hφ₀_strict.comp hψ_strict, hx_φ, hkkt_bar⟩

/-- Global Clarke KKT convergence under `HasMixedTrialLICQ` at every accumulation pair of
`(tr.x k, tr.x k + tr.d k)`. -/
theorem IsBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ (hrun : IsBundleRun P cfg tr)
    (huc2 : IsUpperC2OnBox P.xUpper C L P.r) (hHc : P.HasBoundedConstraintHessian Hc)
    (hlicq : ∀ xBar yBar, MapClusterPt (xBar, yBar) atTop (fun k ↦ (tr.x k, tr.x k + tr.d k)) →
      P.HasMixedTrialLICQ xBar yBar) :
    (∃ xBar, MapClusterPt xBar atTop tr.x) ∧ ∀ xBar, MapClusterPt xBar atTop tr.x →
      P.IsClarkeKKTPoint xBar ∧
        ∃ (φ : ℕ → ℕ) (lamBar : Fin m → ℝ) (zetaLBar zetaUBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ ∧ Tendsto (tr.x ∘ φ) atTop (𝓝 xBar) ∧
            P.IsClarkeKKTAt xBar lamBar zetaLBar zetaUBar := by
  obtain ⟨Λ, _, _, _, hΛ0, _, _, _, hbdd, _⟩ :=
    hrun.bounded_multipliers_of_hasMixedTrialLICQ huc2 hHc hlicq
  have hΛ : ∃ Λ ≥ 0, ∀ k : ℕ, ‖tr.lam k‖ ≤ Λ := ⟨Λ, hΛ0, fun k ↦ (hbdd k).1⟩
  have hd_zero := hrun.tendsto_norm_d_zero_of_bdd_lam huc2 hHc hΛ
  refine hrun.isClarkeKKTPoint_of_bdd_lam_hasLICQ huc2 hHc hΛ fun xBar hxcl ↦ ?_
  obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hxcl.tendsto_subseq
  have hd_φ₀ := (tendsto_zero_iff_norm_tendsto_zero.2 hd_zero).comp hφ₀_strict.tendsto_atTop
  have hxy_φ₀ : Tendsto ((fun k ↦ (tr.x k, tr.x k + tr.d k)) ∘ φ₀) atTop (𝓝 (xBar, xBar)) := by
    simpa [Function.comp_def] using hx_φ₀.prodMk_nhds (hx_φ₀.add hd_φ₀)
  exact (P.hasMixedTrialLICQ_self_iff xBar).1
    (hlicq xBar xBar (mapClusterPt_of_strictMono_tendsto hφ₀_strict hxy_φ₀))

end Papers.arxiv_2204_09631
