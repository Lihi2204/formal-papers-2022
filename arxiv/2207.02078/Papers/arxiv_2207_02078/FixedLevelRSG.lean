module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.SubgradientMethod

/-!
# Fixed-Level Restarted Subgradient Convergence and Complexity

Fixed-level Restarted Subgradient (RSG) convergence theory and complexity bounds for McMeel and
Parpas (`arXiv:2207.02078v1`, Section 4.1 and Appendix A.2; accompanying counterexamples appear in
`Papers.arxiv_2207_02078.FixedLevelCounterexamples`):

1. **1-indexed stochastic RSG loop (`rsgFixedLoopOneIdx`)**: stage recursion matching
   Algorithm 1 (`alg::subroutine`, `sgAvgOneIdx`) and Algorithm 2 (`alg::subroutineRSG`).
2. **Deterministic fixed-level and varying-domain RSG convergence**: `det_rsg_fixed_loop_stage_le`,
   `subgradient_fixed_level_det` (`V = 0` specialization of `theorem::subgradientfixed` with
   `t ≥ α ^ 2 * G ^ 2 / ρ ^ 2`), and `det_rsg_seq_loop_stage_le` (for nested varying domains
   with `t ≥ 4 * α ^ 2 * G ^ 2 / ρ ^ 2`).
3. **Stochastic fixed-level RSG convergence**: the un-enlarged single-stage bound
   `subgradient_fixed_level_stoch_oneStage` (`K ≤ 1`, `t ≥ α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`) and the
   multi-stage global-`ε₀` repair `subgradient_fixed_level_stoch_repaired`
   (`t ≥ 2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε)` under Assumption 1).
4. **Complexity bounds (`cor::FixedLevelGen`)**: `BEps_pos_of_nonempty_levelSet`,
   `fixed_level_complexity_det`, `fixed_level_complexity_stoch_repaired`, and asymptotic
   `Asymptotics.IsBigO` complexity `fixed_level_complexity_bigO`.

## Main declarations

- `Papers.arxiv_2207_02078.rsgFixedLoopOneIdx`,
  `Papers.arxiv_2207_02078.det_rsg_fixed_loop_stage_le`,
  `Papers.arxiv_2207_02078.subgradient_fixed_level_det`,
  `Papers.arxiv_2207_02078.det_rsg_seq_loop_stage_le`,
  `Papers.arxiv_2207_02078.subgradient_fixed_level_stoch_oneStage`,
  `Papers.arxiv_2207_02078.subgradient_fixed_level_stoch_repaired`,
  `Papers.arxiv_2207_02078.BEps_pos_of_nonempty_levelSet`,
  `Papers.arxiv_2207_02078.fixed_level_complexity_det`,
  `Papers.arxiv_2207_02078.fixed_level_complexity_stoch_repaired`,
  `Papers.arxiv_2207_02078.fixed_level_complexity_bigO`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 3: `rsgFixedLoopOneIdx`.
- Section 4.1 (`\label{theorem::subgradientfixed}`, lines 364–366) & Appendix A.2 (lines 760–802):
  `det_rsg_fixed_loop_stage_le`, `subgradient_fixed_level_det`, `det_rsg_seq_loop_stage_le`,
  `subgradient_fixed_level_stoch_oneStage`, `subgradient_fixed_level_stoch_repaired`.
- Section 4.1 (`\label{cor::FixedLevelGen}`, lines 379–381): `BEps_pos_of_nonempty_levelSet`,
  `fixed_level_complexity_det`, `fixed_level_complexity_stoch_repaired`,
  `fixed_level_complexity_bigO`.

## Formalization Notes

- Section 4.1 (`\label{theorem::subgradientfixed}`, lines 364–366; `\label{cor::FixedLevelGen}`,
  lines 379–381) & Appendix A.2 (lines 781–790): in the multi-stage stochastic regime (`V > 0`,
  `K ≥ 2`), `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2` (and hence the `cor::FixedLevelGen` bound
  `⌈α ^ 2 * (G ^ 2 + V ^ 2) * B_ε ^ 2 / ε ^ 2⌉` analyzed asymptotically in
  `fixed_level_complexity_bigO`) fails `E[F(x_K) - F*] ≤ 2 * ε` for both 0-indexed and 1-indexed
  averaging because the proof omits conditioning on `x_{k-1} ∉ S_ε` and reverses Jensen's
  inequality (counterexamples in `FixedLevelCounterexamples`); additionally, line 789 drops a factor
  `1 / 2` and `cor::FixedLevelGen` writes `ε` vs `2 * ε` up to a constant factor. Sound theorems
  hold deterministically (`subgradient_fixed_level_det`, `fixed_level_complexity_det`), for `K ≤ 1`
  (`subgradient_fixed_level_stoch_oneStage`), and for arbitrary `K` when `t` scales by `2 * ε₀ / ε`
  under Assumption 1 (`subgradient_fixed_level_stoch_repaired`,
  `fixed_level_complexity_stoch_repaired`, `O(ε₀ * B_ε ^ 2 / ε ^ 3 * log_α (ε₀ / ε))`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_02078

section OneIdxRSGLoop

variable {H ΩProb : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- 1-indexed stochastic fixed-level RSG inner loop using `sgAvgOneIdx`, matching Algorithm 1
(`alg::subroutine`) and Algorithm 2 (`alg::subroutineRSG`). -/
noncomputable def rsgFixedLoopOneIdx (K_dom : Set H) (hne : K_dom.Nonempty)
    (hcomp : IsComplete K_dom) (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ)
    (gEst : ℕ → ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (t : ℕ) : ℕ → ΩProb → H
  | 0, ω => x₀ ω
  | k + 1, ω =>
      sgAvgOneIdx K_dom hne hcomp hconv (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k) t ω

theorem rsgFixedLoopOneIdx_def (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t : ℕ) :
    ∀ k ω, rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k ω =
      match k with
      | 0 => x₀ ω
      | k + 1 => sgAvgOneIdx K_dom hne hcomp hconv (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k) t ω
  | 0, _ => rfl
  | _ + 1, _ => rfl

@[simp]
theorem rsgFixedLoopOneIdx_zero (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t : ℕ) (ω : ΩProb) :
    rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t 0 ω = x₀ ω := rfl

@[simp]
theorem rsgFixedLoopOneIdx_succ (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t k : ℕ) (ω : ΩProb) :
    rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t (k + 1) ω =
      sgAvgOneIdx K_dom hne hcomp hconv (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k) t ω := rfl

theorem rsgFixedLoopOneIdx_mem {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    {x₀ : ΩProb → H} (hx₀ : ∀ ω, x₀ ω ∈ K_dom) (t : ℕ) :
    ∀ k ω, rsgFixedLoopOneIdx K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k ω ∈ K_dom
  | 0, ω => hx₀ ω
  | k + 1, ω => sgAvgOneIdx_mem hne hcomp hconv _ (gEst k)
      (rsgFixedLoopOneIdx_mem hne hcomp hconv α ε₀ G V gEst hx₀ t k) t ω

end OneIdxRSGLoop

section FixedLevelDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma det_stage_transfer {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G ε ρ M : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    {gSel : H → H} {w : H} {t k : ℕ} (hw : w ∈ K_dom)
    (hgap_bound : F w - optVal F K_dom ≤ M + ε) (ht_pos : 0 < t)
    (hdiv_le : (M / ρ) ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ)) ≤
      rsgStageBound ε₀ α (k + 1) / 2)
    (hg_sub : ∀ s < t, gSel (detSgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G 0 k) gSel w s) ∈
      subdiffOn F K_dom (detSgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G 0 k) gSel w s))
    (hg_norm : ∀ s < t, ‖gSel (detSgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G 0 k) gSel w s)‖ ≤ G) :
    F (detSgAvg K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G 0 k) gSel w t) - optVal F K_dom ≤
      rsgStageBound ε₀ α (k + 1) + ε := by
  have hclosed := hcomp.isClosed
  have hne_sub := nonempty_sublevelSet_of_optSet hopt hε.le
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  let p := closestInSublevel F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub w
  have hp_mem := closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub w
  have hη : 0 < rsgStepSize ε₀ α G 0 k := rsgStepSize_pos hε₀ (by linarith) (by positivity) k
  have hsg := det_const_step_sg_le hne hcomp hconvΩ hconv_sub hη ht_pos hw hp_mem.1 hg_sub hg_norm
  have hα_pos : 0 < α := by linarith
  have hε_k1_pos := rsgStageBound_pos hε₀ hα_pos (k + 1)
  have hG2_term : G ^ 2 * rsgStepSize ε₀ α G 0 k / 2 = rsgStageBound ε₀ α (k + 1) / 2 := by
    rw [rsgStepSize_def]
    have hG2 : G ^ 2 + 0 ^ 2 = G ^ 2 := by ring
    rw [hG2]; field_simp [hG.ne']
  by_cases hw_sub : w ∈ sublevelSet F K_dom ε
  · have hpw : p = w := closestInSublevel_eq_self hne_sub hclosed hF_cont.continuousOn hconv_sub
      hw_sub
    change F _ - F p ≤ _ + ‖w - p‖ ^ 2 / _ at hsg
    rw [hpw, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, hG2_term] at hsg
    linarith [hw_sub.2]
  · have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne_sub hclosed hF_cont.continuousOn
      hconv_sub hw hw_sub
    have hρ_rho : 0 < rhoEps F K_dom ε := hρ_pos.trans_le hρ_le
    have hdist_rho := norm_sub_closestInSublevel_le_div_rhoEps hopt hε hρ_rho hclosed hF_cont
      hF_conv hconvΩ hw
    change ‖w - p‖ ≤ (F w - F p) / rhoEps F K_dom ε at hdist_rho
    have hw_gt : ε < F w - optVal F K_dom := by
      by_contra hle; push Not at hle; exact hw_sub ⟨hw, hle⟩
    have hFwp_nn : 0 ≤ F w - F p := by linarith [hp_lvl.2]
    have hFwp_le : F w - F p ≤ M := by linarith [hp_lvl.2]
    have hdist_le : ‖w - p‖ ≤ M / ρ := by
      calc ‖w - p‖ ≤ (F w - F p) / rhoEps F K_dom ε := hdist_rho
        _ ≤ (F w - F p) / ρ := div_le_div_of_nonneg_left hFwp_nn hρ_pos hρ_le
        _ ≤ M / ρ := div_le_div_of_nonneg_right hFwp_le hρ_pos.le
    have hsq_le : ‖w - p‖ ^ 2 ≤ (M / ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
    have hden_pos : 0 < 2 * rsgStepSize ε₀ α G 0 k * (t : ℝ) := by positivity
    have hterm2 : ‖w - p‖ ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ)) ≤
        rsgStageBound ε₀ α (k + 1) / 2 :=
      (div_le_div_of_nonneg_right hsq_le hden_pos.le).trans hdiv_le
    linarith [hp_lvl.2]

private lemma det_div_le_stageBound {ε₀ α G ρ : ℝ} (hε₀ : 0 < ε₀) (hα : 1 < α) (hG : 0 < G)
    (hρ_pos : 0 < ρ) {c : ℝ} {t k : ℕ} (hc_pos : 0 < c)
    (ht : c ^ 2 * α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ)) :
    (c * rsgStageBound ε₀ α k / ρ) ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ)) ≤
      rsgStageBound ε₀ α (k + 1) / 2 := by
  have hα_pos : 0 < α := by linarith
  have hεk1_pos := rsgStageBound_pos hε₀ hα_pos (k + 1)
  have hη : 0 < rsgStepSize ε₀ α G 0 k := rsgStepSize_pos hε₀ hα_pos (by positivity) k
  have hden_ge : 2 * rsgStepSize ε₀ α G 0 k * (c ^ 2 * α ^ 2 * G ^ 2 / ρ ^ 2) ≤
      2 * rsgStepSize ε₀ α G 0 k * (t : ℝ) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have hlhs_pos : 0 < 2 * rsgStepSize ε₀ α G 0 k * (c ^ 2 * α ^ 2 * G ^ 2 / ρ ^ 2) := by
    positivity
  calc (c * rsgStageBound ε₀ α k / ρ) ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ))
      ≤ (c * rsgStageBound ε₀ α k / ρ) ^ 2 /
          (2 * rsgStepSize ε₀ α G 0 k * (c ^ 2 * α ^ 2 * G ^ 2 / ρ ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlhs_pos hden_ge
    _ = rsgStageBound ε₀ α (k + 1) / 2 := by
        rw [rsgStepSize_def, rsgStageBound_succ]
        have hG2 : G ^ 2 + 0 ^ 2 = G ^ 2 := by ring
        rw [hG2, rsgStageBound_def]
        field_simp [hG.ne', hρ_pos.ne', hα_pos.ne', hc_pos.ne', hε₀.ne']

/-- **Deterministic fixed-level RSG stage bound** (`V = 0` specialization of
`theorem::subgradientfixed`): for `t ≥ α ^ 2 * G ^ 2 / ρ ^ 2`, every stage `k ≤ K` satisfies
`F x_k - optVal F K_dom ≤ rsgStageBound ε₀ α k + ε`. -/
theorem det_rsg_fixed_loop_stage_le {K_dom : Set H} (hne : K_dom.Nonempty)
    (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    {gSel : H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_dom)
    (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    ∀ k ≤ rsgStages ε₀ α ε,
      F (detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t k) - optVal F K_dom ≤
        rsgStageBound ε₀ α k + ε := by
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  intro k hk
  induction k with
  | zero =>
    rw [detRsgFixedLoop_zero, rsgStageBound_zero]; linarith
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have hwk := detRsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G gSel hx₀ t k
    have hdiv := det_div_le_stageBound hε₀ hα hG hρ_pos (c := 1) one_pos
      (by simpa using ht) (k := k)
    rw [one_mul] at hdiv
    rw [detRsgFixedLoop_succ]
    exact det_stage_transfer hne hcomp hconvΩ hF_cont hF_conv hopt hα hε₀ hG hε hρ_pos hρ_le
      hwk ih' ht_pos hdiv
      (fun s _ ↦ hg_sub _ (detSgTrajectory_mem hne hcomp hconvΩ _ gSel hwk s))
      (fun s _ ↦ hg_norm _ (detSgTrajectory_mem hne hcomp hconvΩ _ gSel hwk s))

/-- **Deterministic fixed-level RSG convergence** (`V = 0` specialization of
`theorem::subgradientfixed`): after `K = rsgStages ε₀ α ε` stages of `t ≥ α ^ 2 * G ^ 2 / ρ ^ 2`
iterations each, the output satisfies `F x_K - optVal F K_dom ≤ 2 * ε`. -/
theorem subgradient_fixed_level_det {K_dom : Set H} (hne : K_dom.Nonempty)
    (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    {gSel : H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_dom)
    (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    F (detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t (rsgStages ε₀ α ε)) -
      optVal F K_dom ≤ 2 * ε := by
  have hk := det_rsg_fixed_loop_stage_le hne hcomp hconvΩ hF_cont hF_conv hopt hα hε₀ hG hε
    hρ_pos hρ_le hx₀ hx₀_bound ht hg_sub hg_norm (rsgStages ε₀ α ε) le_rfl
  linarith [rsgStageBound_rsgStages_le hε₀ hα hε]

/-- **Deterministic varying-domain RSG stage bound** (used in `mainresult_varying_inner`): when
`K_seq k ⊆ K_seq (k + 1)` with `optVal F (K_seq k) - optVal F (K_seq (k + 1)) ≤ ε₁ ≤ ε` and
`t ≥ 4 * α ^ 2 * G ^ 2 / ρ ^ 2`, every stage `k ≤ K` satisfies
`F x_k - optVal F (K_seq k) ≤ rsgStageBound ε₀ α k + ε + ε₁`, and for `k = j + 1` also
`F x_{j+1} - optVal F (K_seq j) ≤ rsgStageBound ε₀ α (j + 1) + ε`. -/
theorem det_rsg_seq_loop_stage_le {K_seq : ℕ → Set H} (hne : ∀ k, (K_seq k).Nonempty)
    (hcomp : ∀ k, IsComplete (K_seq k)) (hconv : ∀ k, Convex ℝ (K_seq k))
    (hmono : ∀ k, K_seq k ⊆ K_seq (k + 1)) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) {α ε₀ G ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hG : 0 < G) (hε : 0 < ε) (hρ_pos : 0 < ρ) (hε₁_nn : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ ε)
    (hopt : ∀ k < rsgStages ε₀ α ε, (optSet F (K_seq k)).Nonempty)
    (hρ_le : ∀ k < rsgStages ε₀ α ε, ρ ≤ rhoEps F (K_seq k) ε)
    (hgap : ∀ k < rsgStages ε₀ α ε, optVal F (K_seq k) - optVal F (K_seq (k + 1)) ≤ ε₁)
    {gSel : ℕ → H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_seq 0)
    (hx₀_bound : F x₀ - optVal F (K_seq 0) ≤ ε₀)
    (ht : 4 * α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ x ∈ K_seq k, gSel k x ∈ subdiffOn F (K_seq k) x)
    (hg_norm : ∀ k < rsgStages ε₀ α ε, ∀ x ∈ K_seq k, ‖gSel k x‖ ≤ G) :
    ∀ k ≤ rsgStages ε₀ α ε,
      (∀ j, k = j + 1 →
        F (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t (j + 1)) -
          optVal F (K_seq j) ≤ rsgStageBound ε₀ α (j + 1) + ε) ∧
      F (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k) - optVal F (K_seq k) ≤
        rsgStageBound ε₀ α k + ε + ε₁ := by
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ h ↦ absurd h (Nat.zero_ne_add_one _), ?_⟩
    rw [detRsgSeqLoop_zero, rsgStageBound_zero]; linarith
  | succ k ih =>
    have hk_lt : k < rsgStages ε₀ α ε := hk
    have ih' := (ih hk_lt.le).2
    have hwk := detRsgSeqLoop_mem hne hcomp hconv hmono α ε₀ G gSel hx₀ t k
    have hεk_gt : ε < rsgStageBound ε₀ α k := lt_rsgStageBound_of_lt_rsgStages hε₀ hα hε hk_lt
    have hgap_bound :
        F (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k) - optVal F (K_seq k) ≤
          2 * rsgStageBound ε₀ α k + ε := by linarith
    have ht' : (2 : ℝ) ^ 2 * α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ) := by linarith
    have hdiv := det_div_le_stageBound hε₀ hα hG hρ_pos (c := 2) (by norm_num) ht' (k := k)
    have hstep_prev :
        F (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t (k + 1)) - optVal F (K_seq k) ≤
          rsgStageBound ε₀ α (k + 1) + ε := by
      change F (detSgAvg (K_seq k) (hne k) (hcomp k) (hconv k) (rsgStepSize ε₀ α G 0 k) (gSel k)
        (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k) t) - optVal F (K_seq k) ≤
        rsgStageBound ε₀ α (k + 1) + ε
      exact det_stage_transfer (hne k) (hcomp k) (hconv k) hF_cont hF_conv (hopt k hk_lt)
        hα hε₀ hG hε hρ_pos (hρ_le k hk_lt) hwk hgap_bound ht_pos hdiv
        (fun s _ ↦ hg_sub k hk_lt _ (detSgTrajectory_mem (hne k) (hcomp k) (hconv k) _ _ hwk s))
        (fun s _ ↦ hg_norm k hk_lt _ (detSgTrajectory_mem (hne k) (hcomp k) (hconv k) _ _ hwk s))
    refine ⟨fun j hj ↦ ?_, by linarith [hgap k hk_lt]⟩
    have hjk : j = k := Nat.succ.inj hj.symm
    subst hjk; exact hstep_prev

end FixedLevelDet

section FixedLevelStoch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma closestInSublevel_dist_le {K_dom : Set H} {F : H → ℝ} {ε ρ B : ℝ}
    (hne_sub : (sublevelSet F K_dom ε).Nonempty) (hclosed : IsClosed K_dom)
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F) (hconvΩ : Convex ℝ K_dom)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    (hε : 0 < ε) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    {w : H} (hw : w ∈ K_dom) (hwB : F w - optVal F K_dom ≤ B) :
    let p := closestInSublevel F K_dom ε hne_sub hclosed hF_cont.continuousOn
      (hF_conv.subset (subset_univ K_dom) hconvΩ) w
    0 ≤ F w - F p ∧ F w - F p ≤ F w - optVal F K_dom ∧ ‖w - p‖ ≤ B / ρ := by
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  set p := closestInSublevel F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub w
  have hp_mem := closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub w
  have hopt_le_p : optVal F K_dom ≤ F p := optVal_le_of_mem hbdd hp_mem.1
  by_cases hw_sub : w ∈ sublevelSet F K_dom ε
  · have hpw : p = w := closestInSublevel_eq_self hne_sub hclosed hF_cont.continuousOn hconv_sub
      hw_sub
    have hB_nn : 0 ≤ B := (sub_nonneg.mpr (optVal_le_of_mem hbdd hw)).trans hwB
    refine ⟨by rw [hpw, sub_self], by rw [hpw, sub_self]; exact sub_nonneg.mpr (optVal_le_of_mem
      hbdd hw), ?_⟩
    rw [hpw, sub_self, norm_zero]
    exact div_nonneg hB_nn hρ_pos.le
  · have hp_lvl := mem_levelSet_closestInSublevel_of_notMem hne_sub hclosed hF_cont.continuousOn
      hconv_sub hw hw_sub
    have hgt : ε < F w - optVal F K_dom := by
      by_contra hle; push Not at hle; exact hw_sub ⟨hw, hle⟩
    have hFwp_nn : 0 ≤ F w - F p := by linarith [hp_lvl.2]
    have hdist := norm_sub_closestInSublevel_le_div_rhoEps hopt hε (hρ_pos.trans_le hρ_le) hclosed
      hF_cont hF_conv hconvΩ hw
    change ‖w - p‖ ≤ (F w - F p) / rhoEps F K_dom ε at hdist
    refine ⟨hFwp_nn, by linarith, ?_⟩
    calc ‖w - p‖ ≤ (F w - F p) / rhoEps F K_dom ε := hdist
      _ ≤ (F w - F p) / ρ := div_le_div_of_nonneg_left hFwp_nn hρ_pos hρ_le
      _ ≤ B / ρ := div_le_div_of_nonneg_right (by linarith) hρ_pos.le

/-- **Single-stage stochastic fixed-level RSG bound** (`K ≤ 1`): when `ε₀ ≤ α * ε` (so
`rsgStages ε₀ α ε ≤ 1`), `t ≥ α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2` guarantees `2 * ε`-optimality in
expectation without enlarging `t`. -/
theorem subgradient_fixed_level_stoch_oneStage {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2)
    (hε : 0 < ε) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    (hK_le : rsgStages ε₀ α ε ≤ 1)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_bound : ∀ ω, F (x₀ ω) - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2 ≤ (t : ℝ))
    (hg_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)]
      (fun ω ↦ gEst 0 s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω) ω))
    (hg_L2 : ∀ s < t, MemLp
      (fun ω ↦ gEst 0 s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω) ω) 2 P)
    (hg_sub : ∀ s < t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst 0 s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω') ω' | ℱ s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ
          (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω))
    (hg_mom : ∀ s < t,
      P[fun ω' ↦ ‖gEst 0 s (sgTrajectory K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω') ω'‖ ^ 2 | ℱ s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2)
    (hF_int : ∀ s < t, Integrable (fun ω ↦ F (sgTrajectory K_dom hne hcomp hconvΩ
      (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ s ω) - optVal F K_dom) P)
    (hFavg_int : Integrable (fun ω ↦ F (sgAvg K_dom hne hcomp hconvΩ
      (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ t ω) - optVal F K_dom) P) :
    ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
      (rsgStages ε₀ α ε) ω) - optVal F K_dom) ∂P ≤ 2 * ε := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK_le with hK0 | hK1
  · rw [hK0]
    have hε₀_le : ε₀ ≤ ε := by
      have h0 := rsgStageBound_rsgStages_le hε₀ hα hε
      rwa [hK0, rsgStageBound_zero] at h0
    have hF0_int : Integrable (fun ω ↦ F (x₀ ω) - optVal F K_dom) P := by
      have hmeas : StronglyMeasurable (fun ω ↦ F (x₀ ω) - optVal F K_dom) :=
        (hF_cont.comp_stronglyMeasurable (hx₀_meas.mono (ℱ.le 0))).sub stronglyMeasurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable ε₀ (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd (hx₀_mem ω)))]
      exact hx₀_bound ω
    have hmono := integral_mono hF0_int (integrable_const (2 * ε)) fun ω ↦ by
      linarith [hx₀_bound ω]
    simpa [integral_const] using hmono
  · rw [hK1]
    have hx0_eq : rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t 0 = x₀ :=
      funext fun _ ↦ rfl
    simp only [rsgFixedLoop_succ, hx0_eq]
    have hclosed := hcomp.isClosed
    have hne_sub := nonempty_sublevelSet_of_optSet hopt hε.le
    have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
    let xStar : ΩProb → H := fun ω ↦
      closestInSublevel F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (x₀ ω)
    have hxStar_mem : ∀ ω, xStar ω ∈ K_dom := fun ω ↦
      (closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (x₀ ω)).1
    have hxStar_meas : StronglyMeasurable[ℱ 0] xStar :=
      (GameTheory.continuous_hilbertProjection _ _ _ _).comp_stronglyMeasurable hx₀_meas
    have hxStar_bound : ∀ ω, F (xStar ω) - optVal F K_dom ≤ ε := fun ω ↦
      (closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (x₀ ω)).2
    have hdist_pt : ∀ ω, ‖x₀ ω - xStar ω‖ ≤ ε₀ / ρ := fun ω ↦
      (closestInSublevel_dist_le hne_sub hclosed hF_cont hF_conv hconvΩ hbdd hopt hε hρ_pos
        hρ_le (hx₀_mem ω) (hx₀_bound ω)).2.2
    have hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P :=
      MemLp.of_bound ((hx₀_meas.sub hxStar_meas).mono (ℱ.le 0)).aestronglyMeasurable (ε₀ / ρ)
        (Eventually.of_forall hdist_pt)
    have hFxStar_int : Integrable (fun ω ↦ F (xStar ω) - optVal F K_dom) P := by
      have hmeas : StronglyMeasurable (fun ω ↦ F (xStar ω) - optVal F K_dom) :=
        (hF_cont.comp_stronglyMeasurable (hxStar_meas.mono (ℱ.le 0))).sub stronglyMeasurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable ε (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd (hxStar_mem ω)))]
      exact hxStar_bound ω
    have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
    have hη : 0 < rsgStepSize ε₀ α G V 0 := rsgStepSize_pos hε₀ (by linarith) hGV 0
    have hsg := stoch_const_step_sg_integral_le hne hcomp hconvΩ hconv_sub hη ht_pos hx₀_mem
      hxStar_mem hx₀_meas hxStar_meas hx₀_L2 hg_meas hg_L2 hg_sub hg_mom
      (fun s hs ↦ (hF_int s hs |>.sub hFxStar_int).congr (Eventually.of_forall fun ω ↦ by
        rw [Pi.sub_apply, sub_sub_sub_cancel_right]))
      ((hFavg_int.sub hFxStar_int).congr (Eventually.of_forall fun ω ↦ by
        rw [Pi.sub_apply, sub_sub_sub_cancel_right]))
    have hsq_int : ∫ ω, ‖x₀ ω - xStar ω‖ ^ 2 ∂P ≤ (ε₀ / ρ) ^ 2 := by
      have hle := integral_mono (hx₀_L2.integrable_norm_pow (by norm_num))
        (integrable_const ((ε₀ / ρ) ^ 2)) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hdist_pt ω) 2
      simpa [integral_const] using hle
    have hden_pos : 0 < 2 * rsgStepSize ε₀ α G V 0 * (t : ℝ) := by positivity
    have h1 : (G ^ 2 + V ^ 2) * rsgStepSize ε₀ α G V 0 / 2 = rsgStageBound ε₀ α 1 / 2 := by
      rw [rsgStepSize_def]; field_simp [hGV.ne']
    have h2 : (∫ ω, ‖x₀ ω - xStar ω‖ ^ 2 ∂P) / (2 * rsgStepSize ε₀ α G V 0 * (t : ℝ)) ≤
        rsgStageBound ε₀ α 1 / 2 := by
      have hden_ge : 2 * rsgStepSize ε₀ α G V 0 * (α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2) ≤
          2 * rsgStepSize ε₀ α G V 0 * (t : ℝ) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      have hlhs_pos : 0 < 2 * rsgStepSize ε₀ α G V 0 * (α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2) := by
        positivity
      calc (∫ ω, ‖x₀ ω - xStar ω‖ ^ 2 ∂P) / (2 * rsgStepSize ε₀ α G V 0 * (t : ℝ))
          ≤ (ε₀ / ρ) ^ 2 / (2 * rsgStepSize ε₀ α G V 0 * (t : ℝ)) :=
            div_le_div_of_nonneg_right hsq_int hden_pos.le
        _ ≤ (ε₀ / ρ) ^ 2 /
              (2 * rsgStepSize ε₀ α G V 0 * (α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hlhs_pos hden_ge
        _ = rsgStageBound ε₀ α 1 / 2 := by
            simp only [rsgStepSize_def, rsgStageBound_def, zero_add, pow_one]
            field_simp [hGV.ne', hρ_pos.ne', (by linarith : α ≠ 0), hε₀.ne']
    have hdiff_int : Integrable (fun ω ↦ F (sgAvg K_dom hne hcomp hconvΩ
        (rsgStepSize ε₀ α G V 0) (gEst 0) x₀ t ω) - F (xStar ω)) P :=
      (hFavg_int.sub hFxStar_int).congr (Eventually.of_forall fun ω ↦ by
        rw [Pi.sub_apply, sub_sub_sub_cancel_right])
    have hsum_int : ∫ ω, (F (sgAvg K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V 0) (gEst 0)
        x₀ t ω) - optVal F K_dom) ∂P =
        ∫ ω, (F (sgAvg K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V 0) (gEst 0)
          x₀ t ω) - F (xStar ω)) ∂P + ∫ ω, (F (xStar ω) - optVal F K_dom) ∂P := by
      rw [← integral_add hdiff_int hFxStar_int]
      congr 1; ext ω; ring
    have hε_stage1 : rsgStageBound ε₀ α 1 ≤ ε := by
      simpa [hK1] using rsgStageBound_rsgStages_le hε₀ hα hε
    have hxStar_int_le : ∫ ω, (F (xStar ω) - optVal F K_dom) ∂P ≤ ε := by
      simpa [integral_const] using integral_mono hFxStar_int (integrable_const ε) hxStar_bound
    linarith

/-- **Repaired multi-stage stochastic fixed-level RSG convergence** (`theorem::subgradientfixed`
under Assumption 1 `∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀`): when
`t ≥ 2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε)` and `ℱ k t ≤ ℱ (k + 1) 0`, stage `K`
satisfies `E[F x_K - optVal F K_dom] ≤ 2 * ε`. -/
theorem subgradient_fixed_level_stoch_repaired {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℕ mΩ)
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2)
    (hε : 0 < ε) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ rhoEps F K_dom ε)
    (hbound : ∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < rsgStages ε₀ α ε, ℱ k t ≤ ℱ (k + 1) 0)
    (ht : 2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε) ≤ (t : ℝ))
    (hg_meas : ∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P)
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α ε, ∀ s < t,
      P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2) :
    ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
      (rsgStages ε₀ α ε) ω) - optVal F K_dom) ∂P ≤ 2 * ε := by
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  have hclosed := hcomp.isClosed
  have hne_sub := nonempty_sublevelSet_of_optSet hopt hε.le
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  have hstage : ∀ k ≤ rsgStages ε₀ α ε,
      StronglyMeasurable[ℱ k 0] (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) ∧
      ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω) - optVal F K_dom) ∂P ≤
        rsgStageBound ε₀ α k + ε := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨hx₀_meas, ?_⟩
      have hint0 : Integrable (fun ω ↦ F (x₀ ω) - optVal F K_dom) P := by
        have hm : StronglyMeasurable (fun ω ↦ F (x₀ ω) - optVal F K_dom) :=
          (hF_cont.comp_stronglyMeasurable (hx₀_meas.mono ((ℱ 0).le 0))).sub
            stronglyMeasurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable ε₀ (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd (hx₀_mem ω)))]
        exact hbound _ (hx₀_mem ω)
      have hle := integral_mono hint0 (integrable_const (ε₀ + ε)) fun ω ↦ by
        linarith [hbound _ (hx₀_mem ω)]
      simpa [integral_const] using hle
    | succ k ih =>
      have hk_lt : k < rsgStages ε₀ α ε := hk
      obtain ⟨hxk_meas, ih_int⟩ := ih hk_lt.le
      let xk := rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k
      have hxk_mem : ∀ ω, xk ω ∈ K_dom :=
        rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst hx₀_mem t k
      let η := rsgStepSize ε₀ α G V k
      have hη : 0 < η := rsgStepSize_pos hε₀ (by linarith) hGV k
      let gTrunc : ℕ → H → ΩProb → H := fun s x ω ↦ if s < t then gEst k s x ω else 0
      have htraj_eq : ∀ s ≤ t,
          sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s =
            sgTrajectory K_dom hne hcomp hconvΩ η (gEst k) xk s := by
        intro s hs; induction s with
        | zero => rfl
        | succ s ihs =>
          ext ω; have hlt : s < t := Nat.lt_of_succ_le hs
          simp only [sgTrajectory_succ, congrFun (ihs (Nat.le_of_succ_le hs)) ω, gTrunc, hlt,
            ↓reduceIte]
      have havg_eq :
          sgAvg K_dom hne hcomp hconvΩ η gTrunc xk t =
            sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t := by
        ext ω; simp only [sgAvg_pos K_dom hne hcomp hconvΩ η _ xk ht_pos ω]
        congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
        exact congrFun (htraj_eq s (Finset.mem_range.mp hs).le) ω
      have hgT_meas : ∀ s, StronglyMeasurable[ℱ k (s + 1)]
          (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) := fun s ↦ by
        by_cases hs : s < t
        · simpa only [gTrunc, hs, ↓reduceIte, htraj_eq s hs.le] using hg_meas k hk_lt s hs
        · have hc : (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) =
              fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, hs]
          rw [hc]; exact stronglyMeasurable_const
      have havg_meas : StronglyMeasurable[ℱ (k + 1) 0]
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t (k + 1)) := by
        have hm := stronglyMeasurable_sgAvg (ℱ := ℱ k) hne hcomp hconvΩ η hxk_meas hgT_meas t
        rw [show rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t (k + 1) =
            sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t from
          funext fun ω ↦ rsgFixedLoop_succ K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω,
          ← havg_eq]
        exact hm.mono (hℱ_link k hk_lt)
      refine ⟨havg_meas, ?_⟩
      let p : ΩProb → H := fun ω ↦
        closestInSublevel F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (xk ω)
      have hp_mem : ∀ ω, p ω ∈ K_dom := fun ω ↦
        (closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (xk ω)).1
      have hp_meas : StronglyMeasurable[ℱ k 0] p :=
        (GameTheory.continuous_hilbertProjection _ _ _ _).comp_stronglyMeasurable hxk_meas
      have hp_bound : ∀ ω, F (p ω) - optVal F K_dom ≤ ε := fun ω ↦
        (closestInSublevel_mem F K_dom ε hne_sub hclosed hF_cont.continuousOn hconv_sub (xk ω)).2
      have hcl : ∀ ω, 0 ≤ F (xk ω) - F (p ω) ∧ F (xk ω) - F (p ω) ≤ F (xk ω) - optVal F K_dom ∧
          ‖xk ω - p ω‖ ≤ ε₀ / ρ := fun ω ↦
        closestInSublevel_dist_le hne_sub hclosed hF_cont hF_conv hconvΩ hbdd hopt hε hρ_pos
          hρ_le (hxk_mem ω) (hbound _ (hxk_mem ω))
      have hxk_L2 : MemLp (fun ω ↦ xk ω - p ω) 2 P :=
        MemLp.of_bound ((hxk_meas.sub hp_meas).mono ((ℱ k).le 0)).aestronglyMeasurable (ε₀ / ρ)
          (Eventually.of_forall fun ω ↦ (hcl ω).2.2)
      have hint_K : ∀ {z : ΩProb → H} (hz_mem : ∀ ω, z ω ∈ K_dom)
          (hz_meas : StronglyMeasurable z), Integrable (fun ω ↦ F (z ω) - optVal F K_dom) P :=
        fun hz_mem hz_meas ↦ by
          refine Integrable.of_bound ((hF_cont.comp_stronglyMeasurable hz_meas).sub
            stronglyMeasurable_const).aestronglyMeasurable ε₀ (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd (hz_mem ω)))]
          exact hbound _ (hz_mem ω)
      have hFp_int := hint_K hp_mem (hp_meas.mono ((ℱ k).le 0))
      have hFxk_int := hint_K hxk_mem (hxk_meas.mono ((ℱ k).le 0))
      have hFtraj_int : ∀ s < t, Integrable (fun ω ↦ F (sgTrajectory K_dom hne hcomp hconvΩ η
          (gEst k) xk s ω) - F (p ω)) P := fun s hs ↦ by
        have hsm : StronglyMeasurable (sgTrajectory K_dom hne hcomp hconvΩ η (gEst k) xk s) := by
          rw [← htraj_eq s hs.le]
          exact (stronglyMeasurable_sgTrajectory hne hcomp hconvΩ η hxk_meas hgT_meas s).mono
            ((ℱ k).le s)
        have h1 := hint_K (fun ω ↦ sgTrajectory_mem hne hcomp hconvΩ η (gEst k) hxk_mem s ω) hsm
        exact (h1.sub hFp_int).congr (Eventually.of_forall fun ω ↦ by
          rw [Pi.sub_apply, sub_sub_sub_cancel_right])
      have hFavg_int' : Integrable (fun ω ↦ F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst
          x₀ t (k + 1) ω) - optVal F K_dom) P :=
        hint_K (rsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G V gEst hx₀_mem t (k + 1))
          (havg_meas.mono ((ℱ (k + 1)).le 0))
      have hFavg_int : Integrable (fun ω ↦ F (sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t ω) -
          F (p ω)) P :=
        (hFavg_int'.sub hFp_int).congr (Eventually.of_forall fun ω ↦ by
          rw [Pi.sub_apply, rsgFixedLoop_succ]
          exact sub_sub_sub_cancel_right _ _ _)
      have hsg := stoch_const_step_sg_integral_le hne hcomp hconvΩ hconv_sub hη ht_pos hxk_mem
        hp_mem hxk_meas hp_meas hxk_L2 (hg_meas k hk_lt) (hg_L2 k hk_lt) (hg_sub k hk_lt)
        (hg_mom k hk_lt) hFtraj_int hFavg_int
      have hsq_pt : ∀ ω, ‖xk ω - p ω‖ ^ 2 ≤
          (ε₀ / ρ ^ 2) * (F (xk ω) - optVal F K_dom) := fun ω ↦ by
        obtain ⟨hnn, hle_gap, _⟩ := hcl ω
        have hdist := norm_sub_closestInSublevel_le_div_rhoEps hopt hε (hρ_pos.trans_le hρ_le)
          hclosed hF_cont hF_conv hconvΩ (hxk_mem ω)
        change ‖xk ω - p ω‖ ≤ (F (xk ω) - F (p ω)) / rhoEps F K_dom ε at hdist
        have h1 : ‖xk ω - p ω‖ ≤ (F (xk ω) - F (p ω)) / ρ :=
          hdist.trans (div_le_div_of_nonneg_left hnn hρ_pos hρ_le)
        have h2 : ‖xk ω - p ω‖ ^ 2 ≤ ((F (xk ω) - F (p ω)) / ρ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (F (xk ω) - F (p ω)) ^ 2 ≤ ε₀ * (F (xk ω) - optVal F K_dom) := by
          have hB := hbound (xk ω) (hxk_mem ω)
          nlinarith [sq (F (xk ω) - F (p ω))]
        calc ‖xk ω - p ω‖ ^ 2 ≤ (F (xk ω) - F (p ω)) ^ 2 / ρ ^ 2 := by
              simpa [div_pow] using h2
          _ ≤ (ε₀ * (F (xk ω) - optVal F K_dom)) / ρ ^ 2 :=
              div_le_div_of_nonneg_right h3 (sq_nonneg ρ)
          _ = (ε₀ / ρ ^ 2) * (F (xk ω) - optVal F K_dom) := by ring
      have hsq_int : ∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P ≤
          (ε₀ / ρ ^ 2) * (2 * rsgStageBound ε₀ α k) := by
        have hε_lt := lt_rsgStageBound_of_lt_rsgStages hε₀ hα hε hk_lt
        have hm := integral_mono (hxk_L2.integrable_norm_pow (by norm_num))
          (hFxk_int.const_mul (ε₀ / ρ ^ 2)) hsq_pt
        rw [integral_const_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hden_pos : 0 < 2 * η * (t : ℝ) := by positivity
      have h1 : (G ^ 2 + V ^ 2) * η / 2 = rsgStageBound ε₀ α (k + 1) / 2 := by
        dsimp only [η]; rw [rsgStepSize_def]; field_simp [hGV.ne']
      have hε_lt := lt_rsgStageBound_of_lt_rsgStages hε₀ hα hε hk_lt
      have h2 : (∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P) / (2 * η * (t : ℝ)) ≤
          rsgStageBound ε₀ α (k + 1) / 2 := by
        have hden_ge : 2 * η * (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε)) ≤
            2 * η * (t : ℝ) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        have hlhs_pos : 0 < 2 * η * (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε)) := by
          positivity
        have hα_pos : 0 < α := by linarith
        have hrat_eq : ((ε₀ / ρ ^ 2) * (2 * rsgStageBound ε₀ α k)) /
            (2 * η * (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε))) = ε / (2 * α) := by
          dsimp only [η]
          rw [rsgStepSize_def, rsgStageBound_succ]
          have hεk_pos := rsgStageBound_pos hε₀ hα_pos k
          field_simp [hGV.ne', hρ_pos.ne', hε.ne', hε₀.ne', hα_pos.ne', hεk_pos.ne']
        have hε_div : ε / (2 * α) ≤ rsgStageBound ε₀ α (k + 1) / 2 := by
          have hstep : ε / α ≤ rsgStageBound ε₀ α (k + 1) := by
            rw [rsgStageBound_succ]
            exact div_le_div_of_nonneg_right hε_lt.le hα_pos.le
          calc ε / (2 * α) = (ε / α) / 2 := by ring
            _ ≤ rsgStageBound ε₀ α (k + 1) / 2 := div_le_div_of_nonneg_right hstep (by norm_num)
        calc (∫ ω, ‖xk ω - p ω‖ ^ 2 ∂P) / (2 * η * (t : ℝ))
            ≤ ((ε₀ / ρ ^ 2) * (2 * rsgStageBound ε₀ α k)) / (2 * η * (t : ℝ)) :=
              div_le_div_of_nonneg_right hsq_int hden_pos.le
          _ ≤ ((ε₀ / ρ ^ 2) * (2 * rsgStageBound ε₀ α k)) /
                (2 * η * (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / (ρ ^ 2 * ε))) :=
              div_le_div_of_nonneg_left (by
                have := (rsgStageBound_pos hε₀ hα_pos k).le; positivity) hlhs_pos hden_ge
          _ = ε / (2 * α) := hrat_eq
          _ ≤ rsgStageBound ε₀ α (k + 1) / 2 := hε_div
      have hsum_int : ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t
          (k + 1) ω) - optVal F K_dom) ∂P =
          ∫ ω, (F (sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t ω) - F (p ω)) ∂P +
            ∫ ω, (F (p ω) - optVal F K_dom) ∂P := by
        rw [← integral_add hFavg_int hFp_int]
        congr 1; ext ω; simp [rsgFixedLoop_succ, η, xk]
      have hp_int_le : ∫ ω, (F (p ω) - optVal F K_dom) ∂P ≤ ε := by
        simpa [integral_const] using integral_mono hFp_int (integrable_const ε) hp_bound
      linarith
  linarith [(hstage (rsgStages ε₀ α ε) le_rfl).2, rsgStageBound_rsgStages_le hε₀ hα hε]

end FixedLevelStoch

section Complexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Positivity of `BEps F Ω ε` when `ε > 0` and `levelSet F Ω ε` is nonempty on a closed
feasible set `Ω` with continuous `F`, nonempty `optSet F Ω`, and finite `BEps`. -/
theorem BEps_pos_of_nonempty_levelSet {F : H → ℝ} {Ω : Set H} {ε : ℝ}
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hopt : (optSet F Ω).Nonempty)
    (hlvl : (levelSet F Ω ε).Nonempty) (hε : 0 < ε)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε)) :
    0 < BEps F Ω ε := by
  obtain ⟨x, hx⟩ := hlvl
  have hx_not_opt : x ∉ optSet F Ω := fun hmem ↦ by linarith [hx.2, hmem.2]
  have hcl : IsClosed (optSet F Ω) := isClosed_optSet hclosed hF_cont.continuousOn
  have hpos : 0 < Metric.infDist x (optSet F Ω) := lt_of_le_of_ne Metric.infDist_nonneg
    (fun h0 ↦ hx_not_opt ((hcl.mem_iff_infDist_zero hopt).mpr h0.symm))
  exact hpos.trans_le (infDist_optSet_le_BEps hbddB hx)

/-- **Deterministic fixed-level complexity (`cor::FixedLevelGen`, `V = 0`)**: choosing
`t = Nat.ceil (α ^ 2 * G ^ 2 * (BEps F K_dom ε) ^ 2 / ε ^ 2)` yields
`F x_K - optVal F K_dom ≤ 2 * ε` in `t * rsgStages ε₀ α ε` gradient steps. -/
theorem fixed_level_complexity_det {K_dom : Set H} (hne : K_dom.Nonempty)
    (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hbdd : BddBelow (F '' K_dom))
    (hopt : (optSet F K_dom).Nonempty) {α ε₀ G ε : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hG : 0 < G) (hε : 0 < ε) (hlvl : (levelSet F K_dom ε).Nonempty)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F K_dom)) '' levelSet F K_dom ε))
    {gSel : H → H} {x₀ : H} (hx₀ : x₀ ∈ K_dom) (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    let t := Nat.ceil (α ^ 2 * G ^ 2 * (BEps F K_dom ε) ^ 2 / ε ^ 2)
    let K := rsgStages ε₀ α ε
    F (detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t K) - optVal F K_dom ≤ 2 * ε ∧
      (t * K : ℝ) ≤ (α ^ 2 * G ^ 2 * (BEps F K_dom ε) ^ 2 / ε ^ 2 + 1) * (K : ℝ) := by
  intro t K
  have hB_pos := BEps_pos_of_nonempty_levelSet hcomp.isClosed hF_cont hopt hlvl hε hbddB
  have hρ_le := div_BEps_le_rhoEps hopt hlvl hB_pos hbddB hcomp.isClosed hF_cont hF_conv hconvΩ
    hbdd
  have hρ_pos : 0 < ε / BEps F K_dom ε := div_pos hε hB_pos
  have ht : α ^ 2 * G ^ 2 / (ε / BEps F K_dom ε) ^ 2 ≤ (t : ℝ) := by
    have heq : α ^ 2 * G ^ 2 / (ε / BEps F K_dom ε) ^ 2 =
        α ^ 2 * G ^ 2 * (BEps F K_dom ε) ^ 2 / ε ^ 2 := by field_simp [hε.ne', hB_pos.ne']
    rw [heq]; exact Nat.le_ceil _
  refine ⟨subgradient_fixed_level_det hne hcomp hconvΩ hF_cont hF_conv hopt hα hε₀ hG hε hρ_pos
    hρ_le hx₀ hx₀_bound ht hg_sub hg_norm, ?_⟩
  have hceil : (t : ℝ) ≤ α ^ 2 * G ^ 2 * (BEps F K_dom ε) ^ 2 / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  exact mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)

/-- **Repaired stochastic fixed-level complexity**: under Assumption 1, choosing
`t = Nat.ceil (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 3)` achieves
`E[F x_K - optVal F K_dom] ≤ 2 * ε` in `t * rsgStages ε₀ α ε` stochastic subgradient steps. -/
theorem fixed_level_complexity_stoch_repaired {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℕ mΩ)
    {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom)
    {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G V ε : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + V ^ 2) (hε : 0 < ε)
    (hlvl : (levelSet F K_dom ε).Nonempty)
    (hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet F K_dom)) '' levelSet F K_dom ε))
    (hbound : ∀ x ∈ K_dom, F x - optVal F K_dom ≤ ε₀)
    {gEst : ℕ → ℕ → H → ΩProb → H} {x₀ : ΩProb → H}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K_dom) (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀) :
    let t := Nat.ceil (2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 3)
    let K := rsgStages ε₀ α ε
    (hℱ_link : ∀ k < K, ℱ k t ≤ ℱ (k + 1) 0) →
    (hg_meas : ∀ k < K, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) →
    (hg_L2 : ∀ k < K, ∀ s < t, MemLp
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) →
    (hg_sub : ∀ k < K, ∀ s < t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F K_dom (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) →
    (hg_mom : ∀ k < K, ∀ s < t,
      P[fun ω' ↦ ‖gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2) →
    ∫ ω, (F (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t K ω) - optVal F K_dom) ∂P ≤
      2 * ε := by
  intro t K hℱ_link hg_meas hg_L2 hg_sub hg_mom
  have hB_pos := BEps_pos_of_nonempty_levelSet hcomp.isClosed hF_cont hopt hlvl hε hbddB
  have hρ_le := div_BEps_le_rhoEps hopt hlvl hB_pos hbddB hcomp.isClosed hF_cont hF_conv hconvΩ
    hbdd
  have hρ_pos : 0 < ε / BEps F K_dom ε := div_pos hε hB_pos
  have ht : 2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / ((ε / BEps F K_dom ε) ^ 2 * ε) ≤ (t : ℝ) := by
    have heq : 2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) / ((ε / BEps F K_dom ε) ^ 2 * ε) =
        2 * α ^ 2 * ε₀ * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 3 := by
      field_simp [hε.ne', hB_pos.ne']
    rw [heq]; exact Nat.le_ceil _
  exact subgradient_fixed_level_stoch_repaired ℱ hne hcomp hconvΩ hF_cont hF_conv hbdd hopt hα
    hε₀ hGV hε hρ_pos hρ_le hbound hx₀_mem hx₀_meas hℱ_link ht hg_meas hg_L2 hg_sub hg_mom

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **Asymptotic fixed-level complexity (`cor::FixedLevelGen`)**: when `F` is `L`-Lipschitz on
`K_dom` (`L > 0`) and `levelSet F K_dom ε` is nonempty with finite `BEps F K_dom ε` near `0⁺`, the
total iteration bound scales as
`O((α ^ 2 * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 2) * log_α (ε₀ / ε))` as `ε → 0⁺`. -/
theorem fixed_level_complexity_bigO {K_dom : Set H} {F : H → ℝ}
    (hopt : (optSet F K_dom).Nonempty) {α ε₀ G V L : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hGV : 0 < G ^ 2 + V ^ 2) (hL : 0 < L)
    (hlip : ∀ x ∈ K_dom, ∀ y ∈ K_dom, |F x - F y| ≤ L * ‖x - y‖)
    (hlvl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (levelSet F K_dom ε).Nonempty)
    (hbddB : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      BddAbove ((fun x ↦ Metric.infDist x (optSet F K_dom)) '' levelSet F K_dom ε)) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun ε ↦ (Nat.ceil (α ^ 2 * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 2) : ℝ) *
        (rsgStages ε₀ α ε : ℝ))
      (fun ε ↦ (α ^ 2 * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 2) *
        Real.logb α (ε₀ / ε)) := by
  let c₀ : ℝ := α ^ 2 * (G ^ 2 + V ^ 2) / L ^ 2
  have hc₀ : 0 < c₀ := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (1 + 1 / c₀), ?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (ε₀ / α) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε₀ / α)] with ε hε; exact hε
  filter_upwards [hlvl, hbddB, hsmall] with ε ⟨x, hx⟩ hB_bdd ⟨hε_pos, hε_lt⟩
  have : Nonempty (optSet F K_dom) := hopt.to_subtype
  have hx_dist : ε / L ≤ Metric.infDist x (optSet F K_dom) := by
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun p ↦ ?_
    rw [dist_eq_norm, div_le_iff₀' hL]
    calc ε = F x - F p.1 := by linarith [hx.2, p.2.2]
      _ ≤ |F x - F p.1| := le_abs_self _
      _ ≤ L * ‖x - p.1‖ := hlip x hx.1 p.1 p.2.1
  have hB_ge : ε / L ≤ BEps F K_dom ε := hx_dist.trans (infDist_optSet_le_BEps hB_bdd hx)
  let q : ℝ := α ^ 2 * (G ^ 2 + V ^ 2) * (BEps F K_dom ε) ^ 2 / ε ^ 2
  have hq_ge : c₀ ≤ q := by
    have hsq : (ε / L) ^ 2 ≤ (BEps F K_dom ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB_ge 2
    calc c₀ = α ^ 2 * (G ^ 2 + V ^ 2) * (ε / L) ^ 2 / ε ^ 2 := by
          dsimp only [c₀]; field_simp [hε_pos.ne', hL.ne']
      _ ≤ q := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg ε)
  have hceil_q : (Nat.ceil q : ℝ) ≤ (1 + 1 / c₀) * q := by
    have h1 : (Nat.ceil q : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ (1 / c₀) * q := by
      have := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 1 / c₀)
      simpa [hc₀.ne'] using this
    linarith
  have hlog_ge : 1 ≤ Real.logb α (ε₀ / ε) := by
    rw [Real.le_logb_iff_rpow_le hα (div_pos hε₀ hε_pos), Real.rpow_one,
      le_div_iff₀ hε_pos]
    nlinarith [(le_div_iff₀' (by linarith : 0 < α)).mp hε_lt.le]
  have hceil_K : (rsgStages ε₀ α ε : ℝ) ≤ 2 * Real.logb α (ε₀ / ε) := by
    rw [rsgStages_def]
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hlog_ge)).le]
  have hlog_nn : 0 ≤ Real.logb α (ε₀ / ε) := (zero_le_one).trans hlog_ge
  have hq_nn : 0 ≤ q := hc₀.le.trans hq_ge
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hq_nn hlog_nn)]
  calc (Nat.ceil q : ℝ) * (rsgStages ε₀ α ε : ℝ)
      ≤ ((1 + 1 / c₀) * q) * (2 * Real.logb α (ε₀ / ε)) :=
        mul_le_mul hceil_q hceil_K (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (1 + 1 / c₀) * (q * Real.logb α (ε₀ / ε)) := by ring

end Complexity

end Papers.arxiv_2207_02078
