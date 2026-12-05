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

public import Papers.arxiv_2207_02078.FixedLevelRSG
public import Papers.arxiv_2207_02078.SubmodularMinCut

/-!
# Linear RSG Convergence and Submodular Specializations

First-order optimality characterization, local-error-bound bridges to `BEps` and `rhoEps`,
deterministic linear-rate RSG convergence under global linear error bounds, and specializations to
`lovaszExtension` and `truncatedLovaszObj` for McMeel and Parpas (`arXiv:2207.02078v1`) under
standard Lean axioms. Stochastic linear RSG convergence and counterexamples appear in
`Papers.arxiv_2207_02078.LinearConvergenceStoch`.

## Main declarations

- First-order optimality: `mem_optSet_iff_firstOrderResidual_eq_zero`,
  `mem_optSet_expectedObj_iff_firstOrderResidual_eq_zero`.
- Error-bound bridges: `BEps_le_of_hasLocalErrorBound`, `rhoEps_ge_of_hasLocalErrorBound`,
  `kappa_le_rhoEps_of_linear_error_bound`.
- Linear RSG convergence & Lovász specializations: `det_rsg_linear_stage_le`,
  `linear_convergence_det`, `linear_convergence_det_iterate`,
  `not_iterate_eps_of_two_eps_mul_kappa`, `linear_convergence_bigO`,
  `linear_convergence_lovaszExtension_det`, `linear_convergence_truncatedLovaszObj_det`.

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 4.1 (line 345): `mem_optSet_iff_firstOrderResidual_eq_zero`,
  `mem_optSet_expectedObj_iff_firstOrderResidual_eq_zero`.
- Section 5 (`\label{defn::localerrorbound}`, lines 443–457): `BEps_le_of_hasLocalErrorBound`,
  `rhoEps_ge_of_hasLocalErrorBound`, `kappa_le_rhoEps_of_linear_error_bound`.
- Section 5 (`\label{cor::NewLinear}`, lines 471–473): `det_rsg_linear_stage_le`,
  `linear_convergence_det`, `linear_convergence_det_iterate`,
  `not_iterate_eps_of_two_eps_mul_kappa`, `linear_convergence_bigO`,
  `linear_convergence_lovaszExtension_det`, `linear_convergence_truncatedLovaszObj_det`.

## Formalization Notes

- Section 5 (`\label{cor::NewLinear}`, lines 471–473): deterministically (`V = 0`), direct `optSet`
  projection achieves `ε` objective accuracy and `ε` iterate distance at tolerance `ε' = ε * κ`
  (`linear_convergence_det_iterate`, `linear_convergence_lovaszExtension_det`,
  `linear_convergence_truncatedLovaszObj_det`), whereas black-box `2 * ε'` objective bounds require
  `ε' = ε * κ / 2` (`not_iterate_eps_of_two_eps_mul_kappa`). In the multi-stage stochastic regime
  (`V > 0`), the un-enlarged `t` checked in `linear_convergence_bigO` fails (`> 3 * ε`), and
  repaired bounds scaling `t` by `ε₀ / ε` appear in `LinearConvergenceStoch`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2207_02078

/-! ### First-order residual optimality characterization -/

section FirstOrderOptimality

/-- A point `x` minimizes a continuous convex functional `F : H → ℝ` over a convex set `Ω ⊆ H`
(with `F '' Ω` bounded below) if and only if `x ∈ Ω` and `firstOrderResidual F Ω x = 0`. -/
theorem mem_optSet_iff_firstOrderResidual_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {Ω : Set H} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (F '' Ω)) {x : H} :
    x ∈ optSet F Ω ↔ x ∈ Ω ∧ firstOrderResidual F Ω x = 0 := by
  refine ⟨fun hx_opt ↦ ?_, fun ⟨hxΩ, hres⟩ ↦ ?_⟩
  · obtain ⟨hxΩ, hle⟩ := (mem_optSet_iff_forall_le hbdd).mp hx_opt
    have h0_sub : (0 : H) ∈ subdiffOn F Ω x :=
      mem_subdiffOn_iff.mpr ⟨hxΩ, fun y hy ↦ by simpa using hle y hy⟩
    have hle0 := firstOrderResidual_le_norm_of_mem_subdiffOn hF_cont hF_conv hΩ hxΩ h0_sub
    rw [norm_zero] at hle0
    exact ⟨hxΩ, le_antisymm hle0 (firstOrderResidual_nonneg F Ω x)⟩
  · refine (mem_optSet_iff_forall_le hbdd).mpr ⟨hxΩ, fun y hyΩ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let S : Set ℝ :=
      {r : ℝ | ∃ g ∈ subdiff F x, ∃ v ∈ Optimization.normalCone Ω x, r = ‖g + v‖}
    obtain ⟨g₀, hg₀⟩ := subdiff_nonempty_of_continuous_convex hF_cont hF_conv x
    have hS_ne : S.Nonempty := ⟨‖g₀ + 0‖, g₀, hg₀, 0, Optimization.zero_mem_normalCone hxΩ, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩
    let δ : ℝ := (F x - F y) / (‖y - x‖ + 1)
    have hδ_pos : 0 < δ := by positivity [sub_pos.mpr hlt]
    have hsInf_lt : sInf S < δ := by change firstOrderResidual F Ω x < δ; rw [hres]; exact hδ_pos
    obtain ⟨_, ⟨g, hg, v, hv, rfl⟩, hnorm_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hsInf_lt
    have hg_le := mem_subdiff_iff.mp hg y
    have hv_le := (Optimization.mem_normalCone_iff.mp hv).2 y hyΩ
    have hsub_le : F x - F y ≤ ⟪-(g + v), y - x⟫_ℝ := by
      rw [inner_neg_left, inner_add_left]; linarith
    have hcs : ⟪-(g + v), y - x⟫_ℝ ≤ ‖g + v‖ * ‖y - x‖ := by
      simpa only [norm_neg] using real_inner_le_norm (-(g + v)) (y - x)
    have hprod_le : ‖g + v‖ * ‖y - x‖ ≤ δ * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hnorm_lt.le (norm_nonneg _)
    have hlt_gap : δ * ‖y - x‖ < F x - F y := by
      rw [mul_comm, show ‖y - x‖ * ((F x - F y) / (‖y - x‖ + 1)) =
          (F x - F y) * (‖y - x‖ / (‖y - x‖ + 1)) by ring]
      exact mul_lt_of_lt_one_right (sub_pos.mpr hlt)
        ((div_lt_one (by positivity)).mpr (by linarith))
    linarith

/-- Specialization of `mem_optSet_iff_firstOrderResidual_eq_zero` to `expectedObj π f` on
`MeasureTheory.Lp E 2 π`. -/
theorem mem_optSet_expectedObj_iff_firstOrderResidual_eq_zero {Θ E : Type*}
    [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {π : Measure Θ} [IsProbabilityMeasure π] {f : E → Θ → ℝ} {L : ℝ} {Ω : Set (Lp E 2 π)}
    (hlip : IsL2Lipschitz π f L) (hconv : ∀ᵐ θ ∂π, ConvexOn ℝ Set.univ (fun u ↦ f u θ))
    (hint : ∀ y : Lp E 2 π, Integrable (fun θ ↦ f (y θ) θ) π)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (expectedObj π f '' Ω)) {x : Lp E 2 π} :
    x ∈ optSet (expectedObj π f) Ω ↔
      x ∈ Ω ∧ firstOrderResidual (expectedObj π f) Ω x = 0 :=
  mem_optSet_iff_firstOrderResidual_eq_zero (continuous_expectedObj_of_isL2Lipschitz hlip hint)
    (convexOn_univ_expectedObj hconv hint) hΩ hbdd

end FirstOrderOptimality

/-! ### Bridges from `HasLocalErrorBound` to `BEps` and `rhoEps` -/

section LocalErrorBoundBridges

/-- A local error bound `HasLocalErrorBound F Ω ε c φ` bounds `BEps F Ω ε` above by `c * ε ^ φ`
and establishes boundedness above of `Metric.infDist · (optSet F Ω)` on `levelSet F Ω ε`. -/
theorem BEps_le_of_hasLocalErrorBound {H : Type*} [NormedAddCommGroup H]
    {F : H → ℝ} {Ω : Set H} {ε c φ : ℝ}
    (h : HasLocalErrorBound F Ω ε c φ) (hbdd : BddBelow (F '' Ω))
    (hlvl : (levelSet F Ω ε).Nonempty) :
    BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε) ∧
      BEps F Ω ε ≤ c * ε ^ φ := by
  have hmem_le : ∀ w ∈ levelSet F Ω ε, Metric.infDist w (optSet F Ω) ≤ c * ε ^ φ := fun w hw ↦
    h.infDist_le_pow hbdd hw.1 hw.2.le
  refine ⟨⟨c * ε ^ φ, forall_mem_image.mpr hmem_le⟩, csSup_le (hlvl.image _) ?_⟩
  rintro _ ⟨w, hw, rfl⟩; exact hmem_le w hw

/-- A local error bound `HasLocalErrorBound F Ω ε c φ` yields `ε ^ (1 - φ) / c ≤ rhoEps F Ω ε`. -/
theorem rhoEps_ge_of_hasLocalErrorBound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {Ω : Set H} {ε c φ : ℝ}
    (h : HasLocalErrorBound F Ω ε c φ) (hopt : (optSet F Ω).Nonempty)
    (hlvl : (levelSet F Ω ε).Nonempty) (hε : 0 < ε) (hclosed : IsClosed Ω)
    (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F) (hΩ : Convex ℝ Ω)
    (hbdd : BddBelow (F '' Ω)) :
    ε ^ (1 - φ) / c ≤ rhoEps F Ω ε := by
  obtain ⟨hbddB, hB_le⟩ := BEps_le_of_hasLocalErrorBound h hbdd hlvl
  have hB_pos := BEps_pos_of_nonempty_levelSet hclosed hF_cont hopt hlvl hε hbddB
  have hdiv_rho := div_BEps_le_rhoEps hopt hlvl hB_pos hbddB hclosed hF_cont hF_conv hΩ hbdd
  have hc_pos : 0 < c := h.1
  have hrpow_pos : 0 < ε ^ φ := Real.rpow_pos_of_pos hε φ
  rw [show ε ^ (1 - φ) / c = ε / (c * ε ^ φ) by
    rw [Real.rpow_sub hε 1 φ, Real.rpow_one, div_div, mul_comm (ε ^ φ) c]]
  exact (div_le_div_of_nonneg_left hε.le hB_pos hB_le).trans hdiv_rho

/-- Specialization of `BEps_le_of_hasLocalErrorBound` and `rhoEps_ge_of_hasLocalErrorBound` to a
linear local error bound (`φ = 1`, `c = κ⁻¹`, `0 < κ`), yielding `BEps F Ω ε ≤ ε / κ` and
`κ ≤ rhoEps F Ω ε`. -/
theorem kappa_le_rhoEps_of_linear_error_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {Ω : Set H} {ε κ : ℝ}
    (hκ : 0 < κ)
    (hleb : ∀ w ∈ Ω, F w - optVal F Ω ≤ ε → Metric.infDist w (optSet F Ω) ≤ (F w - optVal F Ω) / κ)
    (hopt : (optSet F Ω).Nonempty) (hlvl : (levelSet F Ω ε).Nonempty) (hε : 0 < ε)
    (hclosed : IsClosed Ω) (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hΩ : Convex ℝ Ω) (hbdd : BddBelow (F '' Ω)) :
    BddAbove ((fun x ↦ Metric.infDist x (optSet F Ω)) '' levelSet F Ω ε) ∧
      BEps F Ω ε ≤ ε / κ ∧ κ ≤ rhoEps F Ω ε := by
  have hloc : HasLocalErrorBound F Ω ε κ⁻¹ 1 := by
    refine ⟨inv_pos.mpr hκ, zero_lt_one, le_rfl, fun w hwΩ hwgap ↦ ?_⟩
    rw [← optVal_def] at hwgap
    rw [← optVal_def, ← optSet_def]
    simpa [Real.rpow_one, div_eq_inv_mul] using hleb w hwΩ hwgap
  obtain ⟨hbddB, hB_le⟩ := BEps_le_of_hasLocalErrorBound hloc hbdd hlvl
  have hrho := rhoEps_ge_of_hasLocalErrorBound hloc hopt hlvl hε hclosed hF_cont hF_conv hΩ hbdd
  rw [Real.rpow_one, inv_mul_eq_div] at hB_le
  rw [sub_self, Real.rpow_zero, div_inv_eq_mul, one_mul] at hrho
  exact ⟨hbddB, hB_le, hrho⟩

end LocalErrorBoundBridges

/-! ### Linear RSG convergence, iterate bounds, and asymptotic complexity -/

section LinearConvergenceDet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma det_linear_div_le {ε₀ α G κ : ℝ} (hε₀ : 0 < ε₀) (hα : 1 < α) (hG : 0 < G)
    (hκ : 0 < κ) {t k : ℕ} (ht : α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ)) :
    (rsgStageBound ε₀ α k / κ) ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ)) ≤
      rsgStageBound ε₀ α (k + 1) / 2 := by
  have hα_pos : 0 < α := by linarith
  have hη : 0 < rsgStepSize ε₀ α G 0 k := rsgStepSize_pos hε₀ hα_pos (by positivity) k
  have hlhs_pos : 0 < 2 * rsgStepSize ε₀ α G 0 k * (α ^ 2 * G ^ 2 / κ ^ 2) := by positivity
  calc (rsgStageBound ε₀ α k / κ) ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ))
      ≤ (rsgStageBound ε₀ α k / κ) ^ 2 /
          (2 * rsgStepSize ε₀ α G 0 k * (α ^ 2 * G ^ 2 / κ ^ 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlhs_pos
          (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = rsgStageBound ε₀ α (k + 1) / 2 := by
        rw [rsgStepSize_def, rsgStageBound_succ, show G ^ 2 + 0 ^ 2 = G ^ 2 by ring,
          rsgStageBound_def]
        field_simp [hG.ne', hκ.ne', hα_pos.ne', hε₀.ne']

/-- **Deterministic linear-rate stage bound**: under a global linear error bound with constant
`κ > 0` and `t ≥ α ^ 2 * G ^ 2 / κ ^ 2`, direct projection onto `optSet F K_dom` at every stage
gives exact `F x_k - optVal F K_dom ≤ rsgStageBound ε₀ α k` without an additive `+ ε` slack. -/
theorem det_rsg_linear_stage_le {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    {gSel : H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_dom) (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    ∀ k : ℕ,
      F (detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t k) - optVal F K_dom ≤
        rsgStageBound ε₀ α k := by
  have ht_pos : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht)
  have hclosed := hcomp.isClosed
  have hconv_sub := hF_conv.subset (subset_univ K_dom) hconvΩ
  intro k
  induction k with
  | zero => rw [detRsgFixedLoop_zero, rsgStageBound_zero]; exact hx₀_bound
  | succ k ih =>
    let xk := detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t k
    have hwk : xk ∈ K_dom := detRsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G gSel hx₀ t k
    let pk := closestOpt F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd xk
    have hpk_mem := closestOpt_mem F K_dom hopt hclosed hF_cont.continuousOn hconv_sub hbdd xk
    have hη : 0 < rsgStepSize ε₀ α G 0 k := rsgStepSize_pos hε₀ (by linarith) (by positivity) k
    have hsg := det_const_step_sg_le hne hcomp hconvΩ hconv_sub hη ht_pos hwk hpk_mem.1
      (fun s _ ↦ hg_sub _ (detSgTrajectory_mem hne hcomp hconvΩ _ gSel hwk s))
      (fun s _ ↦ hg_norm _ (detSgTrajectory_mem hne hcomp hconvΩ _ gSel hwk s))
    have hG2_term : G ^ 2 * rsgStepSize ε₀ α G 0 k / 2 = rsgStageBound ε₀ α (k + 1) / 2 := by
      rw [rsgStepSize_def, show G ^ 2 + 0 ^ 2 = G ^ 2 by ring]; field_simp [hG.ne']
    have hdist_le : ‖xk - pk‖ ≤ rsgStageBound ε₀ α k / κ := by
      rw [norm_sub_closestOpt_eq_infDist F K_dom hopt hclosed hF_cont.continuousOn
        hconv_sub hbdd xk]
      exact (hleb xk hwk).trans (div_le_div_of_nonneg_right ih hκ.le)
    have hterm2 : ‖xk - pk‖ ^ 2 / (2 * rsgStepSize ε₀ α G 0 k * (t : ℝ)) ≤
        rsgStageBound ε₀ α (k + 1) / 2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2)
        (by positivity)).trans (det_linear_div_le hε₀ hα hG hκ ht)
    rw [detRsgFixedLoop_succ]
    change F (detSgAvg K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G 0 k) gSel xk t) -
      optVal F K_dom ≤ rsgStageBound ε₀ α (k + 1)
    rw [← hpk_mem.2]; linarith

/-- **Deterministic linear-rate RSG convergence**: for `K = rsgStages ε₀ α ε` and
`t ≥ α ^ 2 * G ^ 2 / κ ^ 2`, `detRsgFixedLoop` achieves exact `ε`-optimality
`F x_K - optVal F K_dom ≤ ε` without assuming `(levelSet F K_dom ε).Nonempty`. -/
theorem linear_convergence_det {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ Set.univ F)
    (hbdd : BddBelow (F '' K_dom)) (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G ε κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    {gSel : H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_dom) (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    F (detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t (rsgStages ε₀ α ε)) -
      optVal F K_dom ≤ ε :=
  (det_rsg_linear_stage_le hne hcomp hconvΩ hF_cont hF_conv hbdd hopt hα hε₀ hG hκ hleb hx₀
    hx₀_bound ht hg_sub hg_norm (rsgStages ε₀ α ε)).trans (rsgStageBound_rsgStages_le hε₀ hα hε)

/-- **Deterministic iterate linear-rate RSG convergence**: running with tolerance `ε' = ε * κ`
(`K = rsgStages ε₀ α (ε * κ)`) yields both `F x_K - optVal F K_dom ≤ ε * κ` and
`Metric.infDist x_K (optSet F K_dom) ≤ ε`. -/
theorem linear_convergence_det_iterate {K_dom : Set H} (hne : K_dom.Nonempty)
    (hcomp : IsComplete K_dom) (hconvΩ : Convex ℝ K_dom) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ Set.univ F) (hbdd : BddBelow (F '' K_dom))
    (hopt : (optSet F K_dom).Nonempty)
    {α ε₀ G ε κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hκ : 0 < κ)
    (hleb : ∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ)
    {gSel : H → H} {x₀ : H} {t : ℕ} (hx₀ : x₀ ∈ K_dom) (hx₀_bound : F x₀ - optVal F K_dom ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ K_dom, gSel x ∈ subdiffOn F K_dom x)
    (hg_norm : ∀ x ∈ K_dom, ‖gSel x‖ ≤ G) :
    let xK := detRsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G gSel x₀ t
      (rsgStages ε₀ α (ε * κ))
    F xK - optVal F K_dom ≤ ε * κ ∧ Metric.infDist xK (optSet F K_dom) ≤ ε := by
  intro xK
  have hval := linear_convergence_det hne hcomp hconvΩ hF_cont hF_conv hbdd hopt hα hε₀ hG
    (mul_pos hε hκ) hκ hleb hx₀ hx₀_bound ht hg_sub hg_norm
  have hxK_mem := detRsgFixedLoop_mem hne hcomp hconvΩ α ε₀ G gSel hx₀ t (rsgStages ε₀ α (ε * κ))
  refine ⟨hval, (hleb xK hxK_mem).trans ?_⟩
  exact (div_le_div_of_nonneg_right hval hκ.le).trans_eq (mul_div_cancel_right₀ ε hκ.ne')

/-- **Sharpness against `2 * (ε * κ)` objective bounds**: if a point `x ∈ K_dom` only satisfies a
factor-2 objective bound `F x - optVal F K_dom ≤ 2 * (ε * κ)` under a global `κ`-linear error
bound, its distance to `optSet F K_dom` can equal `2 * ε > ε`. -/
theorem not_iterate_eps_of_two_eps_mul_kappa {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (h2ε : 2 * ε ≤ 1) :
    ∃ (K_dom : Set ℝ) (F : ℝ → ℝ) (x : ℝ),
      Continuous F ∧ ConvexOn ℝ Set.univ F ∧ BddBelow (F '' K_dom) ∧ (optSet F K_dom).Nonempty ∧
      (∀ w ∈ K_dom, Metric.infDist w (optSet F K_dom) ≤ (F w - optVal F K_dom) / κ) ∧
      x ∈ K_dom ∧ F x - optVal F K_dom ≤ 2 * (ε * κ) ∧
      ε < Metric.infDist x (optSet F K_dom) := by
  let K_dom : Set ℝ := Set.Icc 0 1
  let F : ℝ → ℝ := fun u ↦ κ * u
  have hF_nn : ∀ w ∈ K_dom, 0 ≤ F w := fun w hw ↦ mul_nonneg hκ.le hw.1
  have hbdd : BddBelow (F '' K_dom) := ⟨0, forall_mem_image.mpr hF_nn⟩
  have hopt_val : optVal F K_dom = 0 := le_antisymm
    (by simpa [F] using optVal_le_of_mem hbdd (show (0 : ℝ) ∈ K_dom from ⟨le_rfl, zero_le_one⟩))
    (le_csInf ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [F]⟩⟩ (forall_mem_image.mpr hF_nn))
  have hopt_eq : optSet F K_dom = {0} := by
    ext w; simp only [mem_optSet_iff, hopt_val, mem_singleton_iff, F]
    exact ⟨fun ⟨_, hw⟩ ↦ (mul_eq_zero.mp hw).resolve_left hκ.ne',
      fun hw ↦ by subst hw; exact ⟨⟨le_rfl, zero_le_one⟩, mul_zero κ⟩⟩
  refine ⟨K_dom, F, 2 * ε, continuous_const.mul continuous_id,
    (LinearMap.mul ℝ ℝ κ).convexOn convex_univ, hbdd, hopt_eq ▸ singleton_nonempty 0, ?_,
    ⟨by linarith, h2ε⟩, ?_, ?_⟩
  · intro w hw
    rw [hopt_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg hw.1, hopt_val,
      sub_zero]
    simp [F, hκ.ne']
  · rw [hopt_val, sub_zero]; dsimp only [F]; linarith
  · rw [hopt_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith

/-- **Asymptotic linear-rate iteration complexity**: as `ε → 0⁺`,
`⌈α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2⌉ * rsgStages ε₀ α ε` is
`O((α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2) * log_α (ε₀ / ε))`. -/
theorem linear_convergence_bigO {α ε₀ G V κ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hGV : 0 < G ^ 2 + V ^ 2) (hκ : 0 < κ) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun ε ↦ (Nat.ceil (α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2) : ℝ) * (rsgStages ε₀ α ε : ℝ))
      (fun ε ↦ (α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2) * Real.logb α (ε₀ / ε)) := by
  let q : ℝ := α ^ 2 * (G ^ 2 + V ^ 2) / κ ^ 2
  have hq : 0 < q := by positivity
  have hceil_q : (Nat.ceil q : ℝ) ≤ (1 + 1 / q) * q := by
    have h1 : (Nat.ceil q : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one hq.le).le
    have h2 : (1 / q) * q = 1 := one_div_mul_cancel hq.ne'
    linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (1 + 1 / q), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε₀ / α)] with ε ⟨hε_pos, hε_lt⟩
  have hlog_ge : 1 ≤ Real.logb α (ε₀ / ε) := by
    rw [Real.le_logb_iff_rpow_le hα (div_pos hε₀ hε_pos), Real.rpow_one, le_div_iff₀ hε_pos]
    nlinarith [(le_div_iff₀' (by linarith : 0 < α)).mp hε_lt.le]
  have hceil_K : (rsgStages ε₀ α ε : ℝ) ≤ 2 * Real.logb α (ε₀ / ε) := by
    rw [rsgStages_def]; linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hlog_ge)).le]
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hq.le (zero_le_one.trans hlog_ge))]
  calc (Nat.ceil q : ℝ) * (rsgStages ε₀ α ε : ℝ)
      ≤ ((1 + 1 / q) * q) * (2 * Real.logb α (ε₀ / ε)) :=
        mul_le_mul hceil_q hceil_K (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (1 + 1 / q) * (q * Real.logb α (ε₀ / ε)) := by ring

end LinearConvergenceDet

/-! ### Specializations to `lovaszExtension` and `truncatedLovaszObj` -/

section LovaszSpecializations

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Nonemptiness of the unit hypercube `unitCube n`. -/
theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty := ⟨0, fun _ ↦ by simp⟩

/-- Completeness of `unitCube n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isComplete_unitCube (n : ℕ) : IsComplete (unitCube n) := by
  have hclosed : IsClosed (unitCube n) := by
    rw [show unitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc 0 1 by
      ext x; simp [unitCube_def]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  exact hclosed.isComplete

/-- Convexity of `unitCube n`. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := fun _ hx _ hy _ _ ha hb hab i ↦
  (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab

/-- Continuity of `lovaszExtension f` on `EuclideanSpace ℝ (Fin n)` when `f ∅ = 0` and
`TauCeti.IsSubmodular f`. -/
theorem continuous_lovaszExtension {n : ℕ} {f : Finset (Fin n) → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) := by
  let φ : (Fin n ≃ Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun σ ↦ ∑ e : Fin n, greedyVec f σ e • EuclideanSpace.proj e
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) =
      Finset.univ.sup' Finset.univ_nonempty (fun σ (x : EuclideanSpace ℝ (Fin n)) ↦ φ σ x) := by
    funext x
    rw [lovaszExtension_eq_sup'_greedyVec h0 hf x.ofLp, Finset.sup'_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ ?_) (Finset.sup'_le _ _ fun σ _ ↦ ?_)
    · exact (by simp [φ, mul_comm] : (∑ e : Fin n, x e * greedyVec f σ e) = φ σ x).trans_le
        (Finset.le_sup' (fun τ : Fin n ≃ Fin n ↦ φ τ x) (Finset.mem_univ σ))
    · exact (by simp [φ, mul_comm] : φ σ x = ∑ e : Fin n, x e * greedyVec f σ e).trans_le
        (Finset.le_sup' (fun τ : Fin n ≃ Fin n ↦ ∑ e : Fin n, x e * greedyVec f τ e)
          (Finset.mem_univ σ))
  rw [heq]
  exact Continuous.finset_sup' Finset.univ_nonempty fun σ _ ↦ (φ σ).continuous

/-- Global convexity of `lovaszExtension f` on `EuclideanSpace ℝ (Fin n)` when `f ∅ = 0` and
`TauCeti.IsSubmodular f`. -/
theorem convexOn_univ_lovaszExtension {n : ℕ} {f : Finset (Fin n) → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using
    (hf.convexOn_lovaszExtension h0).2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab

/-- `optVal` and `optSet` characterization of `lovaszExtension f` on `unitCube n` when `f ∅ = 0`.
-/
theorem optVal_lovaszExtension_unitCube {n : ℕ} {f : Finset (Fin n) → ℝ} (h0 : f ∅ = 0) :
    BddBelow ((fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) '' unitCube n) ∧
      optVal (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) (unitCube n) =
        lovaszMinVal f ∧
      optSet (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) (unitCube n) =
        lovaszOptSet f := by
  obtain ⟨SStar, -, hSStar⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hmin_eq : lovaszMinVal f = f SStar := le_antisymm
    (Finset.inf'_le f (Finset.mem_univ SStar))
    (Finset.le_inf' Finset.univ_nonempty f fun S _ ↦ hSStar S (Finset.mem_univ S))
  have hge : ∀ y ∈ unitCube n, lovaszMinVal f ≤ lovaszExtension f y := fun y hy ↦
    hmin_eq ▸ lovaszExtension_ge_min_setFn h0 (fun e ↦ hy e) fun S ↦ hSStar S (Finset.mem_univ S)
  have hbdd : BddBelow ((fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) '' unitCube n) :=
    ⟨lovaszMinVal f, forall_mem_image.mpr hge⟩
  obtain ⟨xOpt, hxOpt⟩ := lovaszOptSet_nonempty h0
  have hopt_val : optVal (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) (unitCube n) =
      lovaszMinVal f :=
    le_antisymm
      ((lovaszExtension_eq_lovaszMinVal_of_mem_optSet h0 hxOpt) ▸ optVal_le_of_mem hbdd hxOpt.1)
      (le_csInf ⟨lovaszExtension f xOpt, mem_image_of_mem _ hxOpt.1⟩ (forall_mem_image.mpr hge))
  refine ⟨hbdd, hopt_val, ?_⟩
  ext x; rw [mem_optSet_iff_forall_le hbdd, mem_lovaszOptSet_iff]

/-- **Deterministic linear-rate RSG convergence for `lovaszExtension`**: there exists `κ > 0`
depending only on `f` such that projected RSG on `unitCube n` achieves both exact `ε`-objective
convergence at `K = rsgStages ε₀ α ε` and `ε`-iterate convergence at
`K = rsgStages ε₀ α (ε * κ)`. -/
theorem linear_convergence_lovaszExtension_det {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    ∃ κ > 0,
      ∀ {α ε₀ G ε : ℝ}, 1 < α → 0 < ε₀ → 0 < G → 0 < ε →
        ∀ {gSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℕ},
          x₀ ∈ unitCube n →
          lovaszExtension f x₀ - lovaszMinVal f ≤ ε₀ →
          (∀ x ∈ unitCube n, gSel x ∈ subdiffOn
            (fun y : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f y) (unitCube n) x) →
          (∀ x ∈ unitCube n, ‖gSel x‖ ≤ G) →
          (α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ) →
            lovaszExtension f ((detRsgFixedLoop (unitCube n) (unitCube_nonempty n)
              (isComplete_unitCube n) (convex_unitCube n) α ε₀ G gSel x₀ t
              (rsgStages ε₀ α ε) : EuclideanSpace ℝ (Fin n))) - lovaszMinVal f ≤ ε) ∧
          (α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ) →
            let xK : EuclideanSpace ℝ (Fin n) := detRsgFixedLoop (unitCube n) (unitCube_nonempty n)
              (isComplete_unitCube n) (convex_unitCube n) α ε₀ G gSel x₀ t
              (rsgStages ε₀ α (ε * κ))
            lovaszExtension f xK - lovaszMinVal f ≤ ε * κ ∧
            Metric.infDist xK (lovaszOptSet f) ≤ ε) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_lovaszExtension_error_bound h0 hf
  obtain ⟨hbdd, hopt_val, hopt_eq⟩ := optVal_lovaszExtension_unitCube h0
  have hopt_ne : (optSet (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x)
      (unitCube n)).Nonempty := hopt_eq ▸ lovaszOptSet_nonempty h0
  have hleb : ∀ w ∈ unitCube n,
      Metric.infDist w (optSet (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x)
        (unitCube n)) ≤ (lovaszExtension f w - optVal
          (fun x : EuclideanSpace ℝ (Fin n) ↦ lovaszExtension f x) (unitCube n)) / κ := by
    intro w hw; rw [hopt_eq, hopt_val]; exact hκ w hw
  refine ⟨κ, hκ_pos, ?_⟩
  intro α ε₀ G ε hα hε₀ hG hε gSel x₀ t hx₀ hx₀_b hg_sub hg_norm
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hres := linear_convergence_det (unitCube_nonempty n) (isComplete_unitCube n)
      (convex_unitCube n) (continuous_lovaszExtension h0 hf) (convexOn_univ_lovaszExtension h0 hf)
      hbdd hopt_ne hα hε₀ hG hε hκ_pos hleb hx₀ (hopt_val ▸ hx₀_b) ht hg_sub hg_norm
    rwa [hopt_val] at hres
  · have hres := linear_convergence_det_iterate (unitCube_nonempty n) (isComplete_unitCube n)
      (convex_unitCube n) (continuous_lovaszExtension h0 hf) (convexOn_univ_lovaszExtension h0 hf)
      hbdd hopt_ne hα hε₀ hG hε hκ_pos hleb hx₀ (hopt_val ▸ hx₀_b) ht hg_sub hg_norm
    rwa [hopt_val, hopt_eq] at hres

/-- Continuity of `truncatedLovaszObj p f` on `EuclideanSpace ℝ (Fin (m * n))` when each `f j`
is normalized and submodular. -/
theorem continuous_truncatedLovaszObj {m n : ℕ} (p : Fin m → ℝ)
    {f : Fin m → Finset (Fin n) → ℝ} (h0 : ∀ j, f j ∅ = 0)
    (hf : ∀ j, TauCeti.IsSubmodular (f j)) :
    Continuous (truncatedLovaszObj p f) := by
  have heq : truncatedLovaszObj p f = fun x : EuclideanSpace ℝ (Fin (m * n)) ↦
      ∑ j : Fin m, p j * lovaszExtension (f j)
        (WithLp.toLp 2 (fun e : Fin n ↦ x (finProdFinEquiv (j, e)))) := by
    funext x; rw [truncatedLovaszObj_def]
  rw [heq]
  refine continuous_finset_sum_real Finset.univ _ fun j _ ↦ continuous_const.mul ?_
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin (m * n)) ↦
      WithLp.toLp 2 (fun e : Fin n ↦ x (finProdFinEquiv (j, e)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun e ↦ (EuclideanSpace.proj (finProdFinEquiv (j, e))).continuous)
  exact (continuous_lovaszExtension (h0 j) (hf j)).comp hcoord

/-- Global convexity of `truncatedLovaszObj p f` when `p j ≥ 0` and each `f j` is normalized and
submodular. -/
theorem convexOn_univ_truncatedLovaszObj {m n : ℕ} {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    {f : Fin m → Finset (Fin n) → ℝ} (h0 : ∀ j, f j ∅ = 0)
    (hf : ∀ j, TauCeti.IsSubmodular (f j)) :
    ConvexOn ℝ Set.univ (truncatedLovaszObj p f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [truncatedLovaszObj_def, truncatedLovaszObj_def, truncatedLovaszObj_def, smul_eq_mul,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcomb : (fun e : Fin n ↦ (a • x + b • y) (finProdFinEquiv (j, e))) =
      a • (fun e : Fin n ↦ x (finProdFinEquiv (j, e))) +
        b • (fun e : Fin n ↦ y (finProdFinEquiv (j, e))) := by ext e; simp
  have hineq := ((hf j).convexOn_lovaszExtension (h0 j)).2
    (mem_univ (fun e : Fin n ↦ x (finProdFinEquiv (j, e))))
    (mem_univ (fun e : Fin n ↦ y (finProdFinEquiv (j, e)))) ha hb hab
  rw [← hcomb] at hineq; simp only [smul_eq_mul] at hineq; nlinarith [hp j]

/-- `optVal` and nonemptiness of `optSet` for `truncatedLovaszObj p f` on `unitCube (m * n)`. -/
theorem optVal_truncatedLovaszObj_unitCube {m n : ℕ} {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    {f : Fin m → Finset (Fin n) → ℝ} (h0 : ∀ j, f j ∅ = 0) :
    BddBelow (truncatedLovaszObj p f '' unitCube (m * n)) ∧
      optVal (truncatedLovaszObj p f) (unitCube (m * n)) =
        ∑ j : Fin m, p j * lovaszMinVal (f j) ∧
      (optSet (truncatedLovaszObj p f) (unitCube (m * n))).Nonempty := by
  choose xOpt hxOpt using fun j : Fin m ↦ lovaszOptSet_nonempty (h0 j)
  let xStar : EuclideanSpace ℝ (Fin (m * n)) :=
    WithLp.toLp 2 fun idx ↦ xOpt (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hxStar_cube : xStar ∈ unitCube (m * n) := fun _ ↦ (hxOpt _).1 _
  have hge : ∀ y ∈ unitCube (m * n),
      ∑ j : Fin m, p j * lovaszMinVal (f j) ≤ truncatedLovaszObj p f y := fun y hy ↦ by
    rw [truncatedLovaszObj_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    exact (lovaszExtension_eq_lovaszMinVal_of_mem_optSet (h0 j) (hxOpt j)).symm.trans_le
      ((hxOpt j).2 (WithLp.toLp 2 fun e ↦ y (finProdFinEquiv (j, e)))
        fun e ↦ hy (finProdFinEquiv (j, e)))
  have hxStar_val : truncatedLovaszObj p f xStar = ∑ j : Fin m, p j * lovaszMinVal (f j) := by
    rw [truncatedLovaszObj_def]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (p j * ·) ?_
    have hblk : (fun e : Fin n ↦ xStar (finProdFinEquiv (j, e))) = xOpt j := by
      ext e; change xOpt (finProdFinEquiv.symm (finProdFinEquiv (j, e))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, e))).2 = xOpt j e
      rw [Equiv.symm_apply_apply]
    rw [hblk, lovaszExtension_eq_lovaszMinVal_of_mem_optSet (h0 j) (hxOpt j)]
  have hbdd : BddBelow (truncatedLovaszObj p f '' unitCube (m * n)) :=
    ⟨∑ j : Fin m, p j * lovaszMinVal (f j), forall_mem_image.mpr hge⟩
  have hopt_val : optVal (truncatedLovaszObj p f) (unitCube (m * n)) =
      ∑ j : Fin m, p j * lovaszMinVal (f j) :=
    le_antisymm (hxStar_val ▸ optVal_le_of_mem hbdd hxStar_cube)
      (le_csInf ⟨truncatedLovaszObj p f xStar, mem_image_of_mem _ hxStar_cube⟩
        (forall_mem_image.mpr hge))
  exact ⟨hbdd, hopt_val, ⟨xStar, hxStar_cube, hxStar_val.trans hopt_val.symm⟩⟩

/-- **Deterministic linear-rate RSG convergence for `truncatedLovaszObj`**: for nonnegative weights
`p` and normalized submodular `f j`, there exists `κ > 0` yielding linear-rate objective and iterate
convergence over `unitCube (m * n)`. -/
theorem linear_convergence_truncatedLovaszObj_det {m n : ℕ} {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    {f : Fin m → Finset (Fin n) → ℝ} (h0 : ∀ j, f j ∅ = 0)
    (hf : ∀ j, TauCeti.IsSubmodular (f j)) :
    ∃ κ > 0,
      ∀ {α ε₀ G ε : ℝ}, 1 < α → 0 < ε₀ → 0 < G → 0 < ε →
        ∀ {gSel : EuclideanSpace ℝ (Fin (m * n)) → EuclideanSpace ℝ (Fin (m * n))}
          {x₀ : EuclideanSpace ℝ (Fin (m * n))} {t : ℕ},
          x₀ ∈ unitCube (m * n) →
          truncatedLovaszObj p f x₀ - ∑ j : Fin m, p j * lovaszMinVal (f j) ≤ ε₀ →
          (∀ x ∈ unitCube (m * n),
            gSel x ∈ subdiffOn (truncatedLovaszObj p f) (unitCube (m * n)) x) →
          (∀ x ∈ unitCube (m * n), ‖gSel x‖ ≤ G) →
          (α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ) →
            truncatedLovaszObj p f (detRsgFixedLoop (unitCube (m * n))
              (unitCube_nonempty (m * n)) (isComplete_unitCube (m * n)) (convex_unitCube (m * n))
              α ε₀ G gSel x₀ t (rsgStages ε₀ α ε)) -
              ∑ j : Fin m, p j * lovaszMinVal (f j) ≤ ε) ∧
          (α ^ 2 * G ^ 2 / κ ^ 2 ≤ (t : ℝ) →
            let xK := detRsgFixedLoop (unitCube (m * n)) (unitCube_nonempty (m * n))
              (isComplete_unitCube (m * n)) (convex_unitCube (m * n)) α ε₀ G gSel x₀ t
              (rsgStages ε₀ α (ε * κ))
            truncatedLovaszObj p f xK - ∑ j : Fin m, p j * lovaszMinVal (f j) ≤ ε * κ ∧
            Metric.infDist xK (optSet (truncatedLovaszObj p f) (unitCube (m * n))) ≤ ε) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_truncated_lovaszExtension_error_bound hp h0 hf
  obtain ⟨hbdd, hopt_val, hopt_ne⟩ := optVal_truncatedLovaszObj_unitCube hp h0
  have hopt_eq : optSet (truncatedLovaszObj p f) (unitCube (m * n)) =
      {x ∈ unitCube (m * n) |
        ∀ y ∈ unitCube (m * n), truncatedLovaszObj p f x ≤ truncatedLovaszObj p f y} := by
    ext x; exact mem_optSet_iff_forall_le hbdd
  have hleb : ∀ w ∈ unitCube (m * n),
      Metric.infDist w (optSet (truncatedLovaszObj p f) (unitCube (m * n))) ≤
        (truncatedLovaszObj p f w - optVal (truncatedLovaszObj p f) (unitCube (m * n))) / κ := by
    intro w hw; rw [hopt_eq, hopt_val]; exact hκ w hw
  refine ⟨κ, hκ_pos, ?_⟩
  intro α ε₀ G ε hα hε₀ hG hε gSel x₀ t hx₀ hx₀_b hg_sub hg_norm
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hres := linear_convergence_det (unitCube_nonempty (m * n)) (isComplete_unitCube (m * n))
      (convex_unitCube (m * n)) (continuous_truncatedLovaszObj p h0 hf)
      (convexOn_univ_truncatedLovaszObj hp h0 hf) hbdd hopt_ne hα hε₀ hG hε hκ_pos hleb hx₀
      (hopt_val ▸ hx₀_b) ht hg_sub hg_norm
    rwa [hopt_val] at hres
  · have hres := linear_convergence_det_iterate (unitCube_nonempty (m * n))
      (isComplete_unitCube (m * n)) (convex_unitCube (m * n))
      (continuous_truncatedLovaszObj p h0 hf) (convexOn_univ_truncatedLovaszObj hp h0 hf) hbdd
      hopt_ne hα hε₀ hG hε hκ_pos hleb hx₀ (hopt_val ▸ hx₀_b) ht hg_sub hg_norm
    rwa [hopt_val] at hres

end LovaszSpecializations

end Papers.arxiv_2207_02078
