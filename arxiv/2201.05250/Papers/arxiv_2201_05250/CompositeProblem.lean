module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.WijsmanAttouch

import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Composite Problem Primitives and Epigraphical Regularity

This module develops the foundational composite optimization primitives for
Johannes O. Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`,
Sections 1 and 2a):

1. **Terminology helpers**: approximate minimizers `epsArgmin`, relative domain boundary
   `relDomBdry`, and approximate generalized-equation solution sets `approxSolSet`.
2. **Epigraphical regularity (`IsEpiRegularAt`)**: coincidence of limiting and Fréchet
   subdifferentials, convexity of `innerLimitingSubdiff`, convex and `C¹` sufficient conditions,
   and `[Nontrivial]` witnesses.
3. **Canonical composite problem primitives**: `compositeObj`, `IsCompositeProblem`, normal-cone
   and convex-subdifferential bridges, and `[Nontrivial]` witnesses.

## Main declarations

- `Papers.arxiv_2201_05250.epsArgmin`, `Papers.arxiv_2201_05250.relDomBdry`,
  `Papers.arxiv_2201_05250.approxSolSet`.
- `Papers.arxiv_2201_05250.IsEpiRegularAt`,
  `Papers.arxiv_2201_05250.IsEpiRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff`,
  `Papers.arxiv_2201_05250.isEpiRegularAt_of_convex_epigraph`,
  `Papers.arxiv_2201_05250.isEpiRegularAt_coe_of_contDiffAt`.
- `Papers.arxiv_2201_05250.compositeObj`, `Papers.arxiv_2201_05250.IsCompositeProblem`,
  `Papers.arxiv_2201_05250.mem_innerLimitingSubdiff_iff_of_inGamma0`,
  `Papers.arxiv_2201_05250.mem_innerLimitingSubdiff_of_tendsto_inGamma0`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 1 (`\eqref{eqn:actualpr}`, `\eqref{eqn:approxpr}`, lines 93–105): `epsArgmin`,
  `epsArgmin_zero_of_exists_lt_top`, `relDomBdry`, `approxSolSet`, `approxSolSet_zero`,
  `IsEpiRegularAt`, `IsEpiRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff`,
  `IsEpiRegularAt.convex_innerLimitingSubdiff`, `isEpiRegularAt_of_convex_epigraph`,
  `isEpiRegularAt_coe_of_contDiffAt`.
- Section 2 (`(2.1)`, lines 116–130): `compositeObj`, `setOf_compositeObj_lt_top`,
  `IsCompositeProblem`, `innerLimitingSubdiff_charIndicator_eq_of_isClosed`,
  `mem_innerLimitingSubdiff_iff_of_inGamma0`, `mem_innerLimitingSubdiff_of_tendsto_inGamma0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Terminology Helpers: Approximate Minimizers, Relative Boundary, and Solution Sets -/

section Terminology

/-- The set of `ε`-approximate global minimizers `{x | f x < ⊤ ∧ f x ≤ ⨅ y, f y + ε}` of an
extended-real functional `f : α → EReal`. -/
def epsArgmin {α : Type*} (f : α → EReal) (ε : ℝ) : Set α :=
  {x | f x < ⊤ ∧ f x ≤ iInf f + (ε : EReal)}

/-- Definitional unfolding of `epsArgmin`. -/
theorem epsArgmin_def {α : Type*} (f : α → EReal) (ε : ℝ) :
    epsArgmin f ε = {x | f x < ⊤ ∧ f x ≤ iInf f + (ε : EReal)} := rfl

@[simp, grind =] theorem mem_epsArgmin_iff {α : Type*} {f : α → EReal} {ε : ℝ} {x : α} :
    x ∈ epsArgmin f ε ↔ f x < ⊤ ∧ f x ≤ iInf f + (ε : EReal) := Iff.rfl

/-- When `f` has nonempty effective domain (`∃ x, f x < ⊤`), `epsArgmin f 0` coincides with the set
of global minimizers `{x | IsMinOn f Set.univ x}`. -/
theorem epsArgmin_zero_of_exists_lt_top {α : Type*} {f : α → EReal} (hdom : ∃ x, f x < ⊤) :
    epsArgmin f 0 = {x | IsMinOn f Set.univ x} := by
  obtain ⟨x₀, hx₀⟩ := hdom; ext x
  simp only [mem_epsArgmin_iff, EReal.coe_zero, add_zero, mem_ofPred_eq]
  exact ⟨fun ⟨_, hle⟩ y _ ↦ hle.trans (iInf_le f y),
    fun hmin ↦ ⟨(hmin (mem_univ x₀)).trans_lt hx₀, le_iInf fun y ↦ hmin (mem_univ y)⟩⟩

/-- The relative boundary `C \ interior C` of a subset `C` excluding closure points outside `C`. -/
def relDomBdry {α : Type*} [TopologicalSpace α] (C : Set α) : Set α := C \ interior C

/-- Definitional unfolding of `relDomBdry`. -/
theorem relDomBdry_def {α : Type*} [TopologicalSpace α] (C : Set α) :
    relDomBdry C = C \ interior C := rfl

@[simp, grind =] theorem mem_relDomBdry_iff {α : Type*} [TopologicalSpace α] {C : Set α} {x : α} :
    x ∈ relDomBdry C ↔ x ∈ C ∧ x ∉ interior C := Iff.rfl

/-- The set of `δ`-solutions `{x | ∃ v ∈ T x, v ∈ Metric.closedBall 0 δ}` to `0 ∈ T x`. -/
def approxSolSet {α β : Type*} [PseudoMetricSpace β] [Zero β] (T : α → Set β) (δ : ℝ) : Set α :=
  {x | ∃ v ∈ T x, v ∈ Metric.closedBall 0 δ}

/-- Definitional unfolding of `approxSolSet`. -/
theorem approxSolSet_def {α β : Type*} [PseudoMetricSpace β] [Zero β] (T : α → Set β) (δ : ℝ) :
    approxSolSet T δ = {x | ∃ v ∈ T x, v ∈ Metric.closedBall 0 δ} := rfl

@[simp, grind =] theorem mem_approxSolSet_iff {α β : Type*} [PseudoMetricSpace β] [Zero β]
    {T : α → Set β} {δ : ℝ} {x : α} :
    x ∈ approxSolSet T δ ↔ ∃ v ∈ T x, v ∈ Metric.closedBall 0 δ := Iff.rfl

/-- At tolerance `δ = 0` in a metric space, `approxSolSet T 0` equals `{x | 0 ∈ T x}`. -/
@[simp] theorem approxSolSet_zero {α β : Type*} [MetricSpace β] [Zero β] (T : α → Set β) :
    approxSolSet T 0 = {x | 0 ∈ T x} := by ext x; simp

/-- Norm characterization of membership in `approxSolSet` when the codomain is seminormed. -/
theorem mem_approxSolSet_iff_norm {α β : Type*} [SeminormedAddCommGroup β] {T : α → Set β}
    {δ : ℝ} {x : α} : x ∈ approxSolSet T δ ↔ ∃ v ∈ T x, ‖v‖ ≤ δ := by
  simp [Metric.mem_closedBall, dist_zero_right]

end Terminology

/-! ### Epigraphical Regularity (`IsEpiRegularAt`) -/

section EpiRegularity

/-- An extended-real function `f : E → EReal` on a real seminormed space `E` is *epi-regular* at
`x : E` if `f x` is finite and `epigraph f` is normally regular at `(x, (f x).toReal)`. -/
def IsEpiRegularAt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal)

/-- Definitional unfolding of `IsEpiRegularAt`. -/
theorem isEpiRegularAt_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : IsEpiRegularAt f x =
      (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal)) := rfl

@[simp, grind =] theorem isEpiRegularAt_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} : IsEpiRegularAt f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal) := Iff.rfl

/-- Under `IsEpiRegularAt f x` on a real normed space, the limiting and Fréchet subdifferentials of
`f` at `x` coincide. -/
theorem IsEpiRegularAt.limitingSubdiff_eq_frechetSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hf : IsEpiRegularAt f x) :
    limitingSubdiff f x = frechetSubdiff f x := by
  have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hf.2.1 hf.1).symm
  ext ξ; rw [mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr, hf.2.2.2,
    epigraph_def, ← mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr]

/-- Under `IsEpiRegularAt f x` on a real inner product space, `innerLimitingSubdiff f x` equals
`innerFrechetSubdiff f x`. -/
theorem IsEpiRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : H}
    (hf : IsEpiRegularAt f x) : innerLimitingSubdiff f x = innerFrechetSubdiff f x := by
  ext g; simp [hf.limitingSubdiff_eq_frechetSubdiff]

/-- Under `IsEpiRegularAt f x` on a real inner product space, `innerLimitingSubdiff f x` is
convex. -/
theorem IsEpiRegularAt.convex_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H} (hf : IsEpiRegularAt f x) :
    Convex ℝ (innerLimitingSubdiff f x) :=
  hf.innerLimitingSubdiff_eq_innerFrechetSubdiff ▸ convex_innerFrechetSubdiff f x

/-- Any extended-real function with convex epigraph is epi-regular wherever finite. -/
theorem isEpiRegularAt_of_convex_epigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} (hf : Convex ℝ (epigraph f)) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    IsEpiRegularAt f x :=
  ⟨hbot, htop, hf.isNormallyRegularAt (by simp [EReal.le_coe_toReal htop])⟩

private lemma frechetNormalCone_epigraph_coe_apply_eq_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {L : E →L[ℝ] ℝ} {u : E} {α : ℝ}
    {η : (E × ℝ) →L[ℝ] ℝ} (hd : HasFDerivAt g L u)
    (hη : η ∈ frechetNormalCone (epigraph (fun y ↦ (g y : EReal))) (u, α)) :
    η (0, 1) ≤ 0 ∧ ∀ v : E, η (v, L v) = 0 := by
  have hgu : g u ≤ α := EReal.coe_le_coe_iff.1 hη.1
  have hsnd : η (0, 1) ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hη).2 ε hε
    let t := δ / 2; have ht : 0 < t := half_pos hδ
    have hsub : (u, α + t) - (u, α) = t • ((0 : E), (1 : ℝ)) := by ext <;> simp
    have hnorm : ‖(u, α + t) - (u, α)‖ = t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]; simp
    have hineq := hball (u, α + t)
      (by simp only [mem_epigraph_iff, EReal.coe_le_coe_iff]; linarith)
      (hnorm.symm ▸ half_lt_self hδ)
    rw [hnorm, hsub, η.map_smul, smul_eq_mul] at hineq
    linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * η (0, 1) ≤ t * ε)]
  have hdir : ∀ v : E, η (v, L v) ≤ 0 := fun v ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    let ε' := ε / (‖(v, L v)‖ + 1); have hε' : 0 < ε' := div_pos hε (by positivity)
    let q : ℝ → E × ℝ := fun t ↦ (u + t • v, α + g (u + t • v) - g u)
    have hq0 : q 0 = (u, α) := by simp [q]
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hd0 : HasFDerivAt g L (u + (0 : ℝ) • v) := by simpa using hd
    have hqd : HasDerivAt q (v, L v) 0 :=
      hline.prodMk (((hd0.comp_hasDerivAt (0 : ℝ) hline).const_add α).sub_const (g u))
    have hslope := hqd.tendsto_slope_zero_right
    have hq_mem : ∀ t : ℝ, q t ∈ epigraph (fun y ↦ (g y : EReal)) := fun t ↦ by
      simp only [mem_epigraph_iff, EReal.coe_le_coe_iff, q]; linarith
    have hq_cont : Tendsto q (𝓝[>] 0) (𝓝 (u, α)) :=
      hq0 ▸ hqd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hη).2 ε' hε'
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        η (t⁻¹ • (q t - (u, α))) ≤ ε' * ‖t⁻¹ • (q t - (u, α))‖ := by
      filter_upwards [self_mem_nhdsWithin,
        hq_cont.eventually (Metric.ball_mem_nhds (u, α) hδ)] with t (ht : 0 < t) htb
      have hb := hball (q t) (hq_mem t) (by simpa [dist_eq_norm] using Metric.mem_ball.1 htb)
      rw [η.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
        ← mul_assoc, mul_comm ε' t⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (inv_nonneg.2 ht.le)
    have hlim_lhs : Tendsto (fun t : ℝ ↦ η (t⁻¹ • (q t - (u, α)))) (𝓝[>] 0) (𝓝 (η (v, L v))) :=
      ((η.continuous.tendsto (v, L v)).comp hslope).congr fun t ↦ by simp [hq0]
    have hlim_rhs : Tendsto (fun t : ℝ ↦ ε' * ‖t⁻¹ • (q t - (u, α))‖) (𝓝[>] 0)
        (𝓝 (ε' * ‖(v, L v)‖)) :=
      (tendsto_const_nhds.mul ((continuous_norm.tendsto (v, L v)).comp hslope)).congr fun t ↦ by
        simp [hq0]
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
    have hbd : ε' * ‖(v, L v)‖ ≤ ε := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (v, L v)]
    linarith
  refine ⟨hsnd, fun v ↦ le_antisymm (hdir v) ?_⟩
  have hneg := hdir (-v)
  rw [map_neg, show (-v, -L v) = -(v, L v) from rfl, map_neg] at hneg; linarith

/-- Any `C¹` real-valued function `g : E → ℝ` at `x` is epi-regular at `x` when coerced to
`EReal`. -/
theorem isEpiRegularAt_coe_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 1 g x) :
    IsEpiRegularAt (fun y ↦ (g y : EReal)) x := by
  let S := epigraph (fun y ↦ (g y : EReal))
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ⟨by simp, ?_⟩⟩
  refine Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone S (x, g x))
  rintro Φ ⟨p, η, hmem, hp, hη⟩
  have hdiff_ev : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ g u :=
    (hg.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hcont_fd : ContinuousAt (fderiv ℝ g) x := hg.continuousAt_fderiv one_ne_zero
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto (x, g x)).comp hp
  have hev := hp1.eventually hdiff_ev
  have hsnd_le : Φ (0, 1) ≤ 0 :=
    le_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto Φ).comp
      hη) (hev.mono fun n hn ↦
        (frechetNormalCone_epigraph_coe_apply_eq_of_hasFDerivAt hn.hasFDerivAt (hmem n)).1)
  let c : ℝ := -(Φ (0, 1))
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hΦ_eq : Φ = c • epigraphLinear (fderiv ℝ g x) := ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ by
    have hlim_lhs : Tendsto (fun n ↦ η n (v, s)) atTop (𝓝 (Φ (v, s))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (v, s)).continuous.tendsto Φ).comp hη
    have hlim_c : Tendsto (fun n ↦ -(η n (0, 1))) atTop (𝓝 c) :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto Φ).comp hη).neg
    have hlim_fd : Tendsto (fun n ↦ fderiv ℝ g (p n).1 v) atTop (𝓝 (fderiv ℝ g x v)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (fderiv ℝ g x)).comp
        (hcont_fd.tendsto.comp hp1)
    have hlim_rhs : Tendsto (fun n ↦ (-(η n (0, 1))) * (fderiv ℝ g (p n).1 v - s)) atTop
        (𝓝 (c * (fderiv ℝ g x v - s))) := hlim_c.mul (hlim_fd.sub tendsto_const_nhds)
    have heq_ev : (fun n ↦ η n (v, s)) =ᶠ[atTop]
        fun n ↦ (-(η n (0, 1))) * (fderiv ℝ g (p n).1 v - s) := hev.mono fun n hn ↦ by
      have hvan :=
        (frechetNormalCone_epigraph_coe_apply_eq_of_hasFDerivAt hn.hasFDerivAt (hmem n)).2 v
      have hsplit : (v, s) = (v, fderiv ℝ g (p n).1 v) +
          (s - fderiv ℝ g (p n).1 v) • ((0 : E), (1 : ℝ)) := by ext <;> simp
      dsimp only
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hvan, zero_add, smul_eq_mul]; ring
    simpa [epigraphLinear_apply, mul_sub] using
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq_ev.symm)
  rw [hΦ_eq]
  refine smul_mem_frechetNormalCone hc ?_
  exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
    (f := fun y ↦ (g y : EReal)) rfl).1
      (hg.differentiableAt one_ne_zero).hasFDerivAt.mem_frechetSubdiff

/-- Positive `[Nontrivial]` witness for `IsEpiRegularAt`: on any nontrivial real normed space `E`,
the quadratic potential `halfNormSq` is epi-regular at `0` and nonconstant. -/
theorem exists_nontrivial_isEpiRegularAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (f : E → EReal) (x y : E), x ≠ y ∧ f x ≠ f y ∧ IsEpiRegularAt f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨halfNormSq, 0, v, hv.symm, ?_, isEpiRegularAt_of_convex_epigraph
    inGamma0_halfNormSq.convex_epigraph (halfNormSq_ne_bot 0) (halfNormSq_ne_top 0)⟩
  rw [halfNormSq_zero, halfNormSq_apply, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact (show (0 : ℝ) < (2 : ℝ)⁻¹ * ‖v‖ ^ 2 by positivity).ne

/-- Negative `[Nontrivial]` witness for `IsEpiRegularAt`: on any nontrivial complete real inner
product space `H`, `x ↦ ((-|⟪v, x⟫_ℝ| : ℝ) : EReal)` for a unit vector `v` is finite everywhere
yet fails `IsEpiRegularAt` at `0`. -/
theorem exists_nontrivial_not_isEpiRegularAt (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → EReal) (x : H), f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ¬ IsEpiRegularAt f x := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  let v : H := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let f : H → EReal := fun x ↦ ((-|⟪v, x⟫_ℝ| : ℝ) : EReal)
  refine ⟨f, 0, EReal.coe_ne_bot _, EReal.coe_ne_top _, fun hreg ↦ ?_⟩
  have h_empty : innerFrechetSubdiff f 0 = ∅ := eq_empty_of_forall_notMem fun g hg ↦ by
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hg).2.2 (1 / 2) (by norm_num)
    let y : H := (δ / 2) • v
    have hy_norm : ‖y‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, hv_norm, mul_one]
    have hvy : ⟪v, y⟫_ℝ = δ / 2 := by
      dsimp [y]; rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
    have h1 := hball y (by rw [sub_zero, hy_norm]; exact half_lt_self hδ)
    have h2 := hball (-y) (by rw [sub_zero, norm_neg, hy_norm]; exact half_lt_self hδ)
    simp only [f, inner_zero_right, abs_zero, neg_zero, EReal.coe_zero, EReal.toReal_zero,
      zero_add, sub_zero, inner_neg_right, norm_neg, hy_norm, hvy, abs_neg,
      abs_of_pos (half_pos hδ), EReal.coe_le_coe_iff] at h1 h2
    linarith
  let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let uSeq : ℕ → H := fun n ↦ tSeq n • v
  have h_mem : -v ∈ innerLimitingSubdiff f 0 := by
    rw [mem_innerLimitingSubdiff_iff_exists_seq]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, uSeq, fun _ ↦ -v, fun n ↦ ?_, ?_, ?_,
      tendsto_const_nhds⟩
    · rw [mem_innerFrechetSubdiff_iff_exists_pos]
      have ht_pos : 0 < tSeq n := by dsimp [tSeq]; positivity
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨tSeq n, ht_pos, fun y hy ↦ ?_⟩⟩
      have hvu : ⟪v, uSeq n⟫_ℝ = tSeq n := by
        dsimp [uSeq]; rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
      have hvy_pos : 0 ≤ ⟪v, y⟫_ℝ := by
        have hcs : |⟪v, y - uSeq n⟫_ℝ| ≤ ‖y - uSeq n‖ := by
          simpa [hv_norm, one_mul] using abs_real_inner_le_norm v (y - uSeq n)
        rw [inner_sub_right, hvu] at hcs
        linarith [(abs_le.1 hcs).1, hy]
      have hin : ⟪-v, y - uSeq n⟫_ℝ = -⟪v, y⟫_ℝ + tSeq n := by
        rw [inner_neg_left, inner_sub_right, hvu]; ring
      simp only [f, EReal.toReal_coe, hvu, abs_of_pos ht_pos, abs_of_nonneg hvy_pos, hin,
        EReal.coe_le_coe_iff]
      linarith [mul_nonneg hε.le (norm_nonneg (y - uSeq n))]
    · simpa [uSeq, tSeq, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    · have hvu_seq : ∀ n, f (uSeq n) = ((-tSeq n : ℝ) : EReal) := fun n ↦ by
        have ht_pos : 0 < tSeq n := by dsimp [tSeq]; positivity
        simp [f, uSeq, inner_smul_right, hv_norm, abs_of_pos ht_pos]
      simp only [hvu_seq, f, inner_zero_right, abs_zero, neg_zero, EReal.toReal_coe, tSeq]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  rw [hreg.innerLimitingSubdiff_eq_innerFrechetSubdiff, h_empty] at h_mem
  exact h_mem

end EpiRegularity

/-! ### Canonical Composite Problem Primitives -/

section CompositePrimitives

/-- Closed-set normal cone bridge: for a closed set `X` in a real inner product space,
`innerLimitingSubdiff (charIndicator X) x = innerLimitingNormalCone X x`. -/
theorem innerLimitingSubdiff_charIndicator_eq_of_isClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} (hX : IsClosed X) (x : H) :
    innerLimitingSubdiff (charIndicator X) x = innerLimitingNormalCone X x := by
  ext g; rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingNormalCone_iff]
  exact mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed hX

/-- In a Hilbert space, for `h ∈ InGamma0`, `innerLimitingSubdiff h z` coincides with the
convex subdifferential. -/
theorem mem_innerLimitingSubdiff_iff_of_inGamma0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → EReal} (hh : InGamma0 h) {z g : H} :
    g ∈ innerLimitingSubdiff h z ↔
      h z ≠ ⊤ ∧ ∀ z' : H, h z + (⟪g, z' - z⟫_ℝ : EReal) ≤ h z' := by
  constructor
  · intro hg
    have htop : h z ≠ ⊤ := ne_top_of_mem_limitingSubdiff hg
    have hmord : innerSL ℝ g ∈ mordukhovichSubdiff h z :=
      limitingSubdiff_subset_mordukhovichSubdiff h z hg
    rw [mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph hh.convex_epigraph hh.ne_bot htop,
      TauCeti.mem_subdifferential_iff] at hmord
    exact ⟨htop, hmord.2.2⟩
  · rintro ⟨htop, hle⟩
    have hsub : innerSL ℝ g ∈ TauCeti.subdifferential (evalPairing H) h z :=
      (TauCeti.mem_subdifferential_iff (evalPairing H)).2 ⟨hh.ne_bot z, htop, hle⟩
    exact frechetSubdiff_subset_limitingSubdiff h z (subdifferential_subset_frechetSubdiff hsub)

/-- Sequential closed-graph property of `innerLimitingSubdiff` for `h ∈ InGamma0` on a Hilbert
space. -/
theorem mem_innerLimitingSubdiff_of_tendsto_inGamma0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → EReal} (hh : InGamma0 h)
    {zSeq gSeq : ℕ → H} {z g : H} (hz : Tendsto zSeq atTop (𝓝 z))
    (hg : Tendsto gSeq atTop (𝓝 g)) (hmem : ∀ k, gSeq k ∈ innerLimitingSubdiff h (zSeq k)) :
    g ∈ innerLimitingSubdiff h z := by
  have hmem' : ∀ k, h (zSeq k) ≠ ⊤ ∧
      ∀ z' : H, h (zSeq k) + (⟪gSeq k, z' - zSeq k⟫_ℝ : EReal) ≤ h z' :=
    fun k ↦ (mem_innerLimitingSubdiff_iff_of_inGamma0 hh).1 (hmem k)
  obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
  have hbd_seq : ∀ k, (h (zSeq k)).toReal ≤ (h z₀).toReal - ⟪gSeq k, z₀ - zSeq k⟫_ℝ := fun k ↦ by
    have hineq := (hmem' k).2 z₀
    rw [← EReal.coe_toReal (hmem' k).1 (hh.ne_bot _), ← EReal.coe_toReal hz₀ (hh.ne_bot z₀),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq; linarith
  have hlim_z₀ : Tendsto (fun k ↦ (h z₀).toReal - ⟪gSeq k, z₀ - zSeq k⟫_ℝ) atTop
      (𝓝 ((h z₀).toReal - ⟪g, z₀ - z⟫_ℝ)) :=
    tendsto_const_nhds.sub (hg.inner (tendsto_const_nhds.sub hz))
  have htop : h z ≠ ⊤ := fun hzt ↦ by
    let M : ℝ := (h z₀).toReal - ⟪g, z₀ - z⟫_ℝ + 1
    have hlsc := hh.lowerSemicontinuous z (M : EReal)
      (by change (M : EReal) < h z; rw [hzt]; exact EReal.coe_lt_top M)
    obtain ⟨k, hk_gt, hk_lt⟩ := ((hz.eventually hlsc).and
      (hlim_z₀.eventually (Iio_mem_nhds (show (h z₀).toReal - ⟪g, z₀ - z⟫_ℝ < M by
        dsimp [M]; linarith)))).exists
    change (M : EReal) < h (zSeq k) at hk_gt
    rw [← EReal.coe_toReal (hmem' k).1 (hh.ne_bot _), EReal.coe_lt_coe_iff] at hk_gt
    linarith [hbd_seq k]
  set rz : ℝ := (h z).toReal
  have hz_eq : h z = (rz : EReal) := (EReal.coe_toReal htop (hh.ne_bot z)).symm
  have hz_conv : Tendsto (fun k ↦ (h (zSeq k)).toReal) atTop (𝓝 rz) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlsc := hh.lowerSemicontinuous z ((rz - ε : ℝ) : EReal)
      (by change ((rz - ε : ℝ) : EReal) < h z; rw [hz_eq, EReal.coe_lt_coe_iff]; linarith)
    have hlim_z : Tendsto (fun k ↦ rz - ⟪gSeq k, z - zSeq k⟫_ℝ) atTop (𝓝 rz) := by
      simpa using
        (tendsto_const_nhds (x := rz)).sub (hg.inner ((tendsto_const_nhds (x := z)).sub hz))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hz.eventually hlsc).and (hlim_z.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hN k hk
    change ((rz - ε : ℝ) : EReal) < h (zSeq k) at hl
    rw [← EReal.coe_toReal (hmem' k).1 (hh.ne_bot _), EReal.coe_lt_coe_iff] at hl
    have hup_k : (h (zSeq k)).toReal ≤ rz - ⟪gSeq k, z - zSeq k⟫_ℝ := by
      have hineq := (hmem' k).2 z
      rw [← EReal.coe_toReal (hmem' k).1 (hh.ne_bot _), hz_eq, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hineq; linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 hh]
  refine ⟨htop, fun z' ↦ ?_⟩
  rcases eq_or_ne (h z') ⊤ with hz' | hz'
  · rw [hz']; exact le_top
  · rw [hz_eq, ← EReal.coe_toReal hz' (hh.ne_bot z'), ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_tendsto' (hz_conv.add (hg.inner (tendsto_const_nhds.sub hz))) fun k ↦ ?_
    have hineq := (hmem' k).2 z'
    rwa [← EReal.coe_toReal (hmem' k).1 (hh.ne_bot _), ← EReal.coe_toReal hz' (hh.ne_bot z'),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq

section FixedDims

variable {n m : ℕ}

/-- The composite objective function `ϕ(x) = charIndicator X x + h (F x)` on
`EuclideanSpace ℝ (Fin n)`. -/
def compositeObj (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  charIndicator X x + h (F x)

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    compositeObj X h F = fun x ↦ charIndicator X x + h (F x) := rfl

@[simp, grind =] theorem compositeObj_apply (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj X h F x = charIndicator X x + h (F x) := rfl

/-- On `x ∈ X`, `compositeObj X h F x` reduces to `h (F x)`. -/
theorem compositeObj_of_mem {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    compositeObj X h F x = h (F x) := by simp [hx]

/-- Outside `X`, `compositeObj X h F x = ⊤` whenever `h (F x) ≠ ⊥`. -/
theorem compositeObj_of_notMem_of_ne_bot {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ X) (hbot : h (F x) ≠ ⊥) :
    compositeObj X h F x = ⊤ := by simp [hx, EReal.top_add_of_ne_bot hbot]

/-- Effective domain characterization: when `h` never takes `⊥`, `{x | compositeObj X h F x < ⊤}`
equals `{x ∈ X | h (F x) < ⊤}`. -/
theorem setOf_compositeObj_lt_top (X : Set (EuclideanSpace ℝ (Fin n)))
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hbot : ∀ z, h z ≠ ⊥) :
    {x | compositeObj X h F x < ⊤} = {x ∈ X | h (F x) < ⊤} := by
  ext x; by_cases hx : x ∈ X <;> simp [hx, EReal.top_add_of_ne_bot (hbot (F x))]

/-- Universal structural assumptions for composite optimization: `X` is nonempty and closed, `h`
is proper, lower semicontinuous, and convex (`InGamma0 h`), and `F` is locally Lipschitz. -/
def IsCompositeProblem (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ InGamma0 h ∧ LocallyLipschitz F

/-- Definitional unfolding of `IsCompositeProblem`. -/
theorem isCompositeProblem_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsCompositeProblem X h F = (X.Nonempty ∧ IsClosed X ∧ InGamma0 h ∧ LocallyLipschitz F) := rfl

@[simp, grind =] theorem isCompositeProblem_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsCompositeProblem X h F ↔ X.Nonempty ∧ IsClosed X ∧ InGamma0 h ∧ LocallyLipschitz F := Iff.rfl

/-- Nonemptiness of the constraint set `X` under `IsCompositeProblem`. -/
theorem IsCompositeProblem.nonempty {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) : X.Nonempty := hp.1

/-- Closedness of the constraint set `X` under `IsCompositeProblem`. -/
theorem IsCompositeProblem.isClosed {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) : IsClosed X := hp.2.1

/-- Properness, lower semicontinuity, and convexity (`InGamma0`) of `h` under
`IsCompositeProblem`. -/
theorem IsCompositeProblem.inGamma0 {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) : InGamma0 h := hp.2.2.1

/-- Local Lipschitzness of the inner mapping `F` under `IsCompositeProblem`. -/
theorem IsCompositeProblem.locallyLipschitz {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) : LocallyLipschitz F := hp.2.2.2

/-- Under `IsCompositeProblem`, `compositeObj X h F` never takes the value `⊥`. -/
theorem IsCompositeProblem.compositeObj_ne_bot {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj X h F x ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨charIndicator_ne_bot X x, hp.inGamma0.ne_bot (F x)⟩

/-- Under `IsCompositeProblem`, `compositeObj X h F` is lower semicontinuous. -/
theorem IsCompositeProblem.lowerSemicontinuous_compositeObj
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) : LowerSemicontinuous (compositeObj X h F) :=
  (lowerSemicontinuous_charIndicator_iff.2 hp.isClosed).add'
    (hp.inGamma0.lowerSemicontinuous.comp hp.locallyLipschitz.continuous) fun x ↦
      EReal.continuousAt_add (.inr (hp.inGamma0.ne_bot (F x))) (.inl (charIndicator_ne_bot X x))

/-- Under `IsCompositeProblem`, each scalar coordinate `x' ↦ (F x').ofLp i` is locally Lipschitz
at every `x`. -/
theorem IsCompositeProblem.isLocallyLipschitzAt_coord
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocallyLipschitzAt (fun x' ↦ (F x').ofLp i) x := by
  have hproj : LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun y z ↦ by
      simpa [one_mul, dist_eq_norm] using PiLp.norm_apply_le (y - z) i).locallyLipschitz
  exact locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hproj.comp hp.locallyLipschitz) x

/-- Positive `[Nontrivial]` witness for `IsCompositeProblem` in dimension `n ≥ 1`. -/
theorem exists_nontrivial_isCompositeProblem (hn : 1 ≤ n) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (a b : EuclideanSpace ℝ (Fin n)),
      a ≠ b ∧ a ∈ X ∧ b ∉ X ∧ IsCompositeProblem X h F := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨Metric.closedBall 0 1, halfNormSq, fun _ ↦ 0, 0, (2 : ℝ) • e₀, ?_,
    Metric.mem_closedBall_self zero_le_one, ?_, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    Metric.isClosed_closedBall, inGamma0_halfNormSq, LocallyLipschitz.const 0⟩
  · intro heq
    have hnorm := congrArg (‖·‖) heq
    rw [norm_zero, norm_smul, Real.norm_of_nonneg zero_le_two, he₀_norm, mul_one] at hnorm
    norm_num at hnorm
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
      he₀_norm, mul_one]; norm_num

/-- Negative `[Nontrivial]` witness for `IsCompositeProblem` in dimension `n ≥ 1`: an open ball
constraint violates closedness of `X`. -/
theorem exists_nontrivial_not_isCompositeProblem (hn : 1 ≤ n) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      X.Nonempty ∧ InGamma0 h ∧ LocallyLipschitz F ∧ ¬ IsCompositeProblem X h F := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have hn1 := congrArg (‖·‖) h; simp at hn1⟩⟩
  refine ⟨Metric.ball 0 1, halfNormSq, fun _ ↦ 0, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    inGamma0_halfNormSq, LocallyLipschitz.const 0, fun hp ↦ ?_⟩
  have hcl := hp.isClosed.closure_eq
  rw [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] at hcl
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hu_op : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hcl ▸ by
    simp [Metric.mem_closedBall, dist_zero_right, hu_norm]
  simp [Metric.mem_ball, dist_zero_right, hu_norm] at hu_op

end FixedDims

end CompositePrimitives

end Papers.arxiv_2201_05250
