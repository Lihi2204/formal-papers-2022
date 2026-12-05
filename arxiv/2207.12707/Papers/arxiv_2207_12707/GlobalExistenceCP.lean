module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12707.Existence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence for `(CP)`, Coercive Extension, and Scalar Counterexamples

This module formalizes Section 3.2 of Sonntag and Peitz (`arXiv:2207.12707v1`) on top of
`Papers.arxiv_2207_12707.Existence`:
* Reduction of the sign-consistent first-order inclusion `IsRepairedDISolution` to global
  Carathéodory solutions `IsCPSolution` of `(CP)` in arbitrary real Hilbert spaces.
* Global Carathéodory existence for `(CP)` in finite dimensions under global Lipschitz gradients
  (repaired regularity version of Theorem 3.9), plus global bounded existence under bounded-set
  Lipschitz gradients and coercivity of one objective component (Remark 3.10).
* Compiling scalar counterexamples on `H = ℝ`, `ι = Fin 2`, `J x = ![x, -x]`, `α = 1`, `x₀ = 0`,
  `v₀ = 1` documenting the `argMinInner` sign discrepancy (when `α > 0`) and the failure of global
  classical `C^2` regularity across `t = Real.log 2`.

## Main declarations

* `Papers.arxiv_2207_12707.cpSecondComp`, `cpSetValuedMap`, `IsRepairedDISolutionOn`,
  `IsRepairedDISolution`, `mem_cpSecondComp_iff_imog_eq_zero`,
  `isCPSolution_of_isRepairedDISolution`, `isCPSolution_of_isDISolution_of_nonpos`:
  sign-repaired first-order differential inclusion and Carathéodory `(CP)` reduction.
* `Papers.arxiv_2207_12707.exists_global_isRepairedDISolution`,
  `exists_global_isCPSolution`, `exists_global_isCPSolution_of_coercive`: finite-dimensional global
  Carathéodory existence under global Lipschitz gradients and under bounded-set Lipschitz gradients
  with a coercive objective component.
* `Papers.arxiv_2207_12707.not_isCPSolution_of_isDISolution_counterexample`,
  `not_exists_c2_solution_imog_counterexample`: verified scalar counterexamples.

## Source correspondence

* Section 3.2 (`\label{thm:DI_sol_is_CP_sol}`, Theorem 3.9, Remark 3.10) in
  `paper_arXiv.tex` (`arXiv:2207.12707v1`).
-/

public section

namespace Papers.arxiv_2207_12707

open MeasureTheory Filter Set
open scoped Pointwise InnerProductSpace Topology NNReal ENNReal

/-! ### Private energy and coercive a priori helpers -/

section CoerciveHelpers

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma prodL2_norm_le_add_norm (q : WithLp 2 (H × H)) :
    ‖q‖ ≤ ‖q.ofLp.1‖ + ‖q.ofLp.2‖ := by
  have hsq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hle : ‖q‖ ^ 2 ≤ (‖q.ofLp.1‖ + ‖q.ofLp.2‖) ^ 2 := by
    nlinarith [norm_nonneg q.ofLp.1, norm_nonneg q.ofLp.2]
  exact (abs_le_of_sq_le_sq' hle (by positivity)).2

private lemma hasGradientAt_half_norm_sq (v : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) v v := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h : H ↦ (1 / 2 : ℝ) * ‖v + h‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 -
      (InnerProductSpace.toDual ℝ H v) h) = fun h : H ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h; rw [InnerProductSpace.toDual_apply_apply, norm_add_sq_real]; ring
  rw [hdiff, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos two_pos hc)] with h hh
  have hh_lt : ‖h‖ < 2 * c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  rw [Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg h]

private lemma energy_le_init_of_cpDir [Finite ι] {J : H → ι → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i)))
    {α : ℝ} (hα : 0 < α) {u₀ v₀ : H} {τ : ℝ} {u v : ℝ → H}
    (hsol : IsGenDISolutionOn J α (-α • ContinuousLinearMap.id ℝ H) u₀ v₀ τ u v) (i₀ : ι) :
    ∀ t ∈ Set.Icc 0 τ, imogEnergy J i₀ u v t ≤ imogEnergy J i₀ u v 0 := by
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i₀⟩
  rcases isGenDISolutionOn_iff.mp hsol with ⟨hτ, hu0, hv0, a, hv_int, ha_int, hrep, hae⟩
  let e : (H × H) ≃L[ℝ] WithLp 2 (H × H) := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm
  let i₁ : H →L[ℝ] WithLp 2 (H × H) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ H H)
  let i₂ : H →L[ℝ] WithLp 2 (H × H) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ H H)
  let p : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (u s, v s)
  let w : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (v s, a s)
  have hw_eq : w = fun s ↦ i₁ (v s) + i₂ (a s) := by
    ext s : 1; apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext (add_zero (v s)).symm (zero_add (a s)).symm
  have hw_int : IntervalIntegrable w volume 0 τ := by
    rw [hw_eq]
    exact ⟨(i₁.integrable_comp hv_int.1).add (i₂.integrable_comp ha_int.1),
      (i₁.integrable_comp hv_int.2).add (i₂.integrable_comp ha_int.2)⟩
  have hp0 : p 0 = WithLp.toLp 2 (u₀, v₀) := (WithLp.equiv 2 (H × H)).injective (Prod.ext hu0 hv0)
  have hp_rep : ∀ r ∈ Set.Icc 0 τ, p r = p 0 + ∫ s in (0 : ℝ)..r, w s := by
    intro r hr; rw [hp0]
    have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 τ :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hτ.le])
    have hi₁ : IntervalIntegrable (fun s ↦ i₁ (v s)) volume 0 r :=
      ⟨i₁.integrable_comp (hv_int.mono_set hsub).1, i₁.integrable_comp (hv_int.mono_set hsub).2⟩
    have hi₂ : IntervalIntegrable (fun s ↦ i₂ (a s)) volume 0 r :=
      ⟨i₂.integrable_comp (ha_int.mono_set hsub).1, i₂.integrable_comp (ha_int.mono_set hsub).2⟩
    rw [hw_eq, intervalIntegral.integral_add hi₁ hi₂,
      i₁.intervalIntegral_comp_comm (hv_int.mono_set hsub),
      i₂.intervalIntegral_comp_comm (ha_int.mono_set hsub)]
    apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext ((hrep r hr).1.trans (by simp [i₁, i₂, e]))
      ((hrep r hr).2.trans (by simp [i₁, i₂, e]))
  have hu_cont : ContinuousOn u (Set.Icc 0 τ) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hτ.le ⟨v, hv_int, fun r hr ↦ hu0.symm ▸ (hrep r hr).1⟩
  have hv_cont : ContinuousOn v (Set.Icc 0 τ) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hτ.le ⟨a, ha_int, fun r hr ↦ hv0.symm ▸ (hrep r hr).2⟩
  obtain ⟨M_v, hM_v⟩ := (isCompact_Icc.image_of_continuousOn hv_cont).isBounded.exists_norm_le
  have hB_i : ∀ i : ι, ∃ B : ℝ, ∀ s ∈ Set.Icc 0 τ, ‖gradient (fun y ↦ J y i) (u s)‖ ≤ B := fun i ↦
    let ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      ((hcont i).comp_continuousOn hu_cont)).isBounded.exists_norm_le
    ⟨B, fun s hs ↦ hB _ ⟨s, hs, rfl⟩⟩
  choose B_i hB_i using hB_i
  set G_max : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty B_i)
  have hw_bdd : ∃ M_w : ℝ, ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖w s‖ ≤ M_w := by
    refine ⟨max 0 M_v + (G_max + α * max 0 M_v), ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hvs_le : ‖v s‖ ≤ max 0 M_v := (hM_v (v s) ⟨s, hs_mem, rfl⟩).trans (le_max_right _ _)
    rcases mem_genSecondComp_iff.mp hs.2 with ⟨z, hz, has_eq⟩
    obtain ⟨θ, hθ_mem, rfl⟩ := mem_gradHull_iff_simplex.mp (mem_argMinInner_iff.mp hz).1
    rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ0, hθ1⟩
    have hz_le : ‖∑ i, θ i • gradient (fun y ↦ J y i) (u s)‖ ≤ G_max := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖θ i • gradient (fun y ↦ J y i) (u s)‖
          ≤ ∑ i, θ i * G_max := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hθ0 i)]
            exact mul_le_mul_of_nonneg_left ((hB_i i s hs_mem).trans
              ((Finset.le_sup' B_i (Finset.mem_univ i)).trans (le_max_right _ _))) (hθ0 i)
        _ = G_max := by rw [← Finset.sum_mul, hθ1, one_mul]
    have has_le : ‖a s‖ ≤ G_max + α * max 0 M_v := by
      rw [← has_eq, ← neg_add', norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      exact add_le_add hz_le (mul_le_mul_of_nonneg_left hvs_le hα.le)
    exact (prodL2_norm_le_add_norm (w s)).trans (add_le_add hvs_le has_le)
  have hcons₁ : ODE.IsConservativeField (fun y : H ↦ J y i₀)
      (fun y : H ↦ {gradient (fun z ↦ J z i₀) y}) :=
    ODE.isConservativeField_of_hasGradientAt (fun y ↦ (hdiff i₀ y).hasGradientAt) (hcont i₀)
  have hcons₂ : ODE.IsConservativeField (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun y : H ↦ {y}) :=
    ODE.isConservativeField_of_hasGradientAt hasGradientAt_half_norm_sq continuous_id
  let d : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (gradient (fun z ↦ J z i₀) (u s), v s)
  obtain ⟨_, hftc⟩ := (hcons₁.prod_withLp hcons₂).integral_eq_sub hτ hw_bdd hw_int hp_rep
    (Filter.Eventually.of_forall fun s ↦ ⟨(gradient (fun z ↦ J z i₀) (u s), v s), ⟨rfl, rfl⟩, rfl⟩)
  have hae_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ⟪d s, w s⟫_ℝ ≤ 0 := by
    filter_upwards [hae] with s hs
    rcases mem_genSecondComp_iff.mp hs.2 with ⟨z, hz, has_eq⟩
    have hz_min := (mem_argMinInner_iff.mp hz).2 (gradient (fun y ↦ J y i₀) (u s))
      (gradient_mem_gradHull J (u s) i₀)
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right] at hz_min
    have hgrad_le : ⟪gradient (fun z ↦ J z i₀) (u s), v s⟫_ℝ ≤ ⟪v s, z⟫_ℝ := by
      rw [real_inner_comm (v s) z |>.symm]; nlinarith
    rw [WithLp.prod_inner_apply]
    change ⟪gradient (fun z ↦ J z i₀) (u s), v s⟫_ℝ + ⟪v s, a s⟫_ℝ ≤ 0
    rw [← has_eq, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v s‖]
  intro t ht
  rw [imogEnergy_apply, imogEnergy_apply]
  have hftc_t : J (u t) i₀ + 1 / 2 * ‖v t‖ ^ 2 =
      J (u 0) i₀ + 1 / 2 * ‖v 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪d s, w s⟫_ℝ := hftc t ht
  have hint_nonpos : ∫ s in (0 : ℝ)..t, ⟪d s, w s⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) hae_nonpos)
  linarith

private lemma exists_uniform_bound_of_coercive [Finite ι] {J : H → ι → ℝ}
    (hJ : HasBoundedSetLipschitzGrad J) {α : ℝ} (hα : 0 < α) {i₀ : ι}
    (hcoercive : ∀ c : ℝ, Bornology.IsBounded (componentSublevelSet J i₀ c)) (u₀ v₀ : H) :
    ∃ R : ℝ, ∀ τ > 0, ∀ u v : ℝ → H,
      IsGenDISolutionOn J α (-α • ContinuousLinearMap.id ℝ H) u₀ v₀ τ u v →
        ∀ t ∈ Set.Icc 0 τ, u t ∈ componentSublevelSet J i₀ (imogEnergy J i₀ (fun _ ↦ u₀)
          (fun _ ↦ v₀) 0) ∧ ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
  let E₀ : ℝ := J u₀ i₀ + (1 / 2 : ℝ) * ‖v₀‖ ^ 2
  let B : Set H := componentSublevelSet J i₀ E₀
  have hB_bdd : Bornology.IsBounded B := hcoercive E₀
  obtain ⟨R_u, hR_u⟩ := hB_bdd.exists_norm_le
  obtain ⟨M_J, hM_J⟩ := (hJ.isBounded_image_of_isBounded hB_bdd i₀).exists_norm_le
  set R_v : ℝ := Real.sqrt (max 0 (2 * (E₀ + M_J)))
  refine ⟨max R_u R_v, fun τ _ u v hsol t ht ↦ ?_⟩
  have hE_le : J (u t) i₀ + (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ E₀ := by
    have h := energy_le_init_of_cpDir (hasBoundedSetLipschitzGrad_iff.mp hJ).1
      hJ.continuous_gradient hα hsol i₀ t ht
    have h0 := (isGenDISolutionOn_iff.mp hsol).2
    rwa [imogEnergy_apply, imogEnergy_apply, h0.1, h0.2.1] at h
  have hu_mem : u t ∈ B := mem_componentSublevelSet_iff.mpr (by nlinarith [sq_nonneg ‖v t‖])
  have habs : |J (u t) i₀| ≤ M_J := by simpa using hM_J _ ⟨u t, hu_mem, rfl⟩
  have hv_sq : ‖v t‖ ^ 2 ≤ R_v ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm ▸
    ((show ‖v t‖ ^ 2 ≤ 2 * (E₀ + M_J) by linarith [neg_abs_le (J (u t) i₀)]).trans
      (le_max_right _ _))
  rw [imogEnergy_apply]
  exact ⟨hu_mem, (hR_u (u t) hu_mem).trans (le_max_left _ _),
    ((abs_le_of_sq_le_sq' hv_sq (Real.sqrt_nonneg _)).2).trans (le_max_right _ _)⟩

end CoerciveHelpers

/-! ### Section 3.2: Reduction to `(CP)`, global `(CP)` existence, and Remark 3.10 -/

section CauchyProblemAndRepairs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sign-repaired second velocity-derivative component
`(-argMinInner (gradHull J u) (-α • v)) - {α • v}` corresponding via Lemma A.1 to
`-α • v = metricProj (gradHull J u + {a}) 0`. -/
noncomputable def cpSecondComp (J : H → ι → ℝ) (α : ℝ) (u v : H) : Set H :=
  (-argMinInner (gradHull J u) (-α • v)) - {α • v}

/-- Definitional equality for `cpSecondComp`. -/
theorem cpSecondComp_def (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    cpSecondComp J α u v = (-argMinInner (gradHull J u) (-α • v)) - {α • v} := by rfl

/-- Membership characterization for `cpSecondComp`. -/
@[simp, grind =] theorem mem_cpSecondComp_iff {J : H → ι → ℝ} {α : ℝ} {u v w : H} :
    w ∈ cpSecondComp J α u v ↔ ∃ z ∈ argMinInner (gradHull J u) (-α • v), w = -z - α • v := by
  rw [cpSecondComp_def, Set.sub_singleton]; simp only [Set.mem_image, Set.mem_neg]
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨-a, ha, by abel⟩,
    by rintro ⟨z, hz, rfl⟩; exact ⟨-z, by simpa using hz, rfl⟩⟩

private lemma cpSecondComp_eq_genSecondComp (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    cpSecondComp J α u v = genSecondComp J α (-α • ContinuousLinearMap.id ℝ H) u v := by
  ext w; rw [mem_cpSecondComp_iff, mem_genSecondComp_iff]
  simp only [smul_apply, ContinuousLinearMap.id_apply, eq_comm]

/-- Exact pointwise equivalence between `a ∈ cpSecondComp J α x v` and the `(IMOG')` projection
equation `a + α • v + metricProj (gradHull J x) (-a) = 0` via Lemma A.1. -/
theorem mem_cpSecondComp_iff_imog_eq_zero [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {α : ℝ}
    {x v a : H} :
    a ∈ cpSecondComp J α x v ↔
      a + α • v + Optimization.metricProj (gradHull J x) (-a) = 0 := by
  rw [imog_eq_zero_iff_neg_smul_eq_metricProj_add_singleton,
    eq_metricProj_add_singleton_zero_iff (nonempty_gradHull J x) (isCompact_gradHull J x)
      (convex_gradHull J x) (-α • v) a, mem_cpSecondComp_iff]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h]; module, fun h ↦ by rw [h]; module⟩

/-- Sign-repaired first-order set-valued map `F_CP(u, v) = {v} × cpSecondComp J α u v` on
`WithLp 2 (H × H)`. -/
noncomputable def cpSetValuedMap (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    Set (WithLp 2 (H × H)) :=
  {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ cpSecondComp J α p.ofLp.1 p.ofLp.2}

/-- Definitional equality for `cpSetValuedMap`. -/
theorem cpSetValuedMap_def (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    cpSetValuedMap J α p =
      {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ cpSecondComp J α p.ofLp.1 p.ofLp.2} := by rfl

/-- Membership characterization for `cpSetValuedMap`. -/
@[simp, grind =] theorem mem_cpSetValuedMap_iff {J : H → ι → ℝ} {α : ℝ}
    {p q : WithLp 2 (H × H)} :
    q ∈ cpSetValuedMap J α p ↔
      q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ cpSecondComp J α p.ofLp.1 p.ofLp.2 := by rfl

/-- Finite-horizon Carathéodory solution on `[0, T]` (`T > 0`) of the sign-repaired inclusion
`(u', v') ∈ cpSetValuedMap J α (u, v)`. -/
def IsRepairedDISolutionOn (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (T : ℝ) (u v : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
    IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt v (a t) t ∧ a t ∈ cpSecondComp J α (u t) (v t)

/-- Definitional equality for `IsRepairedDISolutionOn`. -/
theorem isRepairedDISolutionOn_def (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (T : ℝ) (u v : ℝ → H) :
    IsRepairedDISolutionOn J α u₀ v₀ T u v = (0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ cpSecondComp J α (u t) (v t)) := by rfl

/-- Equivalence characterization for `IsRepairedDISolutionOn`. -/
@[simp, grind =] theorem isRepairedDISolutionOn_iff {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {T : ℝ}
    {u v : ℝ → H} :
    IsRepairedDISolutionOn J α u₀ v₀ T u v ↔ 0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ cpSecondComp J α (u t) (v t) := by rfl

private lemma isRepairedDISolutionOn_iff_isGenDISolutionOn {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H}
    {T : ℝ} {u v : ℝ → H} :
    IsRepairedDISolutionOn J α u₀ v₀ T u v ↔
      IsGenDISolutionOn J α (-α • ContinuousLinearMap.id ℝ H) u₀ v₀ T u v := by
  rw [isRepairedDISolutionOn_iff, isGenDISolutionOn_iff]
  simp only [cpSecondComp_eq_genSecondComp]

/-- Global forward solution on `[0, +∞)` of the sign-repaired inclusion. -/
def IsRepairedDISolution (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (u v : ℝ → H) : Prop :=
  ∀ T > 0, IsRepairedDISolutionOn J α u₀ v₀ T u v

/-- Definitional equality for `IsRepairedDISolution`. -/
theorem isRepairedDISolution_def (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (u v : ℝ → H) :
    IsRepairedDISolution J α u₀ v₀ u v = (∀ T > 0, IsRepairedDISolutionOn J α u₀ v₀ T u v) := by
  rfl

/-- Equivalence characterization for `IsRepairedDISolution`. -/
@[simp, grind =] theorem isRepairedDISolution_iff {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H}
    {u v : ℝ → H} :
    IsRepairedDISolution J α u₀ v₀ u v ↔ ∀ T > 0, IsRepairedDISolutionOn J α u₀ v₀ T u v := by rfl

/-- In any real Hilbert space `H`, every global solution `(u, v)` of the sign-repaired first-order
inclusion `IsRepairedDISolution J α x₀ v₀ u v` yields a global Carathéodory solution
`IsCPSolution J α x₀ v₀ u` of `(CP)` with velocity `v`. -/
theorem isCPSolution_of_isRepairedDISolution [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {α : ℝ}
    {x₀ v₀ : H} {u v : ℝ → H} (hsol : IsRepairedDISolution J α x₀ v₀ u v) :
    IsCPSolution J α x₀ v₀ u := by
  rw [isRepairedDISolution_iff] at hsol
  have hex_n : ∀ n : ℕ, ∃ a_n : ℝ → H,
      IntervalIntegrable v volume 0 (n + 1 : ℝ) ∧ IntervalIntegrable a_n volume 0 (n + 1 : ℝ) ∧
      (∀ t ∈ Set.Icc 0 (n + 1 : ℝ),
        u t = x₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a_n s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 (n + 1 : ℝ)),
        HasDerivAt v (a_n t) t ∧ a_n t ∈ cpSecondComp J α (u t) (v t) :=
    fun n ↦ (isRepairedDISolutionOn_iff.mp (hsol (n + 1 : ℝ) (by positivity))).2.2.2
  choose a_seq hv_int_n ha_int_n hrep_n hae_n using hex_n
  have hu0 : u 0 = x₀ := (isRepairedDISolutionOn_iff.mp (hsol 1 zero_lt_one)).2.1
  have hv0 : v 0 = v₀ := (isRepairedDISolutionOn_iff.mp (hsol 1 zero_lt_one)).2.2.1
  let a : ℝ → H := fun t ↦ if t < 0 then 0 else a_seq ⌊t⌋₊ t
  have ha_ae_eq : ∀ N : ℕ, a =ᵐ[volume.restrict (Set.Icc 0 (N + 1 : ℝ))] a_seq N := by
    intro N
    have hae_N := (ae_restrict_iff' measurableSet_Icc).mp (hae_n N)
    have hae_all : ∀ k : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc 0 (k + 1 : ℝ) → HasDerivAt v (a_seq k t) t :=
      fun k ↦ by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hae_n k)] with t ht ht_mem
          using (ht ht_mem).1
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hae_N, ae_all_iff.mpr hae_all] with t htN hall ht_mem
    have hfloor_lt : t < (⌊t⌋₊ + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
    have hd_floor : HasDerivAt v (a_seq ⌊t⌋₊ t) t := hall ⌊t⌋₊ ⟨ht_mem.1, hfloor_lt.le⟩
    change (if t < 0 then 0 else a_seq ⌊t⌋₊ t) = a_seq N t
    rw [ite_eq_right (not_lt.mpr ht_mem.1)]
    exact hd_floor.unique (htN ht_mem).1
  have hv_cont_n : ∀ N : ℕ, ContinuousOn v (Set.Icc 0 (N + 1 : ℝ)) := fun N ↦
    ODE.IsAbsolutelyContinuousOn.continuousOn (by positivity)
      ⟨a_seq N, ha_int_n N, fun t ht ↦ hv0.symm ▸ (hrep_n N t ht).2⟩
  let v_clamp : ℕ → ℝ → H := fun N s ↦ v (max 0 (min s (N + 1 : ℝ)))
  have hv_clamp_cont : ∀ N : ℕ, Continuous (v_clamp N) := fun N ↦
    (hv_cont_n N).comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun s ↦ ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  have hU_deriv : ∀ (N : ℕ) (r : ℝ),
      HasDerivAt (fun τ ↦ x₀ + ∫ s in (0 : ℝ)..τ, v_clamp N s) (v_clamp N r) r := fun N r ↦ by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hv_clamp_cont N).intervalIntegrable 0 r)
      ((hv_clamp_cont N).stronglyMeasurableAtFilter volume (𝓝 r))
      (hv_clamp_cont N).continuousAt).const_add x₀
  have hU_eq : ∀ (N : ℕ), ∀ r ∈ Set.Icc 0 (N + 1 : ℝ),
      (x₀ + ∫ s in (0 : ℝ)..r, v_clamp N s) = u r := fun N r hr ↦ by
    rw [(hrep_n N r hr).1]; congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.1] at hs
    simp [v_clamp, min_eq_left (hs.2.trans hr.2), max_eq_right hs.1.le]
  have hu_pos : ∀ t > 0, HasDerivAt u (v t) t := by
    intro t ht
    set N : ℕ := ⌊t⌋₊ + 1
    have ht_lt : t < (N + 1 : ℝ) := by
      have := Nat.lt_floor_add_one t; push_cast [N] at this ⊢; linarith
    have hv_eq : v_clamp N t = v t := by simp [v_clamp, min_eq_left ht_lt.le, max_eq_right ht.le]
    exact (hv_eq ▸ hU_deriv N t).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht ht_lt) fun r hr ↦
        (hU_eq N r (Set.Ioo_subset_Icc_self hr)).symm)
  have hu_within : ∀ t ≥ 0, HasDerivWithinAt u (v t) (Set.Ici 0) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hv_eq0 : v_clamp 0 0 = v 0 := by simp [v_clamp]
      exact (hv_eq0 ▸ (hU_deriv 0 0).hasDerivWithinAt).congr_of_eventuallyEq
        (Filter.mem_of_superset (Icc_mem_nhdsGE zero_lt_one) fun r hr ↦
          (hU_eq 0 r (by simpa using hr)).symm)
        (hU_eq 0 0 ⟨le_rfl, by positivity⟩).symm
    · exact (hu_pos t ht_pos).hasDerivWithinAt
  rw [isCPSolution_iff]
  refine ⟨hu0, v, a, hv0, hu_within, hu_pos, fun T hT ↦ ?_, ?_⟩
  · set N : ℕ := ⌊T⌋₊
    have hT_lt : T < (N + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one T
    have hsub : Set.uIcc 0 T ⊆ Set.uIcc 0 (N + 1 : ℝ) := Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le (by positivity)]; exact ⟨hT.le, hT_lt.le⟩)
    have ha_eq_T : a_seq N =ᵐ[volume.restrict (Set.uIoc 0 T)] a := by
      rw [Set.uIoc_of_le hT.le]
      exact EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hT_lt.le)) (ha_ae_eq N))
    refine ⟨((ha_int_n N).mono_set hsub).congr_ae ha_eq_T, fun t ht ↦ ?_⟩
    have ha_eq_t : a_seq N =ᵐ[volume.restrict (Set.uIoc 0 t)] a := by
      rw [Set.uIoc_of_le ht.1]
      exact EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (ht.2.trans hT_lt.le)))
        (ha_ae_eq N))
    rw [(hrep_n N t ⟨ht.1, ht.2.trans hT_lt.le⟩).2,
      intervalIntegral.integral_congr_ae_restrict ha_eq_t]
  · have hae_N_a : ∀ N : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc 0 (N + 1 : ℝ) →
        HasDerivAt v (a t) t ∧
        a t + α • v t + Optimization.metricProj (gradHull J (u t)) (-a t) = 0 := fun N ↦ by
      refine (ae_restrict_iff' measurableSet_Icc).mp ?_
      filter_upwards [hae_n N, ha_ae_eq N] with t ⟨hd, hm⟩ ha_eq
      exact ⟨ha_eq.symm ▸ hd, mem_cpSecondComp_iff_imog_eq_zero.mp (ha_eq.symm ▸ hm)⟩
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.mpr hae_N_a] with t hall (ht : 0 < t)
    exact hall ⌊t⌋₊ ⟨ht.le, (by exact_mod_cast (Nat.lt_floor_add_one t).le)⟩

/-- When `α ≤ 0`, every solution of the literal inclusion `IsDISolution J α x₀ v₀ u v` also solves
`IsCPSolution J α x₀ v₀ u`. -/
theorem isCPSolution_of_isDISolution_of_nonpos [Finite ι] [Nonempty ι] {J : H → ι → ℝ} {α : ℝ}
    (hα : α ≤ 0) {x₀ v₀ : H} {u v : ℝ → H} (hsol : IsDISolution J α x₀ v₀ u v) :
    IsCPSolution J α x₀ v₀ u := by
  refine isCPSolution_of_isRepairedDISolution (v := v)
    (isRepairedDISolution_iff.mpr fun T hT ↦ ?_)
  rcases isDISolutionOn_iff.mp (isDISolution_iff.mp hsol T hT) with
    ⟨hT, hu0, hv0, a, hv_int, ha_int, hrep, hae⟩
  refine isRepairedDISolutionOn_iff.mpr ⟨hT, hu0, hv0, a, hv_int, ha_int, hrep, ?_⟩
  filter_upwards [hae] with t ⟨hd, hm⟩
  rcases mem_imogSecondComp_iff.mp hm with ⟨z, hz, ha_eq⟩
  rcases mem_argMinInner_iff.mp hz with ⟨hzC, hmin⟩
  refine ⟨hd, mem_cpSecondComp_iff.mpr ⟨z, mem_argMinInner_iff.mpr ⟨hzC, fun q hq ↦ ?_⟩, ha_eq⟩⟩
  rw [neg_smul, inner_neg_right, real_inner_smul_right, inner_neg_right, real_inner_smul_right]
  nlinarith [hmin q hq]

/-- Global existence of solutions `(u, v)` to the sign-repaired inclusion `IsRepairedDISolution` on
`[0, +∞)` in finite dimensions under global Lipschitz continuity of coordinate gradients. -/
theorem exists_global_isRepairedDISolution [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (α : ℝ) (u₀ v₀ : H) :
    ∃ u v : ℝ → H, IsRepairedDISolution J α u₀ v₀ u v := by
  obtain ⟨u, v, hglob⟩ := exists_global_isGenDISolution_of_apriori
    (hasBoundedSetLipschitzGrad_of_hasLipschitzGrad hLip).continuous_gradient α
    (-α • ContinuousLinearMap.id ℝ H) u₀ v₀
    (apriori_of_hasLipschitzGrad hLip α (-α • ContinuousLinearMap.id ℝ H) u₀ v₀)
  exact ⟨u, v, isRepairedDISolution_iff.mpr
    fun T hT ↦ isRepairedDISolutionOn_iff_isGenDISolutionOn.mpr (hglob T hT)⟩

/-- Global existence of Carathéodory solutions `IsCPSolution J α x₀ v₀ x` on `[0, +∞)` in finite
dimensions under global Lipschitz continuity of the coordinate gradients. -/
theorem exists_global_isCPSolution [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (α : ℝ) (x₀ v₀ : H) :
    ∃ x : ℝ → H, IsCPSolution J α x₀ v₀ x := by
  obtain ⟨x, v, hsol⟩ := exists_global_isRepairedDISolution hLip α x₀ v₀
  exact ⟨x, isCPSolution_of_isRepairedDISolution hsol⟩

/-- Global existence of bounded Carathéodory solutions to `(CP)` under bounded-set Lipschitz
coordinate gradients (`HasBoundedSetLipschitzGrad J`), positive damping `0 < α`, and bounded
sublevel sets of at least one component objective `i₀ : ι`. -/
theorem exists_global_isCPSolution_of_coercive [FiniteDimensional ℝ H] [Finite ι] {J : H → ι → ℝ}
    (hJ : HasBoundedSetLipschitzGrad J) {α : ℝ} (hα : 0 < α) {i₀ : ι}
    (hcoercive : ∀ c : ℝ, Bornology.IsBounded (componentSublevelSet J i₀ c)) (x₀ v₀ : H) :
    ∃ x : ℝ → H, IsCPSolution J α x₀ v₀ x ∧ Bornology.IsBounded (x '' Set.Ici 0) := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨R, hR⟩ := exists_uniform_bound_of_coercive hJ hα hcoercive x₀ v₀
  obtain ⟨x, v, hglob⟩ := exists_global_isGenDISolution_of_apriori
    hJ.continuous_gradient α (-α • ContinuousLinearMap.id ℝ H) x₀ v₀
    (fun T _ ↦ ⟨R, fun τ hτ u w hsol t ht ↦ (hR τ hτ.1 u w hsol t ht).2⟩)
  have hrep_sol : IsRepairedDISolution J α x₀ v₀ x v :=
    isRepairedDISolution_iff.mpr
      fun T hT ↦ isRepairedDISolutionOn_iff_isGenDISolutionOn.mpr (hglob T hT)
  refine ⟨x, isCPSolution_of_isRepairedDISolution hrep_sol,
    isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (hR (t + 1) (by linarith [mem_Ici.mp ht]) x v
    (hglob (t + 1) (by linarith [mem_Ici.mp ht])) t ⟨ht, by linarith⟩).2.1

end CauchyProblemAndRepairs

/-! ### Scalar counterexamples for the sign of `argMinInner` and classical `C^2` regularity -/

section Counterexamples

private lemma counterexample_grad_id (x : ℝ) : gradient (fun y : ℝ ↦ y) x = 1 := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (hasDerivAt_id x).hasFDerivAt.congr_fderiv ?_
  ext; simp [InnerProductSpace.toDual_apply_apply]

private lemma counterexample_grad_neg (x : ℝ) : gradient (fun y : ℝ ↦ -y) x = -1 := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (hasDerivAt_id x).neg.hasFDerivAt.congr_fderiv ?_
  ext; simp [InnerProductSpace.toDual_apply_apply]

private lemma counterexample_standing :
    let J : ℝ → Fin 2 → ℝ := fun x ↦ ![x, -x]
    (∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 0 (fun y ↦ J y i) (gradient (fun y ↦ J y i))) := by
  dsimp only
  refine ⟨Fin.forall_fin_two.mpr ⟨convexOn_id convex_univ,
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
    · change HasFDerivAt (fun y : ℝ ↦ y) _ x
      exact hasGradientAt_iff_hasFDerivAt.mp differentiableAt_id.hasGradientAt
    · change ‖gradient (fun z : ℝ ↦ z) x - gradient (fun z : ℝ ↦ z) y‖ ≤ _
      rw [counterexample_grad_id x, counterexample_grad_id y, sub_self, norm_zero, zero_mul]
  · refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
    · change HasFDerivAt (fun y : ℝ ↦ -y) _ x
      exact hasGradientAt_iff_hasFDerivAt.mp differentiableAt_id.neg.hasGradientAt
    · change ‖gradient (fun z : ℝ ↦ -z) x - gradient (fun z : ℝ ↦ -z) y‖ ≤ _
      rw [counterexample_grad_neg x, counterexample_grad_neg y, sub_self, norm_zero, zero_mul]

private lemma counterexample_gradHull (x : ℝ) :
    gradHull (fun y : ℝ ↦ (![y, -y] : Fin 2 → ℝ)) x = Set.Icc (-1 : ℝ) 1 := by
  rw [gradHull_apply]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc (-1) 1)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change gradient (fun y : ℝ ↦ y) x ∈ Set.Icc (-1 : ℝ) 1
      rw [counterexample_grad_id]; norm_num
    · change gradient (fun y : ℝ ↦ -y) x ∈ Set.Icc (-1 : ℝ) 1
      rw [counterexample_grad_neg]; norm_num
  · intro z hz
    have h0 : (1 : ℝ) ∈ convexHull ℝ
        (Set.range fun i : Fin 2 ↦ gradient (fun y : ℝ ↦ (![y, -y] : Fin 2 → ℝ) i) x) :=
      subset_convexHull ℝ _ ⟨0, counterexample_grad_id x⟩
    have h1 : (-1 : ℝ) ∈ convexHull ℝ
        (Set.range fun i : Fin 2 ↦ gradient (fun y : ℝ ↦ (![y, -y] : Fin 2 → ℝ) i) x) :=
      subset_convexHull ℝ _ ⟨1, counterexample_grad_neg x⟩
    have hcomb := (convex_convexHull ℝ _) h0 h1 (a := (1 + z) / 2) (b := (1 - z) / 2)
      (by linarith [hz.1]) (by linarith [hz.2]) (by ring)
    convert hcomb using 1; simp [smul_eq_mul]; ring

private lemma metricProj_Icc_neg_one_one (y : ℝ) :
    Optimization.metricProj (Set.Icc (-1 : ℝ) 1) y = max (-1) (min 1 y) := by
  symm
  rw [Optimization.eq_metricProj_iff (Set.nonempty_Icc.mpr (by norm_num)) isClosed_Icc
    (convex_Icc (-1) 1)]
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun z hz ↦ ?_⟩
  change (z - max (-1) (min 1 y)) * (y - max (-1) (min 1 y)) ≤ 0
  rcases lt_trichotomy y (-1) with hy_lt | rfl | hy_gt
  · rw [min_eq_right (by linarith), max_eq_left hy_lt.le]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1]) (by linarith)
  · norm_num
  · rcases le_or_gt y 1 with hy_le | hy_gt1
    · rw [min_eq_right hy_le, max_eq_right hy_gt.le, sub_self, mul_zero]
    · rw [min_eq_left hy_gt1.le, max_eq_right (by norm_num)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith)

private lemma scalar_imog_props {r w : ℝ} (h : r + w + max (-1 : ℝ) (min 1 (-r)) = 0) :
    (0 < w → r = -w - 1) ∧ |r| ≤ |w| + 1 ∧ w * r ≤ 0 ∧
      ∀ m ≥ 0, (w - m) * (r + m + 1) ≤ 0 := by
  have hp_le : max (-1 : ℝ) (min 1 (-r)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hp_ge : -1 ≤ max (-1 : ℝ) (min 1 (-r)) := le_max_left _ _
  have hcases : (0 < w → r = -w - 1) ∧ (w < 0 → r = -w + 1) := by
    rcases lt_trichotomy (-r) (-1) with hlt | heq | hgt
    · rw [min_eq_right (by linarith), max_eq_left hlt.le] at h
      exact ⟨fun hw ↦ by linarith, fun _ ↦ by linarith⟩
    · rw [heq] at h; norm_num at h
      exact ⟨fun hw ↦ by linarith, fun hw ↦ by linarith⟩
    · rcases le_or_gt (-r) 1 with hle1 | hgt1
      · rw [min_eq_right hle1, max_eq_right hgt.le] at h
        exact ⟨fun hw ↦ by linarith, fun hw ↦ by linarith⟩
      · rw [min_eq_left hgt1.le, max_eq_right (by norm_num)] at h
        exact ⟨fun _ ↦ by linarith, fun hw ↦ by linarith⟩
  refine ⟨hcases.1, abs_le.mpr ⟨by linarith [neg_abs_le w, le_abs_self w],
      by linarith [neg_abs_le w, le_abs_self w]⟩, ?_, fun m hm ↦ ?_⟩
  · rcases lt_trichotomy w 0 with hw_lt | rfl | hw_gt
    · rw [hcases.2 hw_lt]; nlinarith
    · simp
    · rw [hcases.1 hw_gt]; nlinarith
  · rcases lt_or_ge 0 w with hw_pos | hw_le
    · rw [hcases.1 hw_pos]; nlinarith [sq_nonneg (w - m)]
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Counterexample on `H = ℝ`, `ι = Fin 2`, `J x = ![x, -x]`, `α = 1 > 0`, `x₀ = 0`, `v₀ = 1`
showing that `u(t) = t, v(t) = 1` solves the literal inclusion `IsDISolution J 1 0 1` (with `+v`
inside `argMinInner`) yet does NOT solve `IsCPSolution J 1 0 1`. -/
theorem not_isCPSolution_of_isDISolution_counterexample :
    let J : ℝ → Fin 2 → ℝ := fun x ↦ ![x, -x]
    (∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 0 (fun y ↦ J y i) (gradient (fun y ↦ J y i))) ∧
    IsDISolution J 1 0 1 (fun t ↦ t) (fun _ ↦ 1) ∧
    ¬ IsCPSolution J 1 0 1 (fun t ↦ t) := by
  dsimp only
  set J : ℝ → Fin 2 → ℝ := fun x ↦ ![x, -x]
  obtain ⟨hconv, hLip⟩ := counterexample_standing
  refine ⟨hconv, hLip, isDISolution_iff.mpr fun T hT ↦ ?_, ?_⟩
  · refine isDISolutionOn_iff.mpr ⟨hT, rfl, rfl, fun _ ↦ 0, intervalIntegrable_const,
      intervalIntegrable_const, fun t _ ↦ ⟨by simp, by simp⟩,
      ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ⟨hasDerivAt_const t 1, ?_⟩⟩
    rw [mem_imogSecondComp_iff]
    refine ⟨-1, mem_argMinInner_iff.mpr ?_, by norm_num⟩
    rw [counterexample_gradHull t]
    exact ⟨⟨le_rfl, by norm_num⟩, fun y hy ↦ by change 1 * (-1 : ℝ) ≤ 1 * y; linarith [hy.1]⟩
  · intro hcp
    rcases isCPSolution_iff.mp hcp with ⟨_, v, a, _, _, hx_pos, _, hae⟩
    have hv_eq : ∀ t > 0, v t = 1 := fun t ht ↦ (hx_pos t ht).unique (hasDerivAt_id t)
    have hae_sub : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        HasDerivAt v (a t) t ∧
        a t + (1 : ℝ) • v t + Optimization.metricProj (gradHull J t) (-a t) = 0 :=
      ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hae
    have h_exists : ∃ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (a t) t ∧
        a t + (1 : ℝ) • v t + Optimization.metricProj (gradHull J t) (-a t) = 0 := by
      by_contra hno; push Not at hno
      have hae_false : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), False := by
        filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
        exact (hno t ht_mem ht.1) ht.2
      rw [ae_iff] at hae_false; simp at hae_false
    obtain ⟨t₀, ht₀, hdv, heq⟩ := h_exists
    have hconst_d : HasDerivAt v 0 t₀ := (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs ↦ hv_eq s hs.1)
    have ha0 : a t₀ = 0 := hdv.unique hconst_d
    rw [counterexample_gradHull t₀, metricProj_Icc_neg_one_one, one_smul, hv_eq t₀ ht₀.1] at heq
    linarith [(scalar_imog_props heq).1 zero_lt_one]

private lemma counterexample_cp_velocity_profile {x v a : ℝ → ℝ} (hv0 : v 0 = 1)
    (hv_rep : ∀ T > 0, IntervalIntegrable a volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, v t = 1 + ∫ s in (0 : ℝ)..t, a s)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      HasDerivAt v (a t) t ∧
      a t + (1 : ℝ) • v t +
        Optimization.metricProj (gradHull (fun y : ℝ ↦ (![y, -y] : Fin 2 → ℝ)) (x t)) (-a t) = 0) :
    (∀ t ∈ Set.Icc 0 (Real.log 2), v t = 2 * Real.exp (-t) - 1) ∧
    (∀ t ∈ Set.Icc (Real.log 2) (Real.log 2 + 1), v t = 0) := by
  set t₀ : ℝ := Real.log 2
  have ht₀_pos : 0 < t₀ := Real.log_pos one_lt_two
  have hT_pos : 0 < t₀ + 1 := by linarith
  obtain ⟨ha_int_T, hv_int_rep_T⟩ := hv_rep (t₀ + 1) hT_pos
  have hv_cont : ContinuousOn v (Set.Icc 0 (t₀ + 1)) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hT_pos.le
      ⟨a, ha_int_T, fun t ht ↦ hv0.symm ▸ hv_int_rep_T t ht⟩
  obtain ⟨M_v, hM_v⟩ := (isCompact_Icc.image_of_continuousOn hv_cont).isBounded.exists_norm_le
  have hae_Icc : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (t₀ + 1)),
      a s + v s + max (-1 : ℝ) (min 1 (-a s)) = 0 := by
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae, h0] with s hs hs0 hs_mem
    have heq := (hs (hs_mem.1.lt_of_ne' hs0)).2
    rwa [counterexample_gradHull, metricProj_Icc_neg_one_one, one_smul] at heq
  have ha_bdd_T : ∃ M_a : ℝ, ∀ᵐ s ∂volume.restrict (Set.Icc 0 (t₀ + 1)), ‖a s‖ ≤ M_a := by
    refine ⟨max 0 M_v + 1, ?_⟩
    filter_upwards [hae_Icc, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hvs : |v s| ≤ max 0 M_v := by
      rw [← Real.norm_eq_abs]; exact (hM_v (v s) ⟨s, hs_mem, rfl⟩).trans (le_max_right _ _)
    rw [Real.norm_eq_abs]
    exact (scalar_imog_props hs).2.1.trans (add_le_add_left hvs 1)
  have hcons : ODE.IsConservativeField (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun y : ℝ ↦ {y}) :=
    ODE.isConservativeField_of_hasGradientAt hasGradientAt_half_norm_sq continuous_id
  let m : ℝ → ℝ := fun s ↦ 2 * Real.exp (-s) - 1
  let e : ℝ → ℝ := fun s ↦ v s - m s
  let de : ℝ → ℝ := fun s ↦ a s + 2 * Real.exp (-s)
  have hm_deriv : ∀ s : ℝ, HasDerivAt m (-2 * Real.exp (-s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    convert (hexp.const_mul 2).sub_const 1 using 1; ring
  have hexp_cont : Continuous (fun s : ℝ ↦ 2 * Real.exp (-s)) :=
    continuous_const.mul continuous_neg.rexp
  have hde_int : IntervalIntegrable de volume 0 t₀ :=
    (ha_int_T.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le hT_pos.le]; exact ⟨ht₀_pos.le, by linarith⟩))).add
      (hexp_cont.intervalIntegrable 0 t₀)
  have hde_bdd : ∃ M_de : ℝ, ∀ᵐ s ∂volume.restrict (Set.Icc 0 t₀), ‖de s‖ ≤ M_de := by
    obtain ⟨M_a, hM_a⟩ := ha_bdd_T
    refine ⟨M_a + 2, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc_right (by linarith)) hM_a,
      ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs_mem.1])
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos (-s)).le)]; linarith
  have he0 : e 0 = 0 := by norm_num [e, m, hv0]
  have he_rep : ∀ t ∈ Set.Icc 0 t₀, e t = e 0 + ∫ s in (0 : ℝ)..t, de s := by
    intro t ht
    have hm_ftc : ∫ s in (0 : ℝ)..t, (-2 * Real.exp (-s)) = m t - m 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hm_deriv s)
        ((continuous_const.mul continuous_neg.rexp).intervalIntegrable 0 t)
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 (t₀ + 1) := Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le hT_pos.le]; exact ⟨ht.1, by linarith [ht.2]⟩)
    have hint_split : ∫ s in (0 : ℝ)..t, de s =
        (∫ s in (0 : ℝ)..t, a s) + ∫ s in (0 : ℝ)..t, (2 * Real.exp (-s)) :=
      intervalIntegral.integral_add (ha_int_T.mono_set hsub) (hexp_cont.intervalIntegrable 0 t)
    have hint_neg : ∫ s in (0 : ℝ)..t, (2 * Real.exp (-s)) =
        -∫ s in (0 : ℝ)..t, (-2 * Real.exp (-s)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
    have hm0 : m 0 = 1 := by norm_num [m]
    rw [he0, zero_add, hint_split, hint_neg, hm_ftc, hm0,
      show ∫ s in (0 : ℝ)..t, a s = v t - 1 by
        linarith [hv_int_rep_T t ⟨ht.1, by linarith [ht.2]⟩]]
    dsimp [e]; ring
  obtain ⟨_, hftc_e⟩ := hcons.integral_eq_sub ht₀_pos hde_bdd hde_int he_rep
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have he_zero : ∀ t ∈ Set.Icc 0 t₀, v t = m t := by
    intro t ht
    have hae_e_nonpos : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), ⟪e s, de s⟫_ℝ ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [ht.2]))) hae_Icc,
        ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
      have hm_nn : 0 ≤ m s := by
        have hlog : Real.exp (-t₀) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-s) :=
          hlog ▸ Real.exp_le_exp.mpr (neg_le_neg (hs_mem.2.trans ht.2))
        dsimp [m]; linarith
      change de s * e s ≤ 0
      rw [mul_comm, show de s = a s + m s + 1 by dsimp [de, m]; ring]
      exact (scalar_imog_props hs).2.2.2 (m s) hm_nn
    have hint_le : ∫ s in (0 : ℝ)..t, ⟪e s, de s⟫_ℝ ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1]; exact integral_nonpos_of_ae hae_e_nonpos
    have hsq_le := hftc_e t ht; rw [he0, norm_zero] at hsq_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))
  have hvt₀ : v t₀ = 0 := by
    rw [he_zero t₀ ⟨ht₀_pos.le, le_rfl⟩]; dsimp [m, t₀]
    rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
  obtain ⟨hdv_int, hftc_v⟩ := hcons.integral_eq_sub hT_pos ha_bdd_T ha_int_T
    (fun t ht ↦ hv0.symm ▸ hv_int_rep_T t ht) (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨he_zero, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht₀_pos.le.trans ht.1, ht.2⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 (t₀ + 1) := ⟨ht₀_pos.le, by linarith⟩
  have h1 := hftc_v t ht_Icc
  have h2 := hftc_v t₀ ht₀_Icc
  have hadj : (∫ s in (0 : ℝ)..t₀, ⟪v s, a s⟫_ℝ) + ∫ s in t₀..t, ⟪v s, a s⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪v s, a s⟫_ℝ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hdv_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hT_pos.le]; exact ht₀_Icc)))
      (hdv_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hT_pos.le]; exact ht₀_Icc)
        (by rw [Set.uIcc_of_le hT_pos.le]; exact ht_Icc)))
  have hint_t₀_t : ∫ s in t₀..t, ⟪v s, a s⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ht₀_pos.le ht.2)) hae_Icc] with s hs
    change a s * v s ≤ 0; rw [mul_comm]; exact (scalar_imog_props hs).2.2.1
  rw [hvt₀, norm_zero] at h2
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma not_differentiableAt_of_velocity_profile {v : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc 0 (Real.log 2), v t = 2 * Real.exp (-t) - 1)
    (h2 : ∀ t ∈ Set.Icc (Real.log 2) (Real.log 2 + 1), v t = 0) :
    ¬ DifferentiableAt ℝ v (Real.log 2) := by
  intro hdiff
  set t₀ : ℝ := Real.log 2
  have ht₀_pos : 0 < t₀ := Real.log_pos one_lt_two
  have hL := hdiff.hasDerivAt
  have hm_d : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t) - 1) (-1) t₀ := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t₀)) t₀ := by
      simpa using (hasDerivAt_id t₀).neg.exp
    have hval : 2 * (-Real.exp (-t₀)) = -1 := by
      dsimp [t₀]; rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
    simpa [hval] using (hexp.const_mul 2).sub_const 1
  have hleft : HasDerivWithinAt v (-1) (Set.Iic t₀) t₀ :=
    hm_d.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhdsLE ht₀_pos) fun t ht ↦ h1 t ht)
      (h1 t₀ ⟨ht₀_pos.le, le_rfl⟩)
  have hright : HasDerivWithinAt v 0 (Set.Ici t₀) t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Icc_mem_nhdsGE (by linarith)) fun t ht ↦ h2 t ht)
      (h2 t₀ ⟨le_rfl, by linarith⟩)
  have hL_eq_neg1 : deriv v t₀ = -1 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffOn_Iic t₀ t₀ le_rfl).eq
      hL.hasDerivWithinAt.hasFDerivWithinAt hleft.hasFDerivWithinAt)
  have hL_eq_0 : deriv v t₀ = 0 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffOn_Ici t₀ t₀ le_rfl).eq
      hL.hasDerivWithinAt.hasFDerivWithinAt hright.hasFDerivWithinAt)
  linarith

/-- Counterexample on `H = ℝ`, `ι = Fin 2`, `J x = ![x, -x]`, `α = 1 > 0`, `x₀ = 0`, `v₀ = 1`
showing that all standing smoothness and convexity assumptions hold, yet no classical
`IsClassicalCPSolution` and no `ContDiffOn ℝ 2` solution of `IsCPSolution` exists on `[0, +∞)`. -/
theorem not_exists_c2_solution_imog_counterexample :
    let J : ℝ → Fin 2 → ℝ := fun x ↦ ![x, -x]
    (∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) ∧
    (∀ i, TauCeti.HasLipschitzGrad 0 (fun y ↦ J y i) (gradient (fun y ↦ J y i))) ∧
    (¬ ∃ x : ℝ → ℝ, IsClassicalCPSolution J 1 0 1 x) ∧
    ¬ ∃ x : ℝ → ℝ, ContDiffOn ℝ 2 x (Set.Ici 0) ∧ IsCPSolution J 1 0 1 x := by
  dsimp only
  set J : ℝ → Fin 2 → ℝ := fun x ↦ ![x, -x]
  obtain ⟨hconv, hLip⟩ := counterexample_standing
  refine ⟨hconv, hLip, ?_, ?_⟩
  · rintro ⟨x, hcl⟩
    have hcp := hcl.isCPSolution
    rcases isClassicalCPSolution_iff.mp hcl with
      ⟨_, v_cl, _, _, _, _, _, hx_pos_cl, _, hv_deriv_cl, _⟩
    rcases isCPSolution_iff.mp hcp with ⟨_, v, a, hv0, _, hx_pos, hv_rep, hae⟩
    obtain ⟨hp1, hp2⟩ := counterexample_cp_velocity_profile hv0 hv_rep hae
    have ht₀_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hv_eq_cl : v =ᶠ[𝓝 (Real.log 2)] v_cl :=
      Filter.mem_of_superset (Ioi_mem_nhds ht₀_pos) fun s hs ↦
        (hx_pos s hs).unique (hx_pos_cl s hs)
    exact not_differentiableAt_of_velocity_profile hp1 hp2
      ((hv_deriv_cl (Real.log 2) ht₀_pos).congr_of_eventuallyEq hv_eq_cl).differentiableAt
  · rintro ⟨x, hc2, hcp⟩
    rcases isCPSolution_iff.mp hcp with ⟨_, v, a, hv0, _, hx_pos, hv_rep, hae⟩
    obtain ⟨hp1, hp2⟩ := counterexample_cp_velocity_profile hv0 hv_rep hae
    have ht₀_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2_eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
    have hcd_at : ContDiffAt ℝ (↑(1 : ℕ) + 1) x (Real.log 2) :=
      h2_eq ▸ (hc2.mono Set.Ioi_subset_Ici_self).contDiffAt (Ioi_mem_nhds ht₀_pos)
    obtain ⟨f', ⟨U, hU_nhds, hf'_deriv⟩, hf'_cd1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hcd_at
    have hf'_diff : DifferentiableAt ℝ (fun s ↦ f' s 1) (Real.log 2) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (Real.log 2)
        (hf'_cd1.differentiableAt one_ne_zero)
    have hv_eq_f' : (fun s ↦ f' s 1) =ᶠ[𝓝 (Real.log 2)] v :=
      Filter.mem_of_superset (Filter.inter_mem hU_nhds (Ioi_mem_nhds ht₀_pos)) fun s ⟨hsU, hs0⟩ ↦
        (hf'_deriv s hsU).hasDerivAt.unique (hx_pos s hs0)
    exact not_differentiableAt_of_velocity_profile hp1 hp2
      (hf'_diff.congr_of_eventuallyEq hv_eq_f'.symm)

end Counterexamples

end Papers.arxiv_2207_12707
