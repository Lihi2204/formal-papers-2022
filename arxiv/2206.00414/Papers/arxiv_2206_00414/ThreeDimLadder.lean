module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.ThreeDimHierarchy

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import PaperLib.Analysis.Sobolev.PeriodicSpatialAgmon
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Three-Dimensional Enstrophy Ladder, Platform Regularization, and `Q_{2,1}` Bounds

Formalizes Step 1 of Section 7.1 and Appendix C (`\label{f2}`–`\label{f10}`) of
`arXiv:2206.00414v2` for smooth spatially `1`-periodic solutions of the dimensionless 3D ITT
equations under standard Lean axioms, using platform regularization `(H_1 + \eta)^2` to repair
the `\label{f8}`–`\label{f10}` / `\label{Q1a}` omissions documented in `ThreeDimHierarchy.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Continuity of Sobolev Energies, Derivatives, and `L^{2m}`/`L^\infty` Norms -/

private lemma continuousOn_finset_sum_aux {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → X → E} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      exact ((hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
          fun _ _ ↦ Finset.sum_insert ha

private lemma continuousOn_setIntegral_box {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_c : ∀ t ∈ Set.Icc 0 T, Continuous (f t))
    (hf_j : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d)) :
    ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox d, f t x) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | _
  · rw [Set.Icc_eq_empty_of_lt hT]; exact continuousOn_empty _
  · obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hf_j
    exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun t ht ↦ (hf_c t ht).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
        (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
      (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
      ((ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr (Eventually.of_forall fun x hx ↦
        hf_j.comp (Continuous.prodMk_left x).continuousOn fun _ hτ ↦ ⟨hτ, hx⟩))

/-- Joint space-time continuity of `(t, x) \mapsto \partial^\alpha u(t, x)` on
`[0, T] \times [0, 1]^d`. -/
theorem IsPeriodicITTSolutionOn.continuousOn_joint_multiPartialDeriv {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) (α : Fin n → Fin d) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := fun q hq ↦ by
  have hsp := ((hsol.u_spatial_smooth q.1 (hsub hq.1)).boxMultiPartialDeriv (m := ∞) α).continuous
  obtain ⟨hdt_c, hdt⟩ := hsol.u_time_diff n α
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
    (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn (hdt_c.mono (prod_mono
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub) (subset_univ _)))
  let M' := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₁, hδ₁, hsp_at⟩ :=
    Metric.continuousAt_iff.mp (hsp.continuousAt (x := q.2)) (ε / 2) (half_pos hε)
  refine ⟨min (min (r / 2) 1) (min δ₁ (ε / 2 / M')),
    lt_min (lt_min (half_pos hr) zero_lt_one) (lt_min hδ₁ (div_pos (half_pos hε) hM')),
    fun {s} hs ↦ ?_⟩
  rw [Prod.dist_eq] at hs
  have h1 := ((convex_closedBall q.1 (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (hdt τ (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hτ))
      s.2).hasDerivWithinAt)
    (fun τ hτ ↦ (hM (τ, s.2) ⟨hτ, Metric.mem_closedBall.mpr ((le_max_right _ _).trans
      (hs.le.trans ((min_le_left _ _).trans (min_le_right _ _))))⟩).trans (le_max_left M 1))
    (Metric.mem_closedBall_self (half_pos hr).le)
    (Metric.mem_closedBall.mpr ((le_max_left _ _).trans
      (hs.le.trans ((min_le_left _ _).trans (min_le_left _ _)))))).trans_lt
    (by
      have hs1 : ‖s.1 - q.1‖ < ε / 2 / M' := by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (le_max_left _ _).trans_lt
          (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      simpa [mul_div_cancel₀ _ hM'.ne'] using mul_lt_mul_of_pos_left hs1 hM')
  have h2 : ‖multiPartialDeriv α (u q.1) s.2 - multiPartialDeriv α (u q.1) q.2‖ < ε / 2 := by
    simpa [dist_eq_norm] using hsp_at ((le_max_right _ _).trans_lt
      (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  rw [dist_eq_norm]; exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- Continuity of `t \mapsto H_n(u(t))` on `U` for smooth periodic ITT solutions. -/
theorem IsPeriodicITTSolutionOn.continuousOn_sobolevH {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p) (n : ℕ) :
    ContinuousOn (fun t ↦ sobolevH n (u t)) U := fun t ht ↦ by
  simpa only [sobolevH_def] using
    (hsol.hasDerivAt_unitSobolevEnergy hU ht n).continuousAt.continuousWithinAt

/-- Continuity of `t \mapsto \dot{H}_n(u(t))` on `[0, T] \subseteq U`. -/
theorem IsPeriodicITTSolutionOn.continuousOn_deriv_sobolevH {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) :
    ContinuousOn (fun t ↦ deriv (fun τ ↦ sobolevH n (u τ)) t) (Set.Icc 0 T) :=
  ContinuousOn.congr ((continuousOn_finset_sum_aux Finset.univ fun α _ ↦
    continuousOn_setIntegral_box (fun t ht ↦
      ((hsol.u_spatial_smooth t (hsub ht)).boxMultiPartialDeriv (m := ∞) α).continuous.inner
        ((hsol.u_time_diff n α).1.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨hsub ht, mem_univ _⟩))
      ((hsol.continuousOn_joint_multiPartialDeriv hU hsub n α).inner
        ((hsol.u_time_diff n α).1.mono (prod_mono hsub (subset_univ _))))).const_mul 2)
    fun t ht ↦ by
      dsimp only [Function.comp_def, id_eq]
      rw [show (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) from
        funext fun _ ↦ sobolevH_def n _, (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) n).deriv]

/-- Continuity of `t \mapsto \| \nabla^n u(t) \|_{2m}` on `[0, T] \subseteq U` (`0 < m`). -/
theorem IsPeriodicITTSolutionOn.continuousOn_unitLpNorm_iteratedGradHSNorm {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T m : ℝ} (hm : 0 < m) (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) :
    ContinuousOn (fun t ↦ unitLpNorm (2 * m) (iteratedGradHSNorm n (u t))) (Set.Icc 0 T) := by
  simp_rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  refine ContinuousOn.rpow_const (continuousOn_setIntegral_box
    (fun t ht ↦ (((hsol.u_spatial_smooth t (hsub ht)).of_le
      (by simp)).continuous_iteratedGradHSNorm).norm.rpow_const fun _ ↦ Or.inr (by positivity))
    (((continuousOn_finset_sum_aux Finset.univ fun α _ ↦
      (hsol.continuousOn_joint_multiPartialDeriv hU hsub n α).norm.fun_pow 2).sqrt.congr
      fun q _ ↦ by rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]).norm.rpow_const
      fun _ _ ↦ Or.inr (by positivity))) fun _ _ ↦ Or.inr (by positivity)

/-- Continuity of `t \mapsto \| u(t) \|_\infty` on `[0, T] \subseteq U`. -/
theorem IsPeriodicITTSolutionOn.continuousOn_unitSupNorm {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ unitSupNorm (u t)) (Set.Icc 0 T) := fun t ht ↦ by
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox d)).uniformContinuousOn_of_continuous
    ((hsol.continuousOn_joint_multiPartialDeriv hU hsub 0 (Fin.elim0 : Fin 0 → Fin d)).congr
      fun q _ ↦ multiPartialDeriv_zero Fin.elim0 (u q.1) q.2)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hd : ∀ x ∈ unitPeriodicBox d, ‖u s x - u t x‖ < ε / 2 := fun x hx ↦ by
    simpa [dist_eq_norm] using hδ (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa [Prod.dist_eq, max_eq_left] using hdist)
  have hbd : ∀ a b, b ∈ Set.Icc 0 T → (∀ x ∈ unitPeriodicBox d, ‖u a x - u b x‖ < ε / 2) →
      unitSupNorm (u a) ≤ unitSupNorm (u b) + ε / 2 := fun a b hb d ↦
    unitSupNorm_le fun x hx ↦ ((norm_le_norm_sub_add (u a x) (u b x)).trans (add_le_add
      (d x hx).le (norm_le_unitSupNorm (hsol.u_periodic b (hsub hb))
        (hsol.u_spatial_smooth b (hsub hb)).continuous x))).trans_eq (add_comm _ _)
  have h1 := hbd s t ht hd; have h2 := hbd t s hs fun x hx ↦ by simpa [norm_sub_rev] using hd x hx
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### 2. 3D Curl Integration by Parts and Enstrophy Inequalities -/

private lemma int_box3 {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : Continuous f) : IntegrableOn f (unitPeriodicBox 3) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 3)

private lemma isSpatiallyPeriodic_grad {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsSpatiallyPeriodic 1 q) : IsSpatiallyPeriodic 1 (∇ q) := fun y k ↦ by
  have h := congrArg (fderiv ℝ · y) (funext fun z ↦ hq z k)
  rw [fderiv_comp_add_right] at h; simp only [gradient, one_smul] at *; rw [h]

private lemma contDiff_cubic {d : ℕ} {m : WithTop ℕ∞}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (fun y ↦ ‖v y‖ ^ 2 • v y) :=
  (show (fun y ↦ ‖v y‖ ^ 2 • v y) = fun y ↦ ⟪v y, v y⟫_ℝ • v y from
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]) ▸ (hv.inner ℝ hv).smul hv

private lemma directionalConvection_cont {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection v v) :=
  (show TauCeti.PDE.directionalConvection v v = fun x ↦ fderiv ℝ v x (v x) from
    funext fun x ↦ TauCeti.PDE.directionalConvection_apply _ _ x) ▸
    (hv.fderiv_right (by simp)).clm_apply hv

/-- Exact PDE expression, spatial `C^\infty` smoothness, and spatial `1`-periodicity of
`\partial_t u` along any smooth periodic ITT solution (`d \ge 1`). -/
theorem IsPeriodicITTSolutionOn.timeDerivVec_eq_and_smooth_periodic {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {t : ℝ} (ht : t ∈ U) :
    (timeDerivVec u t = fun y ↦ P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y -
      P.Re_β • (‖u t y‖ ^ 2 • u t y) - TauCeti.PDE.directionalConvection (u t) (u t) y -
      ∇ (p t) y) ∧ ContDiff ℝ ∞ (timeDerivVec u t) ∧
      IsSpatiallyPeriodic 1 (timeDerivVec u t) := by
  have hu_p := hsol.u_periodic t ht; have hu_c := hsol.u_spatial_smooth t ht
  have hrhs : timeDerivVec u t = fun y ↦ P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y -
      P.Re_β • (‖u t y‖ ^ 2 • u t y) - TauCeti.PDE.directionalConvection (u t) (u t) y -
      ∇ (p t) y := funext fun y ↦ by have := hsol.pde t ht y; abel_nf at this ⊢; rw [← this]; abel
  have hΔ_c : ContDiff ℝ ∞ (Δ (u t)) :=
    (show Δ (u t) = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j (u t)) x from
      funext fun x ↦ laplacian_eq_sum_coordPartial (hu_c.of_le (by simp)) x) ▸ ContDiff.sum
      fun j _ ↦ (hu_c.coordPartial (m := ∞) (by simp) j).coordPartial (m := ∞) (by simp) j
  have hcv_p : IsSpatiallyPeriodic 1 (TauCeti.PDE.directionalConvection (u t) (u t)) :=
    fun y k ↦ by
      rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply]
      have hfd := congrArg (fderiv ℝ · y) (funext fun z ↦ hu_p z k)
      rw [fderiv_comp_add_right] at hfd; rw [hfd, hu_p y k]
  refine ⟨hrhs, ?_, ?_⟩ <;> rw [hrhs]
  · exact (((((hu_c.const_smul P.α₀).add (hΔ_c.const_smul P.Re_ν⁻¹)).sub
      ((contDiff_cubic hu_c).const_smul P.Re_β)).sub (directionalConvection_cont hu_c)).sub
      ((hsol.p_spatial_smooth t ht).gradient_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
  · exact (((((hu_p.const_smul P.α₀).add (hu_p.laplacian.const_smul P.Re_ν⁻¹)).sub
      ((hu_p.norm.comp (· ^ 2) |>.smul hu_p).const_smul P.Re_β))).sub hcv_p).sub
      (isSpatiallyPeriodic_grad (hsol.p_periodic t ht))

/-- Periodic integration by parts in `3d`:
`-\int_{V_3} \langle \omega(u), \mathrm{curl}(F) \rangle = \int_{V_3} \langle \Delta u,
F \rangle` for spatially `1`-periodic `u \in C^2` (`\mathrm{div}\, u = 0`) and `F \in C^1`. -/
theorem neg_setIntegral_vorticity3D_inner_curl_eq_inner_laplacian
    {u F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hF_per : IsSpatiallyPeriodic 1 F)
    (hu_cd : ContDiff ℝ 2 u) (hF_cd : ContDiff ℝ 1 F)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 3, ⟪vorticity3D u x, vorticity3D F x⟫_ℝ =
      ∫ x in unitPeriodicBox 3, ⟪Δ u x, F x⟫_ℝ := by
  let uc (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := u y i
  let Fc (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := F y i
  have huc i : ContDiff ℝ 2 (uc i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd
  have hFc i : ContDiff ℝ 1 (Fc i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF_cd
  have hucp (i : Fin 3) : IsSpatiallyPeriodic 1 (uc i) := fun x k ↦ by dsimp [uc]; rw [hu_per x k]
  have hFcp (i : Fin 3) : IsSpatiallyPeriodic 1 (Fc i) := fun x k ↦ by dsimp [Fc]; rw [hF_per x k]
  have huc1 i j := (huc i).coordPartial (m := 1) le_rfl j
  have hFc0 i j := ((hFc i).coordPartial (m := 0) le_rfl j).continuous
  have hdiv_sum i x : ∑ j : Fin 3, coordPartial i (coordPartial j (uc j)) x = 0 := by
    have h0 : (fun y ↦ ∑ j : Fin 3, coordPartial j (uc j) y) = 0 := funext fun y ↦ by
      have hy := hdiv y
      rwa [pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable (by norm_num) y)] at hy
    have hd j := (huc1 j j).differentiable one_ne_zero x
    rw [show ∑ j : Fin 3, coordPartial i (coordPartial j (uc j)) x =
        coordPartial i (fun y ↦ ∑ j : Fin 3, coordPartial j (uc j) y) x by
      simp_rw [Fin.sum_univ_three]
      rw [coordPartial_add ((hd 0).fun_add (hd 1)) (hd 2) i, coordPartial_add (hd 0) (hd 1) i],
      h0, coordPartial_zero, Pi.zero_apply]
  let fL (p : Fin 3 × Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    coordPartial p.2 (uc p.1) x * coordPartial p.2 (Fc p.1) x -
    coordPartial p.1 (uc p.2) x * coordPartial p.2 (Fc p.1) x
  let fR (p : Fin 3 × Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (coordPartial p.2 (coordPartial p.2 (uc p.1)) x -
    coordPartial p.1 (coordPartial p.2 (uc p.2)) x) * Fc p.1 x
  have hibp p : -∫ x in unitPeriodicBox 3, fL p x = ∫ x in unitPeriodicBox 3, fR p x := by
    have h1 := setIntegral_coordPartial_mul_periodicBox zero_lt_one ((hucp p.1).coordPartial p.2)
      (hFcp p.1) (huc1 p.1 p.2) (hFc p.1) p.2
    have h2 := setIntegral_coordPartial_mul_periodicBox zero_lt_one ((hucp p.2).coordPartial p.1)
      (hFcp p.1) (huc1 p.2 p.1) (hFc p.1) p.2
    have hcomm : ∫ x in unitPeriodicBox 3, coordPartial p.2 (coordPartial p.1 (uc p.2)) x *
        Fc p.1 x = ∫ x in unitPeriodicBox 3, coordPartial p.1 (coordPartial p.2 (uc p.2)) x *
        Fc p.1 x := setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ by
      rw [coordPartial_comm (huc p.2) p.2 p.1 x]
    have hl := integral_sub (int_box3 ((huc1 p.1 p.2).continuous.fun_mul (hFc0 p.1 p.2)))
      (int_box3 ((huc1 p.2 p.1).continuous.fun_mul (hFc0 p.1 p.2)))
    have hr := integral_sub (int_box3 (((huc1 p.1 p.2).coordPartial (m := 0) le_rfl
      p.2).continuous.fun_mul (hFc p.1).continuous)) (int_box3 (((huc1 p.2 p.2).coordPartial
      (m := 0) le_rfl p.1).continuous.fun_mul (hFc p.1).continuous))
    rw [periodicBox_one] at h1 h2; simp_rw [fL, fR, sub_mul] at hr ⊢; linarith
  have hpt x : ⟪vorticity3D u x, vorticity3D F x⟫_ℝ = ∑ p : Fin 3 × Fin 3, fL p x := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, vorticity3D_apply_zero, vorticity3D_apply_zero,
      vorticity3D_apply_one, vorticity3D_apply_one, vorticity3D_apply_two, vorticity3D_apply_two,
      Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, fL, uc, Fc]; ring
  rw [show (fun x ↦ ⟪vorticity3D u x, vorticity3D F x⟫_ℝ) = fun x ↦ ∑ p : Fin 3 × Fin 3, fL p x
      from funext hpt, integral_finsetSum Finset.univ fun p _ ↦ int_box3
      (((huc1 p.1 p.2).continuous.fun_mul (hFc0 p.1 p.2)).fun_sub
        ((huc1 p.2 p.1).continuous.fun_mul (hFc0 p.1 p.2))),
    ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun p _ ↦ hibp p,
    ← integral_finsetSum Finset.univ fun p _ ↦ int_box3 ((((huc1 p.1 p.2).coordPartial (m := 0)
      le_rfl p.2).continuous.fun_sub ((huc1 p.2 p.2).coordPartial (m := 0) le_rfl
      p.1).continuous).fun_mul (hFc p.1).continuous)]
  refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlap : Δ u x i = ∑ k : Fin 3, coordPartial k (coordPartial k (uc i)) x := by
    rw [laplacian_eq_sum_coordPartial hu_cd x, Fin.sum_univ_three, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.add_apply]
    have hc k : coordPartial k (coordPartial k u) x i =
        coordPartial k (coordPartial k (uc i)) x := by
      rw [coordPartial_euclidean_apply
        ((hu_cd.coordPartial (m := 1) le_rfl k).differentiable one_ne_zero x) k i]
      congr 1; ext y; exact coordPartial_euclidean_apply (hu_cd.differentiable (by norm_num) y) k i
    rw [hc 0, hc 1, hc 2]
  dsimp only [fR, Fc]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hdiv_sum i x, zero_mul, sub_zero, RCLike.inner_apply, conj_trivial, hlap, mul_comm]

/-- Exact negative-definite identity for the 3D cubic vorticity pairing. -/
theorem neg_setIntegral_vorticity3D_inner_cubic_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 3,
        ⟪vorticity3D u x, vorticity3D (fun y ↦ ‖u y‖ ^ 2 • u y) x⟫_ℝ =
      -∑ j : Fin 3, ∫ x in unitPeriodicBox 3,
        (2 * ⟪u x, coordPartial j u x⟫_ℝ ^ 2 + ‖u x‖ ^ 2 * ‖coordPartial j u x‖ ^ 2) := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ ‖u y‖ ^ 2 • u y
  have hF_cd : ContDiff ℝ 2 F := contDiff_cubic hu_cd
  have h1 := neg_setIntegral_vorticity3D_inner_curl_eq_inner_laplacian
    hu_per (fun x j ↦ by dsimp [F]; rw [hu_per x j]) hu_cd (hF_cd.of_le one_le_two) hdiv
  have hibp_j j : ∫ x in unitPeriodicBox 3, ⟪coordPartial j (coordPartial j u) x, F x⟫_ℝ =
      -∫ x in unitPeriodicBox 3,
        (2 * ⟪u x, coordPartial j u x⟫_ℝ ^ 2 + ‖u x‖ ^ 2 * ‖coordPartial j u x‖ ^ 2) := by
    have h := setIntegral_inner_coordPartial_periodicBox zero_lt_one (hu_per.coordPartial j)
      (fun x j ↦ by dsimp [F]; rw [hu_per x j]) (hu_cd.coordPartial (m := 1) le_rfl j)
      (hF_cd.of_le one_le_two) j
    rw [periodicBox_one] at h; rw [h]; congr 1
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ ?_
    have hu_d := hu_cd.differentiable (by simp) x
    have hnsq_d := ((hu_cd.inner ℝ hu_cd).differentiable (by simp) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq (u y)).symm)
    have hnsq_p : coordPartial j (fun y ↦ ‖u y‖ ^ 2) x = 2 * ⟪u x, coordPartial j u x⟫_ℝ := by
      rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ from
        funext fun y ↦ (real_inner_self_eq_norm_sq (u y)).symm, coordPartial_inner hu_d hu_d j,
        real_inner_comm (coordPartial j u x) (u x)]; ring
    have hFd : coordPartial j F x =
        (2 * ⟪u x, coordPartial j u x⟫_ℝ) • u x + ‖u x‖ ^ 2 • coordPartial j u x := by
      change coordPartial j (fun y ↦ ‖u y‖ ^ 2 • u y) x = _
      rw [coordPartial_smul hnsq_d hu_d j, hnsq_p]
    rw [hFd, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (coordPartial j u x) (u x)]; ring
  rw [h1, show (fun x ↦ ⟪Δ u x, F x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, ⟪coordPartial j (coordPartial j u) x, F x⟫_ℝ from
      funext fun x ↦ by rw [laplacian_eq_sum_coordPartial hu_cd x, sum_inner],
    integral_finsetSum Finset.univ fun j _ ↦ int_box3
      ((((hu_cd.coordPartial (m := 1) le_rfl j).coordPartial (m := 0) le_rfl j).continuous).inner
        (𝕜 := ℝ) hF_cd.continuous)]
  simp_rw [hibp_j, Finset.sum_neg_distrib]

/-- Non-positivity of the 3D cubic vorticity integral. -/
theorem neg_setIntegral_vorticity3D_inner_cubic_nonpos
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0) :
    -∫ x in unitPeriodicBox 3,
        ⟪vorticity3D u x, vorticity3D (fun y ↦ ‖u y‖ ^ 2 • u y) x⟫_ℝ ≤ 0 := by
  rw [neg_setIntegral_vorticity3D_inner_cubic_eq hu_per hu_cd hdiv, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg (measurableSet_unitPeriodicBox 3) fun _ _ ↦ by positivity

/-- Exact time derivative of 3D enstrophy `H_1(u(t))` along a smooth periodic ITT solution. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_sobolevH_one_three {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ sobolevH 1 (u τ))
      (2 * (P.α₀ * sobolevH 1 (u t) - P.Re_ν⁻¹ * sobolevH 2 (u t) +
        (∫ x in unitPeriodicBox 3,
          ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ) -
        P.Re_β * ∫ x in unitPeriodicBox 3,
          ⟪vorticity3D (u t) x, vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ)) t := by
  simp only [sobolevH_def]
  refine (hsol.hasDerivAt_unitSobolevEnergy hU ht 1).congr_deriv ?_; congr 1
  have hu_per := hsol.u_periodic t ht; have hu_cd := hsol.u_spatial_smooth t ht
  have hp_cd := hsol.p_spatial_smooth t ht; have hdiv := hsol.div_free t ht
  have hu2 : ContDiff ℝ 2 (u t) := hu_cd.of_le (by norm_num)
  obtain ⟨hrhs_eq, hw_cd, hw_per⟩ := hsol.timeDerivVec_eq_and_smooth_periodic ht
  have hibp_w : ∑ α : Fin 1 → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
      -∫ x in unitPeriodicBox 3, ⟪Δ (u t) x, timeDerivVec u t x⟫_ℝ := by
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm]
    have hterm (j : Fin 3) : ∫ x in unitPeriodicBox 3,
          ⟪multiPartialDeriv ((Equiv.funUnique (Fin 1) (Fin 3)).symm j) (u t) x,
            multiPartialDeriv ((Equiv.funUnique (Fin 1) (Fin 3)).symm j) (timeDerivVec u t) x⟫_ℝ =
        -∫ x in unitPeriodicBox 3,
          ⟪coordPartial j (coordPartial j (u t)) x, timeDerivVec u t x⟫_ℝ := by
      change ∫ x in unitPeriodicBox 3, ⟪coordPartial j (u t) x,
        coordPartial j (timeDerivVec u t) x⟫_ℝ = _
      have h := setIntegral_inner_coordPartial_periodicBox zero_lt_one (hu_per.coordPartial j)
        hw_per (hu2.coordPartial (m := 1) le_rfl j) (hw_cd.of_le (by simp)) j
      rw [periodicBox_one] at h; linarith
    simp_rw [hterm, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ int_box3
      ((((hu2.coordPartial (m := 1) le_rfl j).coordPartial (m := 0) le_rfl j).continuous).inner
        (𝕜 := ℝ) hw_cd.continuous)]
    congr 1; refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ ?_
    rw [laplacian_eq_sum_coordPartial hu2 x, sum_inner]
  have hΔ_lin : -∫ x in unitPeriodicBox 3, ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ =
      P.α₀ * unitSobolevEnergy 1 (u t) := by
    have h := setIntegral_inner_laplacian_periodicBox zero_lt_one hu_per hu2
    rw [periodicBox_one, periodicSobolevEnergy_one] at h
    rw [show (fun x ↦ ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ) = fun x ↦ P.α₀ * ⟪u t x, Δ (u t) x⟫_ℝ from
      funext fun x ↦ by rw [inner_smul_right, real_inner_comm], integral_const_mul,
      show P.α₀ * ∫ x in unitPeriodicBox 3, ⟪u t x, Δ (u t) x⟫_ℝ =
        -(P.α₀ * (-∫ x in unitPeriodicBox 3, ⟪u t x, Δ (u t) x⟫_ℝ)) from by ring, h]; ring
  have hΔ_visc : -∫ x in unitPeriodicBox 3, ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ =
      -P.Re_ν⁻¹ * unitSobolevEnergy 2 (u t) := by
    have h := setIntegral_norm_laplacian_sq_periodicBox zero_lt_one hu_per hu2
    rw [periodicBox_one, periodicSobolevEnergy_one] at h
    rw [show (fun x ↦ ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ) =
        fun x ↦ P.Re_ν⁻¹ * ‖Δ (u t) x‖ ^ 2 from
      funext fun x ↦ by rw [inner_smul_right, real_inner_self_eq_norm_sq],
      integral_const_mul, h]; ring
  have hcub_cd := contDiff_cubic hu_cd
  have hΔ_cub : ∫ x in unitPeriodicBox 3, ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ =
      -P.Re_β * ∫ x in unitPeriodicBox 3,
        ⟪vorticity3D (u t) x, vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ := by
    have h := neg_setIntegral_vorticity3D_inner_curl_eq_inner_laplacian hu_per
      (fun y j ↦ by rw [hu_per y j]) hu2 (hcub_cd.of_le (by norm_num)) hdiv
    rw [show (fun x ↦ ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ) =
        fun x ↦ P.Re_β * ⟪Δ (u t) x, ‖u t x‖ ^ 2 • u t x⟫_ℝ from
      funext fun _ ↦ inner_smul_right _ _ _, integral_const_mul, ← h]; ring
  have hgrad_cd : ContDiff ℝ ∞ (∇ (p t)) :=
    hp_cd.gradient_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hΔ_grad : ∫ x in unitPeriodicBox 3, ⟪Δ (u t) x, ∇ (p t) x⟫_ℝ = 0 := by
    have hp2 : ContDiff ℝ 2 (p t) := hp_cd.of_le (by norm_num)
    have hgc i : (fun y ↦ ∇ (p t) y i) = coordPartial i (p t) := funext fun y ↦ by
      rw [← show ⟪∇ (p t) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ∇ (p t) y i from by
        rw [EuclideanSpace.inner_single_right]; simp, inner_gradient_left, coordPartial_apply]
    have hcurl0 x : vorticity3D (∇ (p t)) x = 0 := by
      ext i; simp only [PiLp.zero_apply]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [vorticity3D_apply_zero, hgc 2, hgc 1, coordPartial_comm hp2 1 2 x, sub_self]
      · rw [vorticity3D_apply_one, hgc 0, hgc 2, coordPartial_comm hp2 2 0 x, sub_self]
      · rw [vorticity3D_apply_two, hgc 1, hgc 0, coordPartial_comm hp2 0 1 x, sub_self]
    rw [← neg_setIntegral_vorticity3D_inner_curl_eq_inner_laplacian hu_per
      (isSpatiallyPeriodic_grad (hsol.p_periodic t ht)) hu2 (hgrad_cd.of_le (by norm_num)) hdiv]
    simp_rw [hcurl0, inner_zero_right, integral_zero, neg_zero]
  have hi {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : Continuous g) :=
    int_box3 (hu2.continuous_laplacian.inner (𝕜 := ℝ) hg)
  have i1 := hi (hu_cd.continuous.const_smul P.α₀)
  have i2 := hi (hu2.continuous_laplacian.const_smul P.Re_ν⁻¹)
  have i3 := hi (hcub_cd.continuous.const_smul P.Re_β)
  have i4 := hi (directionalConvection_cont hu_cd).continuous; have i5 := hi hgrad_cd.continuous
  have hex : (fun x ↦ ⟪Δ (u t) x, timeDerivVec u t x⟫_ℝ) = fun x ↦
      ⟪Δ (u t) x, P.α₀ • u t x⟫_ℝ + ⟪Δ (u t) x, P.Re_ν⁻¹ • Δ (u t) x⟫_ℝ -
      ⟪Δ (u t) x, P.Re_β • (‖u t x‖ ^ 2 • u t x)⟫_ℝ -
      ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ -
      ⟪Δ (u t) x, ∇ (p t) x⟫_ℝ := funext fun x ↦ by
    rw [hrhs_eq]; simp only [inner_sub_right, inner_add_right]
  rw [hibp_w, hex, integral_sub, integral_sub, integral_sub, integral_add]
  · linarith
  · exact i1
  · exact i2
  · exact i1.add i2
  · exact i3
  · exact (i1.add i2).sub i3
  · exact i4
  · exact ((i1.add i2).sub i3).sub i4
  · exact i5

/-- Exact 3D enstrophy balance identity along a smooth periodic ITT solution on open `U`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_energy_identity_three {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t =
      P.α₀ * sobolevH 1 (u t) - P.Re_ν⁻¹ * sobolevH 2 (u t) +
        (∫ x in unitPeriodicBox 3,
          ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ) -
        P.Re_β * ∫ x in unitPeriodicBox 3,
          ⟪vorticity3D (u t) x, vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ := by
  rw [(hsol.hasDerivAt_sobolevH_one_three hU ht).deriv]; ring

/-- Sharp 3D enstrophy differential inequality using the non-positive sign of the cubic
vorticity pairing. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_sharp_inequality_three {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
      P.α₀ * sobolevH 1 (u t) - P.Re_ν⁻¹ * sobolevH 2 (u t) +
        Real.sqrt (sobolevH 2 (u t)) * Real.sqrt (sobolevH 1 (u t)) * unitSupNorm (u t) := by
  have hid := hsol.sobolevH_one_energy_identity_three hU ht
  have hu_per := hsol.u_periodic t ht; have hu_cd := hsol.u_spatial_smooth t ht
  have hΔ_cd : ContDiff ℝ 2 (u t) := hu_cd.of_le (by norm_num)
  have h1_cd : ContDiff ℝ 1 (u t) := hu_cd.of_le (by norm_num)
  have hcub := mul_nonpos_of_nonneg_of_nonpos P.Re_β_pos.le
    (neg_setIntegral_vorticity3D_inner_cubic_nonpos hu_per hΔ_cd (hsol.div_free t ht))
  have hnorm_conv x : ‖TauCeti.PDE.directionalConvection (u t) (u t) x‖ ≤
      ‖u t x‖ * iteratedGradHSNorm 1 (u t) x := by
    have hconv : TauCeti.PDE.directionalConvection (u t) (u t) x =
        ∑ j : Fin 3, u t x j • coordPartial j (u t) x := by
      have hu_exp : u t x = ∑ j : Fin 3, u t x j • EuclideanSpace.single j (1 : ℝ) := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u t x)]; simp
      rw [TauCeti.PDE.directionalConvection_apply]; conv_lhs => rw [hu_exp, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, coordPartial_apply]
    have h1 : Real.sqrt (∑ j : Fin 3, |u t x j| ^ 2) = ‖u t x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs])
    rw [hconv]; exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs])).trans ((Real.sum_mul_le_sqrt_mul_sqrt
      (Finset.univ : Finset (Fin 3)) (fun j ↦ |u t x j|)
      (fun j ↦ ‖coordPartial j (u t) x‖)).trans_eq
      (by rw [h1, iteratedGradHSNorm_def, iteratedGradHSNormSq_one]))
  have hpt1 : ∫ x in unitPeriodicBox 3,
        ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ ≤
      unitSupNorm (u t) *
        ∫ x in unitPeriodicBox 3, ‖Δ (u t) x‖ * iteratedGradHSNorm 1 (u t) x := by
    rw [← integral_const_mul]; refine setIntegral_mono_on
      (int_box3 (hΔ_cd.continuous_laplacian.inner (directionalConvection_cont hu_cd).continuous))
      (int_box3 (continuous_const.fun_mul (hΔ_cd.continuous_laplacian.norm.fun_mul
        h1_cd.continuous_iteratedGradHSNorm))) (measurableSet_unitPeriodicBox 3) fun x _ ↦
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((hnorm_conv x).trans
        (mul_le_mul_of_nonneg_right (norm_le_unitSupNorm hu_per hu_cd.continuous x)
          (iteratedGradHSNorm_nonneg 1 (u t) x))) (norm_nonneg _)).trans_eq (by ring))
  have hΔ_sq : ∫ x in unitPeriodicBox 3, ‖Δ (u t) x‖ ^ 2 = sobolevH 2 (u t) := by
    have h := setIntegral_norm_laplacian_sq_periodicBox zero_lt_one hu_per hΔ_cd
    rwa [periodicBox_one, periodicSobolevEnergy_one, ← sobolevH_apply] at h
  have h1_sq : ∫ x in unitPeriodicBox 3, iteratedGradHSNorm 1 (u t) x ^ 2 = sobolevH 1 (u t) := by
    simp_rw [sq_iteratedGradHSNorm]
    rw [sobolevH_apply, unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
  have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hΔ_cd.continuous_laplacian.norm.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (isCompact_unitPeriodicBox 3) (measurableSet_unitPeriodicBox 3) Set.Subset.rfl 2)
    (h1_cd.continuous_iteratedGradHSNorm.continuousOn.memLp_restrict_of_subset_isCompact
      (μ := volume) (isCompact_unitPeriodicBox 3) (measurableSet_unitPeriodicBox 3)
      Set.Subset.rfl 2)
  rw [hΔ_sq, h1_sq] at hcs_sq
  have hcs : ∫ x in unitPeriodicBox 3, ‖Δ (u t) x‖ * iteratedGradHSNorm 1 (u t) x ≤
      Real.sqrt (sobolevH 2 (u t)) * Real.sqrt (sobolevH 1 (u t)) := by
    rw [← Real.sqrt_mul (sobolevH_nonneg 2 (u t))]; exact Real.le_sqrt_of_sq_le hcs_sq
  have hconv_le : ∫ x in unitPeriodicBox 3,
        ⟪Δ (u t) x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ ≤
      Real.sqrt (sobolevH 2 (u t)) * Real.sqrt (sobolevH 1 (u t)) * unitSupNorm (u t) :=
    (hpt1.trans (mul_le_mul_of_nonneg_left hcs (unitSupNorm_nonneg (u t)))).trans_eq (by ring)
  have hcub_neg : -(P.Re_β * ∫ x in unitPeriodicBox 3, ⟪vorticity3D (u t) x,
      vorticity3D (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) ≤ 0 := by simpa only [mul_neg] using hcub
  linarith

/-- Exact source form of the 3D enstrophy differential inequality. -/
theorem IsPeriodicITTSolutionOn.sobolevH_one_inequality_three {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
      P.α₀ * sobolevH 1 (u t) - (3 / 4 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) +
        Real.sqrt (sobolevH 2 (u t)) * Real.sqrt (sobolevH 1 (u t)) * unitSupNorm (u t) +
        P.Re_β ^ 2 * P.Re_ν * ∫ x in unitPeriodicBox 3, ‖u t x‖ ^ 6 := by
  have hsharp := hsol.sobolevH_one_sharp_inequality_three hU ht
  have h2_nn := mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le) (sobolevH_nonneg 2 (u t))
  have hl6_nn := mul_nonneg (mul_nonneg (sq_nonneg P.Re_β) P.Re_ν_pos.le)
    (setIntegral_nonneg (μ := volume) (measurableSet_unitPeriodicBox 3)
      fun x _ ↦ pow_nonneg (norm_nonneg (u t x)) 6)
  linarith

/-! ### 3. Agmon–Sobolev 3D Enstrophy Differential Inequalities (`\label{f3}`–`\label{f7a}`) -/

private lemma young_three_quarter {C ν H₂ H₁ : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    (hH₂ : 0 ≤ H₂) (hH₁ : 0 ≤ H₁) {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt H₂ * Real.sqrt H₁ * (C * (H₂ ^ (1 / 4 : ℝ) * H₁ ^ (1 / 4 : ℝ))) ≤
      δ * ν⁻¹ * H₂ + ((3 / (4 * δ)) ^ 3 / 4) * C ^ 4 * ν ^ 3 * H₁ ^ 3 := by
  let k := (4 * δ) / (3 * ν); have hk : 0 < k := by positivity
  let A := k * H₂; let B := (C * k ^ (-(3 / 4 : ℝ)) * H₁ ^ (3 / 4 : ℝ)) ^ 4
  have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (p₁ := A)
    (p₂ := B) (by norm_num) (by norm_num) (mul_nonneg hk.le hH₂) (by positivity) (by norm_num)
  have hLHS : Real.sqrt H₂ * Real.sqrt H₁ * (C * (H₂ ^ (1 / 4 : ℝ) * H₁ ^ (1 / 4 : ℝ))) =
      A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hk.le hH₂,
      show B ^ (1 / 4 : ℝ) = C * k ^ (-(3 / 4 : ℝ)) * H₁ ^ (3 / 4 : ℝ) by
        dsimp [B]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num]
    have hk1 : k ^ (3 / 4 : ℝ) * k ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hk]; norm_num
    calc _ = C * (k ^ (3 / 4 : ℝ) * k ^ (-(3 / 4 : ℝ))) * (H₂ ^ (1 / 2 : ℝ) * H₂ ^ (1 / 4 : ℝ)) *
          (H₁ ^ (1 / 2 : ℝ) * H₁ ^ (1 / 4 : ℝ)) := by rw [hk1]; ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hH₂ (by norm_num) (by norm_num),
          ← Real.rpow_add_of_nonneg hH₁ (by norm_num) (by norm_num)]; norm_num; ring
  have hk_inv : (k ^ (-(3 / 4 : ℝ))) ^ 4 = (3 * ν / (4 * δ)) ^ 3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hk.le, show -(3 / 4 : ℝ) * ((4 : ℕ) : ℝ) =
      -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk.le, Real.rpow_natCast, ← inv_pow]
    congr 1; dsimp [k]; rw [inv_div]
  have hB_eq : B = (3 / (4 * δ)) ^ 3 * C ^ 4 * ν ^ 3 * H₁ ^ 3 := by
    dsimp [B]; rw [mul_pow, mul_pow, hk_inv, show (H₁ ^ (3 / 4 : ℝ)) ^ 4 = H₁ ^ 3 by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hH₁]; norm_num]; ring
  have h34 : (3 / 4 : ℝ) * A = δ * ν⁻¹ * H₂ := by dsimp [A, k]; have := hν.ne'; field_simp
  linarith

/-- Zero-mean 3D Agmon–Sobolev enstrophy differential inequality. -/
theorem exists_sobolevH_one_deriv_le_three_of_zeroMean :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {t : ℝ}, t ∈ U →
          IsPeriodicZeroMean 1 (u t) →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
            P.α₀ * sobolevH 1 (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) +
              C * P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 := by
  obtain ⟨Cₐ, hCₐ_pos, hCₐ⟩ :=
    exists_unitSupNorm_sq_three_le_agmon_of_zeroMean (k := 3) (n := 2) le_rfl
  refine ⟨((3 / (4 * (1 / 2 : ℝ))) ^ 3 / 4) * Cₐ ^ 2, by positivity,
    fun {P U} hU {u p} hsol {t} ht hzm ↦ ?_⟩
  have hsharp := hsol.sobolevH_one_sharp_inequality_three hU ht
  have hag := hCₐ (u t) hzm ((hsol.u_spatial_smooth t ht).of_le (by norm_num))
  dsimp only at hag; push_cast at hag
  rw [show (1 / (2 * ((2 : ℝ) - 1))) = 1 / 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← sobolevH_apply, ← sobolevH_apply] at hag
  have hH₂ := sobolevH_nonneg 2 (u t); have hH₁ := sobolevH_nonneg 1 (u t)
  have hsup : unitSupNorm (u t) ≤
      Real.sqrt Cₐ * (sobolevH 2 (u t) ^ (1 / 4 : ℝ) * sobolevH 1 (u t) ^ (1 / 4 : ℝ)) :=
    (Real.le_sqrt_of_sq_le hag).trans_eq (by
      rw [mul_assoc, Real.sqrt_mul hCₐ_pos.le, Real.sqrt_mul (Real.rpow_nonneg hH₂ _),
        Real.sqrt_eq_rpow (sobolevH 2 (u t) ^ (1 / 2 : ℝ)),
        Real.sqrt_eq_rpow (sobolevH 1 (u t) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hH₂,
        ← Real.rpow_mul hH₁]; norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsup
    (mul_nonneg (Real.sqrt_nonneg (sobolevH 2 (u t))) (Real.sqrt_nonneg (sobolevH 1 (u t))))
  have hy := young_three_quarter (Real.sqrt_nonneg Cₐ) P.Re_ν_pos hH₂ hH₁
    (δ := 1 / 2) (by norm_num)
  rw [show Real.sqrt Cₐ ^ 4 = Cₐ ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hCₐ_pos.le]] at hy
  linarith

/-- Arbitrary-mean 3D Agmon–Sobolev enstrophy differential inequality. -/
theorem exists_sobolevH_one_deriv_le_three :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {t : ℝ}, t ∈ U →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
            P.α₀ * sobolevH 1 (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) +
              C * (P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 +
                P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t)) := by
  obtain ⟨Cₐ, hCₐ_pos, hCₐ⟩ := exists_unitSupNorm_sq_three_le_agmon (k := 3) (n := 2) le_rfl
  let C₁ : ℝ := ((3 / (4 * (1 / 4 : ℝ))) ^ 3 / 4) * Cₐ ^ 2; let C : ℝ := max C₁ Cₐ
  refine ⟨C, lt_of_lt_of_le hCₐ_pos (le_max_right C₁ Cₐ), fun {P U} hU {u p} hsol {t} ht ↦ ?_⟩
  have hsharp := hsol.sobolevH_one_sharp_inequality_three hU ht
  have hag := hCₐ (u t) (hsol.u_periodic t ht) ((hsol.u_spatial_smooth t ht).of_le (by norm_num))
  dsimp only at hag; push_cast at hag
  rw [show (1 / (2 * ((2 : ℝ) - 1))) = 1 / 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← sobolevH_apply, ← sobolevH_apply, ← sobolevH_apply] at hag
  have hH₂ := sobolevH_nonneg 2 (u t); have hH₁ := sobolevH_nonneg 1 (u t)
  have hH₀ := sobolevH_nonneg 0 (u t); have hν := P.Re_ν_pos
  have hsup : unitSupNorm (u t) ≤
      Real.sqrt Cₐ * (sobolevH 2 (u t) ^ (1 / 4 : ℝ) * sobolevH 1 (u t) ^ (1 / 4 : ℝ)) +
        Real.sqrt Cₐ * sobolevH 0 (u t) ^ (1 / 2 : ℝ) := by
    have h1 := (Real.le_sqrt_of_sq_le hag).trans_eq (Real.sqrt_mul hCₐ_pos.le _)
    have h2 : Real.sqrt (sobolevH 2 (u t) ^ (1 / 2 : ℝ) * sobolevH 1 (u t) ^ (1 / 2 : ℝ) +
          sobolevH 0 (u t)) ≤ sobolevH 2 (u t) ^ (1 / 4 : ℝ) * sobolevH 1 (u t) ^ (1 / 4 : ℝ) +
          sobolevH 0 (u t) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; refine (Real.rpow_add_le_add_rpow (p := 1 / 2) (by positivity) hH₀
        (by norm_num) (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hH₂ _) (Real.rpow_nonneg hH₁ _),
        ← Real.rpow_mul hH₂, ← Real.rpow_mul hH₁]; norm_num
    nlinarith [Real.sqrt_nonneg Cₐ]
  have hy1 := young_three_quarter (Real.sqrt_nonneg Cₐ) hν hH₂ hH₁ (δ := 1 / 4) (by norm_num)
  rw [show Real.sqrt Cₐ ^ 4 = Cₐ ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hCₐ_pos.le]] at hy1
  have hy2 : Real.sqrt (sobolevH 2 (u t)) * Real.sqrt (sobolevH 1 (u t)) *
        (Real.sqrt Cₐ * sobolevH 0 (u t) ^ (1 / 2 : ℝ)) ≤
      (1 / 4 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) +
        Cₐ * P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t) := by
    have h2m := two_mul_le_add_sq (Real.sqrt ((1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t)))
      (Real.sqrt (2 * Cₐ * P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t)))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2,
      ← Real.sqrt_mul (by positivity)] at h2m
    have hν0 := hν.ne'
    have hprod : (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) *
          (2 * Cₐ * P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t)) =
        sobolevH 2 (u t) * sobolevH 1 (u t) * (Cₐ * sobolevH 0 (u t)) := by field_simp
    rw [hprod, Real.sqrt_mul (mul_nonneg hH₂ hH₁), Real.sqrt_mul hH₂,
      Real.sqrt_mul hCₐ_pos.le, Real.sqrt_eq_rpow (sobolevH 0 (u t))] at h2m; linarith
  have hsplit := (mul_le_mul_of_nonneg_left hsup (mul_nonneg (Real.sqrt_nonneg (sobolevH 2 (u t)))
    (Real.sqrt_nonneg (sobolevH 1 (u t))))).trans_eq (mul_add _ _ _)
  have ht1 : C₁ * P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 ≤
      C * (P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3) :=
    (mul_le_mul_of_nonneg_right (le_max_left C₁ Cₐ) (by positivity)).trans_eq' (by ring)
  have ht2 : Cₐ * P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t) ≤
      C * (P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t)) :=
    (mul_le_mul_of_nonneg_right (le_max_right C₁ Cₐ) (by positivity)).trans_eq' (by ring)
  dsimp only [C₁] at ht1; linarith

/-! ### 4. Platform-Regularized Bounds (`\label{f7b}`–`\label{f10}`) -/

private lemma timeAvg_congr {T : ℝ} {f g : ℝ → ℝ} (h : ∀ t ∈ Set.uIcc 0 T, f t = g t) :
    timeAvg T f = timeAvg T g := by
  rw [timeAvg_def, timeAvg_def, intervalIntegral.integral_congr h]

private lemma timeAvg_sobolevH_two_div_sq_core {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T η : ℝ} (hT : 0 < T) (hsub : Set.Icc 0 T ⊆ U)
    (hden : ∀ t ∈ Set.Icc 0 T, 0 < sobolevH 1 (u t) + η)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hpt : ∀ t ∈ Set.Icc 0 T, (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t ≤
      P.α₀ * sobolevH 1 (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH 2 (u t) + g t) :
    timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2) ≤
      2 * P.α₀ * P.Re_ν * timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 1 (u t) + η) ^ 2) +
        2 * P.Re_ν * timeAvg T (fun t ↦ g t / (sobolevH 1 (u t) + η) ^ 2) +
        P.Re_ν * ((sobolevH 1 (u T) + η)⁻¹ - (sobolevH 1 (u 0) + η)⁻¹) / T := by
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  have hi_div : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 T) →
      IntervalIntegrable (fun t ↦ f t / (sobolevH 1 (u t) + η) ^ 2) volume 0 T := fun hf ↦
    (hf.div ((hH1_c.fun_add (continuousOn_const (c := η))).fun_pow 2)
      fun t ht ↦ pow_ne_zero 2 (hden t ht).ne').intervalIntegrable_of_Icc (μ := volume) hT.le
  have hd_inv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ -(sobolevH 1 (u τ) + η)⁻¹)
      (deriv (fun τ ↦ sobolevH 1 (u τ)) t / (sobolevH 1 (u t) + η) ^ 2) t := fun t ht ↦ by
    have hdr := hsol.hasDerivAt_sobolevH_one_three hU (hsub ht)
    exact (((hasDerivAt_inv (hden t ht).ne').comp t
      (hdr.deriv ▸ hdr.add_const η)).fun_neg).congr_deriv (by ring)
  have hi_d := hi_div (hsol.continuousOn_deriv_sobolevH hU hsub 1)
  have hi_l := (hi_div ((hsol.continuousOn_sobolevH hU 2).mono hsub)).const_mul
    ((1 / 2 : ℝ) * P.Re_ν⁻¹)
  have hi_1 := (hi_div hH1_c).const_mul P.α₀; have hi_g := hi_div hg_cont
  have hmono := timeAvg_mono hT hi_l ((hi_1.add hi_g).add (hi_d.const_mul (-(1 / 2 : ℝ))))
    fun t ht ↦ by
      have := div_le_div_of_nonneg_right (hpt t ht) (sq_pos_of_pos (hden t ht)).le
      linarith [show (1 / 2 * deriv (fun τ ↦ sobolevH 1 (u τ)) t) / (sobolevH 1 (u t) + η) ^ 2 =
          -(-(1 / 2) * (deriv (fun τ ↦ sobolevH 1 (u τ)) t / (sobolevH 1 (u t) + η) ^ 2)) by
        ring, show (P.α₀ * sobolevH 1 (u t) - 1 / 2 * P.Re_ν⁻¹ * sobolevH 2 (u t) + g t) /
          (sobolevH 1 (u t) + η) ^ 2 = P.α₀ * (sobolevH 1 (u t) / (sobolevH 1 (u t) + η) ^ 2) -
          1 / 2 * P.Re_ν⁻¹ * (sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2) +
          g t / (sobolevH 1 (u t) + η) ^ 2 by ring]
  rw [timeAvg_const_mul, timeAvg_add (hi_1.add hi_g) (hi_d.const_mul _), timeAvg_add hi_1 hi_g,
    timeAvg_const_mul, timeAvg_const_mul, timeAvg_deriv hT hd_inv hi_d] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (mul_pos zero_lt_two P.Re_ν_pos).le
  have hν0 := P.Re_ν_pos.ne'
  exact (by field_simp : 2 * P.Re_ν * (1 / 2 * P.Re_ν⁻¹ *
      timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2)) =
      timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2)).symm.trans_le
    (hmul.trans_eq (by ring))

/-- Unconditional platform-regularized finite-horizon bound on
`\langle H_2 / (H_1 + \eta)^2 \rangle_T` for arbitrary spatial mean and `\eta > 0`. -/
theorem exists_timeAvg_sobolevH_two_div_one_add_sq_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {T η : ℝ}, 0 < T → 0 < η → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2) ≤
            2 * P.α₀ * P.Re_ν / η +
              C * (P.Re_ν ^ 4 * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
                P.Re_ν ^ 2 / η * timeAvg T (fun t ↦ sobolevH 0 (u t))) +
              P.Re_ν / (T * η) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_one_deriv_le_three
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol {T η} hT hη hsub ↦ ?_⟩
  have hν := P.Re_ν_pos; have hH0_c := (hsol.continuousOn_sobolevH hU 0).mono hsub
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  have hg_c : ContinuousOn (fun t ↦ C₀ * (P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 +
      P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t))) (Set.Icc 0 T) :=
    continuousOn_const.fun_mul ((continuousOn_const.fun_mul (hH1_c.fun_pow 3)).fun_add
      ((continuousOn_const.fun_mul hH1_c).fun_mul hH0_c))
  have hden : ∀ t ∈ Set.Icc 0 T, 0 < sobolevH 1 (u t) + η :=
    fun t _ ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 (u t)) hη
  have hcore := timeAvg_sobolevH_two_div_sq_core hU hsol hT hsub hden hg_c
    fun t ht ↦ hC₀ hU hsol (hsub ht)
  have h1_bd : ∀ t, sobolevH 1 (u t) / (sobolevH 1 (u t) + η) ^ 2 ≤ η⁻¹ := fun t ↦ by
    rw [div_le_iff₀ (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 (u t)) hη))]
    have hsq : η * sobolevH 1 (u t) ≤ (sobolevH 1 (u t) + η) ^ 2 := by
      nlinarith [sq_nonneg (sobolevH 1 (u t)), sq_nonneg η]
    exact (by field_simp : sobolevH 1 (u t) = η⁻¹ * (η * sobolevH 1 (u t))).trans_le
      (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hη.le))
  have ht1 : timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 1 (u t) + η) ^ 2) ≤ η⁻¹ :=
    (timeAvg_mono hT ((hH1_c.div ((hH1_c.fun_add (continuousOn_const (c := η))).fun_pow 2)
      fun t ht ↦ pow_ne_zero 2 (hden t ht).ne').intervalIntegrable_of_Icc (μ := volume) hT.le)
      intervalIntegrable_const fun t _ ↦ h1_bd t).trans_eq (timeAvg_const hT.ne' _)
  have ht2 : timeAvg T (fun t ↦ C₀ * (P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 +
      P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t)) / (sobolevH 1 (u t) + η) ^ 2) ≤
      C₀ * (P.Re_ν ^ 3 * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
        P.Re_ν / η * timeAvg T (fun t ↦ sobolevH 0 (u t))) := by
    have hi_g := (hg_c.div ((hH1_c.fun_add (continuousOn_const (c := η))).fun_pow 2)
      fun t ht ↦ pow_ne_zero 2 (hden t ht).ne').intervalIntegrable_of_Icc (μ := volume) hT.le
    have hi_1 := (hH1_c.intervalIntegrable_of_Icc (μ := volume) hT.le).const_mul (P.Re_ν ^ 3)
    have hi_0 := (hH0_c.intervalIntegrable_of_Icc (μ := volume) hT.le).const_mul (P.Re_ν / η)
    refine (timeAvg_mono hT hi_g ((hi_1.add hi_0).const_mul C₀) fun t _ ↦ ?_).trans_eq ?_
    · dsimp only [Pi.div_apply]
      have h3 : sobolevH 1 (u t) ^ 3 / (sobolevH 1 (u t) + η) ^ 2 ≤ sobolevH 1 (u t) := by
        rw [div_le_iff₀ (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 (u t)) hη))]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sobolevH_nonneg 1 (u t))
          (by linarith) 2) (sobolevH_nonneg 1 (u t))).trans_eq' (by ring)
      have h0 : P.Re_ν * sobolevH 1 (u t) * sobolevH 0 (u t) / (sobolevH 1 (u t) + η) ^ 2 ≤
          P.Re_ν / η * sobolevH 0 (u t) := by
        rw [mul_assoc P.Re_ν, mul_div_assoc, mul_div_right_comm, div_eq_mul_inv P.Re_ν η]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1_bd t)
          (sobolevH_nonneg 0 (u t))) hν.le).trans_eq (by ring)
      rw [mul_div_assoc, add_div]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ h0) hC₀_pos.le
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hν.le 3)
    · rw [timeAvg_const_mul, timeAvg_add hi_1 hi_0, timeAvg_const_mul, timeAvg_const_mul]
  have hbd : P.Re_ν * ((sobolevH 1 (u T) + η)⁻¹ - (sobolevH 1 (u 0) + η)⁻¹) / T ≤
      P.Re_ν / (T * η) := by
    have hdiff : (sobolevH 1 (u T) + η)⁻¹ - (sobolevH 1 (u 0) + η)⁻¹ ≤ η⁻¹ := by
      linarith [inv_anti₀ hη (le_add_of_nonneg_left (sobolevH_nonneg 1 (u T))),
        inv_nonneg.mpr (hden 0 ⟨le_rfl, hT.le⟩).le]
    have hν0 := hν.ne'; have hT0 := hT.ne'; have hη0 := hη.ne'
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hν.le) hT.le).trans_eq
      (by field_simp)
  have h2_nn : 0 ≤ 2 * P.α₀ * P.Re_ν := mul_nonneg (mul_nonneg zero_le_two P.α₀_pos.le) hν.le
  exact (hcore.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht1 h2_nn)
    (mul_le_mul_of_nonneg_left ht2 (mul_nonneg zero_le_two hν.le))) hbd)).trans_eq (by ring)

/-- Unshifted zero-mean `\label{f7b}` bound when `H_1(u(t)) > 0` on `[0, T]`. -/
theorem exists_timeAvg_sobolevH_two_div_one_sq_le_of_zeroMean :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          (∀ t ∈ Set.Icc 0 T, IsPeriodicZeroMean 1 (u t)) →
          (∀ t ∈ Set.Icc 0 T, 0 < sobolevH 1 (u t)) →
            timeAvg T (fun t ↦ sobolevH 2 (u t) / sobolevH 1 (u t) ^ 2) ≤
              2 * P.α₀ * P.Re_ν * timeAvg T (fun t ↦ (sobolevH 1 (u t))⁻¹) +
                C * P.Re_ν ^ 4 * timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) +
                P.Re_ν * ((sobolevH 1 (u T))⁻¹ - (sobolevH 1 (u 0))⁻¹) / T := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_one_deriv_le_three_of_zeroMean
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol {T} hT hsub hzm hpos ↦ ?_⟩
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  have hcore := timeAvg_sobolevH_two_div_sq_core (η := 0) hU hsol hT hsub
    (fun t ht ↦ by simpa only [add_zero] using hpos t ht)
    (continuousOn_const.fun_mul (hH1_c.fun_pow 3)) fun t ht ↦ hC₀ hU hsol (hsub ht) (hzm t ht)
  simp only [add_zero] at hcore
  have ht1 : timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 1 (u t) ^ 2) =
      timeAvg T (fun t ↦ (sobolevH 1 (u t))⁻¹) := timeAvg_congr fun t ht ↦ by
    rw [sq, div_mul_eq_div_div, div_self (hpos t (Set.uIcc_of_le hT.le ▸ ht)).ne', one_div]
  have ht2 : timeAvg T (fun t ↦ C₀ * P.Re_ν ^ 3 * sobolevH 1 (u t) ^ 3 / sobolevH 1 (u t) ^ 2) =
      C₀ * P.Re_ν ^ 3 * timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) := by
    rw [← timeAvg_const_mul]; exact timeAvg_congr fun t ht ↦ by
      have h1 := (hpos t (Set.uIcc_of_le hT.le ▸ ht)).ne'
      rw [threeDimNormQ_one_one, ← sobolevH_apply]; field_simp
  rw [ht1, ht2] at hcore; exact hcore.trans_eq (by ring)

private lemma q21_main_and_tr {C₀ α₀ A₀ ν E₀ T : ℝ} (hC₀ : 0 < C₀) (hα : 0 < α₀) (hA : 0 < A₀)
    (hν : 0 < ν) (hE : 0 ≤ E₀) (hT : 0 < T) :
    let η := α₀ * A₀ * ν; let A_m := 2 / A₀ + C₀ * α₀ * A₀ * ν ^ 5 + C₀ * ν / α₀
    let A_t := C₀ * ν ^ 5 * E₀ + C₀ * ν * E₀ / (2 * α₀ ^ 2 * A₀) + (α₀ * A₀)⁻¹
    let D_m := 2 * η; let D_t := ν * E₀
    (A_m ^ (1 / 3 : ℝ) + (A_t / T) ^ (1 / 3 : ℝ)) *
        (D_m ^ (2 / 3 : ℝ) + (D_t / T) ^ (2 / 3 : ℝ)) ≤
      4 * max (C₀ ^ (1 / 3 : ℝ)) 1 * (α₀ * A₀ * ν ^ (7 / 3 : ℝ) +
        α₀ ^ (2 / 3 : ℝ) * A₀ ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ) +
        α₀ ^ (1 / 3 : ℝ) * A₀ ^ (2 / 3 : ℝ) * ν) +
        (A_m ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) + A_t ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) +
          A_t ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ)) *
          (T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹) := by
  intro η A_m A_t D_m D_t
  let M := max (C₀ ^ (1 / 3 : ℝ)) 1; let X := α₀ * A₀ * ν ^ (7 / 3 : ℝ)
  let Y := α₀ ^ (2 / 3 : ℝ) * A₀ ^ (1 / 3 : ℝ) * ν ^ (2 / 3 : ℝ)
  let Z := α₀ ^ (1 / 3 : ℝ) * A₀ ^ (2 / 3 : ℝ) * ν
  have hM1 : 1 ≤ M := le_max_right _ _
  have hC_le : C₀ ≤ M ^ 3 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ C₀ ^ (1 / 3 : ℝ)) (le_max_left _ 1) 3).trans_eq'
      (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hC₀.le]; norm_num)
  have hp3 : ∀ {x e : ℝ}, 0 ≤ x → (x ^ e) ^ 3 = x ^ (3 * e) := fun hx ↦ by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx, mul_comm _ _, Nat.cast_ofNat]
  have hX3 : X ^ 3 = α₀ ^ 3 * A₀ ^ 3 * ν ^ 7 := by
    dsimp [X]; rw [mul_pow, mul_pow, hp3 hν.le, show (3 : ℝ) * (7 / 3) = (7 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hY3 : Y ^ 3 = α₀ ^ 2 * A₀ * ν ^ 2 := by
    dsimp [Y]; rw [mul_pow, mul_pow, hp3 hα.le, hp3 hA.le, hp3 hν.le]
    norm_num [Real.rpow_one, Real.rpow_natCast]
  have hZ3 : Z ^ 3 = α₀ * A₀ ^ 2 * ν ^ 3 := by
    dsimp [Z]; rw [mul_pow, mul_pow, hp3 hα.le, hp3 hA.le]
    norm_num [Real.rpow_one, Real.rpow_natCast]
  have hprod : A_m * D_m ^ 2 = 8 * Y ^ 3 + 4 * C₀ * X ^ 3 + 4 * C₀ * Z ^ 3 := by
    rw [hX3, hY3, hZ3]; dsimp [A_m, D_m, η]; have := hA.ne'; have := hα.ne'; field_simp; ring
  have hD_nn : 0 ≤ D_m := by dsimp [D_m, η]; positivity
  have hA_nn : 0 ≤ A_m := by dsimp [A_m]; positivity
  have hmain : A_m ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) ≤ 4 * M * (X + Y + Z) := by
    have hsum_cu : X ^ 3 + Y ^ 3 + Z ^ 3 ≤ (X + Y + Z) ^ 3 := by
      have : 0 ≤ (X + Y + Z) ^ 3 - (X ^ 3 + Y ^ 3 + Z ^ 3) := by ring_nf; positivity
      linarith
    have hmain_cu : A_m * D_m ^ 2 ≤ (4 * M * (X + Y + Z)) ^ 3 := by
      have hM3 : (4 : ℝ) * C₀ ≤ (4 * M) ^ 3 := by nlinarith [sq_nonneg M]
      have h8 : (8 : ℝ) ≤ (4 * M) ^ 3 := by nlinarith [sq_nonneg M]
      rw [hprod, mul_pow (4 * M)]
      exact (by nlinarith [show 0 ≤ X ^ 3 by positivity, show 0 ≤ Y ^ 3 by positivity,
        show 0 ≤ Z ^ 3 by positivity] : 8 * Y ^ 3 + 4 * C₀ * X ^ 3 + 4 * C₀ * Z ^ 3 ≤
        (4 * M) ^ 3 * (X ^ 3 + Y ^ 3 + Z ^ 3)).trans
        (mul_le_mul_of_nonneg_left hsum_cu (by positivity))
    rw [show A_m ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) = (A_m * D_m ^ 2) ^ (1 / 3 : ℝ) by
      rw [Real.mul_rpow hA_nn (sq_nonneg _), ← Real.rpow_natCast D_m 2, ← Real.rpow_mul hD_nn]
      norm_num]
    exact (Real.rpow_le_rpow (mul_nonneg hA_nn (sq_nonneg _)) hmain_cu (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
  let t1 := T ^ (-(1 / 3 : ℝ)); let t2 := T ^ (-(2 / 3 : ℝ)); let t3 := T⁻¹
  have ht1p : 0 ≤ t1 := Real.rpow_nonneg hT.le _; have ht2p : 0 ≤ t2 := Real.rpow_nonneg hT.le _
  have ht3p : 0 ≤ t3 := inv_nonneg.mpr hT.le
  have hTi : t1 * t2 = t3 := by
    rw [← Real.rpow_add hT, show -(1 / 3 : ℝ) + -(2 / 3) = -1 by norm_num, Real.rpow_neg_one]
  rw [Real.div_rpow (by positivity) hT.le, Real.div_rpow (by positivity) hT.le,
    div_eq_mul_inv (D_t ^ _), div_eq_mul_inv (A_t ^ _), ← Real.rpow_neg hT.le,
    ← Real.rpow_neg hT.le]
  have h1 : A_m ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * t2 ≤
      A_m ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * (t1 + t2 + t3) := by gcongr; linarith
  have h2 : A_t ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) * t1 ≤
      A_t ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) * (t1 + t2 + t3) := by gcongr; linarith
  have h3 : A_t ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * t3 ≤
      A_t ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * (t1 + t2 + t3) := by gcongr; linarith
  calc (A_m ^ (1 / 3 : ℝ) + A_t ^ (1 / 3 : ℝ) * t1) * (D_m ^ (2 / 3 : ℝ) + D_t ^ (2 / 3 : ℝ) * t2)
      = A_m ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) + A_m ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * t2 +
        A_t ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) * t1 +
        A_t ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) * (t1 * t2) := by ring
    _ ≤ _ := by rw [hTi]; linarith

/-- Finite-horizon `\mathcal{A}_0`-restored bound on `\langle Q_{2,1} \rangle_T`
(`\label{f9}`–`\label{f10}`) for arbitrary spatial mean. -/
theorem exists_timeAvg_threeDimNormQ_two_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p →
          ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t)) ≤
              C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
                P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
                P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) +
                K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_timeAvg_sobolevH_two_div_one_add_sq_le
  refine ⟨4 * max (C₀ ^ (1 / 3 : ℝ)) 1, by positivity, fun {P U} hU {u p} hsol ↦ ?_⟩
  have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos
  let η : ℝ := P.α₀ * P.activityParam * P.Re_ν; let E₀ : ℝ := sobolevH 0 (u 0)
  have hE₀_nn : 0 ≤ E₀ := sobolevH_nonneg 0 (u 0)
  let A_m := 2 / P.activityParam + C₀ * P.α₀ * P.activityParam * P.Re_ν ^ 5 + C₀ * P.Re_ν / P.α₀
  let A_t := C₀ * P.Re_ν ^ 5 * E₀ +
    C₀ * P.Re_ν * E₀ / (2 * P.α₀ ^ 2 * P.activityParam) + (P.α₀ * P.activityParam)⁻¹
  let D_m := 2 * η; let D_t := P.Re_ν * E₀
  let K := A_m ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ) +
    A_t ^ (1 / 3 : ℝ) * D_m ^ (2 / 3 : ℝ) + A_t ^ (1 / 3 : ℝ) * D_t ^ (2 / 3 : ℝ)
  refine ⟨K, by dsimp [K, A_m, A_t, D_m, D_t, η]; positivity, fun {T} hT hsub ↦ ?_⟩
  have hη_pos : 0 < η := by positivity
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  have hH2_c := (hsol.continuousOn_sobolevH hU 2).mono hsub
  have hden : ∀ t, 0 < sobolevH 1 (u t) + η :=
    fun t ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 (u t)) hη_pos
  have hholder := timeAvg_mul_rpow_le (f := fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2)
    (g := fun t ↦ sobolevH 1 (u t) + η) hT (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    (hH2_c.div ((hH1_c.fun_add (continuousOn_const (c := η))).fun_pow 2) fun t _ ↦
      pow_ne_zero 2 (hden t).ne') (hH1_c.fun_add (continuousOn_const (c := η)))
    (fun t _ ↦ div_nonneg (sobolevH_nonneg 2 (u t)) (sq_nonneg _)) fun t _ ↦ (hden t).le
  have hQ_eq : (fun t ↦ threeDimNormQ 2 1 (u t)) =
      fun t ↦ (sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2) ^ (1 / 3 : ℝ) *
        (sobolevH 1 (u t) + η) ^ (2 / 3 : ℝ) := funext fun t ↦ by
    rw [threeDimNormQ_two_one, Real.div_rpow (sobolevH_nonneg 2 (u t)) (sq_nonneg _),
      ← Real.rpow_natCast (sobolevH 1 (u t) + η) 2, ← Real.rpow_mul (hden t).le,
      show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hden t) _).ne']
  rw [← hQ_eq] at hholder
  have hmax_le : max (E₀ - sobolevH 0 (u T)) 0 ≤ E₀ :=
    max_le (by linarith [sobolevH_nonneg 0 (u T)]) hE₀_nn
  have havg1 : timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤ η + D_t / T := by
    have := hsol.timeAvg_sobolevH_one_le hU hT hsub
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le hν.le) hT.le
    dsimp [η, D_t]; linarith
  have havg0 : timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤ P.activityParam + E₀ / (2 * P.α₀ * T) := by
    have := hsol.timeAvg_sobolevH_zero_le hU hT hsub
    have := div_le_div_of_nonneg_right hmax_le (by positivity : 0 ≤ 2 * P.α₀ * T); linarith
  have hα0 := hα.ne'; have hν0 := hν.ne'; have hA0 := hA.ne'; have hT0 := hT.ne'
  have hratio : timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η) ^ 2) ≤
      A_m + A_t / T := by
    have hsum_avg : P.Re_ν ^ 4 * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
          P.Re_ν ^ 2 / η * timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
        P.Re_ν ^ 4 * (η + D_t / T) +
          P.Re_ν ^ 2 / η * (P.activityParam + E₀ / (2 * P.α₀ * T)) := by gcongr
    have hstep := (hC₀ hU hsol hT hη_pos hsub).trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum_avg hC₀_pos.le)) le_rfl)
    refine hstep.trans_eq ?_; dsimp [A_m, A_t, η, D_t]; field_simp; ring
  have hsum1 : timeAvg T (fun t ↦ sobolevH 1 (u t) + η) ≤ D_m + D_t / T := by
    rw [timeAvg_add (hH1_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
      intervalIntegrable_const, timeAvg_const hT.ne' η]; dsimp [D_m]; linarith
  have hexp := mul_le_mul
    ((Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ div_nonneg (sobolevH_nonneg 2 _)
      (sq_nonneg _)) hratio (by norm_num)).trans
      (Real.rpow_add_le_add_rpow (p := 1 / 3) (by dsimp [A_m]; positivity)
        (div_nonneg (by dsimp [A_t]; positivity) hT.le) (by norm_num) (by norm_num)))
    ((Real.rpow_le_rpow (timeAvg_nonneg hT fun t _ ↦ (hden t).le) hsum1 (by norm_num)).trans
      (Real.rpow_add_le_add_rpow (p := 2 / 3) (by dsimp [D_m, η]; positivity)
        (div_nonneg (by dsimp [D_t]; positivity) hT.le) (by norm_num) (by norm_num)))
    (Real.rpow_nonneg (timeAvg_nonneg hT fun t _ ↦ (hden t).le) _) (by positivity)
  exact hholder.trans (hexp.trans (q21_main_and_tr hC₀_pos hα hA hν hE₀_nn hT))

/-- Unconditional asymptotic `\mathcal{A}_0`-restored bound on `\langle Q_{2,1} \rangle_T`
(`d = 3`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_two_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t))) Filter.atTop ≤
            C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
              P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
              P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_two_one_le
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hC hU hsol
  let M := C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
    P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
    P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν)
  have hlim : Tendsto (fun T ↦ M + K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹))
      Filter.atTop (𝓝 M) := by
    have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).add
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3))).add tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.add (h0.const_mul K)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg 2 1 _)
  exact (Filter.limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
    hK hT (fun _ hτ ↦ hsub hτ.1)) hcob hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- Dominant-parameters `\mathcal{A}_0`-restored `\mathrm{Re}_\nu^{7/3}` asymptotic bound on
`\langle Q_{2,1} \rangle_T`. -/
theorem exists_limsup_timeAvg_threeDimNormQ_two_one_le_of_one_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ → 1 ≤ P.activityParam → 1 ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 2 1 (u t))) Filter.atTop ≤
            C * P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_threeDimNormQ_two_one_le
  refine ⟨3 * C, by positivity, fun {P U} hU hα1 hA1 hν1 {u p} hsol hsub ↦ ?_⟩
  have hlim := hC hU hsol hsub
  have hle1 : ∀ {x e : ℝ}, 1 ≤ x → e ≤ 1 → x ^ e ≤ x := fun hx he ↦
    (Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_one _)
  have hν23 : P.Re_ν ^ (2 / 3 : ℝ) ≤ P.Re_ν ^ (7 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
  have hν17 : P.Re_ν ≤ P.Re_ν ^ (7 / 3 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num : (1 : ℝ) ≤ 7 / 3)).trans_eq'
      (Real.rpow_one P.Re_ν)
  have hα23 := hle1 hα1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hα13 := hle1 hα1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hA13 := hle1 hA1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hA23 := hle1 hA1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
  have ht2 : P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) ≤
      P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by gcongr
  have ht3 : P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν ≤
      P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) := by gcongr
  nlinarith

end Papers.arxiv_2206_00414

end
