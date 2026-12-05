module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13001.Reduced

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Reduced Gradient and Weighted Flows: Conservation, Monotonicity, and Global Well-Posedness

Formalizes the ODE solution predicates, barycenter conservation laws, norm and energy
monotonicity, and global existence and uniqueness on `[0, ∞)` for both the reduced gradient flow
and the fiber-weighted reduced flow of Section 4 in Dohyun Kim, Hansol Park, and
Woojoo Shim (`arXiv:2211.13001v1`), under standard Lean axioms.

## Main declarations

* `IsReducedGradientFlowSolution`, `isReducedGradientFlowSolution_def`,
  `isReducedGradientFlowSolution_iff`, `centerOfMass_eq_of_isReducedGradientFlowSolution`,
  `hasDerivAt_norm_sq_of_isReducedGradientFlowSolution`,
  `norm_sq_antitoneOn_of_isReducedGradientFlowSolution`,
  `norm_antitoneOn_of_isReducedGradientFlowSolution`,
  `hasDerivAt_reducedPotential_of_isReducedGradientFlowSolution`,
  `reducedPotential_antitoneOn_of_isReducedGradientFlowSolution`,
  `exists_unique_isReducedGradientFlowSolution`:
  reduced gradient flow conservation, monotonicity, and global well-posedness.
* `IsReducedWeightedFlowSolution`, `isReducedWeightedFlowSolution_def`,
  `isReducedWeightedFlowSolution_iff`, `weightedCenterOfMass`, `weightedCenterOfMass_def`,
  `weightedCenterOfMass_eq_of_isReducedWeightedFlowSolution`,
  `hasDerivAt_reducedWeightEquiv_norm_sq_of_isReducedWeightedFlowSolution`,
  `reducedWeightEquiv_norm_sq_antitoneOn_of_isReducedWeightedFlowSolution`,
  `reducedWeightEquiv_norm_antitoneOn_of_isReducedWeightedFlowSolution`,
  `hasDerivAt_reducedPotential_of_isReducedWeightedFlowSolution`,
  `reducedPotential_antitoneOn_of_isReducedWeightedFlowSolution`,
  `exists_unique_isReducedWeightedFlowSolution`:
  fiber-weighted reduced flow conservation, weighted-norm and potential monotonicity, and global
  well-posedness via `reducedWeightEquiv`.

## Source correspondence & formalization notes

* Section 4 (`\label{sec:5}`, `arXiv:2211.13001v1`): global solutions for the true reduced gradient
  flow (`-\nabla \mathcal{V}_n^R`) and the fiber-weighted system printed on the RHS of
  `\eqref{E-2}`.
-/

@[expose] public section

open Filter Metric Set
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2211_13001

section FlowHelpers

private lemma eq_zero_of_continuousOn_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  have hconst : ∀ ε ∈ Set.Ioo 0 t, f ε = f t := fun ε hε ↦ by
    have hle : ‖f t - f ε‖ ≤ 0 * ‖t - ε‖ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc ε t) (fun s hs ↦ (hf_deriv s (lt_of_lt_of_le hε.1 hs.1)).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (convex_Icc ε t) (left_mem_Icc.mpr hε.2.le) (right_mem_Icc.mpr hε.2.le)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle.symm
  exact (tendsto_nhds_unique ((hf_cont 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)) (tendsto_const_nhds.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦ (hconst ε hε).symm))).symm

private lemma ode_unique_Ici_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {f g : ℝ → E}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt f (v (f t)) t)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt g (v (g t)) t)
    (h0 : f 0 = g 0) : ∀ t : ℝ, 0 ≤ t → f t = g t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h0
  have hdist_le : ∀ ε ∈ Set.Ioo 0 t,
      dist (f t) (g t) ≤ dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)) := fun ε hε ↦
    dist_le_of_trajectories_ODE (fun _ ↦ hv) (hf_cont.mono fun _ hs ↦ le_trans hε.1.le hs.1)
      (fun s hs ↦ (hf_deriv s (lt_of_lt_of_le hε.1 hs.1)).hasDerivWithinAt)
      (hg_cont.mono fun _ hs ↦ le_trans hε.1.le hs.1)
      (fun s hs ↦ (hg_deriv s (lt_of_lt_of_le hε.1 hs.1)).hasDerivWithinAt)
      le_rfl t ⟨hε.2.le, le_rfl⟩
  have hbound : Tendsto (fun ε : ℝ ↦ dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (dist (f 0) (g 0) * Real.exp ((K : ℝ) * (t - 0)))) :=
    (((hf_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).dist
      ((hg_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))).mul
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        ).tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [h0, dist_self, zero_mul] at hbound
  by_contra hne
  obtain ⟨ε, _, h2⟩ := ((Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hdist_le).and
    (hbound (Iio_mem_nhds (dist_pos.mpr hne)))).exists
  rw [Set.mem_Iio] at h2
  linarith

private lemma isCompact_closedBall_config {d N : ℕ} (R : ℝ) :
    IsCompact (Metric.closedBall (0 : Config d N) R) := by
  let e := configEquivEuclidean d N
  rw [show Metric.closedBall (0 : Config d N) R =
      e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N * d))) R from by
    ext X
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hX ↦ ⟨e X, by simpa [e.norm_map] using hX, e.symm_apply_apply X⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [e.symm.norm_map] using hy⟩]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N * d))) R).image e.symm.continuous

private lemma contDiff_gradient_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    (contDiff_succ_iff_fderiv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2

private lemma antitoneOn_norm_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hsq : AntitoneOn (fun t ↦ ‖g t‖ ^ 2) (Set.Ici 0)) : AntitoneOn (fun t ↦ ‖g t‖) (Set.Ici 0) :=
  fun _ hs _ ht hst ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq hs ht hst)

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hd : ∀ t ∈ Set.Ioi 0, HasDerivAt g (g' t) t) (hnonpos : ∀ t ∈ Set.Ioi 0, g' t ≤ 0) :
    AntitoneOn g (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (hd t ht).hasDerivWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; exact hnonpos t ht

private lemma exists_unique_gradientFlow_of_homog {n d N : ℕ} {f : Config d N → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_nn : ∀ Y, 0 ≤ f Y)
    (hf_inner : ∀ Y, ⟪Y, ∇ f Y⟫ = (2 * n : ℝ) * f Y) (Y₀ : Config d N) :
    ∃ ψ : ℝ → Config d N, ψ 0 = Y₀ ∧ ContinuousOn ψ (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (-∇ f (ψ t)) t) ∧ (∀ t : ℝ, 0 ≤ t → ‖ψ t‖ ≤ ‖Y₀‖) ∧
      ∀ φ : ℝ → Config d N, φ 0 = Y₀ → ContinuousOn φ (Set.Ici 0) →
        (∀ t ∈ Set.Ioi 0, HasDerivAt φ (-∇ f (φ t)) t) →
        (∀ t : ℝ, 0 ≤ t → ‖φ t‖ ≤ ‖Y₀‖) → ∀ t : ℝ, 0 ≤ t → φ t = ψ t := by
  let R : ℝ := ‖Y₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let F : Config d N → Config d N := fun Y ↦ -∇ f Y
  have hF_c1 : ContDiff ℝ 1 F := (contDiff_gradient_of_contDiff_two hf_c2).neg
  obtain ⟨Ymax, _, hmax⟩ := (isCompact_closedBall_config R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
    (hF_c1.continuous_fderiv one_ne_zero).nnNorm.continuousOn
  let v : Config d N → Config d N := F ∘ TauCeti.centeredRadialRetraction 0 R
  have hv : LipschitzWith (‖fderiv ℝ F Ymax‖₊ * 2) v :=
    ((convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun Y _ ↦ hF_c1.differentiable one_ne_zero Y) fun Y hY ↦
        hmax hY).comp_centeredRadialRetraction hR_pos.le
  have hv_mem : ∀ z : Config d N, ‖z‖ ≤ R → v z = F z := fun z hz ↦ by
    dsimp [v]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (by simpa [dist_zero_right] using hz)]
  let γ : ℝ → Config d N := ODE.globalSolution v hv Y₀
  have hγ_zero : γ 0 = Y₀ := ODE.globalSolution_zero v hv Y₀
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply v hv Y₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := ODE.hasDerivAt_globalSolution v hv Y₀
  have hγ_bound : ∀ t : ℝ, 0 ≤ t → ‖γ t‖ < ‖Y₀‖ + 1 / 2 := by
    let r : ℝ := ‖Y₀‖ + 1 / 2
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ r ≤ ‖γ t‖}
    have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1⟩
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B :=
      (isClosed_Ici.inter (isClosed_le continuous_const hγ_cont.norm)).csInf_mem hnot hB_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
      have hle : r ≤ ‖γ 0‖ := h0.symm ▸ ht₁_mem.2
      rw [hγ_zero] at hle
      dsimp [r] at hle
      linarith
    have hanti : AntitoneOn (fun u ↦ ‖γ u‖ ^ 2) (Set.Icc 0 t₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁) (hγ_cont.norm.pow 2).continuousOn
        (f' := fun u ↦ -4 * (n : ℝ) * f (γ u))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hlt_r : ‖γ s‖ < r := by
            by_contra hge
            exact notMem_of_lt_csInf hs.2 hB_bdd ⟨hs.1.le, not_lt.mp hge⟩
          have hds : HasDerivAt γ (-∇ f (γ s)) s := by
            simpa [F, hv_mem (γ s) (by dsimp [r, R] at hlt_r ⊢; linarith)] using hγ_deriv s
          convert hds.norm_sq.hasDerivWithinAt using 1
          rw [inner_neg_right, hf_inner]
          ring)
        fun s _ ↦ by have hfn := hf_nn (γ s); nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hsq_le := hanti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    dsimp only at hsq_le
    rw [hγ_zero] at hsq_le
    have hle_init := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
    have hr_le : r ≤ ‖γ t₁‖ := ht₁_mem.2
    dsimp [r] at hr_le
    linarith
  have hγ_deriv_pos : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (-∇ f (γ t)) t := fun t ht ↦ by
    simpa [F, hv_mem (γ t) ((hγ_bound t ht).le.trans (by dsimp [R]; linarith))] using hγ_deriv t
  have hγ_norm : ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ ‖Y₀‖ := fun t ht ↦ by
    have hanti := antitoneOn_Ici_of_hasDerivAt_nonpos (g' := fun u ↦ -4 * (n : ℝ) * f (γ u))
      (hγ_cont.norm.pow 2).continuousOn
      (fun s hs ↦ by
        convert (hγ_deriv_pos s hs.le).norm_sq using 1
        rw [inner_neg_right, hf_inner]
        ring)
      fun s _ ↦ by have hfn := hf_nn (γ s); nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hsq := hanti self_mem_Ici ht ht
    simp only [Pi.pow_apply, hγ_zero] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact ⟨γ, hγ_zero, hγ_cont.continuousOn, hγ_deriv_pos, hγ_norm, fun φ hφ0 hφc hφd hφb ↦
    ode_unique_Ici_zero hv hφc
      (fun t ht ↦ by
        simpa [F, hv_mem (φ t) ((hφb t ht.le).trans (by dsimp [R]; linarith))] using hφd t ht)
      hγ_cont.continuousOn (fun t _ ↦ hγ_deriv t) (hφ0.trans hγ_zero.symm)⟩

private lemma hasDerivAt_cle_comp {d N : ℕ} (L : Config d N ≃L[ℝ] Config d N)
    {X : ℝ → Config d N} {v : Config d N} {t : ℝ} (hX : HasDerivAt X v t) :
    HasDerivAt (fun s ↦ L (X s)) (L v) t :=
  (L : Config d N →L[ℝ] Config d N).hasFDerivAt.comp_hasDerivAt t hX

end FlowHelpers

/-! ### 1. Reduced gradient flow solutions: conservation, monotonicity, and global existence -/

section ReducedGradientFlow

/-- A curve `X : ℝ → Config d N` is a solution on `[0, ∞)` of the reduced gradient flow. -/
def IsReducedGradientFlowSolution (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧ ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (reducedPotential n κ S) (X t)) t

/-- Definitional unfolding of `IsReducedGradientFlowSolution`. -/
theorem isReducedGradientFlowSolution_def (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) :
    IsReducedGradientFlowSolution n κ S X ↔ ContinuousOn X (Set.Ici 0) ∧
      ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (reducedPotential n κ S) (X t)) t :=
  Iff.rfl

/-- Characterization of `IsReducedGradientFlowSolution`. -/
theorem isReducedGradientFlowSolution_iff (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) :
    IsReducedGradientFlowSolution n κ S X ↔ ContinuousOn X (Set.Ici 0) ∧
      ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (reducedPotential n κ S) (X t)) t :=
  Iff.rfl

/-- Conservation of `centerOfMass` along any `IsReducedGradientFlowSolution`. -/
theorem centerOfMass_eq_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) {t : ℝ} (ht : 0 ≤ t) :
    centerOfMass (X t) = centerOfMass (X 0) := by
  let comL : Config d N →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (N : ℝ)⁻¹ • ∑ i : Fin N, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hcom : ∀ Y : Config d N, comL Y = centerOfMass Y := fun Y ↦ by simp [comL, centerOfMass_def]
  have hcomp_eq : (⇑comL ∘ X) = fun s ↦ centerOfMass (X s) := funext fun s ↦ hcom (X s)
  refine eq_zero_of_continuousOn_of_hasDerivAt_zero
    (hcomp_eq ▸ comL.continuous.comp_continuousOn hX.1) (fun s hs ↦ ?_) ht
  have hzero : comL (-∇ (reducedPotential n κ S) (X s)) = 0 := by
    rw [hcom, centerOfMass_def]
    simp [sum_gradient_reducedPotential_eq_zero]
  have hd := hzero ▸ comL.hasFDerivAt.comp_hasDerivAt s (hX.2 s hs)
  rwa [hcomp_eq] at hd

/-- Exact time derivative of `‖X t‖ ^ 2` along any `IsReducedGradientFlowSolution`. -/
theorem hasDerivAt_norm_sq_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖X s‖ ^ 2) (-4 * (n : ℝ) * reducedPotential n κ S (X t)) t := by
  convert (hX.2 t ht).norm_sq using 1
  rw [inner_neg_right, inner_gradient_reducedPotential_self]
  ring

/-- For `0 ≤ κ`, `t ↦ ‖X t‖ ^ 2` is non-increasing along any `IsReducedGradientFlowSolution`. -/
theorem norm_sq_antitoneOn_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) : AntitoneOn (fun t ↦ ‖X t‖ ^ 2) (Set.Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos (hX.1.norm.pow 2)
    (fun _ ht ↦ hasDerivAt_norm_sq_of_isReducedGradientFlowSolution hX ht) fun t _ ↦ by
      have hpot := reducedPotential_nonneg n hκ S (X t)
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- For `0 ≤ κ`, `t ↦ ‖X t‖` is non-increasing along any `IsReducedGradientFlowSolution`. -/
theorem norm_antitoneOn_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) : AntitoneOn (fun t ↦ ‖X t‖) (Set.Ici 0) :=
  antitoneOn_norm_of_sq (norm_sq_antitoneOn_of_isReducedGradientFlowSolution hκ hX)

/-- Exact time derivative of `reducedPotential n κ S (X t)` along a reduced gradient flow. -/
theorem hasDerivAt_reducedPotential_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ reducedPotential n κ S (X s))
      (-(‖∇ (reducedPotential n κ S) (X t)‖ ^ 2)) t := by
  have hdiff := (contDiff_reducedPotential n κ S 1).differentiable one_ne_zero (X t)
  change HasDerivAt (reducedPotential n κ S ∘ X) (-(‖∇ (reducedPotential n κ S) (X t)‖ ^ 2)) t
  convert hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hX.2 t ht) using 1
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Along any `IsReducedGradientFlowSolution`, `t ↦ reducedPotential n κ S (X t)` is
non-increasing on `[0, ∞)`. -/
theorem reducedPotential_antitoneOn_of_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} {X : ℝ → Config d N}
    (hX : IsReducedGradientFlowSolution n κ S X) :
    AntitoneOn (fun t ↦ reducedPotential n κ S (X t)) (Set.Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos
    ((contDiff_reducedPotential n κ S 1).continuous.comp_continuousOn hX.1)
    (fun _ ht ↦ hasDerivAt_reducedPotential_of_isReducedGradientFlowSolution hX ht)
    fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)

/-- Global existence and uniqueness on `[0, ∞)` of the reduced gradient flow solution. -/
theorem exists_unique_isReducedGradientFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X₀ : Config d N) :
    ∃ X : ℝ → Config d N, X 0 = X₀ ∧ IsReducedGradientFlowSolution n κ S X ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-∇ (reducedPotential n κ S) (X t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖X t‖ ≤ ‖X₀‖) ∧
      ∀ Y : ℝ → Config d N, Y 0 = X₀ → IsReducedGradientFlowSolution n κ S Y →
        ∀ t : ℝ, 0 ≤ t → Y t = X t := by
  obtain ⟨X, hX0, hX_cont, hX_deriv, hX_norm, huniq⟩ := exists_unique_gradientFlow_of_homog
    (contDiff_reducedPotential n κ S 2) (reducedPotential_nonneg n hκ S)
    (inner_gradient_reducedPotential_self n κ S) X₀
  exact ⟨X, hX0, ⟨hX_cont, fun t ht ↦ hX_deriv t ht.le⟩, hX_deriv, hX_norm,
    fun Y hY0 hY ↦ huniq Y hY0 hY.1 hY.2 fun t ht ↦ by
      simpa [hY0] using norm_antitoneOn_of_isReducedGradientFlowSolution hκ hY self_mem_Ici ht ht⟩

end ReducedGradientFlow

/-! ### 2. Fiber-weighted reduced flow solutions: conservation, monotonicity, global existence -/

section ReducedWeightedFlow

/-- A curve `X : ℝ → Config d N` is a solution on `[0, ∞)` of the fiber-weighted reduced flow. -/
def IsReducedWeightedFlowSolution (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧ ∀ t ∈ Set.Ioi 0, HasDerivAt X (-reducedWeightedField n κ S (X t)) t

/-- Definitional unfolding of `IsReducedWeightedFlowSolution`. -/
theorem isReducedWeightedFlowSolution_def (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) :
    IsReducedWeightedFlowSolution n κ S X ↔ ContinuousOn X (Set.Ici 0) ∧
      ∀ t ∈ Set.Ioi 0, HasDerivAt X (-reducedWeightedField n κ S (X t)) t :=
  Iff.rfl

/-- Characterization of `IsReducedWeightedFlowSolution`. -/
theorem isReducedWeightedFlowSolution_iff (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : ℝ → Config d N) :
    IsReducedWeightedFlowSolution n κ S X ↔ ContinuousOn X (Set.Ici 0) ∧
      ∀ t ∈ Set.Ioi 0, HasDerivAt X (-reducedWeightedField n κ S (X t)) t :=
  Iff.rfl

/-- Fiber-weighted barycenter `∑ i, |S_i| • X i`. -/
noncomputable def weightedCenterOfMass {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (X : Config d N) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin N, ((simplicialFiber S i).card : ℝ) • X i

/-- Definitional unfolding of `weightedCenterOfMass`. -/
theorem weightedCenterOfMass_def {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (X : Config d N) :
    weightedCenterOfMass S X = ∑ i : Fin N, ((simplicialFiber S i).card : ℝ) • X i :=
  rfl

/-- Conservation of `weightedCenterOfMass` along any `IsReducedWeightedFlowSolution`. -/
theorem weightedCenterOfMass_eq_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X) {t : ℝ} (ht : 0 ≤ t) :
    weightedCenterOfMass S (X t) = weightedCenterOfMass S (X 0) := by
  let wcomL : Config d N →L[ℝ] EuclideanSpace ℝ (Fin d) := ∑ i : Fin N,
    ((simplicialFiber S i).card : ℝ) •
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hwcom : ∀ Y : Config d N, wcomL Y = weightedCenterOfMass S Y := fun Y ↦ by
    simp [wcomL, weightedCenterOfMass_def]
  have hcomp_eq : (⇑wcomL ∘ X) = fun s ↦ weightedCenterOfMass S (X s) := funext fun s ↦ hwcom (X s)
  refine eq_zero_of_continuousOn_of_hasDerivAt_zero
    (hcomp_eq ▸ wcomL.continuous.comp_continuousOn hX.1) (fun s hs ↦ ?_) ht
  have hzero : wcomL (-reducedWeightedField n κ S (X s)) = 0 := by
    rw [hwcom, weightedCenterOfMass_def]
    simp only [PiLp.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    exact sum_smul_reducedWeightedField_eq_zero κ hS (X s)
  have hd := hzero ▸ wcomL.hasFDerivAt.comp_hasDerivAt s (hX.2 s hs)
  rwa [hcomp_eq] at hd

/-- Exact time derivative of `‖reducedWeightEquiv S hcov (X t)‖ ^ 2` along weighted flow. -/
theorem hasDerivAt_reducedWeightEquiv_norm_sq_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ}
    {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) {X : ℝ → Config d N}
    (hX : IsReducedWeightedFlowSolution n κ S X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖reducedWeightEquiv S hcov (X s)‖ ^ 2)
      (-4 * (n : ℝ) * (S.card : ℝ) * reducedPotential n κ S (X t)) t := by
  let W : Config d N ≃L[ℝ] Config d N := reducedWeightEquiv S hcov
  have hW : HasDerivAt (fun s ↦ W (X s)) (-W (reducedWeightedField n κ S (X t))) t := by
    simpa only [map_neg] using hasDerivAt_cle_comp W (hX.2 t ht)
  convert hW.norm_sq using 1
  rw [inner_neg_right,
    show ⟪W (X t), W (reducedWeightedField n κ S (X t))⟫ =
        (S.card : ℝ) * ⟪X t, ∇ (reducedPotential n κ S) (X t)⟫ from by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      by_cases hN : N = 0
      · subst hN; simp
      have hSne := nonempty_of_simplicialFiber_nonempty (hcov ⟨0, Nat.pos_of_ne_zero hN⟩)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi := hcov i
      rw [reducedWeightEquiv_apply, reducedWeightEquiv_apply,
        reducedWeightedField_apply_eq_gradient_div hS hSne hfi (X t), real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, ← mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_assoc,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hfi.card_pos.ne')],
    inner_gradient_reducedPotential_self]
  ring

/-- For `0 ≤ κ`, `t ↦ ‖reducedWeightEquiv S hcov (X t)‖ ^ 2` is non-increasing along flow. -/
theorem reducedWeightEquiv_norm_sq_antitoneOn_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X) :
    AntitoneOn (fun t ↦ ‖reducedWeightEquiv S hcov (X t)‖ ^ 2) (Set.Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos
    (((reducedWeightEquiv S hcov).continuous.comp_continuousOn hX.1).norm.pow 2)
    (fun _ ht ↦
      hasDerivAt_reducedWeightEquiv_norm_sq_of_isReducedWeightedFlowSolution hS hcov hX ht)
    fun t _ ↦ by
      have hpot := reducedPotential_nonneg n hκ S (X t)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
        (show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _)]

/-- For `0 ≤ κ`, `t ↦ ‖reducedWeightEquiv S hcov (X t)‖` is non-increasing along flow. -/
theorem reducedWeightEquiv_norm_antitoneOn_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) {d N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    {X : ℝ → Config d N} (hX : IsReducedWeightedFlowSolution n κ S X) :
    AntitoneOn (fun t ↦ ‖reducedWeightEquiv S hcov (X t)‖) (Set.Ici 0) :=
  antitoneOn_norm_of_sq
    (reducedWeightEquiv_norm_sq_antitoneOn_of_isReducedWeightedFlowSolution hκ hS hcov hX)

/-- Exact time derivative of `reducedPotential n κ S (X t)` along weighted flow. -/
theorem hasDerivAt_reducedPotential_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) {X : ℝ → Config d N}
    (hX : IsReducedWeightedFlowSolution n κ S X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ reducedPotential n κ S (X s))
      (-(S.card : ℝ)⁻¹ * ‖reducedWeightEquiv S hcov (reducedWeightedField n κ S (X t))‖ ^ 2) t := by
  have hdiff := (contDiff_reducedPotential n κ S 1).differentiable one_ne_zero (X t)
  change HasDerivAt (reducedPotential n κ S ∘ X)
    (-(S.card : ℝ)⁻¹ * ‖reducedWeightEquiv S hcov (reducedWeightedField n κ S (X t))‖ ^ 2) t
  convert hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hX.2 t ht) using 1
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, PiLp.inner_apply,
    reducedWeightEquiv_norm_sq]
  by_cases hN : N = 0
  · subst hN; simp
  have hSne := nonempty_of_simplicialFiber_nonempty (hcov ⟨0, Nat.pos_of_ne_zero hN⟩)
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_mul, neg_inj]
  have hfi := hcov i
  have hfi_ne : ((simplicialFiber S i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfi.card_pos.ne'
  rw [reducedWeightedField_apply_eq_gradient_div hS hSne hfi (X t), real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Along any `IsReducedWeightedFlowSolution`, `t ↦ reducedPotential n κ S (X t)` is
non-increasing on `[0, ∞)`. -/
theorem reducedPotential_antitoneOn_of_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) {X : ℝ → Config d N}
    (hX : IsReducedWeightedFlowSolution n κ S X) :
    AntitoneOn (fun t ↦ reducedPotential n κ S (X t)) (Set.Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos
    ((contDiff_reducedPotential n κ S 1).continuous.comp_continuousOn hX.1)
    (fun _ ht ↦ hasDerivAt_reducedPotential_of_isReducedWeightedFlowSolution hS hcov hX ht)
    fun _ _ ↦ by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))

/-- Global existence and uniqueness on `[0, ∞)` of the fiber-weighted reduced flow solution. -/
theorem exists_unique_isReducedWeightedFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (X₀ : Config d N) :
    ∃ X : ℝ → Config d N, X 0 = X₀ ∧ IsReducedWeightedFlowSolution n κ S X ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-reducedWeightedField n κ S (X t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖reducedWeightEquiv S hcov (X t)‖ ≤ ‖reducedWeightEquiv S hcov X₀‖) ∧
      ∀ Y : ℝ → Config d N, Y 0 = X₀ → IsReducedWeightedFlowSolution n κ S Y →
        ∀ t : ℝ, 0 ≤ t → Y t = X t := by
  let W : Config d N ≃L[ℝ] Config d N := reducedWeightEquiv S hcov
  obtain ⟨ψ, hψ0, hψ_cont, hψ_deriv, hψ_norm, huniq⟩ := exists_unique_gradientFlow_of_homog
    (contDiff_scaledReducedPotential n κ S hcov 2) (scaledReducedPotential_nonneg n hκ S hcov)
    (inner_gradient_scaledReducedPotential_self n κ S hcov) (W X₀)
  let X : ℝ → Config d N := fun t ↦ W.symm (ψ t)
  have hX_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt X (-reducedWeightedField n κ S (X t)) t :=
    fun t ht ↦ by
      rw [show -reducedWeightedField n κ S (X t) =
        W.symm (-∇ (scaledReducedPotential n κ S hcov) (ψ t)) from by
          dsimp only [X]
          rw [(W.apply_symm_apply (ψ t)).symm, map_neg, gradient_scaledReducedPotential κ hS hcov]
          simp [W]]
      exact hasDerivAt_cle_comp W.symm (hψ_deriv t ht)
  refine ⟨X, by simp [X, hψ0, W],
    ⟨W.symm.continuous.comp_continuousOn hψ_cont, fun t ht ↦ hX_deriv t ht.le⟩, hX_deriv,
    fun t ht ↦ by simpa [X, W] using hψ_norm t ht, fun Z hZ0 hZ t ht ↦ ?_⟩
  have hZ_eq : W (Z t) = ψ t := huniq (fun s ↦ W (Z s)) (by simp [hZ0])
    (W.continuous.comp_continuousOn hZ.1)
    (fun s hs ↦ by
      rw [← show W (-reducedWeightedField n κ S (Z s)) = -∇ (scaledReducedPotential n κ S hcov)
        (W (Z s)) from by rw [map_neg, gradient_scaledReducedPotential κ hS hcov]]
      exact hasDerivAt_cle_comp W (hZ.2 s hs))
    (fun s hs ↦ by
      simpa [hZ0] using reducedWeightEquiv_norm_antitoneOn_of_isReducedWeightedFlowSolution
        hκ hS hcov hZ self_mem_Ici hs hs)
    t ht
  calc
    Z t = W.symm (W (Z t)) := (W.symm_apply_apply (Z t)).symm
    _ = X t := congrArg W.symm hZ_eq

end ReducedWeightedFlow

end Papers.arxiv_2211_13001
