module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2212_01530.JumpApprox
import Papers.arxiv_2212_01530.JumpRegularity
import Papers.arxiv_2212_01530.MovingPlanes
import Papers.arxiv_2212_01530.SmoothRegularity
import Papers.arxiv_2212_01530.SymmetryToBall
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Alexandrov Rigidity for Compactly Supported Jump Kernels

Proves Alexandrov-type rigidity for bounded $C^{1,\beta}$ (with $\alpha + \beta > 1$) and $C^1$
(with $\alpha > 1$) domains of constant nonlocal mean curvature satisfying the uniform
$C^1$-graph boundary condition `HasUniformC1GraphBoundary Ω r`, under compactly supported radial
jump kernels `jumpKernel r φ`.

## Main declarations

- `theorem_1_3_jump_c1Holder`, `theorem_1_3_jump_of_gt_one`
- `theorem_1_3_jump_equalRadius_c1Holder`, `theorem_1_3_jump_equalRadius_of_gt_one`
- `theorem_1_3_jump_connected_c1Holder`, `theorem_1_3_jump_connected_of_gt_one`

## Source correspondence

Formalizes Theorem 1.3 (`thm:c2beta_bdd_3`, Section 4) of `arXiv:2212.01530` using only standard
Lean axioms.

## Formalization notes

In `arXiv:2212.01530`, Theorem 1.3 writes $\beta = \min\{\alpha - 1, 0\} \ge 0$; we state the
intended sharp Hölder condition $\beta > 0$ with $\alpha + \beta > 1$ (and the separate $C^1$
variant for $\alpha > 1$). In dimension $n = 1$, disconnected clusters may have unequal radii, so
equal-radius rigidity is stated for $n \ge 2$ while separated-ball-union and connected single-ball
rigidity hold for all $n \ge 1$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Inheritance of `HasUniformC1GraphBoundary` to separated clopen clusters -/

section UniformC1GraphClopen

variable {n : ℕ}

private lemma hasUniformC1GraphBoundary_of_clopen_subset {r : ℝ} (hr : 0 < r)
    {Ω S : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r) (hSsub : S ⊆ Ω) (hSne : S.Nonempty)
    (hSo : IsOpen S) (hVo : IsOpen (Ω \ S))
    (hdisj : Disjoint (closure S) (closure (Ω \ S))) :
    HasUniformC1GraphBoundary S r := by
  obtain ⟨hΩo, hΩb, _, δ, hδ, M, hM0, hM1, hgraph⟩ :=
    (hasUniformC1GraphBoundary_def Ω r).mp hΩ
  have hpos : 0 < r + δ := by linarith
  have hcl_union : closure Ω = closure S ∪ closure (Ω \ S) := by
    rw [← closure_union, Set.union_sdiff_cancel hSsub]
  have hfrS_sub : frontier S ⊆ frontier Ω := fun x hx ↦ by
    refine ⟨closure_mono hSsub hx.1, ?_⟩
    rw [hΩo.interior_eq]
    intro hxΩ
    have hxV : x ∈ Ω \ S := ⟨hxΩ, fun hxS ↦ hx.2 (hSo.interior_eq.symm ▸ hxS)⟩
    exact Set.disjoint_left.mp hdisj hx.1 (subset_closure hxV)
  have hfrV_sub : frontier (Ω \ S) ⊆ frontier Ω := fun x hx ↦ by
    refine ⟨closure_mono Set.sdiff_subset hx.1, ?_⟩
    rw [hΩo.interior_eq]
    intro hxΩ
    have hxS : x ∈ S := by
      by_contra hxnS
      exact hx.2 (hVo.interior_eq.symm ▸ ⟨hxΩ, hxnS⟩)
    exact Set.disjoint_left.mp hdisj (subset_closure hxS) hx.1
  rw [hasUniformC1GraphBoundary_def]
  refine ⟨hSo, hΩb.subset hSsub, hSne, δ, hδ, M, hM0, hM1, fun x hxS ↦ ?_⟩
  obtain ⟨ν, hν, f, hfcd, hf0, hfgrad0, hfproj, hfbound, hΩ_in, hΩ_fr⟩ :=
    hgraph x (hfrS_sub hxS)
  have hfrV_disj : ∀ y ∈ Metric.ball x (r + δ), y ∉ frontier (Ω \ S) := by
    intro y hyB hyfrV
    have hyfrΩ : y ∈ frontier Ω := hfrV_sub hyfrV
    have hy_eq : inner ℝ (y - x) ν = f (y - x) := (hΩ_fr y hyB).mp hyfrΩ
    set w : Euc n := projTan ν (y - x)
    have hw_orth : inner ℝ w ν = 0 := inner_projTan_self hν (y - x)
    have hw_lt : ‖w‖ < r + δ := by
      have hy_lt : ‖y - x‖ < r + δ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      exact (norm_projTan_le hν (y - x)).trans_lt hy_lt
    have hsw_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • w ∈ Metric.ball (0 : Euc n) (r + δ) := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw_lt
    have hf_fderiv : ∀ u ∈ Metric.ball (0 : Euc n) (r + δ),
        HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f u)) u := fun u hu ↦
      hasGradientAt_iff_hasFDerivAt.mp
        ((hfcd.differentiableOn one_ne_zero u hu).differentiableAt
          (Metric.isOpen_ball.mem_nhds hu)).hasGradientAt
    have hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f (s • w)| ≤ M * s * ‖w‖ := by
      intro s hs
      have hfd_le : ∀ u ∈ Metric.ball (0 : Euc n) (r + δ), ‖fderiv ℝ f u‖ ≤ M := fun u hu ↦ by
        rw [(hf_fderiv u hu).fderiv, LinearIsometryEquiv.norm_map]
        exact hfbound u hu
      have hdiff : DifferentiableOn ℝ f (Metric.ball (0 : Euc n) (r + δ)) :=
        hfcd.differentiableOn one_ne_zero
      have hmv := (convex_ball (0 : Euc n) (r + δ)).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu ↦ (hdiff u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu))
        hfd_le (Metric.mem_ball_self hpos) (hsw_ball s hs)
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1, ← mul_assoc] at hmv
      exact hmv
    let g : ℝ → ℝ := fun s ↦ f (s • w)
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (inner ℝ (gradient f (s • w)) w) s := by
      intro s hs
      have hline : HasDerivAt (fun t : ℝ ↦ t • w) w s := by
        simpa using (hasDerivAt_id s).smul_const w
      simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hf_fderiv (s • w) (hsw_ball s hs)).comp_hasDerivAt s hline
    let h : ℝ → ℝ := fun s ↦ s ^ 2 * ‖w‖ ^ 2 + (g s) ^ 2
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt h (2 * s * ‖w‖ ^ 2 + 2 * g s * inner ℝ (gradient f (s • w)) w) s := by
      intro s hs
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖w‖ ^ 2) (2 * s * ‖w‖ ^ 2) s := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact hp.mul_const (‖w‖ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ (g t) ^ 2)
          (2 * g s * inner ℝ (gradient f (s • w)) w) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * g s) (g s) := by
          simpa using hasDerivAt_pow 2 (g s)
        simpa [Function.comp_def, mul_assoc] using hp.comp s (hg_deriv s hs)
      exact h1.add h2
    have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hh_deriv s hsI).deriv]
      have hg_bd : |g s| ≤ M * s * ‖w‖ := hf_lip s hsI
      have hg'_bd : |inner ℝ (gradient f (s • w)) w| ≤ M * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hfbound (s • w) (hsw_ball s hsI)) (norm_nonneg w))
      have hprod : |g s * inner ℝ (gradient f (s • w)) w| ≤ M ^ 2 * s * ‖w‖ ^ 2 := by
        rw [abs_mul]
        calc |g s| * |inner ℝ (gradient f (s • w)) w|
            ≤ (M * s * ‖w‖) * (M * ‖w‖) :=
              mul_le_mul hg_bd hg'_bd (abs_nonneg _)
                (mul_nonneg (mul_nonneg hM0 hsI.1) (norm_nonneg w))
          _ = M ^ 2 * s * ‖w‖ ^ 2 := by ring
      have hge : -(M ^ 2 * s * ‖w‖ ^ 2) ≤ g s * inner ℝ (gradient f (s • w)) w :=
        (abs_le.mp hprod).1
      have h1M : 0 ≤ 1 - M ^ 2 := by nlinarith
      have hsw2 : 0 ≤ s * ‖w‖ ^ 2 := mul_nonneg hsI.1 (sq_nonneg _)
      nlinarith
    let γ : ℝ → Euc n := fun s ↦ x + s • w + g s • ν
    have hγ_norm_sq : ∀ s : ℝ, ‖γ s - x‖ ^ 2 = h s := fun s ↦ by
      have hsub : γ s - x = s • w + g s • ν := by simp only [γ]; abel
      rw [hsub, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hw_orth,
        mul_zero, mul_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hν,
        mul_one, mul_pow, sq_abs, sq_abs]
      dsimp only [h]; ring
    have hγ1 : γ 1 = y := by
      have hfw : g 1 = f (y - x) := by simp [g, w, hfproj]
      have hdecomp : y - x = w + (inner ℝ (y - x) ν) • ν := by simp [w, projTan_def]
      simp only [γ, one_smul, hfw, ← hy_eq]
      calc x + w + inner ℝ (y - x) ν • ν = x + (w + inner ℝ (y - x) ν • ν) := by abel
        _ = x + (y - x) := by rw [← hdecomp]
        _ = y := by abel
    have hγ0 : γ 0 = x := by simp [γ, g, hf0]
    have hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball x (r + δ) := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖γ s - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [hγ_norm_sq s, ← hγ1, hγ_norm_sq 1]
        exact hh_mono hs ⟨zero_le_one, le_rfl⟩ hs.2
      have hle : ‖γ s - x‖ ≤ ‖y - x‖ := by
        nlinarith [norm_nonneg (γ s - x), norm_nonneg (y - x)]
      have hy_lt : ‖y - x‖ < r + δ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      exact hle.trans_lt hy_lt
    have hγ_fr : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ frontier Ω := fun s hs ↦ by
      rw [hΩ_fr (γ s) (hγ_ball s hs)]
      have hsub : γ s - x = s • w + g s • ν := by simp only [γ]; abel
      have hinner : inner ℝ (γ s - x) ν = g s := by
        rw [hsub, inner_add_left, real_inner_smul_left, hw_orth, mul_zero, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      have hproj : projTan ν (γ s - x) = s • w := by
        rw [projTan_def, hinner, hsub]; abel
      rw [← hfproj (γ s - x), hproj, hinner]
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
        (hg_cont.smul continuousOn_const)
    have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont
    have hcov : γ '' Set.Icc (0 : ℝ) 1 ⊆ closure S ∪ closure (Ω \ S) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [← hcl_union]
      exact frontier_subset_closure (hγ_fr s hs)
    have hdisj_img : (γ '' Set.Icc (0 : ℝ) 1 ∩ (closure S ∩ closure (Ω \ S))).Nonempty → False := by
      rintro ⟨z, _, hz1, hz2⟩
      exact Set.disjoint_left.mp hdisj hz1 hz2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn (closure S) (closure (Ω \ S))
        isClosed_closure isClosed_closure hcov (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
          hdisj_img ⟨z, hz⟩) with hsubS | hsubV
    · have hyclS : y ∈ closure S := hsubS ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
      exact Set.disjoint_left.mp hdisj hyclS hyfrV.1
    · have hxclV : x ∈ closure (Ω \ S) := hsubV ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
      exact Set.disjoint_left.mp hdisj hxS.1 hxclV
  have hV_disj : ∀ y ∈ Metric.ball x (r + δ), y ∉ Ω \ S := by
    intro y hyB hyV
    have hB_conn : IsPreconnected (Metric.ball x (r + δ)) :=
      (convex_ball x (r + δ)).isPreconnected
    have hB_cov : Metric.ball x (r + δ) ⊆ (Ω \ S) ∪ (closure (Ω \ S))ᶜ := fun z hzB ↦ by
      by_cases hzV : z ∈ Ω \ S
      · exact Or.inl hzV
      · refine Or.inr fun hzcl ↦ hfrV_disj z hzB ⟨hzcl, ?_⟩
        rwa [hVo.interior_eq]
    obtain ⟨z, _, hzV, hzncl⟩ := hB_conn (Ω \ S) (closure (Ω \ S))ᶜ hVo
      isClosed_closure.isOpen_compl hB_cov ⟨y, hyB, hyV⟩
      ⟨x, Metric.mem_ball_self hpos, Set.disjoint_left.mp hdisj hxS.1⟩
    exact hzncl (subset_closure hzV)
  refine ⟨ν, hν, f, hfcd, hf0, hfgrad0, hfproj, hfbound, fun y hyB ↦ ?_, fun y hyB ↦ ?_⟩
  · rw [← hΩ_in y hyB]
    exact ⟨fun hyS ↦ hSsub hyS, fun hyΩ ↦ by
      by_contra hynS; exact hV_disj y hyB ⟨hyΩ, hynS⟩⟩
  · rw [← hΩ_fr y hyB]
    refine ⟨fun hyfrS ↦ hfrS_sub hyfrS, fun hyfrΩ ↦ ?_⟩
    have hynΩ : y ∉ Ω := by simpa [hΩo.interior_eq] using hyfrΩ.2
    have hyclS : y ∈ closure S := by
      have h := hyfrΩ.1
      rw [hcl_union] at h
      refine h.resolve_right fun hyclV ↦ hfrV_disj y hyB ⟨hyclV, ?_⟩
      rw [hVo.interior_eq]
      exact fun hyV ↦ hynΩ hyV.1
    exact ⟨hyclS, by rw [hSo.interior_eq]; exact fun hyS ↦ hynΩ (hSsub hyS)⟩

end UniformC1GraphClopen

/-! ### 2. Reflection, sphere-integral sign, and zero-measure lemmas for jump kernels -/

section JumpReflectionHelpers

variable {n : ℕ}

private def jumpProfile (r : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < r then φ t else 0

private lemma jumpKernel_eq_jumpProfile (r : ℝ) (φ : ℝ → ℝ) (z : Euc n) :
    jumpKernel r φ z = jumpProfile r φ ‖z‖ := by
  by_cases hz : ‖z‖ < r
  · simp [jumpProfile, hz]
  · simp [jumpKernel_of_ge (not_lt.mp hz), jumpProfile, hz]

private lemma antitoneOn_jumpProfile {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) :
    AntitoneOn (jumpProfile r φ) (Set.Ioi 0) := by
  have hφ_def := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have hnn : ∀ t > 0, 0 ≤ φ t := hφ_def.2.2.2.1
  intro a ha b hb hab
  by_cases hbr : b < r
  · have har : a < r := lt_of_le_of_lt hab hbr
    simp only [jumpProfile, har, hbr, ↓reduceIte]
    exact hφ.strictAntiOn.antitoneOn ⟨ha, har.le⟩ ⟨hb, hbr.le⟩ hab
  · simp only [jumpProfile, hbr, ↓reduceIte]
    by_cases har : a < r
    · simp only [har, ↓reduceIte]; exact hnn a ha
    · simp only [har, ↓reduceIte, le_refl]

private lemma jumpProfile_strict_lt {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) {a b : ℝ}
    (ha0 : 0 < a) (har : a < r) (hab : a < b) :
    jumpProfile r φ b < jumpProfile r φ a := by
  have hφ_def := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφr : 0 < φ r := hφ_def.2.2.2.2.2.1
  simp only [jumpProfile, har, ↓reduceIte]
  by_cases hbr : b < r
  · simp only [hbr, ↓reduceIte]
    exact hφ.strictAntiOn ⟨ha0, har.le⟩ ⟨ha0.trans hab, hbr.le⟩ hab
  · simp only [hbr, ↓reduceIte]
    exact hφr.trans (hφ.strictAntiOn ⟨ha0, har.le⟩ ⟨hr, le_rfl⟩ har)

private lemma ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ z : Euc n ∂volume, z ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  rw [ae_iff]; simp [measure_singleton]

private lemma bdd_on_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) : ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨M, le_trans (abs_nonneg _)
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨a, ⟨le_rfl, hab⟩, rfl⟩),
    fun t ht ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨t, ht, rfl⟩⟩

private lemma integrable_bulk_radial (hn : 1 ≤ n) {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖ * g_eps ε ‖z‖) volume := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hr : 0 < r := happrox'.1
  have hφe_cd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (happrox'.2.2.1 ε hε).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hgd := ((isJumpStepApprox_def r Tau g_eps ▸ hstep).2.2.2.2.2 ε hε).1
  set R : ℝ := r + ε * r / 2
  have hR : 0 < R := by positivity
  have hdw_cont : ContinuousOn (derivWithin (φ_eps ε) (Set.Ici 0)) (Set.Ici 0) :=
    hφe_cd1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hdw_eq : ∀ t > (0 : ℝ), deriv (φ_eps ε) t = derivWithin (φ_eps ε) (Set.Ici 0) t :=
    fun t ht ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm
  obtain ⟨M, _, hbd⟩ := bdd_on_Icc_of_continuousOn hR.le
    ((hdw_cont.mul hgd.continuous.continuousOn).mono Set.Icc_subset_Ici_self)
  have hcont_ioi : ContinuousOn (fun t ↦ deriv (φ_eps ε) t * g_eps ε t) (Set.Ioi 0) :=
    ((hdw_cont.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦ hdw_eq t ht).mul
      hgd.continuous.continuousOn
  have hS_meas : MeasurableSet ({(0 : Euc n)}ᶜ : Set (Euc n)) :=
    isClosed_singleton.measurableSet.compl
  have hmeas : AEStronglyMeasurable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖ * g_eps ε ‖z‖) volume :=
    ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      ((hcont_ioi.comp continuous_norm.continuousOn fun z hz ↦
        norm_pos_iff.mpr hz).aestronglyMeasurable hS_meas)).congr (by
      filter_upwards [ae_ne_zero hn] with z hz
      simp [Set.indicator_of_mem (show z ∈ ({0}ᶜ : Set (Euc n)) from hz)])
  refine ((integrableOn_const (s := Metric.ball (0 : Euc n) R) (C := M)
    (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball).mono' hmeas ?_
  filter_upwards [ae_ne_zero hn] with z hz
  rw [Real.norm_eq_abs]
  by_cases hlt : ‖z‖ < R
  · rw [Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_zero_right]),
      hdw_eq ‖z‖ (norm_pos_iff.mpr hz)]
    exact hbd ‖z‖ ⟨norm_nonneg z, hlt.le⟩
  · push Not at hlt
    rw [Set.indicator_of_notMem (by
      simpa [Metric.mem_ball, dist_zero_right] using not_lt_of_ge hlt),
      hstep.eq_zero_of_ge hε hε2 hlt, mul_zero, abs_zero]

private lemma integrable_radial_mul_dir {ψ : ℝ → ℝ}
    (hψ_int : Integrable (fun z : Euc n ↦ ψ ‖z‖) volume)
    (x₀ : Euc n) {e : Euc n} (he : ‖e‖ = 1) :
    Integrable (fun y : Euc n ↦ ψ ‖x₀ - y‖ * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) volume := by
  have hshift : Integrable (fun y : Euc n ↦ ψ ‖x₀ - y‖) volume := by
    simpa [neg_sub] using (hψ_int.comp_neg).comp_sub_right x₀
  have hdir_meas : Measurable (fun y : Euc n ↦ inner ℝ (x₀ - y) e / ‖x₀ - y‖) :=
    (((continuous_const.sub continuous_id).inner continuous_const).measurable).div
      (continuous_const.sub continuous_id).norm.measurable
  refine hshift.norm.mono' (hshift.aestronglyMeasurable.mul hdir_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hquot : |inner ℝ (x₀ - y) e / ‖x₀ - y‖| ≤ 1 := by
    by_cases h0 : x₀ - y = 0
    · simp [h0]
    · have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr h0
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [he] using abs_real_inner_le_norm (x₀ - y) e
  exact mul_le_of_le_one_right (abs_nonneg _) hquot

private lemma integral_signedIndicator_mul_antiSymm_eq {S : Set (Euc n)} (hS : MeasurableSet S)
    {e : Euc n} (he : ‖e‖ = 1) (l : ℝ) {G : Euc n → ℝ} (hG_int : Integrable G volume)
    (hG_anti : ∀ y, G (reflectHyperplane e l y) = -G y) :
    ∫ y, signedIndicator S y * G y = -2 * ∫ y in S \ (reflectHyperplane e l '' S), G y := by
  set R := reflectHyperplane e l
  set RS := R '' S
  have hmp : MeasurePreserving R volume volume := measurePreserving_reflectHyperplane he l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  let hEquiv := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hmp' : MeasurePreserving hEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
    rwa [hfun]
  have hemb : MeasurableEmbedding R := by
    rw [← hfun]
    exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hRS : MeasurableSet RS := by
    have := hEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
    rwa [hfun] at this
  have hG_zero : ∫ y, G y = 0 := by
    have hcomp := hmp'.integral_comp' (g := G) (f := hEquiv.toHomeomorph.toMeasurableEquiv)
    have hneg : ∫ y, G y = -(∫ y, G y) := by
      calc ∫ y, G y = ∫ y, G (R y) := by rw [← hcomp]; simp [hfun]
        _ = ∫ y, -G y := integral_congr_ae (Filter.Eventually.of_forall hG_anti)
        _ = -(∫ y, G y) := integral_neg G
    linarith
  have hR_inter : R '' (S ∩ RS) = S ∩ RS := by
    ext y; constructor
    · rintro ⟨z, ⟨hzS, w, hwS, rfl⟩, rfl⟩
      exact ⟨by simpa [hinv w] using hwS, R w, hzS, rfl⟩
    · rintro ⟨hyS, z, hzS, rfl⟩
      exact ⟨z, ⟨hzS, R z, hyS, hinv z⟩, rfl⟩
  have hinter_zero : ∫ y in S ∩ RS, G y = 0 := by
    have h1 : ∫ y in S ∩ RS, G y = ∫ y in S ∩ RS, G (R y) := by
      conv_lhs => rw [← hR_inter]
      rw [hmp.setIntegral_image_emb hemb]
    have h2 : ∫ y in S ∩ RS, G (R y) = -(∫ y in S ∩ RS, G y) := by
      rw [← integral_neg]
      exact setIntegral_congr_ae (hS.inter hRS)
        (Filter.Eventually.of_forall fun y _ ↦ hG_anti y)
    linarith
  have hS_eq : ∫ y in S, G y = ∫ y in S \ RS, G y := by
    have hsplit : ∫ y in S, G y = (∫ y in S \ RS, G y) + ∫ y in S ∩ RS, G y := by
      rw [← setIntegral_union disjoint_sdiff_inter (hS.inter hRS)
        hG_int.integrableOn hG_int.integrableOn, sdiff_union_inter]
    linarith
  have hpoint : ∀ y, signedIndicator S y * G y = G y - 2 * S.indicator G y := by
    intro y
    rw [signedIndicator_eq_one_sub_two_indicator]
    by_cases hy : y ∈ S <;> simp [hy]
    ring
  have hInd_int : Integrable (fun y ↦ 2 * S.indicator G y) volume :=
    (hG_int.indicator hS).const_mul 2
  calc ∫ y, signedIndicator S y * G y
      = ∫ y, (G y - 2 * S.indicator G y) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ y, G y) - ∫ y, 2 * S.indicator G y := integral_sub hG_int hInd_int
    _ = -2 * ∫ y in S, G y := by
        rw [hG_zero, zero_sub, integral_const_mul, integral_indicator hS]; ring
    _ = -2 * ∫ y in S \ RS, G y := by rw [hS_eq]

private lemma neg_mul_signedSphereNormalIntegral_nonneg {S : Set (Euc n)}
    (hS : IsC1BoundedOpen n S) {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀_eq : inner ℝ x₀ e = criticalMovingParam S e) :
    0 ≤ -c * signedSphereNormalIntegral S x₀ e r := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hS_open : IsOpen S := (isC1BoundedOpen_def n S ▸ hS).1
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hRS_meas : MeasurableSet RS := (isOpen_reflectHyperplane_image he l hS_open).measurableSet
  have hinv : ∀ y, R (R y) = y := reflectHyperplane_involutive he l
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  let Rlin : Euc n ≃ₗᵢ[ℝ] Euc n := reflectLinearEquiv e he
  let refSphere : Metric.sphere (0 : Euc n) 1 ≃ᵐ Metric.sphere (0 : Euc n) 1 :=
    { toFun := Subtype.map Rlin fun x hx ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using hx
      invFun := Subtype.map Rlin fun x hx ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using hx
      left_inv := fun θ ↦ Subtype.ext (by simp [Rlin, reflectLinear_reflectLinear he])
      right_inv := fun θ ↦ Subtype.ext (by simp [Rlin, reflectLinear_reflectLinear he])
      measurable_toFun :=
        (Rlin.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun :=
        (Rlin.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmp : MeasurePreserving refSphere volume.toSphere volume.toSphere := by
    refine ⟨refSphere.measurable, ?_⟩
    have hvol : (volume : Measure (Euc n)).map Rlin = volume := Rlin.measurePreserving.map_eq
    have hmap := LinearIsometryEquiv.map_toSphere Rlin (volume : Measure (Euc n))
    rw [hvol] at hmap
    exact hmap
  have hR_shift : ∀ θ : Euc n, R (x₀ + r • θ) = x₀ + r • Rlin θ := fun θ ↦ by
    have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr hx₀_eq
    simp only [R, Rlin, reflectHyperplane_def, reflectLinearEquiv_apply, reflectLinear_def,
      inner_add_left, hx₀_eq, real_inner_smul_left]
    module
  have hint_fn : ∀ {A : Set (Euc n)}, MeasurableSet A →
      Integrable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
        signedIndicator A (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n)) volume.toSphere :=
    fun {A} hA ↦ by
      have hcont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 ↦
          x₀ + r • (θ : Euc n)) := continuous_const.add (continuous_subtype_val.const_smul r)
      refine Integrable.of_bound
        (((measurable_signedIndicator hA).comp hcont.measurable).mul
          (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_signedIndicator, one_mul]
      simpa [he, norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm e (θ : Euc n)
  set I : ℝ := ∫ θ : Metric.sphere (0 : Euc n) 1,
    signedIndicator S (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) ∂volume.toSphere
  have hI_refl : I = -(∫ θ : Metric.sphere (0 : Euc n) 1,
      signedIndicator RS (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) ∂volume.toSphere) := by
    dsimp only [I]
    rw [← hmp.integral_comp'
      (g := fun θ : Metric.sphere (0 : Euc n) 1 ↦
        signedIndicator S (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n))
      (f := refSphere), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hval : (refSphere θ : Euc n) = Rlin (θ : Euc n) := rfl
    rw [hval, ← hR_shift (θ : Euc n)]
    have hmem : R (x₀ + r • (θ : Euc n)) ∈ S ↔ x₀ + r • (θ : Euc n) ∈ RS :=
      ⟨fun h ↦ ⟨R (x₀ + r • (θ : Euc n)), h, hinv _⟩,
       fun ⟨w, hw, hwR⟩ ↦ by rwa [← hwR, hinv w]⟩
    have hsig : signedIndicator S (R (x₀ + r • (θ : Euc n))) =
        signedIndicator RS (x₀ + r • (θ : Euc n)) := by
      by_cases hy : x₀ + r • (θ : Euc n) ∈ RS
      · rw [signedIndicator_of_mem (hmem.mpr hy), signedIndicator_of_mem hy]
      · rw [signedIndicator_of_notMem (mt hmem.mp hy), signedIndicator_of_notMem hy]
    have hinner : inner ℝ e (Rlin (θ : Euc n)) = -inner ℝ e (θ : Euc n) := by
      rw [real_inner_comm, reflectLinearEquiv_apply e he (θ : Euc n),
        inner_reflectLinear he, real_inner_comm]
    rw [hsig, hinner, mul_neg]
  have h2I : 2 * I = ∫ θ : Metric.sphere (0 : Euc n) 1,
      (signedIndicator S (x₀ + r • (θ : Euc n)) - signedIndicator RS (x₀ + r • (θ : Euc n))) *
        inner ℝ e (θ : Euc n) ∂volume.toSphere := by
    have hsub :
        (∫ θ : Metric.sphere (0 : Euc n) 1,
          signedIndicator S (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) ∂volume.toSphere) -
        (∫ θ : Metric.sphere (0 : Euc n) 1,
          signedIndicator RS (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) ∂volume.toSphere) =
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (signedIndicator S (x₀ + r • (θ : Euc n)) - signedIndicator RS (x₀ + r • (θ : Euc n))) *
            inner ℝ e (θ : Euc n) ∂volume.toSphere := by
      rw [← integral_sub (hint_fn hS_meas) (hint_fn hRS_meas)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring)
    linarith [hI_refl, hsub]
  have hI_nn : 0 ≤ I := by
    suffices h2nn : 0 ≤ 2 * I by linarith
    rw [h2I]
    refine integral_nonneg fun θ ↦ ?_
    change 0 ≤ _
    set y : Euc n := x₀ + r • (θ : Euc n)
    have hy_inner : inner ℝ y e = l + r * inner ℝ e (θ : Euc n) := by
      simp only [y]
      rw [inner_add_left, hx₀_eq, real_inner_smul_left, real_inner_comm (θ : Euc n) e]
    by_cases hyS : y ∈ S <;> by_cases hyRS : y ∈ RS
    · simp [hyS, hyRS]
    · have hlt : inner ℝ y e < l := hlt_all y ⟨hyS, hyRS⟩
      have hneg : inner ℝ e (θ : Euc n) < 0 := by nlinarith
      rw [signedIndicator_of_mem hyS, signedIndicator_of_notMem hyRS]
      nlinarith
    · have hRy : R y ∈ S \ RS := by
        obtain ⟨z, hzS, hzy⟩ := hyRS
        refine ⟨by rwa [← hzy, hinv z], fun hmem ↦ hyS ?_⟩
        obtain ⟨w, hwS, hwR⟩ := hmem
        have : w = y := by rw [← hinv y, ← hwR, hinv w]
        exact this ▸ hwS
      have hlt : inner ℝ (R y) e < l := hlt_all (R y) hRy
      rw [show R y = reflectHyperplane e l y from rfl, inner_reflectHyperplane he l y] at hlt
      have hpos : 0 < inner ℝ e (θ : Euc n) := by nlinarith
      rw [signedIndicator_of_notMem hyS, signedIndicator_of_mem hyRS]
      nlinarith
    · simp [hyS, hyRS]
  rw [signedSphereNormalIntegral_def]
  have hrw : -c * (-(r ^ (n - 1)) * I) = c * r ^ (n - 1) * I := by ring
  rw [hrw]
  exact mul_nonneg (mul_nonneg hc (pow_nonneg hr.le _)) hI_nn

private lemma tendsto_outer_annulus_volume_real_zero (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦
      volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \ Metric.ball (0 : Euc n) r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  set Bvol : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hcont : Continuous (fun ε : ℝ ↦ ((r + ε * r / 2) ^ n - r ^ n) * Bvol) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ ((r + ε * r / 2) ^ n - r ^ n) * Bvol)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hb_pos : 0 < r + ε * r / 2 := by positivity
  have hsub : Metric.ball (0 : Euc n) r ⊆ Metric.ball (0 : Euc n) (r + ε * r / 2) :=
    Metric.ball_subset_ball (by nlinarith)
  have hball_vol : ∀ R > 0, volume.real (Metric.ball (0 : Euc n) R) = R ^ n * Bvol := fun R hR ↦ by
    simp only [Measure.real_def, Measure.addHaar_ball volume (0 : Euc n) hR.le, hdim,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le n), Bvol]
  symm
  rw [Measure.real_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
    ← Measure.real_def, ← Measure.real_def, hball_vol _ hb_pos, hball_vol _ hr]
  ring

private lemma volume_sdiff_ball_eq_zero_of_interior_contact_jump (hn : 1 ≤ n)
    {r α : ℝ} {φ : ℝ → ℝ} (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {S : Set (Euc n)} (hS : IsC1BoundedOpen n S) {e : Euc n} (he : ‖e‖ = 1)
    {x₀ : Euc n} (hx₀_fr : x₀ ∈ frontier S)
    (hx₀_lt : inner ℝ x₀ e < criticalMovingParam S e)
    (hcurv : nonlocalCurvature (jumpKernel r φ) S x₀ =
      nonlocalCurvature (jumpKernel r φ) S (reflectHyperplane e (criticalMovingParam S e) x₀)) :
    volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ Metric.ball x₀ r) = 0 := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  set ψ : ℝ → ℝ := jumpProfile r φ
  have hJ_eq : jumpKernel r φ = fun z : Euc n ↦ ψ ‖z‖ :=
    funext (jumpKernel_eq_jumpProfile r φ)
  have hS_open : IsOpen S := (isC1BoundedOpen_def n S ▸ hS).1
  have hRS_open : IsOpen RS := isOpen_reflectHyperplane_image he l hS_open
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hD_meas : MeasurableSet (S \ RS) := hS_meas.diff hRS_open.measurableSet
  have hψ_int : Integrable (fun z : Euc n ↦ ψ ‖z‖) volume := by
    rw [← hJ_eq]; exact hφ.integrable hn
  have hdiff_zero : ∫ y in S \ RS, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) = 0 := by
    rw [hJ_eq] at hcurv
    have hrefl := nonlocalCurvature_reflectHyperplane
      (J := fun z : Euc n ↦ ψ ‖z‖) (fun _ _ h ↦ by rw [h]) he l S x₀
    have hsub := nonlocalCurvature_sub_reflect hψ_int he l hS_meas x₀
    have h0 : nonlocalCurvature (fun z ↦ ψ ‖z‖) S x₀ -
        nonlocalCurvature (fun z ↦ ψ ‖z‖) RS x₀ = 0 := by
      rw [← hrefl, hcurv, sub_self]
    have h1 : ∫ y in S \ RS, (ψ ‖x₀ - R y‖ - ψ ‖x₀ - y‖) = 0 := by linarith
    have hneg : ∫ y in S \ RS, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) =
        -(∫ y in S \ RS, (ψ ‖x₀ - R y‖ - ψ ‖x₀ - y‖)) := by
      rw [← integral_neg]
      exact setIntegral_congr_ae hD_meas (Filter.Eventually.of_forall fun y _ ↦ by ring)
    linarith
  have hψshift : Integrable (fun y : Euc n ↦ ψ ‖x₀ - y‖) volume := by
    simpa [neg_sub] using (hψ_int.comp_neg).comp_sub_right x₀
  have hψshiftR : Integrable (fun y : Euc n ↦ ψ ‖x₀ - R y‖) volume := by
    let hEquiv := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    have hemb : MeasurableEmbedding R := by
      rw [← hfun]; exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    exact ((measurePreserving_reflectHyperplane he l).integrable_comp_emb hemb).mpr hψshift
  have hf_int : Integrable (fun y : Euc n ↦ ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) volume :=
    hψshift.sub hψshiftR
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hanti : AntitoneOn ψ (Set.Ioi 0) := antitoneOn_jumpProfile hφ
  have hf_nn : ∀ y ∈ S \ RS, 0 ≤ ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖ := fun y hy ↦ by
    have hy_ne : x₀ - y ≠ 0 := fun h0 ↦
      hx₀_fr.2 (hS_open.interior_eq.symm ▸ (sub_eq_zero.mp h0) ▸ hy.1)
    have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hy_ne
    have hlt_norm := norm_sub_lt_norm_sub_reflectHyperplane he hx₀_lt (hlt_all y hy)
    linarith [hanti hpos (hpos.trans hlt_norm) hlt_norm.le]
  have hDW_le : ∫ y in (S \ RS) ∩ Metric.ball x₀ r, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) ≤
      ∫ y in S \ RS, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) :=
    setIntegral_mono_set hf_int.integrableOn
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall hf_nn))
      (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
  have hDW_nn : 0 ≤ ∫ y in (S \ RS) ∩ Metric.ball x₀ r, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) :=
    setIntegral_nonneg (hD_meas.inter measurableSet_ball) fun y hy ↦ hf_nn y hy.1
  have hDW_zero : ∫ y in (S \ RS) ∩ Metric.ball x₀ r, (ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) = 0 := by
    linarith
  have hpos_ae : ∀ y ∈ (S \ RS) ∩ Metric.ball x₀ r, 0 < ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖ := fun y hy ↦ by
    have hy_ne : x₀ - y ≠ 0 := fun h0 ↦
      hx₀_fr.2 (hS_open.interior_eq.symm ▸ (sub_eq_zero.mp h0) ▸ hy.1.1)
    have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hy_ne
    have hlt_r : ‖x₀ - y‖ < r := by
      have hb : dist y x₀ < r := hy.2
      rwa [dist_eq_norm, norm_sub_rev] at hb
    have hlt_norm := norm_sub_lt_norm_sub_reflectHyperplane he hx₀_lt (hlt_all y hy.1)
    exact sub_pos.mpr (jumpProfile_strict_lt hφ hpos hlt_r hlt_norm)
  have hae_zero : (fun y : Euc n ↦ ψ ‖x₀ - y‖ - ψ ‖x₀ - R y‖) =ᵐ[volume.restrict
      ((S \ RS) ∩ Metric.ball x₀ r)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (hD_meas.inter measurableSet_ball)).mpr
        (Filter.Eventually.of_forall fun y hy ↦ (hpos_ae y hy).le))
      hf_int.integrableOn).mp hDW_zero
  rw [← Measure.restrict_apply_self]
  exact measure_mono_null (fun y hy ↦ ne_of_gt (hpos_ae y hy)) (ae_iff.mp hae_zero)

private lemma volume_sdiff_ball_eq_zero_of_boundary_contact_jump (hn : 1 ≤ n)
    {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {S : Set (Euc n)} (hS_graph : HasUniformC1GraphBoundary S r)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀_fr : x₀ ∈ frontier S)
    (hx₀_eq : inner ℝ x₀ e = criticalMovingParam S e)
    (htend : Tendsto
      (fun ε ↦ inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) S) x₀) e)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ Metric.ball x₀ r) = 0 := by
  have hφ_def := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφ_cd : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := hφ_def.2.2.1
  have hφ_neg : ∀ t ∈ Set.Ioo 0 r, deriv φ t < 0 := hφ_def.2.2.2.2.1
  have hφr : 0 < φ r := hφ_def.2.2.2.2.2.1
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hderiv_nonpos : ∀ ε > 0, ∀ t ∈ Set.Ico 0 r, deriv (φ_eps ε) t ≤ 0 := happrox'.2.2.2.2.1
  have hagree : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t := happrox'.2.2.2.2.2.2.2
  have hS : IsC1BoundedOpen n S := hS_graph.isC1BoundedOpen hr
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hS_open : IsOpen S := (isC1BoundedOpen_def n S ▸ hS).1
  have hRS_open : IsOpen RS := isOpen_reflectHyperplane_image he l hS_open
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hD_meas : MeasurableSet (S \ RS) := hS_meas.diff hRS_open.measurableSet
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr hx₀_eq
  set D₁ : Set (Euc n) := (S \ RS) ∩ Metric.ball x₀ r
  set D₂ : Set (Euc n) := (S \ RS) \ Metric.ball x₀ r
  have hD₁_meas : MeasurableSet D₁ := hD_meas.inter measurableSet_ball
  have hD₂_meas : MeasurableSet D₂ := hD_meas.diff measurableSet_ball
  let F_eps : ℝ → Euc n → ℝ := fun ε y ↦
    (-deriv (φ_eps ε) ‖x₀ - y‖ * g_eps ε ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖)
  have hF_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (F_eps ε) volume := fun ε hε ↦ by
    have hrad := integrable_bulk_radial hn hφ_approx hstep hε.1 (by linarith [hε.2])
    have hdir := (integrable_radial_mul_dir (ψ := fun t ↦ deriv (φ_eps ε) t * g_eps ε t)
      hrad x₀ he).neg
    refine hdir.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F_eps, Pi.neg_apply]
    rw [inner_sub_left, hx₀_eq]; ring
  have hBulk_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ y, signedIndicator S y * (deriv (φ_eps ε) ‖x₀ - y‖ * g_eps ε ‖x₀ - y‖) *
        (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) =
      2 * (∫ y in D₁, F_eps ε y) + 2 * (∫ y in D₂, F_eps ε y) := fun ε hε ↦ by
    let G : Euc n → ℝ := fun y ↦
      (deriv (φ_eps ε) ‖x₀ - y‖ * g_eps ε ‖x₀ - y‖) * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)
    have hG_int : Integrable G volume :=
      integrable_radial_mul_dir (ψ := fun t ↦ deriv (φ_eps ε) t * g_eps ε t)
        (integrable_bulk_radial hn hφ_approx hstep hε.1 (by linarith [hε.2])) x₀ he
    have hG_anti : ∀ y, G (R y) = -G y := fun y ↦ by
      dsimp only [G]
      have hsub : x₀ - R y = reflectLinear e (x₀ - y) := by
        conv_lhs => rw [← hRx₀]
        exact reflectHyperplane_sub_eq_reflectLinear e l x₀ y
      rw [hsub, norm_reflectLinear he, inner_reflectLinear he, neg_div, mul_neg]
    have hI := integral_signedIndicator_mul_antiSymm_eq hS_meas he l hG_int hG_anti
    have hmul : (fun y : Euc n ↦ signedIndicator S y *
        (deriv (φ_eps ε) ‖x₀ - y‖ * g_eps ε ‖x₀ - y‖) * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) =
        fun y ↦ signedIndicator S y * G y := funext fun y ↦ by dsimp only [G]; ring
    rw [hmul, hI]
    have hneg_in : ∫ y in S \ RS, G y = -(∫ y in S \ RS, F_eps ε y) := by
      rw [← integral_neg]
      refine setIntegral_congr_ae hD_meas (Filter.Eventually.of_forall fun y _ ↦ ?_)
      dsimp only [G, F_eps]
      rw [inner_sub_left, hx₀_eq]; ring
    have hsplit : ∫ y in S \ RS, F_eps ε y = (∫ y in D₁, F_eps ε y) + ∫ y in D₂, F_eps ε y := by
      have hdisjD : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      rw [← setIntegral_union hdisjD hD₂_meas
        (hF_int ε hε).integrableOn (hF_int ε hε).integrableOn, Set.inter_union_sdiff]
    rw [hneg_in, hsplit]; ring
  have hderiv_agree : ∀ ε > 0, ∀ t > ε, deriv (φ_eps ε) t = deriv φ t := fun ε hε t ht ↦ by
    have heq : φ_eps ε =ᶠ[𝓝 t] φ :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hagree ε hε s hs
    exact heq.deriv_eq
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0) :=
    ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_derivWithin
      isOpen_Ioi.uniqueDiffOn le_rfl).congr fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
  obtain ⟨Mφ', hMφ', hφ'_Icc⟩ := bdd_on_Icc_of_continuousOn (a := r) (b := 3 * r / 2)
    (by linarith) (hφ'_cont.mono fun t (ht : t ∈ Set.Icc _ _) ↦ lt_of_lt_of_le hr ht.1)
  have hRem_lim : Tendsto (fun ε : ℝ ↦ 2 * ∫ y in D₂, F_eps ε y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdom_lim : Tendsto (fun ε : ℝ ↦
        2 * (Mφ' * volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \
          Metric.ball (0 : Euc n) r))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_outer_annulus_volume_real_zero hn hr).const_mul Mφ').const_mul 2
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hr)] with ε hε
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεr : ε < r := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hε2 : ε ≤ 2 := by linarith
    set A : Set (Euc n) := Metric.ball x₀ (r + ε * r / 2) \ Metric.ball x₀ r
    have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hA_fin : volume A ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hvol_shift : volume.real A =
        volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \ Metric.ball (0 : Euc n) r) := by
      have hpre : A = (fun y : Euc n ↦ y + (-x₀)) ⁻¹'
          (Metric.ball (0 : Euc n) (r + ε * r / 2) \ Metric.ball (0 : Euc n) r) := by
        ext y
        simp [A, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
      rw [hpre, Measure.real_def, Measure.real_def, measure_preimage_add_right]
    have hpt : ∀ y ∈ D₂, ‖F_eps ε y‖ ≤ A.indicator (fun _ ↦ Mφ') y := fun y hy ↦ by
      have hge_r : r ≤ ‖x₀ - y‖ := by
        have hnot := hy.2
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
        exact hnot
      rw [Real.norm_eq_abs]
      by_cases hhi : r + ε * r / 2 ≤ ‖x₀ - y‖
      · simp only [F_eps, hstep.eq_zero_of_ge hε.1 hε2 hhi, mul_zero, zero_mul, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hMφ') y
      · push Not at hhi
        have hyA : y ∈ A := ⟨by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev], hy.2⟩
        rw [Set.indicator_of_mem hyA]
        have hIcc := hstep.mem_Icc hε.1 hε2 ‖x₀ - y‖
        have hder : deriv (φ_eps ε) ‖x₀ - y‖ = deriv φ ‖x₀ - y‖ :=
          hderiv_agree ε hε.1 _ (lt_of_lt_of_le hεr hge_r)
        have hquot : |(l - inner ℝ y e) / ‖x₀ - y‖| ≤ 1 := by
          have hpos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hr hge_r
          rw [← hx₀_eq, ← inner_sub_left, abs_div, abs_of_pos hpos, div_le_one hpos]
          simpa [he] using abs_real_inner_le_norm (x₀ - y) e
        dsimp only [F_eps]
        rw [hder, abs_mul, abs_mul, abs_neg, abs_of_nonneg hIcc.1]
        have h1 : |deriv φ ‖x₀ - y‖| * g_eps ε ‖x₀ - y‖ * |(l - inner ℝ y e) / ‖x₀ - y‖| ≤
            |deriv φ ‖x₀ - y‖| :=
          (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hIcc.1) hquot).trans
            (mul_le_of_le_one_right (abs_nonneg _) hIcc.2)
        exact h1.trans (hφ'_Icc ‖x₀ - y‖ ⟨hge_r, by nlinarith⟩)
    have hnorm_le : |∫ y in D₂, F_eps ε y| ≤ Mφ' * volume.real A := by
      calc |∫ y in D₂, F_eps ε y|
          = ‖∫ y in D₂, F_eps ε y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in D₂, ‖F_eps ε y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in D₂, A.indicator (fun _ ↦ Mφ') y :=
            setIntegral_mono_on (hF_int ε ⟨hε.1, hε1⟩).norm.integrableOn
              ((integrableOn_const (C := Mφ')
                (hs := hA_fin)).integrable_indicator hA_meas).integrableOn
              hD₂_meas hpt
        _ ≤ ∫ y, A.indicator (fun _ ↦ Mφ') y :=
            setIntegral_le_integral
              ((integrableOn_const (C := Mφ') (hs := hA_fin)).integrable_indicator hA_meas)
              (Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hMφ') y)
        _ = Mφ' * volume.real A := by
            rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, ← hvol_shift]
    exact mul_le_mul_of_nonneg_left hnorm_le two_pos.le
  set L_jump : ℝ := -φ r * signedSphereNormalIntegral S x₀ e r
  have hL_nn : 0 ≤ L_jump :=
    neg_mul_signedSphereNormalIntegral_nonneg hS hr hφr.le he hx₀_eq
  have hJump_lim := lemma_4_3_jump_mollifier_tendsto hn hφ hφ_approx hstep hS_graph hx₀_fr e
  have hMain_lim : Tendsto (fun ε : ℝ ↦ 2 * ∫ y in D₁, F_eps ε y) (𝓝[>] (0 : ℝ)) (𝓝 (-L_jump)) := by
    have hcomb : Tendsto (fun ε : ℝ ↦
        inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) S) x₀) e -
        (∫ y, signedIndicator S y * (φ_eps ε ‖x₀ - y‖ * deriv (g_eps ε) ‖x₀ - y‖) *
          (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) -
        2 * ∫ y in D₂, F_eps ε y) (𝓝[>] (0 : ℝ)) (𝓝 (-L_jump)) := by
      have h0 : 0 - L_jump - 0 = -L_jump := by ring
      rw [← h0]
      exact (htend.sub hJump_lim).sub hRem_lim
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [lemma_4_3_inner_gradient_eq_add hn hφ_approx hstep hS_meas hε.1 (by linarith [hε.2]) x₀ e,
      hBulk_eq ε hε]
    ring
  have hE_null : ∀ δ ∈ Set.Ioo (0 : ℝ) (r / 2),
      volume (D₁ ∩ {y : Euc n | δ < ‖x₀ - y‖ ∧ ‖x₀ - y‖ < r - δ}) = 0 := by
    intro δ hδ
    set E := D₁ ∩ {y : Euc n | δ < ‖x₀ - y‖ ∧ ‖x₀ - y‖ < r - δ}
    have hE_meas : MeasurableSet E :=
      hD₁_meas.inter ((isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).inter
        (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)).measurableSet
    set η : ℝ := min 1 (min δ (2 * δ / r))
    have hη_pos : 0 < η := lt_min zero_lt_one (lt_min hδ.1 (div_pos (mul_pos two_pos hδ.1) hr))
    let g0 : Euc n → ℝ := fun y ↦ (-deriv φ ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖)
    have hF_eq_g0 : ∀ ε ∈ Set.Ioo (0 : ℝ) η, ∀ y ∈ E, F_eps ε y = g0 y := fun ε hε y hy ↦ by
      have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hεδ : ε < δ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hεr : ε < 2 * δ / r := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : deriv (φ_eps ε) ‖x₀ - y‖ = deriv φ ‖x₀ - y‖ :=
        hderiv_agree ε hε.1 _ (hεδ.trans hy.2.1)
      have h2 : g_eps ε ‖x₀ - y‖ = 1 :=
        hstep.eq_one_of_le hε.1 (by linarith) (by
          have hmul : ε * r < 2 * δ := (lt_div_iff₀ hr).mp hεr
          linarith [hy.2.2])
      simp only [F_eps, g0, h1, h2, mul_one]
    have hg0_int : IntegrableOn g0 E volume := by
      have hε0 : η / 2 ∈ Set.Ioo (0 : ℝ) η := ⟨half_pos hη_pos, half_lt_self hη_pos⟩
      have hε01 : η / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hε0.1, hε0.2.trans_le (min_le_left _ _)⟩
      exact (hF_int (η / 2) hε01).integrableOn.congr_fun
        (fun y hy ↦ hF_eq_g0 (η / 2) hε0 y hy) hE_meas
    have hg0_pos : ∀ y ∈ E, 0 < g0 y := fun y hy ↦ by
      have hpos_n : 0 < ‖x₀ - y‖ := hδ.1.trans hy.2.1
      have hlt_r : ‖x₀ - y‖ < r := by linarith [hy.2.2, hδ.1]
      exact mul_pos (neg_pos.mpr (hφ_neg _ ⟨hpos_n, hlt_r⟩))
        (div_pos (sub_pos.mpr (hlt_all y hy.1.1)) hpos_n)
    have hle_half : ∫ y in E, g0 y ≤ (1 / 2 : ℝ) * (-L_jump) := by
      have hlim_half : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (2 * ∫ y in D₁, F_eps ε y))
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * (-L_jump))) := hMain_lim.const_mul (1 / 2 : ℝ)
      refine ge_of_tendsto hlim_half ?_
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
      have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
      rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      have hF_nn : ∀ y ∈ D₁, 0 ≤ F_eps ε y := fun y hy ↦ by
        have hlt_r : ‖x₀ - y‖ < r := by
          have hb : dist y x₀ < r := hy.2
          rwa [dist_eq_norm, norm_sub_rev] at hb
        have hd_np := hderiv_nonpos ε hε.1 ‖x₀ - y‖ ⟨norm_nonneg _, hlt_r⟩
        have hg_nn := (hstep.mem_Icc hε.1 (by linarith [hε1.2]) ‖x₀ - y‖).1
        exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hd_np) hg_nn)
          (div_nonneg (sub_nonneg.mpr (hlt_all y hy.1).le) (norm_nonneg _))
      have heq_E : ∫ y in E, g0 y = ∫ y in E, F_eps ε y :=
        setIntegral_congr_ae hE_meas (Filter.Eventually.of_forall fun y hy ↦
          (hF_eq_g0 ε hε y hy).symm)
      rw [heq_E]
      exact setIntegral_mono_set (hF_int ε hε1).integrableOn
        ((ae_restrict_iff' hD₁_meas).mpr (Filter.Eventually.of_forall hF_nn))
        (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
    have hge0 : 0 ≤ ∫ y in E, g0 y := setIntegral_nonneg hE_meas fun y hy ↦ (hg0_pos y hy).le
    have hzero : ∫ y in E, g0 y = 0 := le_antisymm (by linarith) hge0
    have hae_zero : g0 =ᵐ[volume.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hE_meas).mpr (Filter.Eventually.of_forall fun y hy ↦ (hg0_pos y hy).le))
        hg0_int).mp hzero
    rw [← Measure.restrict_apply_self]
    exact measure_mono_null (fun y hy ↦ ne_of_gt (hg0_pos y hy)) (ae_iff.mp hae_zero)
  have hunion : D₁ ⊆ ⋃ k : ℕ, D₁ ∩
      {y : Euc n | r / (2 * ((k : ℝ) + 2)) < ‖x₀ - y‖ ∧
        ‖x₀ - y‖ < r - r / (2 * ((k : ℝ) + 2))} := by
    intro y hy
    have hylt : inner ℝ y e < l := hlt_all y hy.1
    have hne : x₀ - y ≠ 0 := fun h0 ↦ by
      have hxy : x₀ = y := sub_eq_zero.mp h0
      rw [← hxy, hx₀_eq] at hylt
      exact lt_irrefl l hylt
    have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hne
    have hlt_r : ‖x₀ - y‖ < r := by
      have hb : dist y x₀ < r := hy.2
      rwa [dist_eq_norm, norm_sub_rev] at hb
    set m : ℝ := min ‖x₀ - y‖ (r - ‖x₀ - y‖)
    have hm_pos : 0 < m := lt_min hpos (sub_pos.mpr hlt_r)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (mul_pos two_pos hm_pos) hr)
    have hδ_lt : r / (2 * ((k : ℝ) + 2)) < m := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
      have hlt2 : (1 : ℝ) / ((k : ℝ) + 2) < (1 : ℝ) / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt hk1 (by linarith)
      have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 2 * m / r := hlt2.trans hk
      rw [div_lt_div_iff₀ (by positivity) hr] at h1
      rw [div_lt_iff₀ hk2]
      linarith
    refine Set.mem_iUnion.mpr ⟨k, hy, ?_, ?_⟩
    · exact hδ_lt.trans_le (min_le_left _ _)
    · have := hδ_lt.trans_le (min_le_right _ _)
      linarith
  refine measure_mono_null hunion (measure_iUnion_null fun k ↦ hE_null _ ?_)
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

private lemma inter_ball_eq_reflect_of_volume_sdiff_eq_zero
    {S : Set (Euc n)} (hS : IsC1BoundedOpen n S) {e : Euc n} (he : ‖e‖ = 1)
    {r : ℝ} {x₀ : Euc n} (hx₀ : inner ℝ x₀ e ≤ criticalMovingParam S e)
    (hvol : volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩
      Metric.ball x₀ r) = 0) :
    S ∩ Metric.ball x₀ r =
      (reflectHyperplane e (criticalMovingParam S e) '' S) ∩ Metric.ball x₀ r := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hmp : MeasurePreserving R volume volume := measurePreserving_reflectHyperplane he l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hemb : MeasurableEmbedding R := by
    let hEquiv := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    rw [← hfun]; exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hsub : (RS \ S) ∩ Metric.ball x₀ r ⊆ R ⁻¹' ((S \ RS) ∩ Metric.ball x₀ r) := by
    rintro y ⟨⟨⟨z, hzS, rfl⟩, hRz⟩, hyball⟩
    have hz_sdiff : z ∈ S \ RS := by
      refine ⟨hzS, ?_⟩
      rintro ⟨w, hwS, hwz⟩
      have : R z = w := by rw [← hwz, hinv w]
      exact hRz (this ▸ hwS)
    rw [Set.mem_preimage, hinv z]
    refine ⟨hz_sdiff, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyball ⊢
    have hlt_z : inner ℝ z e < l := hlt_all z hz_sdiff
    rcases lt_or_eq_of_le hx₀ with hlt_x | heq_x
    · have hnorm := norm_sub_lt_norm_sub_reflectHyperplane he hlt_x hlt_z
      rw [norm_sub_rev z x₀]
      rw [norm_sub_rev (R z) x₀] at hyball
      exact hnorm.trans hyball
    · have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr heq_x
      have hnorm : ‖z - x₀‖ = ‖R z - x₀‖ := by
        conv_rhs => rw [← hRx₀]
        rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
      rw [hnorm]; exact hyball
  have hRS_null : volume ((RS \ S) ∩ Metric.ball x₀ r) = 0 := by
    have hpre_null : volume (R ⁻¹' ((S \ RS) ∩ Metric.ball x₀ r)) = 0 := by
      rw [hmp.measure_preimage_emb hemb]; exact hvol
    exact measure_mono_null hsub hpre_null
  have hsymm : volume (((S \ RS) ∪ (RS \ S)) ∩ Metric.ball x₀ r) = 0 := by
    rw [Set.union_inter_distrib_right]
    exact measure_union_null hvol hRS_null
  exact hS.inter_eq_of_volume_symmDiff_eq_zero (isC1BoundedOpen_reflectHyperplane hS he l)
    isOpen_ball hsymm

end JumpReflectionHelpers

/-! ### 3. Theorem 1.3: Compactly supported jump kernels -/

section JumpKernelTheorem

private lemma rCluster_eq_ball_jump {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {S : Set (Euc n)} (hS_graph : HasUniformC1GraphBoundary S r) (hchain : IsRChainConnected r S)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier S, nonlocalCurvature (jumpKernel r φ) S x = H₀)
    (hconv : TendstoC1OnFrontier S
      (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) S)
      (nonlocalCurvature (jumpKernel r φ) S)) :
    ∃ (c : Euc n) (R : ℝ), 0 < R ∧ S = Metric.ball c R := by
  have hr : 0 < r := (isCompactJumpDecreasingKernel_def n r α φ ▸ hφ).1
  have hS : IsC1BoundedOpen n S := hS_graph.isC1BoundedOpen hr
  refine exists_eq_ball_of_all_directions_critical_symmetric hn hS fun e he ↦ ?_
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  have hint : ∀ z ∈ frontier S, inner ℝ z e < l → R z ∈ frontier S →
      S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r := fun z hz_fr hz_lt hRz_fr ↦ by
    have hvol := volume_sdiff_ball_eq_zero_of_interior_contact_jump hn hφ hS he hz_fr hz_lt
      (by rw [hconst z hz_fr, hconst (R z) hRz_fr])
    exact inter_ball_eq_reflect_of_volume_sdiff_eq_zero hS he hz_lt.le hvol
  have hbdry : ∀ z ∈ frontier S, inner ℝ z e = l → inner ℝ (outwardNormal S z) e = 0 →
      S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r := fun z hz_fr hz_eq hz_orth ↦ by
    have horth : inner ℝ e (outwardNormal S z) = 0 := by rw [real_inner_comm]; exact hz_orth
    have htend := tendsto_tangentialDeriv_zero_of_const hS hconv hconst hz_fr horth
    have hvol := volume_sdiff_ball_eq_zero_of_boundary_contact_jump hn hφ hφ_approx hstep
      hS_graph he hz_fr hz_eq htend
    exact inter_ball_eq_reflect_of_volume_sdiff_eq_zero hS he hz_eq.le hvol
  have hinit : ∃ z₀ ∈ frontier S, S ∩ Metric.ball z₀ r = (R '' S) ∩ Metric.ball z₀ r := by
    rcases hS.exists_critical_contact he with ⟨z₀, hcrit, hlt, hRz₀⟩ | ⟨z₀, hcrit⟩
    · have hz₀ : z₀ ∈ frontier S := (isInteriorCriticalTangency_iff.mp hcrit).1.1
      exact ⟨z₀, hz₀, hint z₀ hz₀ hlt hRz₀⟩
    · have hcrit' := isBoundaryCriticalTangency_iff.mp hcrit
      exact ⟨z₀, hcrit'.1.1, hbdry z₀ hcrit'.1.1 hcrit'.1.2 hcrit'.2⟩
  exact reflectHyperplane_eq_self_of_rChainConnected hr hS hchain he hinit hint hbdry

private lemma theorem_1_3_jump_core {n : ℕ} (hn : 1 ≤ n) {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (Euc n)} (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀)
    (hcluster_conv : ∀ φ_eps Tau g_eps,
      IsJumpSmoothProfileApprox n r α φ φ_eps → IsJumpStepApprox r Tau g_eps →
      ∀ S : Set (Euc n), HasUniformC1GraphBoundary S r → S ⊆ Ω → IsOpen (Ω \ S) →
        TendstoC1OnFrontier S
          (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) S)
          (nonlocalCurvature (jumpKernel r φ) S)) :
    IsSeparatedBallUnion r Ω := by
  obtain ⟨H₀, hH₀⟩ := hconst
  have hr : 0 < r := (isCompactJumpDecreasingKernel_def n r α φ ▸ hφ).1
  obtain ⟨Tau, g_eps, hstep⟩ := exists_jumpStepApprox hr
  obtain ⟨φ_eps, hφ_approx⟩ := exists_jumpSmoothProfileApprox hφ
  have hΩ : IsC1BoundedOpen n Ω := hΩ_graph.isC1BoundedOpen hr
  have hJ_supp : ∀ z : Euc n, r ≤ ‖z‖ → jumpKernel r φ z = 0 := fun _ hz ↦ jumpKernel_of_ge hz
  obtain ⟨k, hk, S, hS_c1, hS_chain, hS_props, _, hS_sep, hΩ_eq⟩ :=
    exists_rCluster_decomposition hr hΩ
  have hS_disj : ∀ i : Fin k, Disjoint (closure (S i)) (closure (Ω \ S i)) := by
    intro i
    classical
    have hsdiff_eq : Ω \ S i = ⋃ j ∈ Finset.univ.erase i, S j := by
      ext y; constructor
      · rintro ⟨hyΩ, hyni⟩
        rw [hΩ_eq, Set.mem_iUnion] at hyΩ
        obtain ⟨j, hySj⟩ := hyΩ
        have hji : j ≠ i := fun h ↦ hyni (h ▸ hySj)
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hySj⟩
      · intro hy
        obtain ⟨j, hj, hySj⟩ := Set.mem_iUnion₂.mp hy
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        refine ⟨(hS_props j).1 hySj, fun hySi ↦ ?_⟩
        have hdist := hS_sep i j hji.symm y (subset_closure hySi) y (subset_closure hySj)
        rw [dist_self] at hdist; linarith
    rw [hsdiff_eq, Finset.closure_biUnion, Set.disjoint_left]
    intro p hpSi hpV
    obtain ⟨j, hj, hpSj⟩ := Set.mem_iUnion₂.mp hpV
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hdist := hS_sep i j hji.symm p hpSi p hpSj
    rw [dist_self] at hdist; linarith
  have hS_graph : ∀ i : Fin k, HasUniformC1GraphBoundary (S i) r := fun i ↦
    hasUniformC1GraphBoundary_of_clopen_subset hr hΩ_graph (hS_props i).1
      (isC1BoundedOpen_def n (S i) ▸ hS_c1 i).2.2.1 (isC1BoundedOpen_def n (S i) ▸ hS_c1 i).1
      (hS_props i).2.1 (hS_disj i)
  have hS_const : ∀ i : Fin k, ∀ x ∈ frontier (S i),
      nonlocalCurvature (jumpKernel r φ) (S i) x = H₀ := by
    intro i x hx
    have hsep_x : ∀ y ∈ Ω \ S i, r ≤ dist x y := by
      intro y ⟨hyΩ, hySi⟩
      rw [hΩ_eq, Set.mem_iUnion] at hyΩ
      obtain ⟨j, hySj⟩ := hyΩ
      have hij : i ≠ j := fun h ↦ hySi (h ▸ hySj)
      exact hS_sep i j hij x (frontier_subset_closure hx) y (subset_closure hySj)
    rw [nonlocalCurvature_eq_of_dist_sdiff_ge hJ_supp (hS_props i).1 hsep_x]
    exact hH₀ x ((hS_props i).2.2.1 hx)
  have hS_ball : ∀ i : Fin k, ∃ (c : Euc n) (R : ℝ), 0 < R ∧ S i = Metric.ball c R := fun i ↦
    rCluster_eq_ball_jump hn hφ hφ_approx hstep (hS_graph i) (hS_chain i) (hS_const i)
      (hcluster_conv φ_eps Tau g_eps hφ_approx hstep (S i) (hS_graph i)
        (hS_props i).1 (hS_props i).2.1)
  choose c R hR_pos hS_eq using hS_ball
  refine isSeparatedBallUnion_of_rCluster_balls hr hk (c := c) hR_pos ?_ ?_
  · intro i j hij x hx y hy
    rw [← hS_eq i] at hx
    rw [← hS_eq j] at hy
    exact hS_sep i j hij x hx y hy
  · rw [hΩ_eq]
    simp_rw [hS_eq]

private lemma isEqualRadiusSeparatedBallUnion_of_jump {n : ℕ} (hn : 2 ≤ n)
    {r α : ℝ} {φ : ℝ → ℝ} (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (Euc n)} (hsep : IsSeparatedBallUnion r Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω := by
  have hφ_def := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφr : 0 < φ r := hφ_def.2.2.2.2.2.1
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  let J : Euc n → ℝ := fun z ↦ if z = 0 then 0 else jumpKernel r φ z
  have hJ_ae : J =ᵐ[volume] jumpKernel r φ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with z hz
    have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    simp [J, hz']
  have hJ_curv : ∀ x : Euc n, nonlocalCurvature J Ω x = nonlocalCurvature (jumpKernel r φ) Ω x := by
    intro x
    rw [nonlocalCurvature_def, nonlocalCurvature_def]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hy))
    simp [J, hxy]
  refine isEqualRadiusSeparatedBallUnion_of_const_nonlocalCurvature hn hr (J := J)
    (fun x y hxy ↦ by
      have h0 : x = 0 ↔ y = 0 := by
        rw [← norm_eq_zero (a := x), ← norm_eq_zero (a := y), hxy]
      by_cases hx : x = 0
      · simp [J, hx, h0.mp hx]
      · simp only [J, hx, mt h0.mpr hx, ↓reduceIte, jumpKernel_eq_jumpProfile, hxy])
    ((hφ.integrable hn1).congr hJ_ae.symm)
    (fun z ↦ by
      by_cases hz : z = 0
      · simp [J, hz]
      · simp only [J, hz, ↓reduceIte]
        by_cases hzr : ‖z‖ < r
        · rw [jumpKernel_of_lt hzr]; exact hφ_def.2.2.2.1 ‖z‖ (norm_pos_iff.mpr hz)
        · rw [jumpKernel_of_ge (not_lt.mp hzr)])
    (fun z hz0 hzr ↦ by
      have hz : z ≠ 0 := norm_pos_iff.mp hz0
      simp only [J, hz, ↓reduceIte, jumpKernel_of_lt hzr]
      exact hφr.trans (hφ.strictAntiOn ⟨hz0, hzr.le⟩ ⟨hr, le_rfl⟩ hzr))
    (fun z hzr ↦ by
      have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hzr)
      simp only [J, hz, ↓reduceIte, jumpKernel_of_ge hzr])
    hsep ?_
  obtain ⟨H₀, hH₀⟩ := hconst
  exact ⟨H₀, fun x hx ↦ by rw [hJ_curv x]; exact hH₀ x hx⟩

/-- Rigidity for compactly supported radial jump kernels on bounded $C^{1,\beta}$ domains with
$\alpha + \beta > 1$ satisfying `HasUniformC1GraphBoundary Ω r`: any such domain of constant
nonlocal mean curvature is a finite union of pairwise $r$-separated open Euclidean balls. -/
theorem theorem_1_3_jump_c1Holder {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hΩ_hold : IsC1HolderBoundedOpen n β Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    IsSeparatedBallUnion r Ω := by
  refine theorem_1_3_jump_core hn hφ hΩ_graph hconst fun _ _ _ hφ_approx hstep S hS hSsub hVo ↦ ?_
  have hS' := (hasUniformC1GraphBoundary_def S r).mp hS
  have hS_hold : IsC1HolderBoundedOpen n β S :=
    isC1HolderBoundedOpen_of_clopen_subset hΩ_hold hSsub hS'.2.2.1 hS'.1 hVo
  exact lemma_4_3_jump_c1_convergence hn hβ hαβ hφ hφ_approx hstep hS hS_hold

/-- Rigidity for compactly supported radial jump kernels with $\alpha > 1$ on bounded domains
satisfying `HasUniformC1GraphBoundary Ω r`: any such domain of constant nonlocal mean curvature is
a finite union of pairwise $r$-separated open Euclidean balls. -/
theorem theorem_1_3_jump_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    IsSeparatedBallUnion r Ω :=
  theorem_1_3_jump_core hn hφ hΩ_graph hconst fun _ _ _ hφ_approx hstep _ hS _ _ ↦
    lemma_4_3_jump_c1_convergence_of_gt_one hn hα hφ hφ_approx hstep hS

/-- Equal-radius rigidity in dimension $n \ge 2$ for compactly supported radial jump kernels on
bounded $C^{1,\beta}$ domains with $\alpha + \beta > 1$ satisfying
`HasUniformC1GraphBoundary Ω r`: any such domain of constant nonlocal mean curvature is a finite
union of pairwise $r$-separated open balls of equal radius. -/
theorem theorem_1_3_jump_equalRadius_c1Holder {n : ℕ} (hn : 2 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hΩ_hold : IsC1HolderBoundedOpen n β Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω :=
  isEqualRadiusSeparatedBallUnion_of_jump hn hφ
    (theorem_1_3_jump_c1Holder (by omega) hβ hαβ hφ hΩ_graph hΩ_hold hconst) hconst

/-- Equal-radius rigidity in dimension $n \ge 2$ for compactly supported radial jump kernels with
$\alpha > 1$ on bounded domains satisfying `HasUniformC1GraphBoundary Ω r`: any such domain of
constant nonlocal mean curvature is a finite union of pairwise $r$-separated open balls of equal
radius. -/
theorem theorem_1_3_jump_equalRadius_of_gt_one {n : ℕ} (hn : 2 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω :=
  isEqualRadiusSeparatedBallUnion_of_jump hn hφ
    (theorem_1_3_jump_of_gt_one (by omega) hα hφ hΩ_graph hconst) hconst

/-- Connected single-ball rigidity for compactly supported radial jump kernels on bounded
$C^{1,\beta}$ domains with $\alpha + \beta > 1$ satisfying `HasUniformC1GraphBoundary Ω r`. -/
theorem theorem_1_3_jump_connected_c1Holder {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hΩ_hold : IsC1HolderBoundedOpen n β Ω)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R :=
  (theorem_1_3_jump_c1Holder hn hβ hαβ hφ hΩ_graph hΩ_hold hconst).exists_eq_ball_of_isPreconnected
    (isCompactJumpDecreasingKernel_def n r α φ ▸ hφ).1.le hconn

/-- Connected single-ball rigidity for compactly supported radial jump kernels with $\alpha > 1$ on
bounded domains satisfying `HasUniformC1GraphBoundary Ω r`. -/
theorem theorem_1_3_jump_connected_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (jumpKernel r φ) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R :=
  (theorem_1_3_jump_of_gt_one hn hα hφ hΩ_graph hconst).exists_eq_ball_of_isPreconnected
    (isCompactJumpDecreasingKernel_def n r α φ ▸ hφ).1.le hconn

end JumpKernelTheorem

end Papers.arxiv_2212_01530

end

end
