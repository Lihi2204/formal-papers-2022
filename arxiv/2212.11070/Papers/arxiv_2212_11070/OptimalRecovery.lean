module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.ErrorFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pointwise and Global Optimal Recovery on Admissible Domains (Theorem `Th1`)

This module formalizes the quadratic Taylor remainder estimate for `W^2_∞[0, a]`, the sharp
pointwise upper bound for the optimal spline operator `optimalSpline` on any admissible domain `P`,
nonnegativity of `errorFn`, Theorem `Th1` (pointwise optimality for Problem `P1` and global
optimality for Problem `P2` in every monotone seminorm on `C(P, ℝ)`), and Corollary `q1'` (zero
information supremum characterization), all proved under standard Lean axioms.

## Main declarations

- `abs_sub_linear_le_of_mem_W2Infty`: quadratic remainder bound on `W2Infty 0 a`.
- `abs_sub_optimalSpline_le_errorFn`: sharp pointwise bound
  `|f w - optimalSpline T P f w| ≤ errorFn T w`.
- `errorFn_nonneg`: nonnegativity `0 ≤ errorFn T w` on `ℝ^d`.
- `pointwiseError_optimalPointwiseAlg`, `optPointwiseError_W2Class`,
  `isPointwiseOptimalAlg_optimalPointwiseAlg`, `isPointwiseOptimalGlobalAlg_optimalGlobalAlg`:
  Problem `P1` optimality and exact error formula.
- `globalError_optimalGlobalAlg`, `optGlobalError_W2Class`,
  `isGlobalOptimalAlg_optimalGlobalAlg`: Problem `P2` optimality and exact error formula.
- `thm_optimalRecovery`: bundled statement of Theorem `Th1`.
- `cor_zero_info_sup_ennreal`, `cor_zero_info_sup`: Corollary `q1'`.
-/

public section

namespace Papers.arxiv_2212_11070

noncomputable section

open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

/-! ### Quadratic remainder estimate on `W^2_∞[0, a]` -/

/-- Quadratic remainder bound for univariate functions in `W2Infty 0 a`: for `a > 0`,
`|g a - g 0 - derivWithin g (Set.Icc 0 a) 0 * a| ≤ a ^ 2 / 2`. -/
theorem abs_sub_linear_le_of_mem_W2Infty {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : g ∈ W2Infty 0 a) :
    |g a - g 0 - derivWithin g (Set.Icc 0 a) 0 * a| ≤ a ^ 2 / 2 := by
  rw [mem_W2Infty_iff] at hg
  rcases hg with ⟨hg_diff, hg_lip⟩
  set g0' : ℝ := derivWithin g (Set.Icc 0 a) 0
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) a := ⟨le_rfl, ha.le⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 a) := hg_diff.continuousOn
  have hderiv_interior : ∀ t ∈ interior (Set.Icc (0 : ℝ) a),
      HasDerivAt g (derivWithin g (Set.Icc 0 a) t) t := by
    intro t ht
    have hnhds : Set.Icc (0 : ℝ) a ∈ nhds t := mem_interior_iff_mem_nhds.1 ht
    have hdiff_at : DifferentiableAt ℝ g t :=
      (hg_diff t (interior_subset ht)).differentiableAt hnhds
    have hEq : derivWithin g (Set.Icc 0 a) t = deriv g t := derivWithin_of_mem_nhds hnhds
    rw [hEq]
    exact hdiff_at.hasDerivAt
  have hupper : g a - g 0 - g0' * a - a ^ 2 / 2 ≤ 0 := by
    set h₁ : ℝ → ℝ := fun t ↦ g t - g 0 - g0' * t - t ^ 2 / 2
    have hh₁_cont : ContinuousOn h₁ (Set.Icc 0 a) :=
      (((hg_cont.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id)).sub
        ((continuousOn_id.pow 2).div_const 2))
    have hh₁_hasDeriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) a),
        HasDerivAt h₁ (derivWithin g (Set.Icc 0 a) t - g0' - t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ g s - g 0) (derivWithin g (Set.Icc 0 a) t) t :=
        (hderiv_interior t ht).sub_const (g 0)
      have h2 : HasDerivAt (fun s ↦ g0' * s) g0' t := by
        simpa using (hasDerivAt_id t).const_mul g0'
      have h3 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hdiv := hsq.div_const (2 : ℝ)
        have hsimp : (2 * t) / 2 = t := by ring
        rwa [hsimp] at hdiv
      exact (h1.sub h2).sub h3
    have hh₁_diff : DifferentiableOn ℝ h₁ (interior (Set.Icc 0 a)) :=
      fun t ht ↦ (hh₁_hasDeriv t ht).differentiableAt.differentiableWithinAt
    have hh₁_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) a), deriv h₁ t ≤ 0 := by
      intro t ht
      rw [(hh₁_hasDeriv t ht).deriv]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) a := interior_subset ht
      have hlip := hg_lip t ht_mem 0 h0_mem
      rw [sub_zero, abs_of_nonneg ht_mem.1] at hlip
      have hle : derivWithin g (Set.Icc 0 a) t - g0' ≤ t := (abs_le.1 hlip).2
      linarith
    have hanti : AntitoneOn h₁ (Set.Icc 0 a) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hh₁_cont hh₁_diff hh₁_nonpos
    have hstep : h₁ a ≤ h₁ 0 := hanti h0_mem ha_mem ha.le
    have h0 : h₁ 0 = 0 := by simp [h₁]
    have ha1 : h₁ a = g a - g 0 - g0' * a - a ^ 2 / 2 := rfl
    linarith
  have hlower : 0 ≤ g a - g 0 - g0' * a + a ^ 2 / 2 := by
    set h₂ : ℝ → ℝ := fun t ↦ g t - g 0 - g0' * t + t ^ 2 / 2
    have hh₂_cont : ContinuousOn h₂ (Set.Icc 0 a) :=
      (((hg_cont.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id)).add
        ((continuousOn_id.pow 2).div_const 2))
    have hh₂_hasDeriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) a),
        HasDerivAt h₂ (derivWithin g (Set.Icc 0 a) t - g0' + t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ g s - g 0) (derivWithin g (Set.Icc 0 a) t) t :=
        (hderiv_interior t ht).sub_const (g 0)
      have h2 : HasDerivAt (fun s ↦ g0' * s) g0' t := by
        simpa using (hasDerivAt_id t).const_mul g0'
      have h3 : HasDerivAt (fun s ↦ s ^ 2 / 2) t t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hdiv := hsq.div_const (2 : ℝ)
        have hsimp : (2 * t) / 2 = t := by ring
        rwa [hsimp] at hdiv
      exact (h1.sub h2).add h3
    have hh₂_diff : DifferentiableOn ℝ h₂ (interior (Set.Icc 0 a)) :=
      fun t ht ↦ (hh₂_hasDeriv t ht).differentiableAt.differentiableWithinAt
    have hh₂_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) a), 0 ≤ deriv h₂ t := by
      intro t ht
      rw [(hh₂_hasDeriv t ht).deriv]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) a := interior_subset ht
      have hlip := hg_lip t ht_mem 0 h0_mem
      rw [sub_zero, abs_of_nonneg ht_mem.1] at hlip
      have hge : -t ≤ derivWithin g (Set.Icc 0 a) t - g0' := (abs_le.1 hlip).1
      linarith
    have hmono : MonotoneOn h₂ (Set.Icc 0 a) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hh₂_cont hh₂_diff hh₂_nonneg
    have hstep : h₂ 0 ≤ h₂ a := hmono h0_mem ha_mem ha.le
    have h0 : h₂ 0 = 0 := by simp [h₂]
    have ha2 : h₂ a = g a - g 0 - g0' * a + a ^ 2 / 2 := rfl
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Segment-wise first-order Taylor remainder bound for functions in `W2Class P` on a convex
domain `P`, handling both `x = y` and `x ≠ y`. -/
private lemma abs_sub_firstOrder_le_of_mem_W2Class {P : Set (E d)} (hP : Convex ℝ P)
    {f : E d → ℝ} (hf : f ∈ W2Class P) {x y : E d} (hx : x ∈ P) (hy : y ∈ P) :
    |f y - f x - ⟪gradientWithin f P x, y - x⟫| ≤ ‖y - x‖ ^ 2 / 2 := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [mem_W2Class_iff] at hf
    set r : ℝ := ‖y - x‖
    have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
    set g : ℝ → ℝ := fun t ↦ f (x + (t / r) • (y - x))
    have hg : g ∈ W2Infty 0 r := hf.2 x hx y hy hxy
    have hbound := abs_sub_linear_le_of_mem_W2Infty hr hg
    have hg0 : g 0 = f x := by simp [g]
    have hgr : g r = f y := by
      simp [g, div_self hr.ne']
    have hderiv0 : HasDerivWithinAt g
        ⟪gradientWithin f P (x + ((0 : ℝ) / r) • (y - x)), (1 / r) • (y - x)⟫
        (Set.Icc 0 r) 0 :=
      hasDerivWithinAt_line_of_contDiffOn hP hf.1 hx hy hxy ⟨le_rfl, hr.le⟩
    have hd0 : derivWithin g (Set.Icc 0 r) 0 = ⟪gradientWithin f P x, (1 / r) • (y - x)⟫ := by
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 r) 0 :=
        (uniqueDiffOn_Icc hr) 0 ⟨le_rfl, hr.le⟩
      simpa using hderiv0.derivWithin huniq
    have hd0_mul : derivWithin g (Set.Icc 0 r) 0 * r = ⟪gradientWithin f P x, y - x⟫ := by
      rw [hd0, inner_smul_right]
      field_simp [hr.ne']
    rwa [hgr, hg0, hd0_mul] at hbound

/-! ### Sharp pointwise error bound and nonnegativity of `errorFn` -/

/-- Algebraic identity expressing `errorFn T w` as a convex combination of squared distances to the
key points `q_i = w - φ(w) + u_i`. -/
private lemma half_sum_keypoint_sq_eq_errorFn (T : SimplexD d) (w : E d) :
    (1 / 2 : ℝ) * ∑ i : Fin (d + 1), halfBaryCoord T i (projU T w) *
      (‖(w - projU T w + (halfSimplex T).points i) - w‖ ^ 2 +
       ‖(w - projU T w + (halfSimplex T).points i) - T.points i‖ ^ 2) =
    errorFn T w := by
  set φ : E d := projU T w
  set c : E d := T.circumcenter
  have hterm : ∀ i : Fin (d + 1),
      ‖(w - φ + (halfSimplex T).points i) - w‖ ^ 2 +
      ‖(w - φ + (halfSimplex T).points i) - T.points i‖ ^ 2 =
      ‖φ - c‖ ^ 2 + ‖w - φ‖ ^ 2 + 2 * ⟪c - (halfSimplex T).points i, w - c⟫ +
      T.circumradius ^ 2 / 2 := by
    intro i
    have hq1 : (w - φ + (halfSimplex T).points i) - w =
        -((φ - c) + (1 / 2 : ℝ) • (c - T.points i)) := by
      rw [halfSimplex_points]
      ext k; simp; ring
    have hq2 : (w - φ + (halfSimplex T).points i) - T.points i =
        (w - φ) + (1 / 2 : ℝ) • (c - T.points i) := by
      rw [halfSimplex_points]
      ext k; simp; ring
    have hcu : c - (halfSimplex T).points i = (1 / 2 : ℝ) • (c - T.points i) := by
      rw [halfSimplex_points]
      ext k; simp; ring
    rw [hq1, norm_neg, hq2, norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_circumcenter_sub_vertex T i]
    have hinner :
        2 * ⟪φ - c, (1 / 2 : ℝ) • (c - T.points i)⟫ +
        2 * ⟪w - φ, (1 / 2 : ℝ) • (c - T.points i)⟫ =
        2 * ⟪c - (halfSimplex T).points i, w - c⟫ := by
      rw [← mul_add, ← inner_add_left, ← hcu, real_inner_comm]
      have hadd : (φ - c) + (w - φ) = w - c := by abel
      rw [hadd]
    linarith
  have hsum_inner :
      ∑ i : Fin (d + 1), halfBaryCoord T i φ * ⟪c - (halfSimplex T).points i, w - c⟫ =
      ⟪c - φ, w - c⟫ := by
    have h1 : ∀ i : Fin (d + 1),
        halfBaryCoord T i φ * ⟪c - (halfSimplex T).points i, w - c⟫ =
        ⟪halfBaryCoord T i φ • (c - (halfSimplex T).points i), w - c⟫ := by
      intro i; rw [inner_smul_left]; simp
    simp_rw [h1, ← sum_inner]
    have hvec : ∑ i : Fin (d + 1), halfBaryCoord T i φ • (c - (halfSimplex T).points i) =
        c - φ := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_halfBaryCoord, one_smul,
        sum_halfBaryCoord_smul]
    rw [hvec]
  simp_rw [hterm]
  have hsplit :
      ∑ i : Fin (d + 1), halfBaryCoord T i φ *
        (‖φ - c‖ ^ 2 + ‖w - φ‖ ^ 2 + 2 * ⟪c - (halfSimplex T).points i, w - c⟫ +
          T.circumradius ^ 2 / 2) =
      (∑ i : Fin (d + 1), halfBaryCoord T i φ) * (‖φ - c‖ ^ 2 + ‖w - φ‖ ^ 2 +
        T.circumradius ^ 2 / 2) +
      2 * ∑ i : Fin (d + 1), halfBaryCoord T i φ * ⟪c - (halfSimplex T).points i, w - c⟫ := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, sum_halfBaryCoord, one_mul, hsum_inner, errorFn_def]
  have hdecomp : w - φ = (c - φ) + (w - c) := by abel
  have hnorm_sq : ‖w - φ‖ ^ 2 = ‖c - φ‖ ^ 2 + 2 * ⟪c - φ, w - c⟫ + ‖w - c‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
  have hrev : ‖φ - c‖ = ‖c - φ‖ := norm_sub_rev φ c
  rw [hrev]
  linarith

/-- Sharp pointwise upper bound for the optimal spline `optimalSpline` on an admissible domain `P`:
`|f w - optimalSpline T P f w| ≤ errorFn T w`. -/
theorem abs_sub_optimalSpline_le_errorFn (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {f : E d → ℝ} (hf : f ∈ W2Class P) {w : E d} (hw : w ∈ P) :
    |f w - optimalSpline T P f w| ≤ errorFn T w := by
  rw [isAdmissibleDomain_def] at hP
  rcases hP with ⟨hP_conv, hTP, hP_key⟩
  set φ : E d := projU T w
  set I : Finset (Fin (d + 1)) := activeFace T φ
  set q : Fin (d + 1) → E d := fun i ↦ w - φ + (halfSimplex T).points i
  have hφ_mem : φ ∈ openFaceU T I := (mem_openFaceU_activeFace T (projU_mem T w)).2
  have hb_nonneg : ∀ i : Fin (d + 1), 0 ≤ halfBaryCoord T i φ :=
    (mem_halfSimplexSet_iff T).1 (projU_mem T w)
  have hb_zero : ∀ i ∉ I, halfBaryCoord T i φ = 0 := (mem_openFaceU_iff T I φ).1 hφ_mem |>.2
  have hq_mem : ∀ i ∈ I, q i ∈ P := fun i hi ↦ hP_key w hw I hφ_mem i hi
  have hv_mem : ∀ i : Fin (d + 1), T.points i ∈ P := fun i ↦ hTP (vertex_mem_simplexSet T i)
  have hq_sub_v : ∀ i : Fin (d + 1),
      q i - T.points i = w - φ + (1 / 2 : ℝ) • (T.circumcenter - T.points i) := by
    intro i
    simp only [q, halfSimplex_points]
    ext k; simp; ring
  have hgrad_cancel :
      ∑ i : Fin (d + 1), halfBaryCoord T i φ * ⟪gradientWithin f P w, q i - w⟫ = 0 := by
    have h1 : ∀ i : Fin (d + 1),
        halfBaryCoord T i φ * ⟪gradientWithin f P w, q i - w⟫ =
        ⟪gradientWithin f P w, halfBaryCoord T i φ • (q i - w)⟫ := by
      intro i; rw [inner_smul_right]
    simp_rw [h1, ← inner_sum]
    have hvec : ∑ i : Fin (d + 1), halfBaryCoord T i φ • (q i - w) = 0 := by
      have hqi : ∀ i : Fin (d + 1), q i - w = (halfSimplex T).points i - φ := by
        intro i; simp only [q]; abel
      simp_rw [hqi, smul_sub]
      rw [Finset.sum_sub_distrib, sum_halfBaryCoord_smul, ← Finset.sum_smul, sum_halfBaryCoord,
        one_smul, sub_self]
    rw [hvec, inner_zero_right]
  have hdiff :
      optimalSpline T P f w - f w =
      ∑ i ∈ I, halfBaryCoord T i φ *
        ((f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
         (f (q i) - f (T.points i) - ⟪gradientWithin f P (T.points i), q i - T.points i⟫)) := by
    have hfull :
        optimalSpline T P f w - f w =
        ∑ i : Fin (d + 1), halfBaryCoord T i φ *
          ((f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
           (f (q i) - f (T.points i) - ⟪gradientWithin f P (T.points i), q i - T.points i⟫)) := by
      rw [optimalSpline_def, optimalSplineOfInfo_def]
      have hfw : f w = ∑ i : Fin (d + 1), halfBaryCoord T i φ * f w := by
        rw [← Finset.sum_mul, sum_halfBaryCoord, one_mul]
      calc (∑ i : Fin (d + 1), halfBaryCoord T i φ *
              ((infoVec T P f).1 i +
                ⟪(infoVec T P f).2 i, w - φ + (1 / 2 : ℝ) • (T.circumcenter - T.points i)⟫)) -
              f w
          = (∑ i : Fin (d + 1), halfBaryCoord T i φ *
              (f (T.points i) + ⟪gradientWithin f P (T.points i), q i - T.points i⟫)) -
            (∑ i : Fin (d + 1), halfBaryCoord T i φ * f w) -
            ∑ i : Fin (d + 1), halfBaryCoord T i φ * ⟪gradientWithin f P w, q i - w⟫ := by
              rw [hgrad_cancel, sub_zero, ← hfw]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [infoVec_fst, infoVec_snd, hq_sub_v]
        _ = ∑ i : Fin (d + 1), halfBaryCoord T i φ *
              ((f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
               (f (q i) - f (T.points i) -
                 ⟪gradientWithin f P (T.points i), q i - T.points i⟫)) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    rw [hfull]
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    rw [hb_zero i hi, zero_mul]
  have hbound_I :
      |f w - optimalSpline T P f w| ≤
      (1 / 2 : ℝ) * ∑ i ∈ I, halfBaryCoord T i φ *
        (‖q i - w‖ ^ 2 + ‖q i - T.points i‖ ^ 2) := by
    rw [abs_sub_comm, hdiff, Finset.mul_sum]
    calc |∑ i ∈ I, halfBaryCoord T i φ *
            ((f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
             (f (q i) - f (T.points i) -
               ⟪gradientWithin f P (T.points i), q i - T.points i⟫))|
        ≤ ∑ i ∈ I, |halfBaryCoord T i φ *
            ((f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
             (f (q i) - f (T.points i) -
               ⟪gradientWithin f P (T.points i), q i - T.points i⟫))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, (1 / 2 : ℝ) *
            (halfBaryCoord T i φ * (‖q i - w‖ ^ 2 + ‖q i - T.points i‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_of_nonneg (hb_nonneg i)]
          have h1 := abs_sub_firstOrder_le_of_mem_W2Class hP_conv hf hw (hq_mem i hi)
          have h2 := abs_sub_firstOrder_le_of_mem_W2Class hP_conv hf (hv_mem i) (hq_mem i hi)
          have htri :
              |(f (q i) - f w - ⟪gradientWithin f P w, q i - w⟫) -
               (f (q i) - f (T.points i) -
                 ⟪gradientWithin f P (T.points i), q i - T.points i⟫)| ≤
              ‖q i - w‖ ^ 2 / 2 + ‖q i - T.points i‖ ^ 2 / 2 :=
            le_trans (abs_sub _ _) (add_le_add h1 h2)
          have hmul := mul_le_mul_of_nonneg_left htri (hb_nonneg i)
          linarith
  have hsum_eq :
      ∑ i ∈ I, halfBaryCoord T i φ * (‖q i - w‖ ^ 2 + ‖q i - T.points i‖ ^ 2) =
      ∑ i : Fin (d + 1), halfBaryCoord T i φ * (‖q i - w‖ ^ 2 + ‖q i - T.points i‖ ^ 2) := by
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    rw [hb_zero i hi, zero_mul]
  rw [hsum_eq] at hbound_I
  exact le_trans hbound_I (half_sum_keypoint_sq_eq_errorFn T w).le

/-- The error function `errorFn T` is nonnegative everywhere on `ℝ^d`. -/
theorem errorFn_nonneg (T : SimplexD d) (w : E d) : 0 ≤ errorFn T w := by
  have h := abs_sub_optimalSpline_le_errorFn T (isAdmissibleDomain_univ T)
    (errorFn_mem_W2Class_univ T) (Set.mem_univ w)
  exact le_trans (abs_nonneg _) h

/-- Evaluating `optimalSplineOfInfo` on the zero information vector gives `0`. -/
@[simp]
lemma optimalSplineOfInfo_zero (T : SimplexD d) (w : E d) :
    optimalSplineOfInfo T 0 w = 0 := by
  simp [optimalSplineOfInfo_def]

/-- Any function with zero information vector has vanishing optimal recovery spline. -/
lemma optimalSpline_eq_zero_of_infoVec_eq_zero (T : SimplexD d) {P : Set (E d)} {f : E d → ℝ}
    (hf : infoVec T P f = 0) (w : E d) :
    optimalSpline T P f w = 0 := by
  rw [optimalSpline_def, hf, optimalSplineOfInfo_zero]

/-! ### Theorem `Th1`: Pointwise and global optimal recovery -/

/-- Lower bound for any pointwise recovery algorithm `Ψ` on `W2Class P` using `±errorFn T`. -/
private lemma errorFn_le_pointwiseError (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) (w : E d) (Ψ : InfoVec d → ℝ) :
    ENNReal.ofReal (errorFn T w) ≤ pointwiseError T P (W2Class P) w Ψ := by
  rw [isAdmissibleDomain_def] at hP
  have hE_mem : errorFn T ∈ W2Class P := errorFn_mem_W2Class T P
  have hnegE_mem : (-errorFn T) ∈ W2Class P := neg_errorFn_mem_W2Class T P
  have hI_E : infoVec T P (errorFn T) = 0 := infoVec_errorFn T hP.1 hP.2.1
  have hI_negE : infoVec T P (-errorFn T) = 0 := infoVec_neg_errorFn T hP.1 hP.2.1
  have hreal :
      errorFn T w ≤ max |errorFn T w - Ψ 0| |(-errorFn T) w - Ψ 0| := by
    have h1 : errorFn T w - Ψ 0 ≤ |errorFn T w - Ψ 0| := le_abs_self _
    have h2 : -((-errorFn T) w - Ψ 0) ≤ |(-errorFn T) w - Ψ 0| := neg_le_abs _
    have hneg_apply : (-errorFn T) w = -errorFn T w := rfl
    rw [hneg_apply] at h2 ⊢
    have hm1 : |errorFn T w - Ψ 0| ≤ max |errorFn T w - Ψ 0| |-errorFn T w - Ψ 0| :=
      le_max_left _ _
    have hm2 : |-errorFn T w - Ψ 0| ≤ max |errorFn T w - Ψ 0| |-errorFn T w - Ψ 0| :=
      le_max_right _ _
    linarith
  calc ENNReal.ofReal (errorFn T w)
      ≤ ENNReal.ofReal (max |errorFn T w - Ψ 0| |(-errorFn T) w - Ψ 0|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = max (ENNReal.ofReal |errorFn T w - Ψ 0|)
          (ENNReal.ofReal |(-errorFn T) w - Ψ 0|) := ENNReal.ofReal_max _ _
    _ ≤ pointwiseError T P (W2Class P) w Ψ := by
        rw [pointwiseError_def]
        refine max_le ?_ ?_
        · rw [← hI_E]
          exact le_iSup₂_of_le (errorFn T) hE_mem le_rfl
        · rw [← hI_negE]
          exact le_iSup₂_of_le (-errorFn T) hnegE_mem le_rfl

/-- Exact worst-case pointwise error of `optimalPointwiseAlg T w` on `W2Class P`. -/
theorem pointwiseError_optimalPointwiseAlg (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {w : E d} (hw : w ∈ P) :
    pointwiseError T P (W2Class P) w (optimalPointwiseAlg T w) =
      ENNReal.ofReal (errorFn T w) := by
  refine le_antisymm ?_ (errorFn_le_pointwiseError T hP w (optimalPointwiseAlg T w))
  rw [pointwiseError_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [optimalPointwiseAlg_def, ← optimalSpline_def]
  exact ENNReal.ofReal_le_ofReal (abs_sub_optimalSpline_le_errorFn T hP hf hw)

/-- Optimal pointwise recovery error `e_w(W²(P)) = E(w)` (Theorem `Th1`, eq. `h`). -/
theorem optPointwiseError_W2Class (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {w : E d} (hw : w ∈ P) :
    optPointwiseError T P (W2Class P) w = ENNReal.ofReal (errorFn T w) := by
  rw [optPointwiseError_def]
  refine le_antisymm ?_ (le_iInf fun Ψ ↦ errorFn_le_pointwiseError T hP w Ψ)
  rw [← pointwiseError_optimalPointwiseAlg T hP hw]
  exact iInf_le _ (optimalPointwiseAlg T w)

/-- `optimalPointwiseAlg T w` is optimal for Problem `P1` at every `w ∈ P` (Theorem `Th1`). -/
theorem isPointwiseOptimalAlg_optimalPointwiseAlg (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {w : E d} (hw : w ∈ P) :
    IsPointwiseOptimalAlg T P (W2Class P) w (optimalPointwiseAlg T w) := by
  rw [isPointwiseOptimalAlg_def, pointwiseError_optimalPointwiseAlg T hP hw,
    optPointwiseError_W2Class T hP hw]

/-- `optimalGlobalAlg T P` is pointwise optimal on `W2Class P` (Theorem `Th1`). -/
theorem isPointwiseOptimalGlobalAlg_optimalGlobalAlg (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) :
    IsPointwiseOptimalGlobalAlg T P (W2Class P) (optimalGlobalAlg T P) := by
  rw [isPointwiseOptimalGlobalAlg_def]
  intro w
  have hfun : (fun v ↦ optimalGlobalAlg T P v w) = optimalPointwiseAlg T w := by
    ext v
    rw [optimalGlobalAlg_apply, optimalPointwiseAlg_def]
  rw [hfun]
  exact isPointwiseOptimalAlg_optimalPointwiseAlg T hP w.2

/-- Lower bound for any global recovery algorithm `Φ` on `W2Class P` in any seminorm `s` on
`C(P, ℝ)` using `±errorFn T`. -/
private lemma seminorm_errorFn_le_globalError (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) (s : Seminorm ℝ C(P, ℝ)) (Φ : InfoVec d → C(P, ℝ)) :
    ENNReal.ofReal (s (restrictContinuous P (errorFn T))) ≤
      globalError T P (W2Class P) s Φ := by
  rw [isAdmissibleDomain_def] at hP
  have hE_mem : errorFn T ∈ W2Class P := errorFn_mem_W2Class T P
  have hnegE_mem : (-errorFn T) ∈ W2Class P := neg_errorFn_mem_W2Class T P
  have hI_E : infoVec T P (errorFn T) = 0 := infoVec_errorFn T hP.1 hP.2.1
  have hI_negE : infoVec T P (-errorFn T) = 0 := infoVec_neg_errorFn T hP.1 hP.2.1
  have hE_cont : ContinuousOn (errorFn T) P := (contDiff_errorFn T).continuous.continuousOn
  have hnegE_cont : ContinuousOn (-errorFn T) P :=
    (contDiff_errorFn T).continuous.neg.continuousOn
  set g : C(P, ℝ) := restrictContinuous P (errorFn T)
  set h : C(P, ℝ) := Φ 0
  have hneg_g : restrictContinuous P (-errorFn T) = -g := by
    ext x
    simp only [g, ContinuousMap.neg_apply, restrictContinuous_apply hnegE_cont,
      restrictContinuous_apply hE_cont, Pi.neg_apply]
  have h2g : (2 : ℝ) • g = (g - h) + -(-g - h) := by
    ext x
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.neg_apply, smul_eq_mul]
    ring
  have hreal : s g ≤ max (s (g - h)) (s (-g - h)) := by
    have h1 : 2 * s g = s ((2 : ℝ) • g) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : s ((g - h) + -(-g - h)) ≤ s (g - h) + s (-(-g - h)) :=
      map_add_le_add s (g - h) (-(-g - h))
    rw [map_neg_eq_map] at h2
    rw [h2g] at h1
    have hm1 : s (g - h) ≤ max (s (g - h)) (s (-g - h)) := le_max_left _ _
    have hm2 : s (-g - h) ≤ max (s (g - h)) (s (-g - h)) := le_max_right _ _
    linarith
  calc ENNReal.ofReal (s g)
      ≤ ENNReal.ofReal (max (s (g - h)) (s (-g - h))) := ENNReal.ofReal_le_ofReal hreal
    _ = max (ENNReal.ofReal (s (g - h))) (ENNReal.ofReal (s (-g - h))) := ENNReal.ofReal_max _ _
    _ ≤ globalError T P (W2Class P) s Φ := by
        rw [globalError_def]
        refine max_le ?_ ?_
        · change ENNReal.ofReal (s (restrictContinuous P (errorFn T) - Φ 0)) ≤ _
          rw [← hI_E]
          exact le_iSup₂_of_le (errorFn T) hE_mem le_rfl
        · rw [← hneg_g]
          change ENNReal.ofReal (s (restrictContinuous P (-errorFn T) - Φ 0)) ≤ _
          rw [← hI_negE]
          exact le_iSup₂_of_le (-errorFn T) hnegE_mem le_rfl

/-- Exact worst-case global error of `optimalGlobalAlg T P` on `W2Class P` in any monotone seminorm
`s` on `C(P, ℝ)`. -/
theorem globalError_optimalGlobalAlg (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) (s : Seminorm ℝ C(P, ℝ)) (hs : IsMonotoneSeminorm s) :
    globalError T P (W2Class P) s (optimalGlobalAlg T P) =
      ENNReal.ofReal (s (restrictContinuous P (errorFn T))) := by
  refine le_antisymm ?_ (seminorm_errorFn_le_globalError T hP s (optimalGlobalAlg T P))
  rw [globalError_def]
  rw [isMonotoneSeminorm_def] at hs
  have hE_cont : ContinuousOn (errorFn T) P := (contDiff_errorFn T).continuous.continuousOn
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_cont : ContinuousOn f P := ((mem_W2Class_iff P f).1 hf).1.continuousOn
  apply hs
  intro x
  simp only [ContinuousMap.sub_apply, restrictContinuous_apply hf_cont,
    restrictContinuous_apply hE_cont, optimalGlobalAlg_apply]
  rw [← optimalSpline_def, abs_of_nonneg (errorFn_nonneg T x.1)]
  exact abs_sub_optimalSpline_le_errorFn T hP hf x.2

/-- Optimal global recovery error `R(W²(P); s) = s(E)` in any monotone seminorm `s` on `C(P, ℝ)`
(Theorem `Th1`, eq. `h1`). -/
theorem optGlobalError_W2Class (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) (s : Seminorm ℝ C(P, ℝ)) (hs : IsMonotoneSeminorm s) :
    optGlobalError T P (W2Class P) s =
      ENNReal.ofReal (s (restrictContinuous P (errorFn T))) := by
  rw [optGlobalError_def]
  refine le_antisymm ?_ (le_iInf fun Φ ↦ seminorm_errorFn_le_globalError T hP s Φ)
  rw [← globalError_optimalGlobalAlg T hP s hs]
  exact iInf_le _ (optimalGlobalAlg T P)

/-- `optimalGlobalAlg T P` is optimal for Problem `P2` in every monotone seminorm `s` on `C(P, ℝ)`
(Theorem `Th1`). -/
theorem isGlobalOptimalAlg_optimalGlobalAlg (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) (s : Seminorm ℝ C(P, ℝ)) (hs : IsMonotoneSeminorm s) :
    IsGlobalOptimalAlg T P (W2Class P) s (optimalGlobalAlg T P) := by
  rw [isGlobalOptimalAlg_def, globalError_optimalGlobalAlg T hP s hs,
    optGlobalError_W2Class T hP s hs]

/-- Theorem `Th1`: bundled statement of pointwise optimality (Problem `P1`), global optimality in
every monotone seminorm (Problem `P2`), and exact error formulas on any admissible domain `P`. -/
theorem thm_optimalRecovery (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) :
    (∀ w ∈ P, IsPointwiseOptimalAlg T P (W2Class P) w (optimalPointwiseAlg T w) ∧
      optPointwiseError T P (W2Class P) w = ENNReal.ofReal (errorFn T w)) ∧
    IsPointwiseOptimalGlobalAlg T P (W2Class P) (optimalGlobalAlg T P) ∧
    ∀ (s : Seminorm ℝ C(P, ℝ)), IsMonotoneSeminorm s →
      IsGlobalOptimalAlg T P (W2Class P) s (optimalGlobalAlg T P) ∧
      optGlobalError T P (W2Class P) s =
        ENNReal.ofReal (s (restrictContinuous P (errorFn T))) :=
  ⟨fun _ hw ↦ ⟨isPointwiseOptimalAlg_optimalPointwiseAlg T hP hw,
      optPointwiseError_W2Class T hP hw⟩,
    isPointwiseOptimalGlobalAlg_optimalGlobalAlg T hP,
    fun s hs ↦ ⟨isGlobalOptimalAlg_optimalGlobalAlg T hP s hs,
      optGlobalError_W2Class T hP s hs⟩⟩

/-! ### Corollary `q1'`: Supremum over zero-information functions -/

/-- Corollary `q1'` (`ℝ≥0∞` form): on an admissible domain `P`, the supremum of `f w` over
`f ∈ W2Class P` with vanishing information vector `I(f) = 0` equals `errorFn T w`. -/
theorem cor_zero_info_sup_ennreal (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {w : E d} (hw : w ∈ P) :
    ⨆ f ∈ {f ∈ W2Class P | infoVec T P f = 0}, ENNReal.ofReal (f w) =
      ENNReal.ofReal (errorFn T w) := by
  have hP' := (isAdmissibleDomain_def T P).mp hP
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    have hsp : optimalSpline T P f w = 0 :=
      optimalSpline_eq_zero_of_infoVec_eq_zero T hf.2 w
    have hbound := abs_sub_optimalSpline_le_errorFn T hP hf.1 hw
    rw [hsp, sub_zero] at hbound
    exact le_trans (le_abs_self (f w)) hbound
  · exact le_iSup₂_of_le (errorFn T) ⟨errorFn_mem_W2Class T P, infoVec_errorFn T hP'.1 hP'.2.1⟩
      le_rfl

/-- Corollary `q1'` (`ℝ` form): on an admissible domain `P`, the supremum of `f w` over
`f ∈ W2Class P` with vanishing information vector `I(f) = 0` equals `errorFn T w`. -/
theorem cor_zero_info_sup (T : SimplexD d) {P : Set (E d)}
    (hP : IsAdmissibleDomain T P) {w : E d} (hw : w ∈ P) :
    sSup ((fun f ↦ f w) '' {f ∈ W2Class P | infoVec T P f = 0}) = errorFn T w := by
  have hP' := (isAdmissibleDomain_def T P).mp hP
  have hmem : errorFn T w ∈ (fun f ↦ f w) '' {f ∈ W2Class P | infoVec T P f = 0} :=
    ⟨errorFn T, ⟨errorFn_mem_W2Class T P, infoVec_errorFn T hP'.1 hP'.2.1⟩, rfl⟩
  have hupper : ∀ y ∈ (fun f ↦ f w) '' {f ∈ W2Class P | infoVec T P f = 0}, y ≤ errorFn T w := by
    rintro y ⟨f, ⟨hfW, hfI⟩, rfl⟩
    have hsp : optimalSpline T P f w = 0 :=
      optimalSpline_eq_zero_of_infoVec_eq_zero T hfI w
    have hbound := abs_sub_optimalSpline_le_errorFn T hP hfW hw
    rw [hsp, sub_zero] at hbound
    exact le_trans (le_abs_self (f w)) hbound
  exact le_antisymm (csSup_le ⟨errorFn T w, hmem⟩ hupper) (le_csSup ⟨errorFn T w, hupper⟩ hmem)

end

end Papers.arxiv_2212_11070
