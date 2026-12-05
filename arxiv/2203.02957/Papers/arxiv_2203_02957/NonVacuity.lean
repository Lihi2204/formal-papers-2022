module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps
public import Papers.arxiv_2203_02957.Example

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Quadratic Non-Vacuity Witness for HpgSRN (`arXiv:2203.02957`)

Unconditional non-degenerate 1D quadratic witness $f(z) = \frac{1}{2}(z_0 - \frac{17}{4})^2$
jointly satisfying all standing and local hypotheses of Section 4 (Assumption 4.1, Assumption 4.2,
global KL property of exponent $1/2$, second-order stationarity, local error bound, and direction
control condition) for Yuqia Wu, Shaohua Pan, and Xiaoqi Yang, `arXiv:2203.02957`.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Part B: Quadratic Non-Vacuity Witness for Section 4 Headlines -/

/-- Smooth quadratic loss $f(z) := \frac{1}{2}(z_0 - \frac{17}{4})^2$ on $\mathbb{R}^1$ for the
Section 4 non-vacuity witness. -/
noncomputable def quadF (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (z.ofLp 0 - 17 / 4) ^ 2

/-- Definitional unfolding of `quadF`. -/
theorem quadF_def (z : EuclideanSpace ℝ (Fin 1)) :
    quadF z = (1 / 2 : ℝ) * (z.ofLp 0 - 17 / 4) ^ 2 := by rfl

/-- Evaluation of `quadF`. -/
@[simp]
theorem quadF_apply (z : EuclideanSpace ℝ (Fin 1)) :
    quadF z = (1 / 2 : ℝ) * (z.ofLp 0 - 17 / 4) ^ 2 := by rfl

/-- Identity design matrix $A = I_1 \in \mathbb{R}^{1 \times 1}$ for the quadratic witness. -/
noncomputable def quadA : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `quadA`. -/
theorem quadA_def : quadA = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Second-order stationary limit point $x^* = (4) \in \mathbb{R}^1$ for the quadratic witness. -/
noncomputable def quadXStar : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(4 : ℝ)]

/-- Definitional unfolding of `quadXStar`. -/
theorem quadXStar_def :
    quadXStar = (WithLp.toLp 2 ![(4 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by rfl

private noncomputable def quadScalar (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t - 17 / 4) ^ 2

private noncomputable def quadScalarDeriv (t : ℝ) : ℝ :=
  t - 17 / 4

private noncomputable def quadScalarDeriv2 (_ : ℝ) : ℝ :=
  1

private lemma hasDerivAt_quadScalar (t : ℝ) :
    HasDerivAt quadScalar (quadScalarDeriv t) t :=
  ((((hasDerivAt_id t).sub_const (17 / 4 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by dsimp [quadScalarDeriv]; ring)

private lemma hasDerivAt_quadScalarDeriv (t : ℝ) :
    HasDerivAt quadScalarDeriv (quadScalarDeriv2 t) t :=
  ((hasDerivAt_id t).sub_const (17 / 4 : ℝ)).congr_deriv (by simp [quadScalarDeriv2])

private lemma lipschitzWith_quadScalarDeriv2 :
    LipschitzWith 0 quadScalarDeriv2 := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [quadScalarDeriv2]

/-- Second-order continuous differentiability of `quadF` on $\mathbb{R}^1$. -/
theorem quadF_contDiff_two : ContDiff ℝ 2 quadF := by
  rw [show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl]
  exact contDiff_two_fin1_of_hasDerivAt hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
    lipschitzWith_quadScalarDeriv2.continuous

/-- Lower boundedness of `quadF` on $\mathbb{R}^1$. -/
theorem quadF_bddBelow : BddBelow (Set.range quadF) := by
  refine ⟨0, ?_⟩; rintro _ ⟨z, rfl⟩; rw [quadF_apply]; positivity

/-- Local Lipschitz continuity of the Hessian $\nabla^2 f$ of `quadF` (Assumption 4.1). -/
theorem quadF_locallyLipschitz_hessian :
    LocallyLipschitz (fderiv ℝ (gradient quadF)) := by
  rw [show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl]
  exact locallyLipschitz_fderiv_gradient_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
    lipschitzWith_quadScalarDeriv2

private lemma quad_limitingSubdiff_norm_eq (y : EuclideanSpace ℝ (Fin 1))
    (hy : y.ofLp 0 ≠ 0) (ξ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) y) :
    ‖ξ‖ = |y.ofLp 0 - 17 / 4 +
      (1 / 2 : ℝ) * Real.sign (y.ofLp 0) * |y.ofLp 0| ^ (-(1 : ℝ) / 2)| := by
  let v : EuclideanSpace ℝ (Fin 1) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ξ
  have hinner_eq : innerSL ℝ v = ξ := by
    ext w; simp [v, InnerProductSpace.toDual_symm_apply]
  have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) y := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hinner_eq]; exact hξ
  have hv0 := (innerLimitingSubdiff_objective quadF_contDiff_two
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) zero_lt_one y v).1 hv_mem 0 hy
  have hpsi : psi quadA quadF = quadF := by
    ext w; rw [psi_def, quadA_def, toEuclideanLin_one_fin1]
  have hgrad0 : (gradient (psi quadA quadF) y).ofLp 0 = y.ofLp 0 - 17 / 4 := by
    rw [hpsi, show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl,
      gradient_fin1 hasDerivAt_quadScalar y]
    have he0 : e0Fin1.ofLp 0 = 1 := rfl
    simp [quadScalarDeriv, he0]
  rw [← LinearIsometryEquiv.norm_map
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm) ξ]
  change ‖v‖ = _
  rw [norm_fin1_eq_abs, hv0, hgrad0]; ring_nf

private lemma hasSubdiffLojasiewiczAt_fin1_of_c2
    {F1D F1D' F1D'' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hF_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      objective quadA quadF (1 / 2) 1 z = F1D (z.ofLp 0))
    (hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 1), y.ofLp 0 ≠ 0 →
      ∀ ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) y,
      ‖ξ‖ = |F1D' (y.ofLp 0)|)
    (h1 : ∀ t ≠ 0, HasDerivAt F1D (F1D' t) t)
    (h2 : ∀ t ≠ 0, HasDerivAt F1D' (F1D'' t) t)
    (hcont'' : ContinuousAt F1D'' (x.ofLp 0))
    (ht₀ : x.ofLp 0 ≠ 0)
    (hnondeg : F1D' (x.ofLp 0) ≠ 0 ∨ F1D'' (x.ofLp 0) ≠ 0) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) x (1 / 2) := by
  let φ : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)
  set t₀ : ℝ := x.ofLp 0
  have hne_near : ∀ᶠ s in 𝓝 t₀, s ≠ 0 := by
    rcases lt_or_gt_of_ne ht₀ with h | h
    · exact Filter.Eventually.mono (Iio_mem_nhds h) fun _ hs ↦ hs.ne
    · exact Filter.Eventually.mono (Ioi_mem_nhds h) fun _ hs ↦ hs.ne'
  by_cases hcrit : F1D' t₀ ≠ 0
  · have hnot0 :
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff φ x := by
      intro h0; have heq := hnorm_eq x ht₀ 0 h0; rw [norm_zero] at heq
      exact hcrit (abs_eq_zero.1 heq.symm)
    exact VariationalAnalysis.hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hnot0 ⟨by norm_num, by norm_num⟩
  · push Not at hcrit
    have hF1D''_ne : F1D'' t₀ ≠ 0 := hnondeg.resolve_left (not_not.2 hcrit)
    rcases lt_or_gt_of_ne hF1D''_ne with hneg'' | hpos''
    · obtain ⟨r, hr, hr_spec⟩ := Metric.mem_nhds_iff.1
        ((hcont''.eventually (Iio_mem_nhds hneg'')).and hne_near)
      have hanti' : StrictAntiOn F1D' (Metric.ball t₀ r) :=
        strictAntiOn_of_hasDerivWithinAt_neg (convex_ball t₀ r)
          (fun s hs ↦ (h2 s (hr_spec hs).2).continuousAt.continuousWithinAt)
          (fun s hs ↦ (h2 s (hr_spec (interior_subset hs)).2).hasDerivWithinAt)
          (fun s hs ↦ (hr_spec (interior_subset hs)).1)
      rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
      refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
        Metric.ball x r, Metric.ball_mem_nhds x hr, 1, zero_lt_one, 1, zero_lt_one,
        fun y hy _ _ hy_val _ _ ↦ ?_⟩
      rw [EReal.toReal_coe, EReal.toReal_coe] at hy_val
      set t : ℝ := y.ofLp 0
      have ht_ball : t ∈ Metric.ball t₀ r := by
        have hd : dist y x < r := Metric.mem_ball.1 hy
        rwa [dist_fin1_eq_abs, ← Real.dist_eq, ← Metric.mem_ball] at hd
      have hle_val : F1D t ≤ F1D t₀ := by
        rcases lt_trichotomy t t₀ with htt₀ | htt₀ | ht₀t
        · have hsub : Set.Icc t t₀ ⊆ Metric.ball t₀ r :=
            (convex_ball t₀ r).ordConnected.out ht_ball (Metric.mem_ball_self hr)
          have hmono : StrictMonoOn F1D (Set.Icc t t₀) :=
            strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t t₀)
              (fun s hs ↦ (h1 s (hr_spec (hsub hs)).2).continuousAt.continuousWithinAt)
              (fun s hs ↦ (h1 s (hr_spec (hsub (interior_subset hs))).2).hasDerivWithinAt)
              fun s hs ↦ by
                rw [interior_Icc] at hs
                have hgt : F1D' t₀ < F1D' s :=
                  hanti' (hsub (Ioo_subset_Icc_self hs)) (Metric.mem_ball_self hr) hs.2
                linarith
          exact (hmono (left_mem_Icc.2 htt₀.le) (right_mem_Icc.2 htt₀.le) htt₀).le
        · rw [htt₀]
        · have hsub : Set.Icc t₀ t ⊆ Metric.ball t₀ r :=
            (convex_ball t₀ r).ordConnected.out (Metric.mem_ball_self hr) ht_ball
          have hanti : StrictAntiOn F1D (Set.Icc t₀ t) :=
            strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₀ t)
              (fun s hs ↦ (h1 s (hr_spec (hsub hs)).2).continuousAt.continuousWithinAt)
              (fun s hs ↦ (h1 s (hr_spec (hsub (interior_subset hs))).2).hasDerivWithinAt)
              fun s hs ↦ by
                rw [interior_Icc] at hs
                have hlt : F1D' s < F1D' t₀ :=
                  hanti' (Metric.mem_ball_self hr) (hsub (Ioo_subset_Icc_self hs)) hs.1
                linarith
          exact (hanti (left_mem_Icc.2 ht₀t.le) (right_mem_Icc.2 ht₀t.le) ht₀t).le
      have hcontra : objective quadA quadF (1 / 2) 1 y ≤ objective quadA quadF (1 / 2) 1 x := by
        rw [hF_eq y, hF_eq x]; exact hle_val
      linarith [hy_val.1]
    · let m : ℝ := F1D'' t₀ / 2; let M : ℝ := F1D'' t₀ + 1
      have hm_pos : 0 < m := half_pos hpos''; have hM_pos : 0 < M := by positivity
      have hm_lt : m < F1D'' t₀ := by dsimp [m]; linarith
      have hM_gt : F1D'' t₀ < M := by dsimp [M]; linarith
      have hmem_nhds : {s : ℝ | m ≤ F1D'' s ∧ F1D'' s ≤ M ∧ s ≠ 0} ∈ 𝓝 t₀ :=
        (hcont''.eventually (Ici_mem_nhds hm_lt)).and
          ((hcont''.eventually (Iic_mem_nhds hM_gt)).and hne_near)
      obtain ⟨r, hr, hr_spec⟩ := Metric.mem_nhds_iff.1 hmem_nhds
      have hgrad_lip : ∀ s ∈ Metric.ball t₀ r, |F1D' s| ≤ M * |s - t₀| := fun s hs ↦ by
        have hmv := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw ↦ (h2 w (hr_spec hw).2.2).hasDerivWithinAt)
          (fun w hw ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hm_pos.le.trans (hr_spec hw).1)]
            exact (hr_spec hw).2.1)
          (Metric.mem_ball_self hr) hs
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, hcrit, sub_zero] at hmv
      have hgrad_mono : MonotoneOn (fun s : ℝ ↦ F1D' s - m * s) (Metric.ball t₀ r) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_ball t₀ r)
          (fun s hs ↦ ((h2 s (hr_spec hs).2.2).sub
            ((hasDerivAt_id s).const_mul m)).continuousAt.continuousWithinAt)
          (fun s hs ↦ ((h2 s (hr_spec (interior_subset hs)).2.2).sub
            ((hasDerivAt_id s).const_mul m)).hasDerivWithinAt)
          fun s hs ↦ by simp only [mul_one, sub_nonneg]; exact (hr_spec (interior_subset hs)).1
      rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
      refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
        Metric.ball x r, Metric.ball_mem_nhds x hr, 1, zero_lt_one,
        m / Real.sqrt M, div_pos hm_pos (Real.sqrt_pos.2 hM_pos),
        fun y hy _ _ hy_val ξ hξ ↦ ?_⟩
      rw [EReal.toReal_coe, EReal.toReal_coe] at hy_val
      set t : ℝ := y.ofLp 0
      have ht_ball : t ∈ Metric.ball t₀ r := by
        have hd : dist y x < r := Metric.mem_ball.1 hy
        rwa [dist_fin1_eq_abs, ← Real.dist_eq, ← Metric.mem_ball] at hd
      have ht_ne : t ≠ 0 := (hr_spec ht_ball).2.2
      have hgrad_lower : m * |t - t₀| ≤ |F1D' t| := by
        rcases le_total t t₀ with htt₀ | ht₀t
        · have hle := hgrad_mono ht_ball (Metric.mem_ball_self hr) htt₀
          dsimp only at hle; rw [hcrit, zero_sub] at hle
          rw [abs_of_nonpos (sub_nonpos.2 htt₀)]
          exact le_trans (by linarith) (neg_le_abs (F1D' t))
        · have hle := hgrad_mono (Metric.mem_ball_self hr) ht_ball ht₀t
          dsimp only at hle; rw [hcrit, zero_sub] at hle
          rw [abs_of_nonneg (sub_nonneg.2 ht₀t)]
          exact le_trans (by linarith) (le_abs_self (F1D' t))
      have hval_upper : F1D t - F1D t₀ ≤ M * |t - t₀| ^ 2 := by
        have hcb_sub : Metric.closedBall t₀ |t - t₀| ⊆ Metric.ball t₀ r := fun s hs ↦ by
          rw [Metric.mem_closedBall, Real.dist_eq] at hs
          rw [Metric.mem_ball, Real.dist_eq]
          exact hs.trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball)
        have hmv := (convex_closedBall t₀ |t - t₀|).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (h1 s (hr_spec (hcb_sub hs)).2.2).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs]
            have h2s : |s - t₀| ≤ |t - t₀| := by
              simpa [Metric.mem_closedBall, Real.dist_eq] using hs
            exact (hgrad_lip s (hcb_sub hs)).trans (mul_le_mul_of_nonneg_left h2s hM_pos.le))
          (Metric.mem_closedBall_self (abs_nonneg _))
          (Metric.mem_closedBall.2 (by rw [Real.dist_eq]))
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hsq : M * |t - t₀| * |t - t₀| = M * |t - t₀| ^ 2 := by ring
        linarith [(abs_le.1 hmv).2]
      have hdiff_eq : objective quadA quadF (1 / 2) 1 y - objective quadA quadF (1 / 2) 1 x =
          F1D t - F1D t₀ := by rw [hF_eq y, hF_eq x]
      rw [EReal.toReal_coe, EReal.toReal_coe, hdiff_eq]
      have hrpow_le : (F1D t - F1D t₀) ^ (1 / 2 : ℝ) ≤ Real.sqrt M * |t - t₀| := by
        calc (F1D t - F1D t₀) ^ (1 / 2 : ℝ)
            ≤ (M * |t - t₀| ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by rw [← hdiff_eq]; exact (sub_pos.2 hy_val.1).le)
                hval_upper (by norm_num)
          _ = M ^ (1 / 2 : ℝ) * (|t - t₀| ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow hM_pos.le (sq_nonneg _)
          _ = Real.sqrt M * |t - t₀| := by
              rw [← Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (abs_nonneg _),
                show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [hnorm_eq y ht_ne ξ hξ]
      calc (m / Real.sqrt M) * (F1D t - F1D t₀) ^ (1 / 2 : ℝ)
          ≤ (m / Real.sqrt M) * (Real.sqrt M * |t - t₀|) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = m * |t - t₀| := by field_simp [(Real.sqrt_pos.2 hM_pos).ne']
        _ ≤ |F1D' t| := hgrad_lower

/-- Everywhere Kurdyka–Łojasiewicz property of exponent $1/2$ for the quadratic composite
objective (`quad_hasSubdiffLojasiewiczAt_half`). -/
theorem quad_hasSubdiffLojasiewiczAt_half :
    ∀ x : EuclideanSpace ℝ (Fin 1),
      VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) x (1 / 2) := by
  intro x
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      objective quadA quadF (1 / 2) 1 z =
        (1 / 2 : ℝ) * (z.ofLp 0 - 17 / 4) ^ 2 + |z.ofLp 0| ^ ((1 : ℝ) / 2) := fun z ↦ by
    rw [objective_def, psi_def, quadA_def, toEuclideanLin_one_fin1, quadF_apply, lqQuasiNormPow_def]
    simp
  set t₀ : ℝ := x.ofLp 0
  rcases eq_or_ne t₀ 0 with ht₀ | ht₀
  · rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Metric.ball x (1 / 100), Metric.ball_mem_nhds x (by norm_num),
      1, zero_lt_one, 1 / 2, by norm_num, fun y hy _ _ hy_val ξ hξ ↦ ?_⟩
    rw [EReal.toReal_coe, EReal.toReal_coe] at hy_val
    set t : ℝ := y.ofLp 0
    have ht_abs : |t| < 1 / 100 := by
      have hd : dist y x < 1 / 100 := Metric.mem_ball.1 hy
      rw [dist_fin1_eq_abs] at hd
      have ht₀' : x.ofLp 0 = 0 := ht₀
      rwa [ht₀', sub_zero] at hd
    have ht_ne : t ≠ 0 := fun h0 ↦ by
      have hxy : y = x := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact h0.trans ht₀.symm
      rw [hxy] at hy_val; exact lt_irrefl _ hy_val.1
    have ht_pos : 0 < |t| := abs_pos.2 ht_ne
    have h100 : (1 / 100 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 10 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsqrt_lt : |t| ^ ((1 : ℝ) / 2) < 1 / 10 :=
      (Real.rpow_lt_rpow ht_pos.le ht_abs (by norm_num)).trans_eq h100
    have hdiff_eq : objective quadA quadF (1 / 2) 1 y - objective quadA quadF (1 / 2) 1 x =
        |t| ^ ((1 : ℝ) / 2) + (1 / 2 : ℝ) * t ^ 2 - (17 / 4 : ℝ) * t := by
      rw [hobj_eq y, hobj_eq x, show x.ofLp 0 = 0 from ht₀]
      simp only [zero_sub, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), add_zero]
      ring
    have hdiff_le : objective quadA quadF (1 / 2) 1 y - objective quadA quadF (1 / 2) 1 x ≤ 1 := by
      rw [hdiff_eq]
      have hsq : (1 / 2 : ℝ) * t ^ 2 ≤ 1 / 200 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      have hlin : -(17 / 4 : ℝ) * t ≤ 17 / 400 := by linarith [(abs_le.1 ht_abs.le).1]
      linarith
    have hrpow_le : (objective quadA quadF (1 / 2) 1 y -
        objective quadA quadF (1 / 2) 1 x) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (sub_pos.2 hy_val.1).le hdiff_le (by norm_num)
    have hinv_gt : (10 : ℝ) < |t| ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le,
        show (10 : ℝ) = (1 / 10 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos ht_pos _) hsqrt_lt
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ξ‖ := by
      rw [quad_limitingSubdiff_norm_eq y ht_ne ξ hξ]
      have htri := abs_sub_abs_le_abs_sub
        ((1 / 2 : ℝ) * Real.sign t * |t| ^ (-(1 : ℝ) / 2)) (-(t - 17 / 4))
      have hterm1 : |(1 / 2 : ℝ) * Real.sign t * |t| ^ (-(1 : ℝ) / 2)| =
          (1 / 2 : ℝ) * |t| ^ (-(1 : ℝ) / 2) := by
        have hs_abs : |Real.sign t| = 1 := by
          rcases lt_or_gt_of_ne ht_ne with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        rw [abs_mul, abs_mul, hs_abs, mul_one, abs_of_pos (by norm_num),
          abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      have hterm2 : |-(t - 17 / 4)| ≤ 1 / 100 + 17 / 4 := by
        rw [abs_neg]
        calc |t - 17 / 4| ≤ |t| + |17 / 4| := abs_sub _ _
          _ ≤ 1 / 100 + 17 / 4 := by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 17 / 4)]; linarith
      rw [hterm1, sub_neg_eq_add, add_comm] at htri; linarith
    rw [EReal.toReal_coe, EReal.toReal_coe]
    calc (1 / 2 : ℝ) * (objective quadA quadF (1 / 2) 1 y -
          objective quadA quadF (1 / 2) 1 x) ^ (1 / 2 : ℝ)
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ ≤ ‖ξ‖ := by linarith
  · let F1D : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t - 17 / 4) ^ 2 + |t| ^ ((1 : ℝ) / 2)
    let F1D' : ℝ → ℝ := fun t ↦ t - 17 / 4 + (1 / 2 : ℝ) * Real.sign t * |t| ^ (-(1 : ℝ) / 2)
    let F1D'' : ℝ → ℝ := fun t ↦ 1 - (1 / 4 : ℝ) * |t| ^ (-(3 : ℝ) / 2)
    have hsign_near : ∀ t : ℝ, t ≠ 0 → ∀ᶠ s in 𝓝 t, Real.sign s = Real.sign t ∧ s ≠ 0 :=
      fun t ht ↦ by
        rcases lt_or_gt_of_ne ht with h | h
        · exact Filter.Eventually.mono (Iio_mem_nhds h) fun s hs ↦
            ⟨by simp [Real.sign_of_neg hs, Real.sign_of_neg h], hs.ne⟩
        · exact Filter.Eventually.mono (Ioi_mem_nhds h) fun s hs ↦
            ⟨by simp [Real.sign_of_pos hs, Real.sign_of_pos h], hs.ne'⟩
    have hF1D_d : ∀ t : ℝ, t ≠ 0 → HasDerivAt F1D (F1D' t) t := fun t ht ↦ by
      have h1 := (((hasDerivAt_id t).sub_const (17 / 4 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)
      have hpow := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (abs_ne_zero.2 ht))
      have h2 : HasDerivAt (fun s : ℝ ↦ |s| ^ ((1 : ℝ) / 2))
          ((1 / 2 : ℝ) * Real.sign t * |t| ^ (-(1 : ℝ) / 2)) t := by
        rcases lt_or_gt_of_ne ht with h | h
        · refine (hpow.comp t (hasDerivAt_abs_neg h)).congr_deriv ?_
          rw [Real.sign_of_neg h, show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]; ring
        · refine (hpow.comp t (hasDerivAt_abs_pos h)).congr_deriv ?_
          rw [Real.sign_of_pos h, show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]; ring
      exact (h1.add h2).congr_deriv (by dsimp [F1D']; ring)
    have hF1D'_d : ∀ t : ℝ, t ≠ 0 → HasDerivAt F1D' (F1D'' t) t := fun t ht ↦ by
      have h1 := (hasDerivAt_id t).sub_const (17 / 4 : ℝ)
      have hpow := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl (abs_ne_zero.2 ht))
      have habs : HasDerivAt (fun s : ℝ ↦ |s| ^ (-(1 : ℝ) / 2))
          (-(1 / 2 : ℝ) * Real.sign t * |t| ^ (-(3 : ℝ) / 2)) t := by
        rcases lt_or_gt_of_ne ht with h | h
        · refine (hpow.comp t (hasDerivAt_abs_neg h)).congr_deriv ?_
          rw [Real.sign_of_neg h, show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; ring
        · refine (hpow.comp t (hasDerivAt_abs_pos h)).congr_deriv ?_
          rw [Real.sign_of_pos h, show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; ring
      have hmul : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sign t * |s| ^ (-(1 : ℝ) / 2))
          (-(1 / 4 : ℝ) * |t| ^ (-(3 : ℝ) / 2)) t := by
        refine (habs.const_mul ((1 / 2 : ℝ) * Real.sign t)).congr_deriv ?_
        have hss : Real.sign t * Real.sign t = 1 := by
          rcases lt_or_gt_of_ne ht with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        calc (1 / 2 : ℝ) * Real.sign t * (-(1 / 2 : ℝ) * Real.sign t * |t| ^ (-(3 : ℝ) / 2))
            = -(1 / 4 : ℝ) * (Real.sign t * Real.sign t) * |t| ^ (-(3 : ℝ) / 2) := by ring
          _ = -(1 / 4 : ℝ) * |t| ^ (-(3 : ℝ) / 2) := by rw [hss, mul_one]
      have hev : (fun s : ℝ ↦ s - 17 / 4 + (1 / 2 : ℝ) * Real.sign t * |s| ^ (-(1 : ℝ) / 2)) =ᶠ[𝓝 t]
          F1D' := (hsign_near t ht).mono fun s ⟨hs, _⟩ ↦ by dsimp [F1D']; rw [hs]
      exact ((h1.add hmul).congr_of_eventuallyEq hev.symm).congr_deriv (by dsimp [F1D'']; ring)
    have hF1D''_cont : ContinuousAt F1D'' t₀ :=
      continuousAt_const.sub (continuousAt_const.mul
        ((continuous_abs.continuousAt).rpow_const (Or.inl (abs_ne_zero.2 ht₀))))
    have hnondeg : F1D' t₀ ≠ 0 ∨ F1D'' t₀ ≠ 0 := by
      by_contra hboth; push Not at hboth; rcases hboth with ⟨hcrit, h0⟩
      rcases lt_or_gt_of_ne ht₀ with ht_neg | ht_pos
      · have h1 : F1D' t₀ = t₀ - 17 / 4 - (1 / 2 : ℝ) * |t₀| ^ (-(1 : ℝ) / 2) := by
          dsimp [F1D']; rw [Real.sign_of_neg ht_neg]; ring
        have hpow_nn : 0 ≤ |t₀| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
        linarith
      · have h1 : (1 / 2 : ℝ) * t₀ ^ (-(1 : ℝ) / 2) = 17 / 4 - t₀ := by
          dsimp [F1D'] at hcrit; rw [Real.sign_of_pos ht_pos, abs_of_pos ht_pos] at hcrit; linarith
        have h2 : (1 / 4 : ℝ) * t₀ ^ (-(3 : ℝ) / 2) = 1 := by
          dsimp [F1D''] at h0; rw [abs_of_pos ht_pos] at h0; linarith
        have hsplit : t₀ ^ (-(3 : ℝ) / 2) = t₀⁻¹ * t₀ ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_neg_one t₀, ← Real.rpow_add ht_pos]; congr 1; ring
        have ht₀_eq : t₀ = 17 / 12 := by
          have h3 : (1 / 2 : ℝ) * t₀⁻¹ * ((1 / 2 : ℝ) * t₀ ^ (-(1 : ℝ) / 2)) = 1 := by
            rw [hsplit] at h2; linarith
          rw [h1] at h3
          have h4 : (1 / 2 : ℝ) * (17 / 4 - t₀) = t₀ := by
            calc (1 / 2 : ℝ) * (17 / 4 - t₀) =
                  t₀ * ((1 / 2 : ℝ) * t₀⁻¹ * (17 / 4 - t₀)) := by field_simp [ht_pos.ne']
              _ = t₀ * 1 := by rw [h3]
              _ = t₀ := mul_one t₀
          linarith
        have hpow_eq : (17 / 12 : ℝ) ^ (-(3 : ℝ) / 2) = 4 := by rw [ht₀_eq] at h2; linarith
        have hpow_sq : (17 / 12 : ℝ) ^ (-3 : ℝ) = 16 := by
          calc (17 / 12 : ℝ) ^ (-3 : ℝ) = ((17 / 12 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (2 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ = (4 : ℝ) ^ (2 : ℝ) := by rw [hpow_eq]
            _ = 16 := by norm_num
        have hpow_val : (17 / 12 : ℝ) ^ (-3 : ℝ) = (12 / 17 : ℝ) ^ (3 : ℕ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        rw [hpow_val] at hpow_sq; norm_num at hpow_sq
    exact hasSubdiffLojasiewiczAt_fin1_of_c2 hobj_eq quad_limitingSubdiff_norm_eq hF1D_d hF1D'_d
      hF1D''_cont ht₀ hnondeg

/-- The quadratic composite objective is a KL function everywhere
(`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem quad_isSubdiffKLFun :
    VariationalAnalysis.IsSubdiffKLFun
      (fun z ↦ (objective quadA quadF (1 / 2) 1 z : EReal)) := by
  intro x _; exact (quad_hasSubdiffLojasiewiczAt_half x).hasLocalSubdiffKLAt

/-- Positive semidefiniteness of $\nabla^2 F_{S_*}(u^*)$ and local error bound around $u^*$ for
the quadratic non-vacuity witness. -/
theorem quad_hessianSub_posDef_and_errorBound :
    let SStar : Finset (Fin 1) := {0}
    let uStar := restrictSubspace SStar quadXStar
    (∀ v : EuclideanSpace ℝ SStar,
      0 ≤ ⟪hessianSub quadA quadF (1 / 2) 1 SStar uStar v, v⟫) ∧
    ∃ δ > (0 : ℝ), ∃ κ₁ > (0 : ℝ),
      ∀ u ∈ Metric.ball uStar δ,
        κ₁ * Metric.infDist u (secondOrderStationarySub quadA quadF (1 / 2) 1 SStar) ≤
          ‖gradient (objectiveSub quadA quadF (1 / 2) 1 SStar) u‖ := by
  intro SStar uStar
  have h0 : (0 : Fin 1) ∈ SStar := Finset.mem_singleton_self 0
  have hhess_eq : ∀ u : EuclideanSpace ℝ SStar, u.ofLp ⟨0, h0⟩ ≠ 0 →
      hessianSub quadA quadF (1 / 2) 1 SStar u =
        (1 - (1 / 4 : ℝ) * |u.ofLp ⟨0, h0⟩| ^ (-(3 : ℝ) / 2)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SStar) := by
    intro u hu
    ext v ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have heq_idx : (⟨0, hi⟩ : SStar) = ⟨0, h0⟩ := rfl
    have hu_all : ∀ j : SStar, u.ofLp j ≠ 0 := fun ⟨j, hj⟩ ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0; exact hu
    rw [heq_idx, quadA_def, hessianSub_apply quadF_contDiff_two 1 SStar hu_all v,
      hessianSub_psiSub_eq quadF_contDiff_two SStar u]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, Matrix.transpose_one, toEuclideanLin_one_fin1,
      restrictSubspace_apply, PiLp.add_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl,
      fderiv_gradient_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv (embedSubspace SStar u),
      smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
      embedSubspace_apply_of_mem _ h0, embedSubspace_apply_of_mem _ h0, quadScalarDeriv2,
      show (1 / 2 : ℝ) - 2 = -(3 : ℝ) / 2 by ring]
    ring
  have huStar0 : uStar.ofLp ⟨0, h0⟩ = 4 := by rw [restrictSubspace_apply, quadXStar_def]; rfl
  have huStar_ne : uStar.ofLp ⟨0, h0⟩ ≠ 0 := by rw [huStar0]; norm_num
  have hhess_uStar : hessianSub quadA quadF (1 / 2) 1 SStar uStar =
      (31 / 32 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SStar) := by
    rw [hhess_eq uStar huStar_ne, huStar0, abs_of_pos (by norm_num), rpow_four_neg_three_halves]
    norm_num
  have hposDef : ∀ v : EuclideanSpace ℝ SStar,
      0 ≤ ⟪hessianSub quadA quadF (1 / 2) 1 SStar uStar v, v⟫ := fun v ↦ by
    rw [hhess_uStar, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, conj_trivial]
    exact mul_nonneg (by norm_num) (@real_inner_self_nonneg _ _ _ v)
  have hgrad_eq : ∀ u : EuclideanSpace ℝ SStar, 0 < u.ofLp ⟨0, h0⟩ →
      (gradient (objectiveSub quadA quadF (1 / 2) 1 SStar) u).ofLp ⟨0, h0⟩ =
        (u.ofLp ⟨0, h0⟩ - 4) + (1 / 2 : ℝ) * (u.ofLp ⟨0, h0⟩ ^ (-(1 : ℝ) / 2) - 1 / 2) := by
    intro u hu
    rw [quadA_def, show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl,
      gradient_objectiveSub_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
        lipschitzWith_quadScalarDeriv2.continuous (1 / 2) 1 SStar h0 hu.ne',
      quadScalarDeriv, Real.sign_of_pos hu, abs_of_pos hu,
      show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring]
    ring
  have huStar_mem : uStar ∈ secondOrderStationarySub quadA quadF (1 / 2) 1 SStar := by
    rw [secondOrderStationarySub_def]
    refine ⟨fun ⟨i, hi⟩ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact huStar_ne,
      ?_, hposDef⟩
    ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0
    have heq_idx : (⟨0, hi⟩ : SStar) = ⟨0, h0⟩ := rfl
    rw [heq_idx, hgrad_eq uStar (by rw [huStar0]; norm_num), huStar0, rpow_four_neg_half]; norm_num
  refine ⟨hposDef, 1, zero_lt_one, 1 / 2, by norm_num, fun u hu ↦ ?_⟩
  set t : ℝ := u.ofLp ⟨0, h0⟩
  have hdist_u : ‖u - uStar‖ = |t - 4| := by rw [norm_sub_fin1_eq_abs h0, PiLp.sub_apply, huStar0]
  have ht_lt1 : |t - 4| < 1 := by
    have hd : dist u uStar < 1 := Metric.mem_ball.1 hu
    rwa [dist_eq_norm, hdist_u] at hd
  have ht3 : 3 < t := by linarith [(abs_lt.1 ht_lt1).1]
  have hinf_le : Metric.infDist u (secondOrderStationarySub quadA quadF (1 / 2) 1 SStar) ≤
      |t - 4| :=
    (Metric.infDist_le_dist_of_mem huStar_mem).trans_eq (by rw [dist_eq_norm, hdist_u])
  let g' : ℝ → ℝ := fun s ↦ (s - 4) + (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) - 1 / 2)
  have hgrad_norm : ‖gradient (objectiveSub quadA quadF (1 / 2) 1 SStar) u‖ = |g' t| := by
    rw [norm_sub_fin1_eq_abs h0, hgrad_eq u (by linarith)]
  have hlb : (1 / 2 : ℝ) * |t - 4| ≤ |g' t| := by
    rcases lt_trichotomy t 4 with ht4 | ht4 | h4t
    · have hrpow := (rpow_neg_half_sub_bounds (m := 0) (M := 1) (by linarith) ht4 fun c hc ↦
        ⟨Real.rpow_nonneg (by linarith [hc.1]) _,
          (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1]) (by norm_num)).trans_eq
            (Real.one_rpow _)⟩).2
      rw [rpow_four_neg_half] at hrpow
      have hle : g' t ≤ -(1 / 2 : ℝ) * (4 - t) := by dsimp [g']; linarith
      rw [abs_sub_comm t 4, abs_of_pos (sub_pos.2 ht4)]
      exact le_trans (by linarith) (neg_le_abs (g' t))
    · rw [ht4]; simp [g', rpow_four_neg_half]
    · have hrpow := (rpow_neg_half_sub_bounds (m := 0) (M := 1) (by norm_num) h4t fun c hc ↦
        ⟨Real.rpow_nonneg (by linarith [hc.1]) _,
          (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1]) (by norm_num)).trans_eq
            (Real.one_rpow _)⟩).2
      rw [rpow_four_neg_half] at hrpow
      have hge : (1 / 2 : ℝ) * (t - 4) ≤ g' t := by dsimp [g']; linarith
      rw [abs_of_pos (sub_pos.2 h4t)]
      exact le_trans hge (le_abs_self (g' t))
  rw [hgrad_norm]
  calc (1 / 2 : ℝ) * Metric.infDist u (secondOrderStationarySub quadA quadF (1 / 2) 1 SStar)
      ≤ (1 / 2 : ℝ) * |t - 4| := mul_le_mul_of_nonneg_left hinf_le (by norm_num)
    _ ≤ |g' t| := hlb

private noncomputable def quadGrad1D (t : ℝ) : ℝ :=
  (t - 17 / 4) + (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2)

private noncomputable def quadHess1D (t : ℝ) : ℝ :=
  1 - (1 / 4 : ℝ) * t ^ (-(3 : ℝ) / 2)

private noncomputable def quadRegHess1D (t : ℝ) : ℝ :=
  quadHess1D t + (quadGrad1D t) ^ ((1 : ℝ) / 2)

/-- Scalar regularized Newton iterate sequence $\{t^k\}_{k \in \mathbb{N}}$ for the quadratic
witness. -/
noncomputable def quadTSeq : ℕ → ℝ
  | 0 => 9 / 2
  | k + 1 => quadTSeq k -
      ((quadTSeq k - 17 / 4) + (1 / 2 : ℝ) * quadTSeq k ^ (-(1 : ℝ) / 2)) /
        (1 - (1 / 4 : ℝ) * quadTSeq k ^ (-(3 : ℝ) / 2) +
          ((quadTSeq k - 17 / 4) + (1 / 2 : ℝ) * quadTSeq k ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2))

/-- Initial value `quadTSeq 0 = 9 / 2`. -/
@[simp]
theorem quadTSeq_zero : quadTSeq 0 = 9 / 2 := by rfl

/-- Recursive step formula for `quadTSeq`. -/
theorem quadTSeq_succ (k : ℕ) :
    quadTSeq (k + 1) = quadTSeq k -
      ((quadTSeq k - 17 / 4) + (1 / 2 : ℝ) * quadTSeq k ^ (-(1 : ℝ) / 2)) /
        (1 - (1 / 4 : ℝ) * quadTSeq k ^ (-(3 : ℝ) / 2) +
          ((quadTSeq k - 17 / 4) + (1 / 2 : ℝ) * quadTSeq k ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) := by
  rfl

private lemma quadTSeq_succ' (k : ℕ) :
    quadTSeq (k + 1) = quadTSeq k - quadGrad1D (quadTSeq k) / quadRegHess1D (quadTSeq k) := by
  rfl

private lemma quad_step_bounds {t : ℝ} (ht4 : 4 < t) (ht92 : t ≤ 9 / 2) :
    let t' := t - quadGrad1D t / quadRegHess1D t
    (3 / 4 : ℝ) * (t - 4) ≤ quadGrad1D t ∧ quadGrad1D t ≤ t - 4 ∧
      (31 / 32 : ℝ) ≤ quadHess1D t ∧ quadHess1D t ≤ 1 ∧
      (31 / 32 : ℝ) ≤ quadRegHess1D t ∧ quadRegHess1D t ≤ 2 ∧
      4 < t' ∧ t' - 4 ≤ (5 / 8 : ℝ) * (t - 4) := by
  intro t'
  have ht_pos : 0 < t := by linarith
  have hgrad_eq : quadGrad1D t =
      (t - 4) - (1 / 2 : ℝ) * ((4 : ℝ) ^ (-(1 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) := by
    dsimp [quadGrad1D]; rw [rpow_four_neg_half]; ring
  have hpow_lt : t ^ (-(1 : ℝ) / 2) < (4 : ℝ) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_neg zero_lt_four ht4 (by norm_num)
  have hgrad_le : quadGrad1D t ≤ t - 4 := by linarith
  obtain ⟨hrpow_lb, hrpow_ub⟩ := rpow_neg_half_sub_bounds (m := t ^ (-(3 : ℝ) / 2))
    (M := 1 / 8) (by norm_num) ht4 fun c hc ↦
    ⟨Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (by norm_num),
      (Real.rpow_le_rpow_of_nonpos zero_lt_four hc.1.le (by norm_num)).trans_eq
        rpow_four_neg_three_halves⟩
  have hgrad_ge : (3 / 4 : ℝ) * (t - 4) ≤ quadGrad1D t := by linarith
  have hgrad_pos : 0 < quadGrad1D t := by linarith
  have hhess_ge : (31 / 32 : ℝ) ≤ quadHess1D t := by
    have hpow := (Real.rpow_le_rpow_of_nonpos zero_lt_four ht4.le (by norm_num)).trans_eq
      rpow_four_neg_three_halves
    dsimp [quadHess1D]; linarith
  have hhess_le : quadHess1D t ≤ 1 := by
    have hpow_nn : 0 ≤ t ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    dsimp [quadHess1D]; linarith
  have hrpow_nn : 0 ≤ quadGrad1D t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hgrad_pos.le _
  have hrpow_le : quadGrad1D t ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hgrad_pos.le (by linarith) (by norm_num)
  have hG_ge : (31 / 32 : ℝ) ≤ quadRegHess1D t := by dsimp [quadRegHess1D]; linarith
  have hG_le : quadRegHess1D t ≤ 2 := by dsimp [quadRegHess1D]; linarith
  have hgt4 : 4 < t' := by
    have hnum_pos : 0 < (t - 4) * quadRegHess1D t - quadGrad1D t := by
      have heq : (t - 4) * quadRegHess1D t - quadGrad1D t =
          (t - 4) * quadGrad1D t ^ ((1 : ℝ) / 2) +
            (1 / 2 : ℝ) * (((4 : ℝ) ^ (-(1 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) -
              (1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 2) * (t - 4)) := by
        dsimp [quadRegHess1D, quadHess1D]; rw [hgrad_eq]; ring
      have h1 : 0 < (t - 4) * quadGrad1D t ^ ((1 : ℝ) / 2) :=
        mul_pos (sub_pos.2 ht4) (Real.rpow_pos_of_pos hgrad_pos _)
      linarith
    have heq_t' : t' - 4 = ((t - 4) * quadRegHess1D t - quadGrad1D t) / quadRegHess1D t := by
      dsimp [t']; field_simp [(by linarith : quadRegHess1D t ≠ 0)]; ring
    rw [← sub_pos, heq_t']; exact div_pos hnum_pos (by linarith)
  have hle_contract : t' - 4 ≤ (5 / 8 : ℝ) * (t - 4) := by
    have hdiv_ge : (3 / 8 : ℝ) * (t - 4) ≤ quadGrad1D t / quadRegHess1D t := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    dsimp [t']; linarith
  exact ⟨hgrad_ge, hgrad_le, hhess_ge, hhess_le, hG_ge, hG_le, hgt4, hle_contract⟩

/-- Every iterate `quadTSeq k` lies in `(4, 9 / 2]`. -/
theorem quadTSeq_mem_Ioc (k : ℕ) :
    quadTSeq k ∈ Set.Ioc (4 : ℝ) (9 / 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases quad_step_bounds ih.1 ih.2 with ⟨_, _, _, _, _, _, h4, hle⟩
    rw [quadTSeq_succ']; exact ⟨h4, by linarith [ih.2]⟩

/-- Convergence of the scalar iterates `quadTSeq k` to `4`. -/
theorem tendsto_quadTSeq :
    Tendsto quadTSeq atTop (𝓝 (4 : ℝ)) := by
  have hbound : ∀ k : ℕ, quadTSeq k - 4 ≤ (5 / 8 : ℝ) ^ k * (1 / 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk := quadTSeq_mem_Ioc k
      have hle := (quad_step_bounds hk.1 hk.2).2.2.2.2.2.2.2
      rw [quadTSeq_succ', pow_succ']; linarith
  have hlim0 : Tendsto (fun k : ℕ ↦ (5 / 8 : ℝ) ^ k * (1 / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      (1 / 2 : ℝ)
  have hsub0 : Tendsto (fun k : ℕ ↦ quadTSeq k - 4) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ sub_nonneg.2 (quadTSeq_mem_Ioc k).1.le) hbound
  simpa using hsub0.add_const (4 : ℝ)

private lemma exists_quad_pg_candidate {t : ℝ} (ht4 : 4 < t) (ht92 : t ≤ 9 / 2) :
    ∃ tBar : ℝ, 4 < tBar ∧ tBar < t ∧
      (3 / 16 : ℝ) * (t - 4) ≤ t - tBar ∧
      (WithLp.toLp 2 ![tBar] : EuclideanSpace ℝ (Fin 1)) ∈
        proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) (4 : ℝ)⁻¹
          ((WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)) -
            (4 : ℝ)⁻¹ • gradient (psi quadA quadF) (WithLp.toLp 2 ![t])) := by
  let s : ℝ := t - (1 / 4 : ℝ) * (t - 17 / 4)
  have hs_eq : s = (3 / 4 : ℝ) * t + 17 / 16 := by dsimp [s]; ring
  let h' : ℝ → ℝ := fun z ↦ 4 * (z - s) + (1 / 2 : ℝ) * z ^ (-(1 : ℝ) / 2)
  have hh'_cont : ContinuousOn h' (Set.Icc 4 t) :=
    ContinuousOn.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (ContinuousOn.mul continuousOn_const fun z hz ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hz.1]))).continuousWithinAt)
  have hh'_t : h' t = quadGrad1D t := by dsimp [h', quadGrad1D, s]; ring
  have hh'_pos : 0 < h' t := by rw [hh'_t]; linarith [(quad_step_bounds ht4 ht92).1]
  have hh'_4 : h' 4 < 0 := by
    have heq : h' 4 = -3 * (t - 4) := by dsimp [h', s]; rw [rpow_four_neg_half]; ring
    linarith
  obtain ⟨tBar, htBar_mem, htBar_eq⟩ := intermediate_value_Ioo ht4.le hh'_cont ⟨hh'_4, hh'_pos⟩
  have htBar4 : 4 < tBar := htBar_mem.1; have htBar_t : tBar < t := htBar_mem.2
  let h'' : ℝ → ℝ := fun z ↦ 4 - (1 / 4 : ℝ) * z ^ (-(3 : ℝ) / 2)
  have hh'_deriv : ∀ z ∈ Set.Icc tBar t, HasDerivAt h' (h'' z) z := fun z hz ↦ by
    have hz_pos : 0 < z := by linarith [hz.1]
    refine (((hasDerivAt_id z).sub_const s).const_mul (4 : ℝ) |>.add
      ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl hz_pos.ne')).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; dsimp [h'']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h' h'' htBar_t
    (fun z hz ↦ (hh'_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hh'_deriv z (Ioo_subset_Icc_self hz))
  have hc_le4 : h'' c ≤ 4 := by
    have hpow_nn : 0 ≤ c ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by linarith [hc.1]) _
    dsimp [h'']; linarith
  have hdiff_eq : quadGrad1D t = h'' c * (t - tBar) := by
    have h1 : h' t - h' tBar = h'' c * (t - tBar) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htBar_t.ne')]
    rwa [hh'_t, htBar_eq, sub_zero] at h1
  have hstep_ge : (3 / 16 : ℝ) * (t - 4) ≤ t - tBar := by
    have hgrad_ge := (quad_step_bounds ht4 ht92).1
    have h4 : quadGrad1D t ≤ 4 * (t - tBar) := by
      rw [hdiff_eq]; exact mul_le_mul_of_nonneg_right hc_le4 (sub_nonneg.2 htBar_t.le)
    linarith
  have hval_le : (4 / 2 : ℝ) * (tBar - s) ^ 2 + tBar ^ ((1 : ℝ) / 2) ≤
      (4 / 2 : ℝ) * (s - 1) ^ 2 := by
    have htBar_s : |tBar - s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hsq1 : (tBar - s) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htBar_s 2
    have hrpow_le : tBar ^ ((1 : ℝ) / 2) ≤ 3 := by
      have h9 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
        rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans_eq h9
    have hsq2 : (3 : ℝ) ^ 2 ≤ (s - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  refine ⟨tBar, htBar4, htBar_t, hstep_ge, ?_⟩
  have hs_eq' : s = t - (4 : ℝ)⁻¹ * quadScalarDeriv t := by dsimp [s, quadScalarDeriv]; ring
  rw [quadA_def, show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl]
  refine proxMap_fin1_of_h1D_min hasDerivAt_quadScalar (by norm_num) ?_
  simpa only [← hs_eq'] using h1D_half_global_min le_rfl (by linarith)
    (by linarith) htBar_eq hval_le

private noncomputable def quadTBarSeq (k : ℕ) : ℝ :=
  Classical.choose (exists_quad_pg_candidate (quadTSeq_mem_Ioc k).1 (quadTSeq_mem_Ioc k).2)

private lemma quadTBarSeq_spec (k : ℕ) :
    4 < quadTBarSeq k ∧ quadTBarSeq k < quadTSeq k ∧
      (3 / 16 : ℝ) * (quadTSeq k - 4) ≤ quadTSeq k - quadTBarSeq k ∧
      (WithLp.toLp 2 ![quadTBarSeq k] : EuclideanSpace ℝ (Fin 1)) ∈
        proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) (4 : ℝ)⁻¹
          ((WithLp.toLp 2 ![quadTSeq k] : EuclideanSpace ℝ (Fin 1)) -
            (4 : ℝ)⁻¹ • gradient (psi quadA quadF) (WithLp.toLp 2 ![quadTSeq k])) :=
  Classical.choose_spec (exists_quad_pg_candidate (quadTSeq_mem_Ioc k).1 (quadTSeq_mem_Ioc k).2)

private noncomputable def quadDSeq (k : ℕ) : ℝ :=
  -quadGrad1D (quadTSeq k) / quadRegHess1D (quadTSeq k)

private lemma quadTSeq_succ_eq_add_d (k : ℕ) :
    quadTSeq (k + 1) = quadTSeq k + quadDSeq k := by
  rw [quadTSeq_succ']; dsimp [quadDSeq]; ring

private lemma quadDSeq_neg (k : ℕ) : quadDSeq k < 0 := by
  have hk := quadTSeq_mem_Ioc k; have hb := quad_step_bounds hk.1 hk.2
  have hgrad_pos : 0 < quadGrad1D (quadTSeq k) := by linarith [hb.1, hk.1]
  have hG_pos : 0 < quadRegHess1D (quadTSeq k) := by linarith [hb.2.2.2.2.1]
  dsimp [quadDSeq]; rw [neg_div]; exact neg_lt_zero.2 (div_pos hgrad_pos hG_pos)

private lemma objective_quad_eq_of_pos {t : ℝ} (ht : 0 < t) :
    objective quadA quadF (1 / 2) 1 (WithLp.toLp 2 ![t]) =
      (1 / 2 : ℝ) * (t - 17 / 4) ^ 2 + t ^ ((1 : ℝ) / 2) := by
  rw [objective_def, psi_def, quadA_def, toEuclideanLin_one_fin1, quadF_apply, lqQuasiNormPow_def]
  simp [abs_of_pos ht]

/-- Explicit `HpgSRNSequence` for the quadratic non-vacuity witness. -/
noncomputable def quadSeq :
    HpgSRNSequence quadA quadF (1 / 2) 1 2 1 4 5 (1 / 2) (1 / 4) (1 / 2) 2 1 :=
  mkFin1HpgSRNSequence (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
    quadTSeq quadTBarSeq quadDSeq
    (fun k ↦ by linarith [(quadTSeq_mem_Ioc k).1])
    (fun k ↦ by linarith [(quadTBarSeq_spec k).1])
    (fun k ↦ (quadTBarSeq_spec k).2.1)
    (fun k ↦ by
      refine ⟨(quadTBarSeq_spec k).2.2.2, ?_⟩
      have hk := quadTSeq_mem_Ioc k; have hkB := quadTBarSeq_spec k
      set xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![quadTSeq k]
      set xBk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![quadTBarSeq k]
      have hmin := (mem_proxMap_iff (by norm_num : (0 : ℝ) < 4⁻¹)).1 hkB.2.2.2 xk
      have hpsi : psi quadA quadF = quadF := by
        ext w; rw [psi_def, quadA_def, toEuclideanLin_one_fin1]
      have hgrad_x : gradient (psi quadA quadF) xk = (quadTSeq k - 17 / 4) • e0Fin1 := by
        rw [hpsi, show quadF = fun w : EuclideanSpace ℝ (Fin 1) ↦ quadScalar (w.ofLp 0) from rfl]
        exact gradient_fin1 hasDerivAt_quadScalar xk
      rw [hgrad_x] at hmin
      have he0 : e0Fin1.ofLp 0 = 1 := rfl
      have hnorm1 : ‖xBk - (xk - (4 : ℝ)⁻¹ • ((quadTSeq k - 17 / 4) • e0Fin1))‖ ^ 2 =
          ((quadTBarSeq k - quadTSeq k) + (1 / 4 : ℝ) * (quadTSeq k - 17 / 4)) ^ 2 := by
        rw [norm_fin1_eq_abs, sq_abs]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          xk, xBk, he0, Matrix.cons_val_zero]; ring_nf
      have hnorm2 : ‖xk - (xk - (4 : ℝ)⁻¹ • ((quadTSeq k - 17 / 4) • e0Fin1))‖ ^ 2 =
          ((1 / 4 : ℝ) * (quadTSeq k - 17 / 4)) ^ 2 := by
        rw [norm_fin1_eq_abs, sq_abs]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          xk, he0, Matrix.cons_val_zero]; ring_nf
      have hg_x : (1 : ℝ) * lqQuasiNormPow (1 / 2) xk = quadTSeq k ^ ((1 : ℝ) / 2) := by
        have hpos : 0 < quadTSeq k := by linarith [hk.1]
        simp [lqQuasiNormPow_def, xk, abs_of_pos hpos]
      have hg_xB : (1 : ℝ) * lqQuasiNormPow (1 / 2) xBk = quadTBarSeq k ^ ((1 : ℝ) / 2) := by
        have hpos : 0 < quadTBarSeq k := by linarith [hkB.1]
        simp [lqQuasiNormPow_def, xBk, abs_of_pos hpos]
      rw [hnorm1, hnorm2, hg_x, hg_xB] at hmin
      have hnorm : ‖xBk - xk‖ ^ 2 = (quadTBarSeq k - quadTSeq k) ^ 2 := by
        rw [norm_fin1_eq_abs, PiLp.sub_apply, sq_abs]; rfl
      change objective quadA quadF (1 / 2) 1 xBk ≤
        objective quadA quadF (1 / 2) 1 xk - (1 / 2 : ℝ) * ‖xBk - xk‖ ^ 2
      rw [objective_quad_eq_of_pos (by linarith [hk.1]),
        objective_quad_eq_of_pos (by linarith [hkB.1]), hnorm]
      nlinarith [sq_nonneg (quadTBarSeq k - quadTSeq k)])
    (fun k h0 ↦ by
      have hk := quadTSeq_mem_Ioc k; have hb := quad_step_bounds hk.1 hk.2
      set S : Finset (Fin 1) := support (WithLp.toLp 2 ![quadTSeq k] : EuclideanSpace ℝ (Fin 1))
      let u : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![quadTSeq k])
      have hu0 : u.ofLp ⟨0, h0⟩ = quadTSeq k := restrictSubspace_apply S _ ⟨0, h0⟩
      have hu_pos : 0 < u.ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hgrad_val : quadScalarDeriv (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * Real.sign (u.ofLp ⟨0, h0⟩) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 1) =
          quadGrad1D (quadTSeq k) := by
        rw [Real.sign_of_pos hu_pos, abs_of_pos hu_pos,
          show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]
        dsimp [quadGrad1D, quadScalarDeriv]; ring
      have hhess_val : quadScalarDeriv2 (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * ((1 / 2 : ℝ) - 1) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 2) =
          quadHess1D (quadTSeq k) := by
        rw [abs_of_pos hu_pos, show (1 / 2 : ℝ) - 2 = -(3 : ℝ) / 2 by ring, hu0]
        dsimp [quadScalarDeriv2, quadHess1D]; ring
      have hhess_nn : 0 ≤ quadScalarDeriv2 (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * ((1 / 2 : ℝ) - 1) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 2) := by
        rw [hhess_val]; linarith [hb.2.2.1]
      have hreg := regHessianSub_fin1_eq hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
        lipschitzWith_quadScalarDeriv2.continuous (1 / 2) 1 2 1 (1 / 2) S h0 hu_pos.ne' hhess_nn
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
        lipschitzWith_quadScalarDeriv2.continuous (1 / 2) 1 S h0 hu_pos.ne'
      change (regHessianSub 1 (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1 2 1 (1 / 2) S u
        (restrictSubspace S (WithLp.toLp 2 ![quadDSeq k]))).ofLp ⟨0, h0⟩ =
        -(gradient (objectiveSub 1 (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1 S) u).ofLp ⟨0, h0⟩
      rw [hreg, hgrad, hgrad_val, hhess_val]
      simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
        restrictSubspace_apply, Matrix.cons_val_zero]
      have hgrad_pos : 0 < quadGrad1D (quadTSeq k) := by linarith [hb.1, hk.1]
      rw [abs_of_pos hgrad_pos, one_mul]
      have hG_eq : quadHess1D (quadTSeq k) + quadGrad1D (quadTSeq k) ^ ((1 : ℝ) / 2) =
          quadRegHess1D (quadTSeq k) := rfl
      have hG_ne : quadRegHess1D (quadTSeq k) ≠ 0 := by linarith [hb.2.2.2.2.1]
      rw [hG_eq]; dsimp [quadDSeq]; field_simp [hG_ne])
    (fun k h0 ↦ by
      dsimp only
      have hk := quadTSeq_mem_Ioc k; have hk1 := quadTSeq_mem_Ioc (k + 1)
      have hb := quad_step_bounds hk.1 hk.2
      set S : Finset (Fin 1) := support (WithLp.toLp 2 ![quadTSeq k] : EuclideanSpace ℝ (Fin 1))
      let u : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![quadTSeq k])
      let du : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![quadDSeq k])
      have hu0 : u.ofLp ⟨0, h0⟩ = quadTSeq k := restrictSubspace_apply S _ ⟨0, h0⟩
      have hu_pos : 0 < u.ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hemb_u : embedSubspace S u = WithLp.toLp 2 ![quadTSeq k] :=
        embedSubspace_restrictSubspace_eq Subset.rfl
      have hemb_udu : embedSubspace S (u + (1 / 2 : ℝ) ^ 0 • du) =
          WithLp.toLp 2 ![quadTSeq (k + 1)] := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [pow_zero, one_smul, map_add, PiLp.add_apply, hemb_u,
          embedSubspace_apply_of_mem du h0, restrictSubspace_apply]
        exact (quadTSeq_succ_eq_add_d k).symm
      rw [← objective_embedSubspace 1 quadF (by norm_num : (0 : ℝ) < 1 / 2) 1 S
          (u + (1 / 2 : ℝ) ^ 0 • du),
        ← objective_embedSubspace 1 quadF (by norm_num : (0 : ℝ) < 1 / 2) 1 S u,
        hemb_udu, hemb_u]
      change objective quadA quadF (1 / 2) 1 (WithLp.toLp 2 ![quadTSeq (k + 1)]) ≤
        objective quadA quadF (1 / 2) 1 (WithLp.toLp 2 ![quadTSeq k]) +
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 0 *
            ⟪gradient (objectiveSub 1 (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1 S) u, du⟫
      rw [objective_quad_eq_of_pos (by linarith [hk1.1]),
        objective_quad_eq_of_pos (by linarith [hk.1])]
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
        lipschitzWith_quadScalarDeriv2.continuous (1 / 2) 1 S h0 hu_pos.ne'
      have hgrad_val : (gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1 S) u).ofLp ⟨0, h0⟩ =
          quadGrad1D (quadTSeq k) := by
        rw [hgrad, Real.sign_of_pos hu_pos, abs_of_pos hu_pos,
          show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]
        dsimp [quadGrad1D, quadScalarDeriv]; ring
      have hinner : ⟪gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1 S) u, du⟫ =
          quadGrad1D (quadTSeq k) * quadDSeq k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have huniv : (Finset.univ : Finset S) = {⟨0, h0⟩} := by
          ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
        simp only [dotProduct, star_trivial, Pi.star_apply, huniv, Finset.sum_singleton, hgrad_val,
          du, restrictSubspace_apply, Matrix.cons_val_zero]; ring
      rw [pow_zero, mul_one, hinner]
      set t : ℝ := quadTSeq k; set t' : ℝ := quadTSeq (k + 1)
      have ht'_lt : t' < t := by have := quadDSeq_neg k; linarith [quadTSeq_succ_eq_add_d k]
      let r : ℝ → ℝ := fun s ↦ s ^ ((1 : ℝ) / 2)
      let r' : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ (-(1 : ℝ) / 2)
      have hr_d : ∀ s : ℝ, 0 < s → HasDerivAt r (r' s) s := fun s hs ↦ by
        refine (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hs.ne')).congr_deriv ?_
        rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r r' ht'_lt
        (fun s hs ↦ (hr_d s (by linarith [hk1.1, hs.1])).continuousAt.continuousWithinAt)
        (fun s hs ↦ hr_d s (by linarith [hk1.1, hs.1]))
      have hrpow_le : t' ^ ((1 : ℝ) / 2) - t ^ ((1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) * quadDSeq k := by
        have hdiff : t ^ ((1 : ℝ) / 2) - t' ^ ((1 : ℝ) / 2) =
            (1 / 2 : ℝ) * c ^ (-(1 : ℝ) / 2) * (t - t') := by
          have h1 : r t - r t' = r' c * (t - t') := by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 ht'_lt.ne')]
          dsimp [r, r'] at h1; linarith
        have hc_ge : t ^ (-(1 : ℝ) / 2) ≤ c ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hk1.1, hc.1]) hc.2.le (by norm_num)
        have hd_eq : t - t' = -quadDSeq k := by linarith [quadTSeq_succ_eq_add_d k]
        have hmul : (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) * (t - t') ≤
            (1 / 2 : ℝ) * c ^ (-(1 : ℝ) / 2) * (t - t') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge (by norm_num))
            (sub_nonneg.2 ht'_lt.le)
        rw [hd_eq] at hdiff hmul; linarith
      have hquad_poly : (1 / 2 : ℝ) * (t' - 17 / 4) ^ 2 - (1 / 2 : ℝ) * (t - 17 / 4) ^ 2 =
          (t - 17 / 4) * quadDSeq k + (1 / 2 : ℝ) * quadDSeq k ^ 2 := by
        have h1 : t' = t + quadDSeq k := quadTSeq_succ_eq_add_d k
        rw [h1]; ring
      have hG_ge : (31 / 32 : ℝ) ≤ quadRegHess1D t := hb.2.2.2.2.1
      have hG_ne : quadRegHess1D t ≠ 0 := by linarith
      have hgrad_eq : quadGrad1D t = -quadRegHess1D t * quadDSeq k := by
        change quadGrad1D t = -quadRegHess1D t * (-quadGrad1D t / quadRegHess1D t)
        rw [mul_div_left_comm, neg_div, div_self hG_ne]; ring
      have hquad_step : (1 / 2 : ℝ) * quadDSeq k ^ 2 ≤
          -(3 / 4 : ℝ) * quadGrad1D t * quadDSeq k := by
        rw [hgrad_eq]; nlinarith [sq_nonneg (quadDSeq k)]
      have hgrad1d_eq : quadGrad1D t = (t - 17 / 4) + (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) := rfl
      have hcomb : (t - 17 / 4) * quadDSeq k + (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) * quadDSeq k =
          quadGrad1D t * quadDSeq k := by rw [hgrad1d_eq]; ring
      linarith)
    quadTSeq_succ_eq_add_d

/-- Initial iterate of `quadSeq` is `WithLp.toLp 2 ![(9 / 2 : ℝ)]`. -/
theorem quadSeq_x_zero :
    quadSeq.x 0 = WithLp.toLp 2 ![(9 / 2 : ℝ)] := by rfl

/-- Coordinate representation of `quadSeq.x k`. -/
theorem quadSeq_x_eq (k : ℕ) :
    quadSeq.x k = WithLp.toLp 2 ![quadTSeq k] := by rfl

@[simp] private lemma quadSeq_xBar (k : ℕ) :
    quadSeq.xBar k = WithLp.toLp 2 ![quadTBarSeq k] := by rfl

@[simp] private lemma quadSeq_d (k : ℕ) :
    quadSeq.d k = WithLp.toLp 2 ![quadDSeq k] := by rfl

@[simp] private lemma quadSeq_muBar (k : ℕ) :
    quadSeq.muBar k = 4 := by rfl

/-- Main theorem for the quadratic non-vacuity witness: `quadSeq.x` converges to `quadXStar = (4)`
and satisfies both `CurveRatioCondition` and `DirectionControlCondition`. -/
theorem quadSeq_properties :
    Tendsto quadSeq.x atTop (𝓝 quadXStar) ∧
      quadSeq.CurveRatioCondition ∧
      quadSeq.DirectionControlCondition := by
  have hbase := mkFin1_curveRatio_and_tendsto quadSeq quadSeq_x_eq quadSeq_d
    (fun k ↦ by linarith [(quadTSeq_mem_Ioc k).1]) quadDSeq_neg
    (fun k h0 ↦ by
      have hk := quadTSeq_mem_Ioc k; have hb := quad_step_bounds hk.1 hk.2
      have hu0 : (quadSeq.u k).ofLp ⟨0, h0⟩ = quadTSeq k := by
        rw [restrictSubspace_apply, quadSeq_x_eq]; rfl
      have hu_pos : 0 < (quadSeq.u k).ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_quadScalar hasDerivAt_quadScalarDeriv
        lipschitzWith_quadScalarDeriv2.continuous (1 / 2) 1 (quadSeq.supp k) h0 hu_pos.ne'
      change 0 < (gradient (objectiveSub 1 (fun w ↦ quadScalar (w.ofLp 0)) (1 / 2) 1
        (quadSeq.supp k)) (quadSeq.u k)).ofLp ⟨0, h0⟩
      rw [hgrad, Real.sign_of_pos hu_pos, abs_of_pos hu_pos,
        show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]
      dsimp [quadScalarDeriv, quadGrad1D] at hb ⊢; linarith [hb.1, hk.1])
    tendsto_quadTSeq
  have hdir : quadSeq.DirectionControlCondition := by
    rw [HpgSRNSequence.directionControlCondition_def]
    refine ⟨32 / 3, by norm_num, fun k _ ↦ ?_⟩
    have hk := quadTSeq_mem_Ioc k; have hb := quad_step_bounds hk.1 hk.2
    have hkB := quadTBarSeq_spec k
    have hnorm_d : ‖quadSeq.d k‖ ≤ 2 * (quadTSeq k - 4) := by
      rw [quadSeq_d, norm_fin1_eq_abs]
      have heq : |(WithLp.toLp 2 ![quadDSeq k] : EuclideanSpace ℝ (Fin 1)).ofLp 0| = -quadDSeq k :=
        abs_of_neg (quadDSeq_neg k)
      rw [heq]
      have hG_ge : (31 / 32 : ℝ) ≤ quadRegHess1D (quadTSeq k) := hb.2.2.2.2.1
      have hgrad_pos : 0 < quadGrad1D (quadTSeq k) := by linarith [hb.1, hk.1]
      have hdiv : quadGrad1D (quadTSeq k) / quadRegHess1D (quadTSeq k) ≤
          quadGrad1D (quadTSeq k) / (31 / 32 : ℝ) :=
        div_le_div_of_nonneg_left hgrad_pos.le (by norm_num) hG_ge
      dsimp [quadDSeq]; rw [neg_div]; linarith [hb.2.1]
    have hnorm_x : (3 / 16 : ℝ) * (quadTSeq k - 4) ≤ ‖quadSeq.x k - quadSeq.xBar k‖ := by
      rw [quadSeq_x_eq, quadSeq_xBar, norm_fin1_eq_abs, PiLp.sub_apply]
      have heq : |(WithLp.toLp 2 ![quadTSeq k] : EuclideanSpace ℝ (Fin 1)).ofLp 0 -
          (WithLp.toLp 2 ![quadTBarSeq k] : EuclideanSpace ℝ (Fin 1)).ofLp 0| =
          quadTSeq k - quadTBarSeq k := abs_of_pos (sub_pos.2 hkB.2.1)
      rw [heq]; exact hkB.2.2.1
    linarith
  exact ⟨hbase.1, hbase.2, hdir⟩

end Papers.arxiv_2203_02957
