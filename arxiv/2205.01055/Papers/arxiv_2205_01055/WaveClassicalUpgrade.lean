module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.WaveLocalContraction

import PaperLib.Analysis.Wave.Duhamel1D
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Classical $C_b^2 \times C_b^1$ Local Existence via Uniform Derivative Convergence

Upgrades the contraction fixed-point solution of `WaveLocalContraction` to a classical
$C^2((0, T) \times \mathbb{R}) \cap C^1([0, T) \times \mathbb{R})$ solution
(`isCosmologicalWaveSolBefore_of_cb2_cb1`) via Picard iteration on the linearized spatial-derivative
operator `dphiOp` and uniform convergence (`hasDerivAt_of_tendstoUniformly`)
(`main.tex`, Section 1 lines 308–311, Appendix B lines 743–747).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE intervalIntegral
open scoped BoundedContinuousFunction ContDiff NNReal Topology

/-! ### Classical $C_b^2 \times C_b^1$ Local Existence -/

section ClassicalUpgrade

private def dphiOp {t₀ B₁ B₂ : ℝ} (ht₀ : 0 < t₀) {f'' g' : ℝ → ℝ}
    (hf'' : Continuous f'') (hg' : Continuous g')
    (hf''b : ∀ x, |f'' x| ≤ B₁) (hg'b : ∀ x, |g' x| ≤ B₂)
    (v w : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ :=
  have hp : Continuous fun q : (↥(Icc 0 t₀) × ℝ) × ℝ ↦ (q.2, q.1.2 + q.1.1.1 - q.2) :=
    continuous_snd.prodMk
      (((continuous_snd.comp continuous_fst).add
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).sub continuous_snd)
  have hm : Continuous fun q : (↥(Icc 0 t₀) × ℝ) × ℝ ↦ (q.2, q.1.2 - q.1.1.1 + q.2) :=
    continuous_snd.prodMk
      (((continuous_snd.comp continuous_fst).sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add continuous_snd)
  have hint_c : Continuous fun p : ↥(Icc 0 t₀) × ℝ ↦ ∫ s in (0 : ℝ)..p.1.1,
      (slabExt ht₀.le v s (p.2 + p.1.1 - s) * slabExt ht₀.le w s (p.2 + p.1.1 - s) -
        slabExt ht₀.le v s (p.2 - p.1.1 + s) * slabExt ht₀.le w s (p.2 - p.1.1 + s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((((continuous_slabExt ht₀.le v).comp hp).mul ((continuous_slabExt ht₀.le w).comp hp)).sub
        (((continuous_slabExt ht₀.le v).comp hm).mul ((continuous_slabExt ht₀.le w).comp hm)))
      (continuous_subtype_val.comp continuous_fst)
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ linVel f'' g' p.1.1 p.2 +
        ∫ s in (0 : ℝ)..p.1.1,
          (slabExt ht₀.le v s (p.2 + p.1.1 - s) * slabExt ht₀.le w s (p.2 + p.1.1 - s) -
            slabExt ht₀.le v s (p.2 - p.1.1 + s) * slabExt ht₀.le w s (p.2 - p.1.1 + s)),
      ((continuous_linVel hf'' hg').comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).add hint_c⟩
    (2 * (B₁ + B₂ + 2 * ‖v‖ * ‖w‖ * t₀)) fun ⟨⟨t₁, ht₁⟩, x₁⟩ ⟨⟨t₂, ht₂⟩, x₂⟩ ↦ by
      rw [Real.dist_eq]
      have hbd : ∀ t ∈ Icc 0 t₀, ∀ x, |linVel f'' g' t x +
          ∫ s in (0 : ℝ)..t,
            (slabExt ht₀.le v s (x + t - s) * slabExt ht₀.le w s (x + t - s) -
              slabExt ht₀.le v s (x - t + s) * slabExt ht₀.le w s (x - t + s))| ≤
          B₁ + B₂ + 2 * ‖v‖ * ‖w‖ * t₀ := fun t ht x ↦ by
        refine (abs_add_le _ _).trans (add_le_add (abs_linVel_le hf''b hg'b t x) ?_)
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖v‖ * ‖w‖)
          fun s _ ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs]
          have hb1 : |slabExt ht₀.le v s (x + t - s) * slabExt ht₀.le w s (x + t - s)| ≤
              ‖v‖ * ‖w‖ := by
            rw [abs_mul]; exact mul_le_mul (abs_slabExt_le ht₀.le v s _)
              (abs_slabExt_le ht₀.le w s _) (abs_nonneg _) (norm_nonneg _)
          have hb2 : |slabExt ht₀.le v s (x - t + s) * slabExt ht₀.le w s (x - t + s)| ≤
              ‖v‖ * ‖w‖ := by
            rw [abs_mul]; exact mul_le_mul (abs_slabExt_le ht₀.le v s _)
              (abs_slabExt_le ht₀.le w s _) (abs_nonneg _) (norm_nonneg _)
          exact (abs_sub _ _).trans (by linarith)
        · rw [sub_zero, abs_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
      change |(linVel f'' g' t₁ x₁ + ∫ s in (0 : ℝ)..t₁, _) -
          (linVel f'' g' t₂ x₂ + ∫ s in (0 : ℝ)..t₂, _)| ≤ _
      exact (abs_sub _ _).trans (by linarith [hbd t₁ ht₁ x₁, hbd t₂ ht₂ x₂])

private lemma dphiOp_apply {t₀ B₁ B₂ : ℝ} (ht₀ : 0 < t₀) {f'' g' : ℝ → ℝ}
    (hf'' : Continuous f'') (hg' : Continuous g')
    (hf''b : ∀ x, |f'' x| ≤ B₁) (hg'b : ∀ x, |g' x| ≤ B₂)
    (v w : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (p : ↥(Icc 0 t₀) × ℝ) :
    dphiOp ht₀ hf'' hg' hf''b hg'b v w p = linVel f'' g' p.1.1 p.2 +
      ∫ s in (0 : ℝ)..p.1.1,
        (slabExt ht₀.le v s (p.2 + p.1.1 - s) * slabExt ht₀.le w s (p.2 + p.1.1 - s) -
          slabExt ht₀.le v s (p.2 - p.1.1 + s) * slabExt ht₀.le w s (p.2 - p.1.1 + s)) := by
  dsimp [dphiOp]; rfl

private lemma hasDerivAt_phiOp_space {t₀ A B B₁ B₂ : ℝ} (ht₀ : 0 < t₀)
    {f' f'' g g' : ℝ → ℝ} (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hg_d : ∀ x, HasDerivAt g (g' x) x)
    (hf' : Continuous f') (hf'' : Continuous f'') (hg : Continuous g) (hg' : Continuous g')
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (hf''b : ∀ x, |f'' x| ≤ B₁) (hg'b : ∀ x, |g' x| ≤ B₂)
    (v w : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ)
    (hv_d : ∀ (t : ↥(Icc 0 t₀)) (x : ℝ), HasDerivAt (fun y ↦ v (t, y)) (w (t, x)) x)
    (t : ↥(Icc 0 t₀)) (x : ℝ) :
    HasDerivAt (fun y ↦ phiOp ht₀ hf' hg hf'b hgb v (t, y))
      (dphiOp ht₀ hf'' hg' hf''b hg'b v w (t, x)) x := by
  have hlin : HasDerivAt (fun y ↦ linVel f' g t.1 y) (linVel f'' g' t.1 x) x := by
    simp_rw [linVel_apply]
    have h1 := ((hf'_d (x + t.1)).comp x ((hasDerivAt_id x).add_const t.1)).add
      ((hf'_d (x - t.1)).comp x ((hasDerivAt_id x).sub_const t.1))
    have h2 := (hg_d (x + t.1)).comp x ((hasDerivAt_id x).add_const t.1)
    have h3 := (hg_d (x - t.1)).comp x ((hasDerivAt_id x).sub_const t.1)
    exact ((((h1.add h2).sub h3).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Function.comp_def, id_eq])).congr_deriv (by ring)
  let F : ℝ → ℝ → ℝ := fun s y ↦
    (slabExt ht₀.le v s (y + t.1 - s)) ^ 2 - (slabExt ht₀.le v s (y - t.1 + s)) ^ 2
  let Fy : ℝ → ℝ → ℝ := fun s y ↦
    2 * (slabExt ht₀.le v s (y + t.1 - s) * slabExt ht₀.le w s (y + t.1 - s) -
      slabExt ht₀.le v s (y - t.1 + s) * slabExt ht₀.le w s (y - t.1 + s))
  have hFc : Continuous (uncurry F) :=
    ((((continuous_slabExt ht₀.le v).comp (continuous_fst.prodMk
      ((continuous_snd.add continuous_const).sub continuous_fst))).pow 2).sub
      (((continuous_slabExt ht₀.le v).comp (continuous_fst.prodMk
        ((continuous_snd.sub continuous_const).add continuous_fst))).pow 2))
  have hFyc : Continuous (uncurry Fy) :=
    continuous_const.mul
      ((((continuous_slabExt ht₀.le v).comp (continuous_fst.prodMk
          ((continuous_snd.add continuous_const).sub continuous_fst))).mul
        ((continuous_slabExt ht₀.le w).comp (continuous_fst.prodMk
          ((continuous_snd.add continuous_const).sub continuous_fst)))).sub
        (((continuous_slabExt ht₀.le v).comp (continuous_fst.prodMk
          ((continuous_snd.sub continuous_const).add continuous_fst))).mul
          ((continuous_slabExt ht₀.le w).comp (continuous_fst.prodMk
            ((continuous_snd.sub continuous_const).add continuous_fst)))))
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) t₀, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun z ↦ F s z) (Fy s y) y := fun s hs y _ ↦ by
    have hv1 : HasDerivAt (fun z ↦ slabExt ht₀.le v s (z + t.1 - s))
        (slabExt ht₀.le w s (y + t.1 - s)) y := by
      have hd := (hv_d ⟨s, hs⟩ (y + t.1 - s)).comp y
        (((hasDerivAt_id y).add_const t.1).sub_const s)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        slabExt_eq ht₀.le v hs _)).congr_deriv ?_
      rw [slabExt_eq ht₀.le w hs]; simp
    have hv2 : HasDerivAt (fun z ↦ slabExt ht₀.le v s (z - t.1 + s))
        (slabExt ht₀.le w s (y - t.1 + s)) y := by
      have hd := (hv_d ⟨s, hs⟩ (y - t.1 + s)).comp y
        (((hasDerivAt_id y).sub_const t.1).add_const s)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        slabExt_eq ht₀.le v hs _)).congr_deriv ?_
      rw [slabExt_eq ht₀.le w hs]; simp
    exact ((hv1.pow 2).sub (hv2.pow 2)).congr_deriv (by dsimp [Fy]; ring)
  have hduh := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := F) (Ft := Fy) (r := fun _ ↦ 0) (s := fun _ ↦ t.1)
    (A := 0) (B := t₀) (δ := 1) zero_lt_one hFc.continuousOn hFyc.continuousOn hF_deriv
    (Eventually.of_forall fun _ ↦ left_mem_Icc.2 ht₀.le)
    (Eventually.of_forall fun _ ↦ t.2) (hasDerivAt_const x 0) (hasDerivAt_const x t.1)
  have hduh' : HasDerivAt (fun y ↦ duhVel ht₀.le v t.1 y)
      (∫ s in (0 : ℝ)..t.1,
        (slabExt ht₀.le v s (x + t.1 - s) * slabExt ht₀.le w s (x + t.1 - s) -
          slabExt ht₀.le v s (x - t.1 + s) * slabExt ht₀.le w s (x - t.1 + s))) x := by
    simp_rw [duhVel_apply]
    refine (hduh.const_mul (1 / 2)).congr_deriv ?_
    simp only [mul_zero, sub_self, zero_add, Fy]
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [phiOp_apply, dphiOp_apply]
  exact hlin.add hduh'

private lemma cb2_cb1_normalized {A₁ A₂ B₀ B₁ : ℝ}
    {f f' f'' g g' : ℝ → ℝ} (hf_d : ∀ x, HasDerivAt f (f' x) x)
    (hf'_d : ∀ x, HasDerivAt f' (f'' x) x) (hg_d : ∀ x, HasDerivAt g (g' x) x)
    (hf'' : Continuous f'') (hg' : Continuous g')
    (hf'b : ∀ x, |f' x| ≤ A₁) (hf''b : ∀ x, |f'' x| ≤ A₂)
    (hgb : ∀ x, |g x| ≤ B₀) (hg'b : ∀ x, |g' x| ≤ B₁) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ, IsCosmologicalWaveSolBefore 1 1 T f g u := by
  have hf' : Continuous f' := continuous_iff_continuousAt.2 fun x ↦ (hf'_d x).continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg_d x).continuousAt
  set R : ℝ := max 1 (2 * (A₁ + B₀))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A₁ + B₀ ≤ R / 2 := by linarith [le_max_right 1 (2 * (A₁ + B₀))]
  set t₀ : ℝ := 1 / (8 * R)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  let Φ := phiOp ht₀ hf' hg hf'b hgb
  let dΦ := dphiOp ht₀ hf'' hg' hf''b hg'b
  set Mw : ℝ := max 1 (2 * (A₂ + B₁))
  have hMw : 0 < Mw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA2B1 : A₂ + B₁ ≤ Mw / 2 := by linarith [le_max_right 1 (2 * (A₂ + B₁))]
  let vw : ℕ → ((↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) × ((↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) :=
    Nat.rec (0, 0) fun _ p ↦ (Φ p.1, dΦ p.1 p.2)
  have h_bound : ∀ n, ‖(vw n).1‖ ≤ R ∧ ‖(vw n).2‖ ≤ Mw := by
    intro n; induction n with
    | zero => exact ⟨by simp [vw, hR.le], by simp [vw, hMw.le]⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have hmem : Φ (vw n).1 ∈ closedBall (0 : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) R :=
          phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb (by simpa [mem_closedBall, dist_zero_right]
            using ih.1)
        simpa [vw, mem_closedBall, dist_zero_right] using hmem
      · refine (BoundedContinuousFunction.norm_le hMw.le).2 fun ⟨⟨t, ht⟩, x⟩ ↦ ?_
        rw [Real.norm_eq_abs, dphiOp_apply]
        refine (abs_add_le _ _).trans ?_
        have hl := abs_linVel_le hf''b hg'b t x
        have hn : |∫ s in (0 : ℝ)..t,
            (slabExt ht₀.le (vw n).1 s (x + t - s) * slabExt ht₀.le (vw n).2 s (x + t - s) -
              slabExt ht₀.le (vw n).1 s (x - t + s) * slabExt ht₀.le (vw n).2 s (x - t + s))| ≤
            2 * R * Mw * t₀ := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * R * Mw)
            fun s _ ↦ ?_).trans ?_
          · rw [Real.norm_eq_abs]
            have h1 : |slabExt ht₀.le (vw n).1 s (x + t - s) *
                slabExt ht₀.le (vw n).2 s (x + t - s)| ≤ R * Mw := by
              rw [abs_mul]; exact mul_le_mul ((abs_slabExt_le ht₀.le _ _ _).trans ih.1)
                ((abs_slabExt_le ht₀.le _ _ _).trans ih.2) (abs_nonneg _) hR.le
            have h2 : |slabExt ht₀.le (vw n).1 s (x - t + s) *
                slabExt ht₀.le (vw n).2 s (x - t + s)| ≤ R * Mw := by
              rw [abs_mul]; exact mul_le_mul ((abs_slabExt_le ht₀.le _ _ _).trans ih.1)
                ((abs_slabExt_le ht₀.le _ _ _).trans ih.2) (abs_nonneg _) hR.le
            exact (abs_sub _ _).trans (by linarith)
          · rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have ht0_eq : 2 * R * Mw * t₀ = Mw / 4 := by dsimp [t₀]; field_simp; ring
        linarith
  have hv_iter : ∀ n, (vw n).1 = Φ^[n] 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
  have hContr := contractingWith_phiOp hR hAB hf' hg hf'b hgb
  have hv_conv : Tendsto (fun n ↦ (vw n).1) atTop (𝓝 (fixedVel hR hAB hf' hg hf'b hgb)) := by
    simp_rw [hv_iter]
    rw [fixedVel_def hR hAB hf' hg hf'b hgb]
    exact hContr.tendsto_iterate_efixedPoint' isClosed_closedBall.isComplete
      (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) (mem_closedBall_self hR.le)
      (edist_ne_top _ _)
  have hv_diff_rate : ∀ n, ‖(vw (n + 1)).1 - (vw n).1‖ ≤ (1 / 4 : ℝ) ^ n * R := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, one_mul, zero_add]
      simpa [vw] using (h_bound 1).1
    | succ n ih =>
      have h_quarter : ‖Φ (vw (n + 1)).1 - Φ (vw n).1‖ ≤
          (1 / 4 : ℝ) * ‖(vw (n + 1)).1 - (vw n).1‖ := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ⟨⟨t, ht⟩, x⟩ ↦ ?_
        rw [FunLike.coe_sub, Pi.sub_apply, phiOp_apply, phiOp_apply, Real.norm_eq_abs]
        have heq : (linVel f' g t x + duhVel ht₀.le (vw (n + 1)).1 t x) -
            (linVel f' g t x + duhVel ht₀.le (vw n).1 t x) = (1 / 2) * ∫ s in (0 : ℝ)..t,
              (((slabExt ht₀.le (vw (n + 1)).1 s (x + t - s)) ^ 2 -
                  (slabExt ht₀.le (vw n).1 s (x + t - s)) ^ 2) -
                ((slabExt ht₀.le (vw (n + 1)).1 s (x - t + s)) ^ 2 -
                  (slabExt ht₀.le (vw n).1 s (x - t + s)) ^ 2)) := by
          rw [duhVel_apply, duhVel_apply]
          have hi : ∀ z : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ, IntervalIntegrable (fun s ↦
              (slabExt ht₀.le z s (x + t - s)) ^ 2 - (slabExt ht₀.le z s (x - t + s)) ^ 2)
              volume 0 t := fun z ↦
            ((((continuous_slabExt ht₀.le z).comp (continuous_id.prodMk
                ((continuous_const.add continuous_const).sub continuous_id))).pow 2).sub
              (((continuous_slabExt ht₀.le z).comp (continuous_id.prodMk
                ((continuous_const.sub continuous_const).add continuous_id))).pow
                2)).intervalIntegrable 0 t
          rw [add_sub_add_left_eq_sub, ← mul_sub,
            ← intervalIntegral.integral_sub (hi (vw (n + 1)).1) (hi (vw n).1)]
          congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
        have hni : ‖∫ s in (0 : ℝ)..t,
            (((slabExt ht₀.le (vw (n + 1)).1 s (x + t - s)) ^ 2 -
                (slabExt ht₀.le (vw n).1 s (x + t - s)) ^ 2) -
              ((slabExt ht₀.le (vw (n + 1)).1 s (x - t + s)) ^ 2 -
                (slabExt ht₀.le (vw n).1 s (x - t + s)) ^ 2))‖ ≤
            4 * R * ‖(vw (n + 1)).1 - (vw n).1‖ * t := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := 4 * R * ‖(vw (n + 1)).1 - (vw n).1‖) fun s _ ↦ ?_).trans_eq
            (by rw [sub_zero, abs_of_nonneg ht.1])
          rw [Real.norm_eq_abs]
          have hd : ∀ y, |(slabExt ht₀.le (vw (n + 1)).1 s y) ^ 2 -
              (slabExt ht₀.le (vw n).1 s y) ^ 2| ≤
              2 * R * ‖(vw (n + 1)).1 - (vw n).1‖ := fun y ↦ by
            rw [sq_sub_sq, abs_mul]
            have hA : |slabExt ht₀.le (vw (n + 1)).1 s y +
                slabExt ht₀.le (vw n).1 s y| ≤ 2 * R := by
              linarith [abs_add_le (slabExt ht₀.le (vw (n + 1)).1 s y)
                (slabExt ht₀.le (vw n).1 s y),
                (abs_slabExt_le ht₀.le _ s y).trans (h_bound (n + 1)).1,
                (abs_slabExt_le ht₀.le _ s y).trans (h_bound n).1]
            have hB : |slabExt ht₀.le (vw (n + 1)).1 s y -
                slabExt ht₀.le (vw n).1 s y| ≤ ‖(vw (n + 1)).1 - (vw n).1‖ := by
              simpa [slabExt_apply, Real.norm_eq_abs] using
                ((vw (n + 1)).1 - (vw n).1).norm_coe_le_norm _
            exact (mul_le_mul hA hB (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact (abs_sub _ _).trans (by linarith [hd (x + t - s), hd (x - t + s)])
        have ht_le : t ≤ 1 / (8 * R) := ht.2
        calc (1 / 2) * ‖∫ s in (0 : ℝ)..t, _‖
            ≤ (1 / 2) * (4 * R * ‖(vw (n + 1)).1 - (vw n).1‖ * t) := by gcongr
          _ ≤ (1 / 2) * (4 * R * ‖(vw (n + 1)).1 - (vw n).1‖ * (1 / (8 * R))) := by gcongr
          _ = (1 / 4) * ‖(vw (n + 1)).1 - (vw n).1‖ := by field_simp; ring
      change ‖Φ (vw (n + 1)).1 - Φ (vw n).1‖ ≤ (1 / 4 : ℝ) ^ (n + 1) * R
      rw [pow_succ']
      exact h_quarter.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have hw_step : ∀ v₁ v₂ w₁ w₂ : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ,
      ‖v₁‖ ≤ R → ‖w₂‖ ≤ Mw →
      ‖dΦ v₁ w₁ - dΦ v₂ w₂‖ ≤ (1 / 4 : ℝ) * ‖w₁ - w₂‖ + (Mw / (4 * R)) * ‖v₁ - v₂‖ := by
    intro v₁ v₂ w₁ w₂ hv₁ hw₂
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ⟨⟨t, ht⟩, x⟩ ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |dΦ v₁ w₁ (⟨t, ht⟩, x) - dΦ v₂ w₂ (⟨t, ht⟩, x)| ≤ _
    let H : ((↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) → ((↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) → ℝ → ℝ := fun vv ww s ↦
      slabExt ht₀.le vv s (x + t - s) * slabExt ht₀.le ww s (x + t - s) -
        slabExt ht₀.le vv s (x - t + s) * slabExt ht₀.le ww s (x - t + s)
    have hHc : ∀ vv ww, Continuous (H vv ww) := fun vv ww ↦
      (((continuous_slabExt ht₀.le vv).comp (continuous_id.prodMk
          ((continuous_const.add continuous_const).sub continuous_id))).mul
        ((continuous_slabExt ht₀.le ww).comp (continuous_id.prodMk
          ((continuous_const.add continuous_const).sub continuous_id)))).sub
      (((continuous_slabExt ht₀.le vv).comp (continuous_id.prodMk
          ((continuous_const.sub continuous_const).add continuous_id))).mul
        ((continuous_slabExt ht₀.le ww).comp (continuous_id.prodMk
          ((continuous_const.sub continuous_const).add continuous_id))))
    have heq : dΦ v₁ w₁ (⟨t, ht⟩, x) - dΦ v₂ w₂ (⟨t, ht⟩, x) =
        ∫ s in (0 : ℝ)..t, (H v₁ w₁ s - H v₂ w₂ s) := by
      dsimp [dΦ]; rw [dphiOp_apply, dphiOp_apply]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hHc v₁ w₁).intervalIntegrable 0 t) ((hHc v₂ w₂).intervalIntegrable 0 t)]
    rw [heq, ← Real.norm_eq_abs]
    have hni : ‖∫ s in (0 : ℝ)..t, (H v₁ w₁ s - H v₂ w₂ s)‖ ≤
        2 * (R * ‖w₁ - w₂‖ + Mw * ‖v₁ - v₂‖) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (R * ‖w₁ - w₂‖ + Mw * ‖v₁ - v₂‖)) fun s _ ↦ by
        rw [Real.norm_eq_abs]
        have hd : ∀ y, |slabExt ht₀.le v₁ s y * slabExt ht₀.le w₁ s y -
            slabExt ht₀.le v₂ s y * slabExt ht₀.le w₂ s y| ≤
            R * ‖w₁ - w₂‖ + Mw * ‖v₁ - v₂‖ := fun y ↦ by
          have hsp : slabExt ht₀.le v₁ s y * slabExt ht₀.le w₁ s y -
              slabExt ht₀.le v₂ s y * slabExt ht₀.le w₂ s y =
              slabExt ht₀.le v₁ s y * (slabExt ht₀.le w₁ s y - slabExt ht₀.le w₂ s y) +
              (slabExt ht₀.le v₁ s y - slabExt ht₀.le v₂ s y) * slabExt ht₀.le w₂ s y := by ring
          rw [hsp]
          have h1 : |slabExt ht₀.le v₁ s y * (slabExt ht₀.le w₁ s y - slabExt ht₀.le w₂ s y)| ≤
              R * ‖w₁ - w₂‖ := by
            rw [abs_mul]; exact mul_le_mul ((abs_slabExt_le ht₀.le _ s y).trans hv₁)
              (by simpa [slabExt_apply, Real.norm_eq_abs] using (w₁ - w₂).norm_coe_le_norm _)
              (abs_nonneg _) hR.le
          have h2 : |(slabExt ht₀.le v₁ s y - slabExt ht₀.le v₂ s y) * slabExt ht₀.le w₂ s y| ≤
              Mw * ‖v₁ - v₂‖ := by
            rw [abs_mul, mul_comm Mw]; exact mul_le_mul
              (by simpa [slabExt_apply, Real.norm_eq_abs] using (v₁ - v₂).norm_coe_le_norm _)
              ((abs_slabExt_le ht₀.le _ s y).trans hw₂) (abs_nonneg _) (norm_nonneg _)
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        dsimp [H]
        rw [show (slabExt ht₀.le v₁ s (x + t - s) * slabExt ht₀.le w₁ s (x + t - s) -
            slabExt ht₀.le v₁ s (x - t + s) * slabExt ht₀.le w₁ s (x - t + s)) -
            (slabExt ht₀.le v₂ s (x + t - s) * slabExt ht₀.le w₂ s (x + t - s) -
            slabExt ht₀.le v₂ s (x - t + s) * slabExt ht₀.le w₂ s (x - t + s)) =
            (slabExt ht₀.le v₁ s (x + t - s) * slabExt ht₀.le w₁ s (x + t - s) -
            slabExt ht₀.le v₂ s (x + t - s) * slabExt ht₀.le w₂ s (x + t - s)) -
            (slabExt ht₀.le v₁ s (x - t + s) * slabExt ht₀.le w₁ s (x - t + s) -
            slabExt ht₀.le v₂ s (x - t + s) * slabExt ht₀.le w₂ s (x - t + s)) by ring]
        exact (abs_sub _ _).trans (by linarith [hd (x + t - s), hd (x - t + s)])
    rw [sub_zero, abs_of_nonneg ht.1] at hni
    calc ‖∫ s in (0 : ℝ)..t, _‖ ≤ 2 * (R * ‖w₁ - w₂‖ + Mw * ‖v₁ - v₂‖) * t := hni
      _ ≤ 2 * (R * ‖w₁ - w₂‖ + Mw * ‖v₁ - v₂‖) * (1 / (8 * R)) := by
        gcongr; exact ht.2
      _ = (1 / 4 : ℝ) * ‖w₁ - w₂‖ + (Mw / (4 * R)) * ‖v₁ - v₂‖ := by field_simp; ring
  have hw_diff_rate : ∀ n, ‖(vw (n + 1)).2 - (vw n).2‖ ≤ (1 / 2 : ℝ) ^ n * Mw := by
    intro n; induction n with
    | zero => simpa [vw] using (h_bound 1).2
    | succ n ih =>
      have h1 := hw_step (vw (n + 1)).1 (vw n).1 (vw (n + 1)).2 (vw n).2
        (h_bound (n + 1)).1 (h_bound n).2
      change ‖(vw (n + 2)).2 - (vw (n + 1)).2‖ ≤ _ at h1
      have hq4 : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by gcongr; norm_num
      have h2 := hv_diff_rate n
      calc ‖(vw (n + 2)).2 - (vw (n + 1)).2‖
          ≤ (1 / 4) * ‖(vw (n + 1)).2 - (vw n).2‖ + (Mw / (4 * R)) * ‖(vw (n + 1)).1 - (vw n).1‖ :=
            h1
        _ ≤ (1 / 4) * ((1 / 2) ^ n * Mw) + (Mw / (4 * R)) * ((1 / 4) ^ n * R) := by gcongr
        _ ≤ (1 / 4) * ((1 / 2) ^ n * Mw) + (Mw / (4 * R)) * ((1 / 2) ^ n * R) := by gcongr
        _ = (1 / 2) ^ (n + 1) * Mw := by field_simp; ring
  have hw_cauchy : CauchySeq fun n ↦ (vw n).2 :=
    cauchySeq_of_le_geometric (1 / 2) Mw (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]; exact (hw_diff_rate n).trans_eq (mul_comm _ _)
  obtain ⟨w_lim, hw_conv⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hv_d : ∀ n (t : ↥(Icc 0 t₀)) (x : ℝ), HasDerivAt (fun y ↦ (vw n).1 (t, y))
      ((vw n).2 (t, x)) x := by
    intro n; induction n with
    | zero => intro t x; exact (hasDerivAt_const x (0 : ℝ))
    | succ n ih =>
      intro t x
      exact hasDerivAt_phiOp_space ht₀ hf'_d hg_d hf' hf'' hg hg' hf'b hgb hf''b hg'b
        (vw n).1 (vw n).2 ih t x
  have hv_lim_d : ∀ (t : ↥(Icc 0 t₀)) (x : ℝ),
      HasDerivAt (fun y ↦ fixedVel hR hAB hf' hg hf'b hgb (t, y)) (w_lim (t, x)) x := by
    intro t x
    have hv_unif := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hv_conv).comp
      (fun y : ℝ ↦ (t, y))
    have hw_unif := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hw_conv).comp
      (fun y : ℝ ↦ (t, y))
    exact hasDerivAt_of_tendstoUniformly hw_unif (Eventually.of_forall fun n y ↦ hv_d n t y)
      (fun y ↦ hv_unif.tendsto_at y) x
  let v := slabExt ht₀.le (fixedVel hR hAB hf' hg hf'b hgb)
  let F : ℝ → ℝ → ℝ := fun s y ↦ (v s y) ^ 2
  let u : ℝ → ℝ → ℝ := fun t x ↦ dAlembert f g t x + PDE.waveDuhamel1D F t x
  have hF_c : ContinuousOn (uncurry F) (Ico 0 t₀ ×ˢ univ) :=
    ((continuous_slabExt ht₀.le _).pow 2).continuousOn
  have hv_diff : ∀ t ∈ Ico 0 t₀, Differentiable ℝ (v t) := fun t ht x ↦
    ((hv_lim_d ⟨t, Ico_subset_Icc_self ht⟩ x).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      slabExt_eq ht₀.le _ (Ico_subset_Icc_self ht) z)).differentiableAt
  have hvx_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (Ico 0 t₀ ×ˢ univ) := by
    have hwc : ContinuousOn (fun p : ℝ × ℝ ↦ w_lim (⟨clampIcc t₀ p.1, clampIcc_mem ht₀.le p.1⟩,
        p.2)) (Ico 0 t₀ ×ˢ univ) :=
      (w_lim.continuous.comp (((continuous_clampIcc t₀).comp continuous_fst).subtype_mk _ |>.prodMk
        continuous_snd)).continuousOn
    refine hwc.congr fun ⟨t, x⟩ hp ↦ ?_
    dsimp only
    have heq := ((hv_lim_d ⟨t, Ico_subset_Icc_self hp.1⟩ x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ slabExt_eq ht₀.le _ (Ico_subset_Icc_self hp.1) z)).deriv
    rw [heq]; congr 2; exact Subtype.ext (clampIcc_eq_self (Ico_subset_Icc_self hp.1)).symm
  have hF_d : ∀ t ∈ Ico 0 t₀, Differentiable ℝ (F t) := fun t ht ↦ (hv_diff t ht).pow 2
  have hF_dx_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (Ico 0 t₀ ×ˢ univ) := by
    have hderiv_eq : EqOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2)
        (fun p : ℝ × ℝ ↦ 2 * v p.1 p.2 * deriv (v p.1) p.2) (Ico 0 t₀ ×ˢ univ) := fun ⟨t, x⟩ hp ↦ by
      dsimp only
      exact (((hv_diff t hp.1 x).hasDerivAt).pow 2).deriv.trans (by ring)
    exact (((continuous_const (y := (2 : ℝ)).mul
        (continuous_slabExt ht₀.le (fixedVel hR hAB hf' hg hf'b hgb))).continuousOn.mul
      hvx_c).congr hderiv_eq)
  have hW_c2 : ContDiffOn ℝ 2 (uncurry (PDE.waveDuhamel1D F)) (Ico 0 t₀ ×ˢ univ) :=
    PDE.contDiffOn_two_waveDuhamel1D ht₀ hF_c hF_d hF_dx_c
  have hg_cd : ContDiff ℝ 1 g := contDiff_succ_iff_deriv.2
    ⟨fun x ↦ (hg_d x).differentiableAt, by simp, contDiff_zero.2 <| by
      simpa only [funext fun x ↦ (hg_d x).deriv] using hg'⟩
  have hf'_cd : ContDiff ℝ 1 f' := contDiff_succ_iff_deriv.2
    ⟨fun x ↦ (hf'_d x).differentiableAt, by simp, contDiff_zero.2 <| by
      simpa only [funext fun x ↦ (hf'_d x).deriv] using hf''⟩
  have hf_cd : ContDiff ℝ 2 f := (contDiff_succ_iff_deriv (n := 1)).2
    ⟨fun x ↦ (hf_d x).differentiableAt, by simp, by
      simpa only [funext fun x ↦ (hf_d x).deriv] using hf'_cd⟩
  have hdA_c2 : ContDiff ℝ 2 (uncurry (dAlembert f g)) := TauCeti.PDE.contDiff_dAlembert hf_cd hg_cd
  have hu_c2 : ContDiffOn ℝ 2 (uncurry u) (Ico 0 t₀ ×ˢ univ) := hdA_c2.contDiffOn.add hW_c2
  refine ⟨t₀, ht₀, u, isCosmologicalWaveSolBefore_iff.2 ⟨ht₀, hu_c2.of_le one_le_two,
    hu_c2.mono (prod_mono Ioo_subset_Ico_self Subset.rfl),
    fun x ↦ by simp [u], fun x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · have hdt0 := (hasDerivAt_dAlembert_time (hf_cd.of_le one_le_two).differentiable_one
      hg 0 x).hasDerivWithinAt (s := Ici 0)
    have hW0 : HasDerivWithinAt (fun r ↦ PDE.waveDuhamel1D F r x) 0 (Ico 0 t₀) 0 := by
      simpa using PDE.hasDerivWithinAt_waveDuhamel1D_time hF_c ⟨le_rfl, ht₀⟩ x
    have hW0' : HasDerivWithinAt (fun r ↦ PDE.waveDuhamel1D F r x) 0 (Ici 0) 0 :=
      hW0.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio t₀, isOpen_Iio, ht₀,
        fun r hr ↦ ⟨hr.2, hr.1⟩⟩)
    exact (hdt0.fun_add hW0').congr_deriv (by simp only [add_zero, sub_zero, smul_eq_mul]; ring)
  · have ht_ico : t ∈ Ico 0 t₀ := Ioo_subset_Ico_self ht
    have hIoo : Ico 0 t₀ ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
    have hdA_s2 : ContDiff ℝ 2 (dAlembert f g t) := hdA_c2.comp (contDiff_const.prodMk contDiff_id)
    have hW_s2 : ContDiff ℝ 2 (PDE.waveDuhamel1D F t) :=
      hW_c2.comp_contDiff (contDiff_const.prodMk contDiff_id) fun y ↦ ⟨ht_ico, trivial⟩
    have hdA_t2 : ContDiff ℝ 2 (fun r ↦ dAlembert f g r x) :=
      hdA_c2.comp (contDiff_id.prodMk contDiff_const)
    have hW_t2 : ContDiffOn ℝ 2 (fun r ↦ PDE.waveDuhamel1D F r x) (Ico 0 t₀) :=
      hW_c2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr ↦ ⟨hr, trivial⟩
    have hW_t2_at : ContDiffAt ℝ 2 (fun r ↦ PDE.waveDuhamel1D F r x) t := hW_t2.contDiffAt hIoo
    have hu_x1 : deriv (u t) = deriv (dAlembert f g t) + deriv (PDE.waveDuhamel1D F t) := by
      ext y; exact deriv_add ((hdA_s2.differentiable two_ne_zero) y)
        ((hW_s2.differentiable two_ne_zero) y)
    have hu_x2 : deriv (deriv (u t)) x =
        deriv (deriv (dAlembert f g t)) x + deriv (deriv (PDE.waveDuhamel1D F t)) x := by
      rw [hu_x1]
      exact deriv_add ((hdA_s2.differentiable_deriv_two) x) ((hW_s2.differentiable_deriv_two) x)
    have hu_t1 : (fun s ↦ deriv (fun r ↦ u r x) s) =ᶠ[𝓝 t]
        fun s ↦ deriv (fun r ↦ dAlembert f g r x) s +
          derivWithin (fun r ↦ PDE.waveDuhamel1D F r x) (Ico 0 t₀) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hIs : Ico 0 t₀ ∈ 𝓝 s :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ico_self
      have hWd : DifferentiableAt ℝ (fun r ↦ PDE.waveDuhamel1D F r x) s :=
        (hW_t2.contDiffAt hIs).differentiableAt two_ne_zero
      rw [show (fun r ↦ u r x) = (fun r ↦ dAlembert f g r x) + (fun r ↦ PDE.waveDuhamel1D F r x)
        from rfl, deriv_add ((hdA_t2.differentiable two_ne_zero) s) hWd,
        derivWithin_of_mem_nhds hIs]
    have hW_t1_at : DifferentiableAt ℝ
        (fun s ↦ derivWithin (fun r ↦ PDE.waveDuhamel1D F r x) (Ico 0 t₀) s) t := by
      have hcongr : (fun s ↦ derivWithin (fun r ↦ PDE.waveDuhamel1D F r x) (Ico 0 t₀) s) =ᶠ[𝓝 t]
          deriv (fun r ↦ PDE.waveDuhamel1D F r x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact derivWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ico_self)
      exact ((hW_t2_at.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).congr_of_eventuallyEq hcongr
    have hu_t2 : deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
        deriv (fun s ↦ deriv (fun r ↦ dAlembert f g r x) s) t +
          derivWithin (fun s ↦ derivWithin (fun r ↦ PDE.waveDuhamel1D F r x) (Ico 0 t₀) s)
            (Ico 0 t₀) t := by
      rw [hu_t1.deriv_eq, deriv_fun_add ((hdA_t2.differentiable_deriv_two) t) hW_t1_at,
        derivWithin_of_mem_nhds hIoo]
    have hpde := PDE.derivWithin_derivWithin_waveDuhamel1D_sub_deriv_deriv
      hF_c hF_d hF_dx_c ht_ico x
    have hda_pde := TauCeti.PDE.deriv_deriv_dAlembert hf_cd hg_cd t x
    have hux_v : deriv (u t) x = v t x := by
      have h1 := (hasDerivAt_dAlembert_space (hf_cd.of_le one_le_two).differentiable_one
        hg t x).fun_add (PDE.hasDerivAt_waveDuhamel1D_space hF_c ht_ico x)
      rw [show u t = fun y ↦ dAlembert f g t y + PDE.waveDuhamel1D F t y from rfl, h1.deriv,
        show v t x = fixedVel hR hAB hf' hg hf'b hgb (⟨t, Ico_subset_Icc_self ht_ico⟩, x) from
          slabExt_eq ht₀.le _ (Ico_subset_Icc_self ht_ico) x,
        fixedVel_eq hR hAB hf' hg hf'b hgb (Ico_subset_Icc_self ht_ico) x,
        linVel_apply, duhVel_apply]
      rw [(hf_d (x + t)).deriv, (hf_d (x - t)).deriv]
      dsimp [F, v]
      ring
    rw [hu_t2, hu_x2, hux_v, one_mul, one_mul]
    dsimp [F] at hpde; linarith

/-- Classical $C_b^2 \times C_b^1$ local-in-time Cauchy existence for
$\partial_t^2 u = \alpha (\partial_x u)^2 + \beta \partial_x^2 u$ ($\alpha \in \mathbb{R}$,
$\beta > 0$). -/
theorem isCosmologicalWaveSolBefore_of_cb2_cb1 (α : ℝ) {β A₁ A₂ B₀ B₁ : ℝ} (hβ : 0 < β)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf'b : ∀ x, |deriv f x| ≤ A₁) (hf''b : ∀ x, |deriv (deriv f) x| ≤ A₂)
    (hgb : ∀ x, |g x| ≤ B₀) (hg'b : ∀ x, |deriv g x| ≤ B₁) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ, IsCosmologicalWaveSolBefore α β T f g u := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  set sβ := Real.sqrt β
  have hsq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hpos : 0 < -α := neg_pos.2 hα_neg
    let f₁ : ℝ → ℝ := fun x ↦ (-α / β) * (-f (sβ * x))
    let f₁' : ℝ → ℝ := fun x ↦ (α / sβ) * deriv f (sβ * x)
    let f₁'' : ℝ → ℝ := fun x ↦ α * deriv (deriv f) (sβ * x)
    let g₁ : ℝ → ℝ := fun x ↦ (-α / β) * (-g (sβ * x))
    let g₁' : ℝ → ℝ := fun x ↦ (α / sβ) * deriv g (sβ * x)
    have hf1 : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
      have hd := (hf.differentiable two_ne_zero (sβ * x)).hasDerivAt
      refine (((hd.neg.comp x ((hasDerivAt_id x).const_mul sβ))).const_mul
        (-α / β)).congr_deriv ?_
      dsimp [f₁']; rw [← hsq]; field_simp
    have hf1' : ∀ x, HasDerivAt f₁' (f₁'' x) x := fun x ↦ by
      have hd := (hf.differentiable_deriv_two (sβ * x)).hasDerivAt
      refine ((hd.comp x ((hasDerivAt_id x).const_mul sβ)).const_mul (α / sβ)).congr_deriv ?_
      dsimp [f₁'']; field_simp
    have hg1 : ∀ x, HasDerivAt g₁ (g₁' x) x := fun x ↦ by
      have hd := (hg.differentiable one_ne_zero (sβ * x)).hasDerivAt
      refine (((hd.neg.comp x ((hasDerivAt_id x).const_mul sβ))).const_mul
        (-α / β)).congr_deriv ?_
      dsimp [g₁']; rw [← hsq]; field_simp
    have hf1''c : Continuous f₁'' := continuous_const.mul
      ((((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous_deriv_one).comp
        (continuous_const.mul continuous_id))
    have hg1'c : Continuous g₁' := continuous_const.mul
      ((hg.continuous_deriv_one).comp (continuous_const.mul continuous_id))
    obtain ⟨T, hT, u₁, hu₁⟩ := cb2_cb1_normalized
      (A₁ := |α / sβ| * A₁) (A₂ := |α| * A₂) (B₀ := |α / β| * B₀) (B₁ := |α / sβ| * B₁)
      hf1 hf1' hg1 hf1''c hg1'c
      (fun x ↦ by
        simpa [f₁', abs_mul] using mul_le_mul_of_nonneg_left (hf'b _) (abs_nonneg _))
      (fun x ↦ by
        simpa [f₁'', abs_mul] using mul_le_mul_of_nonneg_left (hf''b _) (abs_nonneg _))
      (fun x ↦ by
        simpa [g₁, abs_mul, neg_div, abs_neg] using
          mul_le_mul_of_nonneg_left (hgb _) (abs_nonneg _))
      (fun x ↦ by
        simpa [g₁', abs_mul] using mul_le_mul_of_nonneg_left (hg'b _) (abs_nonneg _))
    have hu_neg : IsCosmologicalWaveSolBefore (-α) β T (-f) (-g) (unscaleNormalizedWave (-α) β u₁)
      := by
      rw [← isCosmologicalWaveSolBefore_rescale_iff hpos hβ,
        rescaleCosmologicalWave_unscaleNormalizedWave hpos.ne' hβ]
      simpa [f₁, g₁] using hu₁
    refine ⟨T, hT, fun t y ↦ -unscaleNormalizedWave (-α) β u₁ t y, ?_⟩
    rcases isCosmologicalWaveSolBefore_iff.1 hu_neg with ⟨_, hc1, hc2, h0, hg0, hpde⟩
    refine isCosmologicalWaveSolBefore_iff.2 ⟨hT, hc1.neg, hc2.neg, fun x ↦ by rw [h0 x]; simp,
      fun x ↦ by convert (hg0 x).neg using 1; simp, fun t ht x ↦ ?_⟩
    have hp := hpde t ht x
    have h_neg1 : (fun r ↦ -unscaleNormalizedWave (-α) β u₁ r x) =
        -(fun r ↦ unscaleNormalizedWave (-α) β u₁ r x) := rfl
    have h_neg2 : (fun y ↦ -unscaleNormalizedWave (-α) β u₁ t y) =
        -(unscaleNormalizedWave (-α) β u₁ t) := rfl
    rw [h_neg1, deriv.neg',
      show (fun s ↦ -deriv (fun r ↦ unscaleNormalizedWave (-α) β u₁ r x) s) =
        -(fun s ↦ deriv (fun r ↦ unscaleNormalizedWave (-α) β u₁ r x) s) from rfl,
      deriv.neg, h_neg2, deriv.neg',
      show (fun x ↦ -deriv (unscaleNormalizedWave (-α) β u₁ t) x) =
        -deriv (unscaleNormalizedWave (-α) β u₁ t) from rfl,
      deriv.neg, Pi.neg_apply, neg_sq]
    linarith
  · let fs : ℝ → ℝ := fun x ↦ f (sβ * x); let gs : ℝ → ℝ := fun x ↦ g (sβ * x)
    have hfs : ContDiff ℝ 2 fs := hf.comp (contDiff_const.mul contDiff_id)
    have hgs : ContDiff ℝ 1 gs := hg.comp (contDiff_const.mul contDiff_id)
    let u : ℝ → ℝ → ℝ := fun t y ↦ dAlembert fs gs t (y / sβ)
    have hc_da := TauCeti.PDE.contDiff_dAlembert hfs hgs
    have hc_u : ContDiff ℝ 2 (uncurry u) :=
      hc_da.comp (contDiff_fst.prodMk (contDiff_snd.div_const sβ))
    refine ⟨1, zero_lt_one, u, isCosmologicalWaveSolBefore_iff.2 ⟨zero_lt_one,
      (hc_u.of_le one_le_two).contDiffOn, hc_u.contDiffOn,
      fun x ↦ by simp [u, fs, mul_div_cancel₀ x hs], fun x ↦ ?_, fun t _ x ↦ ?_⟩⟩
    · have hd := (hasDerivAt_dAlembert_time (hfs.of_le one_le_two).differentiable_one
        hgs.continuous 0 (x / sβ)).hasDerivWithinAt (s := Ici 0)
      refine hd.congr_deriv (by simp [gs, mul_div_cancel₀ x hs]; ring)
    · have hd_da := TauCeti.PDE.deriv_deriv_dAlembert hfs hgs t (x / sβ)
      have hc_da2 := TauCeti.PDE.contDiff_dAlembert hfs hgs
      have hd_s1 : ∀ y, HasDerivAt (u t) ((1 / sβ) * deriv (dAlembert fs gs t) (y / sβ)) y :=
        fun y ↦ (((hc_da2.comp (contDiff_const.prodMk contDiff_id)).differentiable
          two_ne_zero (y / sβ)).hasDerivAt.comp y ((hasDerivAt_id y).div_const sβ)).congr_deriv
          (by dsimp [Function.comp_def, uncurry, id_eq]; ring)
      have hsp1 : deriv (u t) = fun y ↦ (1 / sβ) * deriv (dAlembert fs gs t) (y / sβ) :=
        funext fun y ↦ (hd_s1 y).deriv
      have hd_s2 : HasDerivAt (fun y ↦ (1 / sβ) * deriv (dAlembert fs gs t) (y / sβ))
          ((1 / β) * deriv (deriv (dAlembert fs gs t)) (x / sβ)) x :=
        ((((hc_da2.comp (contDiff_const.prodMk contDiff_id)).differentiable_deriv_two
          (x / sβ)).hasDerivAt.comp x ((hasDerivAt_id x).div_const sβ)).const_mul
          (1 / sβ)).congr_deriv (by
            dsimp [Function.comp_def, uncurry, id_eq]; rw [← hsq]; field_simp)
      have hsp2 : deriv (deriv (u t)) x =
          (1 / β) * deriv (deriv (dAlembert fs gs t)) (x / sβ) := by
        rw [hsp1]; exact hd_s2.deriv
      rw [hsp2, show (fun r ↦ u r x) = fun r ↦ dAlembert fs gs r (x / sβ) from rfl, hd_da,
        zero_mul, zero_add]
      field_simp
  · let f₁ : ℝ → ℝ := fun x ↦ (α / β) * f (sβ * x)
    let f₁' : ℝ → ℝ := fun x ↦ (α / sβ) * deriv f (sβ * x)
    let f₁'' : ℝ → ℝ := fun x ↦ α * deriv (deriv f) (sβ * x)
    let g₁ : ℝ → ℝ := fun x ↦ (α / β) * g (sβ * x)
    let g₁' : ℝ → ℝ := fun x ↦ (α / sβ) * deriv g (sβ * x)
    have hf1 : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
      have hd := (hf.differentiable two_ne_zero (sβ * x)).hasDerivAt
      refine ((hd.comp x ((hasDerivAt_id x).const_mul sβ)).const_mul (α / β)).congr_deriv ?_
      dsimp [f₁']; rw [← hsq]; field_simp
    have hf1' : ∀ x, HasDerivAt f₁' (f₁'' x) x := fun x ↦ by
      have hd := (hf.differentiable_deriv_two (sβ * x)).hasDerivAt
      refine ((hd.comp x ((hasDerivAt_id x).const_mul sβ)).const_mul (α / sβ)).congr_deriv ?_
      dsimp [f₁'']; field_simp
    have hg1 : ∀ x, HasDerivAt g₁ (g₁' x) x := fun x ↦ by
      have hd := (hg.differentiable one_ne_zero (sβ * x)).hasDerivAt
      refine ((hd.comp x ((hasDerivAt_id x).const_mul sβ)).const_mul (α / β)).congr_deriv ?_
      dsimp [g₁']; rw [← hsq]; field_simp
    have hf1''c : Continuous f₁'' := continuous_const.mul
      ((((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous_deriv_one).comp
        (continuous_const.mul continuous_id))
    have hg1'c : Continuous g₁' := continuous_const.mul
      ((hg.continuous_deriv_one).comp (continuous_const.mul continuous_id))
    obtain ⟨T, hT, u₁, hu₁⟩ := cb2_cb1_normalized
      (A₁ := |α / sβ| * A₁) (A₂ := |α| * A₂) (B₀ := |α / β| * B₀) (B₁ := |α / sβ| * B₁)
      hf1 hf1' hg1 hf1''c hg1'c
      (fun x ↦ by
        simpa [f₁', abs_mul] using mul_le_mul_of_nonneg_left (hf'b _) (abs_nonneg _))
      (fun x ↦ by
        simpa [f₁'', abs_mul] using mul_le_mul_of_nonneg_left (hf''b _) (abs_nonneg _))
      (fun x ↦ by
        simpa [g₁, abs_mul] using mul_le_mul_of_nonneg_left (hgb _) (abs_nonneg _))
      (fun x ↦ by
        simpa [g₁', abs_mul] using mul_le_mul_of_nonneg_left (hg'b _) (abs_nonneg _))
    refine ⟨T, hT, unscaleNormalizedWave α β u₁, ?_⟩
    rw [← isCosmologicalWaveSolBefore_rescale_iff hα_pos hβ,
      rescaleCosmologicalWave_unscaleNormalizedWave hα_pos.ne' hβ]
    exact hu₁

end ClassicalUpgrade

end Papers.arxiv_2205_01055

end

end
