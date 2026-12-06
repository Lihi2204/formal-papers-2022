module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08281.FirstOrderSuperEpoch

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Counterexamples for Section 3.2 First-Order Bounds

This module constructs explicit 1D smooth strongly convex instances satisfying all standing,
mixture-dominance, smoothness, location-scale, and finite-variance assumptions of
`arXiv:2204.08281v1`, witnessing discrepancies in the printed bounds of Lemma 3, Theorem 2, and
Corollary 2, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.exists_counterexample_lemma_bounded_gradient`: standing-assumption-
  compliant 1D counterexample to the printed gradient-bias bound of Lemma 3.
- `Papers.arxiv_2204_08281.exists_counterexample_thm_fo_convergence`: standing-assumption-
  compliant 1D counterexample to the printed one-epoch contraction of Theorem 2.
- `Papers.arxiv_2204_08281.exists_counterexample_cor_main_fo`,
  `Papers.arxiv_2204_08281.exists_counterexample_stepDecay_recursion`: standing-assumption-
  compliant 1D Algorithm 2 counterexample and exact step-decay recursion counterexample to the
  printed super-epoch count `K` of Corollary 2.

## Source correspondence

- Section 3.2 & Appendix C (`results_empirical.tex:92–99`, `120–138`,
  `2022aaai_final.tex:460–568`): counterexamples to the unamended statements of Lemma 3,
  Theorem 2, and Corollary 2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Optimization.FirstOrder ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

section Counterexamples

/-! ### 5. 1D smooth strongly convex family for Lemma 3 / Theorem 2 / Corollary 2 counterexamples -/

private noncomputable def foCePsi (t : ℝ) : ℝ := Real.log (Real.cosh t)

private lemma contDiff_foCePsi (n : WithTop ℕ∞) : ContDiff ℝ n foCePsi :=
  Real.contDiff_cosh.log fun t ↦ (Real.cosh_pos t).ne'

private lemma hasDerivAt_foCePsi (t : ℝ) : HasDerivAt foCePsi (Real.tanh t) t := by
  have hlog : HasDerivAt foCePsi (Real.sinh t / Real.cosh t) t :=
    (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at hlog

private lemma abs_tanh_le_one_fo (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
    div_le_one (Real.cosh_pos t)]
  have hsq : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos (Real.cosh_pos t)] using Real.sqrt_le_sqrt hsq

private lemma hasDerivAt_tanh_fo (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have heq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  linear_combination -(Real.cosh_sq_sub_sinh_sq t) / Real.cosh t ^ 2

private lemma hasDerivAt_sech_sq_fo (t : ℝ) :
    HasDerivAt (fun s ↦ 1 / Real.cosh s ^ 2) (-2 * Real.tanh t / Real.cosh t ^ 2) t := by
  have hpow : HasDerivAt (fun s ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
    have hm := (Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_cosh t)
    have hfun : Real.cosh * Real.cosh = fun s ↦ Real.cosh s ^ 2 := by ext s; simp [sq]
    rw [hfun] at hm
    exact hm.congr_deriv (by ring)
  convert (hasDerivAt_const t (1 : ℝ)).div hpow (pow_ne_zero 2 (Real.cosh_pos t).ne') using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  ring

private lemma abs_deriv_sech_sq_le_fo (t : ℝ) :
    |-2 * Real.tanh t / Real.cosh t ^ 2| ≤ 1 := by
  have h1 := abs_tanh_le_one_fo t
  have hch : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hch2 : 1 ≤ Real.cosh t ^ 2 := by nlinarith
  have hsq : (-2 * Real.tanh t / Real.cosh t ^ 2) ^ 2 ≤ 1 ^ 2 := by
    set u := Real.tanh t ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by
      have h2 : |Real.tanh t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, one_pow] at h2
    have hsech : 1 / Real.cosh t ^ 2 = 1 - u := by
      have hrt : Real.tanh t = Real.sinh t / Real.cosh t := Real.tanh_eq_sinh_div_cosh t
      dsimp [u]
      rw [hrt, div_pow, eq_sub_iff_add_eq, ← add_div,
        div_eq_iff (pow_ne_zero 2 (Real.cosh_pos t).ne')]
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hlhs : (-2 * Real.tanh t / Real.cosh t ^ 2) ^ 2 = 4 * u * (1 - u) ^ 2 := by
      have hrewrite : -2 * Real.tanh t / Real.cosh t ^ 2 =
          (-2 * Real.tanh t) * (1 / Real.cosh t ^ 2) := by ring
      rw [hrewrite, mul_pow, hsech]; dsimp [u]; ring
    rw [hlhs]
    have hfac : (16 : ℝ) / 27 - 4 * u * (1 - u) ^ 2 =
        (4 / 27) * (3 * u - 1) ^ 2 * (4 - 3 * u) := by ring
    have hpos : 0 ≤ (4 / 27) * (3 * u - 1) ^ 2 * (4 - 3 * u) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)
    linarith
  have hrt := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs] using hrt

private lemma abs_tanh_sub_le_fo (t₁ t₂ : ℝ) : |Real.tanh t₁ - Real.tanh t₂| ≤ |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_tanh_fo t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh t]) (by positivity))
    (mem_univ t₂) (mem_univ t₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_sech_sq_sub_le_fo (t₁ t₂ : ℝ) :
    |1 / Real.cosh t₁ ^ 2 - 1 / Real.cosh t₂ ^ 2| ≤ |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_sech_sq_fo t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_sech_sq_le_fo t)
    (mem_univ t₂) (mem_univ t₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma cosh_le_100_div_99_fo {t : ℝ} (ht : |t| ≤ (1 : ℝ) / 100) :
    Real.cosh t ≤ (100 : ℝ) / 99 := by
  have habs := abs_le.mp ht
  have hexp1 : Real.exp t ≤ (100 : ℝ) / 99 := by
    have h1 : 1 - t ≤ Real.exp (-t) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
    have hpos : (99 : ℝ) / 100 ≤ 1 - t := by linarith
    rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
    have hle := inv_anti₀ (by positivity : (0 : ℝ) < 99 / 100) (hpos.trans h1)
    norm_num at hle; exact hle
  have hexp2 : Real.exp (-t) ≤ (100 : ℝ) / 99 := by
    have h1 : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
    have hpos : (99 : ℝ) / 100 ≤ 1 + t := by linarith
    rw [Real.exp_neg]
    have hle := inv_anti₀ (by positivity : (0 : ℝ) < 99 / 100) (hpos.trans h1)
    norm_num at hle; exact hle
  rw [Real.cosh_eq]; linarith

private def foCeX : Set ℝ := Set.Icc (-(1 : ℝ) / 25000) ((1 : ℝ) / 25000)

private noncomputable def foCeLoss (x z : ℝ) : ℝ :=
  (2 : ℝ) / 125 * foCePsi (250 * x) - (9 : ℝ) / 100 * x + 9 * z

private noncomputable def foCeA : ℝ →L[ℝ] ℝ := (1 / 100 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def foCeD (x : ℝ) : Measure ℝ := Measure.dirac ((1 / 100 : ℝ) * x)

private lemma foCeA_apply (x : ℝ) : foCeA x = (1 / 100 : ℝ) * x := rfl

private lemma foCeA_adjoint_apply (z : ℝ) : foCeA.adjoint z = (1 / 100 : ℝ) * z := by
  have h1 : ⟪foCeA.adjoint z, (1 : ℝ)⟫_ℝ = ⟪z, foCeA 1⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left foCeA 1 z
  simpa [foCeA_apply, RCLike.inner_apply, conj_trivial] using h1

private lemma norm_foCeA : ‖foCeA‖ = (1 / 100 : ℝ) := by
  rw [foCeA, norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]
  norm_num

private lemma foCeX_isDecisionSet : IsDecisionSet foCeX (1 / 25000) (1 / 25000) := by
  rw [isDecisionSet_iff]
  refine ⟨isClosed_Icc, convex_Icc _ _, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    simp only [foCeX, Set.mem_Icc] at hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma foCeLoss_gradX (x z : ℝ) :
    HasDerivAt (fun x' ↦ foCeLoss x' z) (4 * Real.tanh (250 * x) - 9 / 100) x := by
  have h1 : HasDerivAt (fun x' ↦ (2 : ℝ) / 125 * foCePsi (250 * x'))
      ((2 : ℝ) / 125 * (Real.tanh (250 * x) * 250)) x := by
    have hmul : HasDerivAt (fun x' : ℝ ↦ 250 * x') 250 x := by
      simpa using (hasDerivAt_id x).const_mul 250
    have hcomp := (hasDerivAt_foCePsi (250 * x)).comp x hmul
    exact (hcomp.const_mul ((2 : ℝ) / 125)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x' ↦ -(9 : ℝ) / 100 * x' + 9 * z) (-(9 : ℝ) / 100) x := by
    simpa using ((hasDerivAt_id x).const_mul (-(9 : ℝ) / 100)).add_const (9 * z)
  have hsum := h1.add h2
  have heq : ((fun x' ↦ (2 : ℝ) / 125 * foCePsi (250 * x')) +
      fun x' ↦ -(9 : ℝ) / 100 * x' + 9 * z) = fun x' ↦ foCeLoss x' z := by
    ext x'; simp only [Pi.add_apply, foCeLoss]; ring
  rw [heq] at hsum
  exact hsum.congr_deriv (by ring)

private lemma foCeLoss_gradZ (x z : ℝ) :
    HasDerivAt (fun z' ↦ foCeLoss x z') 9 z := by
  have heq : (fun z' ↦ foCeLoss x z') =
      fun z' ↦ ((2 : ℝ) / 125 * foCePsi (250 * x) - (9 : ℝ) / 100 * x) + 9 * z' := by
    ext z'; simp only [foCeLoss]
  rw [heq]
  have hz : HasDerivAt (fun z' : ℝ ↦ 9 * z') 9 z := by
    simpa using (hasDerivAt_id z).const_mul 9
  exact hz.const_add _

private lemma foCeLoss_contDiff : ContDiff ℝ 2 (jointLoss foCeLoss) := by
  have heq : jointLoss foCeLoss = fun p : WithLp 2 (ℝ × ℝ) ↦
      (2 : ℝ) / 125 * foCePsi (250 * p.fst) - (9 : ℝ) / 100 * p.fst + 9 * p.snd := by
    ext p; simp [jointLoss_def, foCeLoss]
  rw [heq]
  have hfst : ContDiff ℝ 2 (fun p : WithLp 2 (ℝ × ℝ) ↦ p.fst) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ 2 (fun p : WithLp 2 (ℝ × ℝ) ↦ p.snd) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff
  exact ((contDiff_const.mul ((contDiff_foCePsi 2).comp (contDiff_const.mul hfst))).sub
    (contDiff_const.mul hfst)).add (contDiff_const.mul hsnd)

private lemma foCeLoss_gradient (x z : ℝ) :
    gradient (jointLoss foCeLoss) (WithLp.toLp 2 (x, z)) =
      WithLp.toLp 2 (4 * Real.tanh (250 * x) - 9 / 100, (9 : ℝ)) := by
  have hd : Differentiable ℝ (jointLoss foCeLoss) := foCeLoss_contDiff.differentiable (by decide)
  rw [gradient_jointLoss_eq (hd _)]
  have hgx : gradX foCeLoss x z = 4 * Real.tanh (250 * x) - 9 / 100 := by
    rw [gradX_def]; simpa using (foCeLoss_gradX x z).hasGradientAt.gradient
  have hgz : gradZ foCeLoss x z = 9 := by
    rw [gradZ_def]; simpa using (foCeLoss_gradZ x z).hasGradientAt.gradient
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hgx]) (by simp [hgz]))

private lemma foCe_standing : StandingAssumptions foCeX foCeLoss foCeD 10 1000 980 (1 / 100) := by
  have hgrad_norm : ∀ p : WithLp 2 (ℝ × ℝ), ‖gradient (jointLoss foCeLoss) p‖ ≤ 10 := by
    intro p
    rcases p with ⟨x, z⟩
    rw [foCeLoss_gradient x z, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    have ht : |Real.tanh (250 * x)| ≤ 1 := abs_tanh_le_one_fo (250 * x)
    have hmul4 : |4 * Real.tanh (250 * x)| ≤ 4 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have ht1 : |4 * Real.tanh (250 * x) - 9 / 100| ≤ 41 / 10 := by
      have h2 := abs_sub_le (4 * Real.tanh (250 * x)) 0 (9 / 100)
      have h3 : |(0 : ℝ) - 9 / 100| = 9 / 100 := by norm_num
      have h4 : |4 * Real.tanh (250 * x) - 0| ≤ 4 := by simpa using hmul4
      linarith
    have hsq : (4 * Real.tanh (250 * x) - 9 / 100) ^ 2 ≤ (41 / 10 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) ht1 2
      rwa [sq_abs] at h
    have hlt : (4 * Real.tanh (250 * x) - 9 / 100) ^ 2 + 9 ^ 2 ≤ (10 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt ((4 * Real.tanh (250 * x) - 9 / 100) ^ 2 + 9 ^ 2) ≤
          Real.sqrt ((10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hlt
      _ = 10 := by rw [Real.sqrt_sq (by norm_num)]
  have hlip : ∀ p₁ p₂ : WithLp 2 (ℝ × ℝ), |jointLoss foCeLoss p₁ - jointLoss foCeLoss p₂| ≤
      10 * ‖p₁ - p₂‖ := by
    intro p₁ p₂
    have hf := fun p : WithLp 2 (ℝ × ℝ) ↦
      ((foCeLoss_contDiff.differentiable (by decide) p).hasGradientAt).hasFDerivAt
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ ↦ (hf p).hasFDerivWithinAt)
      (fun p _ ↦ by
        rw [LinearIsometryEquiv.norm_map]; exact hgrad_norm p)
      (mem_univ p₂) (mem_univ p₁)
    simpa only [Real.norm_eq_abs] using hmv
  have hgrad_lip : ∀ p₁ p₂ : WithLp 2 (ℝ × ℝ),
      ‖gradient (jointLoss foCeLoss) p₁ - gradient (jointLoss foCeLoss) p₂‖ ≤
        1000 * ‖p₁ - p₂‖ := by
    intro p₁ p₂
    rcases p₁ with ⟨x₁, z₁⟩; rcases p₂ with ⟨x₂, z₂⟩
    rw [foCeLoss_gradient x₁ z₁, foCeLoss_gradient x₂ z₂]
    have hdiff : WithLp.toLp 2 (4 * Real.tanh (250 * x₁) - 9 / 100, (9 : ℝ)) -
        WithLp.toLp 2 (4 * Real.tanh (250 * x₂) - 9 / 100, (9 : ℝ)) =
        WithLp.toLp 2 (4 * (Real.tanh (250 * x₁) - Real.tanh (250 * x₂)), (0 : ℝ)) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp))
    rw [hdiff, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
    have htan := abs_tanh_sub_le_fo (250 * x₁) (250 * x₂)
    have hmul : |250 * x₁ - 250 * x₂| = 250 * |x₁ - x₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    have hnx : |x₁ - x₂| ≤ ‖WithLp.toLp 2 (x₁, z₁) - WithLp.toLp 2 (x₂, z₂)‖ := by
      have hsq : |x₁ - x₂| ^ 2 ≤ ‖WithLp.toLp 2 (x₁, z₁) - WithLp.toLp 2 (x₂, z₂)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hrt := Real.sqrt_le_sqrt hsq
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using hrt
    nlinarith
  have hsc : ∀ z : ℝ, StrongConvexOn foCeX 980 (fun x ↦ foCeLoss x z) := by
    intro z
    refine strongConvexOn_of_deriv2_ge (convex_Icc _ _) (fun x _ ↦ foCeLoss_gradX x z)
      (g' := fun x ↦ 1000 / Real.cosh (250 * x) ^ 2) ?_ ?_
    · intro x _
      have hmul : HasDerivAt (fun x' : ℝ ↦ 250 * x') 250 x := by
        simpa using (hasDerivAt_id x).const_mul 250
      have hcomp := (hasDerivAt_tanh_fo (250 * x)).comp x hmul
      exact ((hcomp.const_mul 4).sub_const (9 / 100)).congr_deriv (by ring)
    · intro x hx
      simp only [Set.mem_Icc] at hx
      have hc_abs : |250 * x| ≤ 1 / 100 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        have hax : |x| ≤ 1 / 25000 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hch := cosh_le_100_div_99_fo hc_abs
      have hsech : (99 / 100 : ℝ) ^ 2 ≤ 1 / Real.cosh (250 * x) ^ 2 := by
        rw [le_div_iff₀ (pow_pos (Real.cosh_pos (250 * x)) 2)]
        have hc2 : Real.cosh (250 * x) ^ 2 ≤ (100 / 99 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos (250 * x)).le hch 2
        nlinarith
      calc (980 : ℝ) ≤ 1000 * (99 / 100 : ℝ) ^ 2 := by norm_num
        _ ≤ 1000 * (1 / Real.cosh (250 * x) ^ 2) := by gcongr
        _ = 1000 / Real.cosh (250 * x) ^ 2 := by ring
  have hDprob : ∀ x : ℝ, IsFiniteFirstMomentProb (foCeD x) := fun x ↦
    isFiniteFirstMomentProb_dirac ((1 / 100 : ℝ) * x)
  have hDw1 : ∀ x ∈ foCeX, ∀ x' ∈ foCeX,
      wasserstein1 (foCeD x) (foCeD x') ≤ (1 / 100 : ℝ) * ‖x - x'‖ := by
    intro x _ x' _
    rw [foCeD, foCeD, wasserstein1_dirac_dirac, Real.dist_eq, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_pos (by norm_num)]
  rw [standingAssumptions_iff]
  exact ⟨foCeLoss_contDiff.of_le (by decide), ⟨by norm_num, hlip⟩, ⟨by norm_num, hgrad_lip⟩,
    ⟨by norm_num, hsc⟩, ⟨by norm_num, hDprob, hDw1⟩⟩

private lemma foCe_isLocationScale : IsLocationScaleFamily foCeD (Measure.dirac 0) foCeA := by
  rw [isLocationScaleFamily_iff]
  refine ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 0, fun x ↦ ?_⟩
  have hm : Measurable (fun ζ : ℝ ↦ ζ + foCeA x) := measurable_id.add_const (foCeA x)
  rw [foCeD, Measure.map_dirac' hm, zero_add, foCeA_apply]

private lemma foCe_isMixtureDominant : IsMixtureDominant foCeX foCeLoss foCeD := by
  rw [isMixtureDominant_iff_linear
    (fun x _ y _ ↦ foCe_standing.integrable_loss x (foCe_standing.prob_D y))]
  intro x _ v _ w _ s _ _
  simp only [foCeD, integral_dirac, foCeLoss]
  have hlin : (1 / 100 : ℝ) * (s * v + (1 - s) * w) =
      s * ((1 / 100 : ℝ) * v) + (1 - s) * ((1 / 100 : ℝ) * w) := by ring
  simp only [smul_eq_mul, hlin]
  apply le_of_eq
  ring

private lemma foCe_performativeRisk (x : ℝ) :
    performativeRisk foCeLoss foCeD x = (2 : ℝ) / 125 * foCePsi (250 * x) := by
  simp only [performativeRisk_def, foCeD, integral_dirac, foCeLoss]
  ring

private lemma foCe_isSmoothPerformativeRisk :
    IsSmoothPerformativeRisk foCeLoss foCeD (10001 / 10) 250000 := by
  have heq : performativeRisk foCeLoss foCeD = fun x ↦ (2 : ℝ) / 125 * foCePsi (250 * x) :=
    funext foCe_performativeRisk
  have hcont : ContDiff ℝ 2 (performativeRisk foCeLoss foCeD) := by
    rw [heq]
    exact contDiff_const.mul ((contDiff_foCePsi 2).comp (contDiff_const.mul contDiff_id))
  have hderiv : ∀ x : ℝ,
      HasDerivAt (performativeRisk foCeLoss foCeD) (4 * Real.tanh (250 * x)) x := by
    intro x
    rw [heq]
    have hmul : HasDerivAt (fun x' : ℝ ↦ 250 * x') 250 x := by
      simpa using (hasDerivAt_id x).const_mul 250
    have hcomp := (hasDerivAt_foCePsi (250 * x)).comp x hmul
    exact (hcomp.const_mul ((2 : ℝ) / 125)).congr_deriv (by ring)
  have hgrad : ∀ x : ℝ, gradient (performativeRisk foCeLoss foCeD) x = 4 * Real.tanh (250 * x) := by
    intro x
    exact (hderiv x).hasGradientAt.gradient
  have hgrad_deriv : ∀ x : ℝ, HasDerivAt (gradient (performativeRisk foCeLoss foCeD))
      (1000 / Real.cosh (250 * x) ^ 2) x := by
    intro x
    have hfun : gradient (performativeRisk foCeLoss foCeD) = fun t ↦ 4 * Real.tanh (250 * t) :=
      funext hgrad
    rw [hfun]
    have hmul : HasDerivAt (fun x' : ℝ ↦ 250 * x') 250 x := by
      simpa using (hasDerivAt_id x).const_mul 250
    have hcomp := (hasDerivAt_tanh_fo (250 * x)).comp x hmul
    exact (hcomp.const_mul 4).congr_deriv (by ring)
  have hG : ∀ x y : ℝ,
      ‖gradient (performativeRisk foCeLoss foCeD) x -
        gradient (performativeRisk foCeLoss foCeD) y‖ ≤ (10001 / 10 : ℝ) * ‖x - y‖ := by
    intro x y
    rw [hgrad x, hgrad y, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num)]
    have h1 := abs_tanh_sub_le_fo (250 * x) (250 * y)
    have h2 : |250 * x - 250 * y| = 250 * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    nlinarith [abs_nonneg (x - y)]
  have hH : ∀ x y : ℝ,
      ‖fderiv ℝ (gradient (performativeRisk foCeLoss foCeD)) x -
        fderiv ℝ (gradient (performativeRisk foCeLoss foCeD)) y‖ ≤ 250000 * ‖x - y‖ := by
    intro x y
    have hf (t : ℝ) : fderiv ℝ (gradient (performativeRisk foCeLoss foCeD)) t =
        (1000 / Real.cosh (250 * t) ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hgrad_deriv t).hasFDerivAt.fderiv]
      ext; simp [smul_eq_mul, mul_comm]
    rw [hf x, hf y, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hfac : 1000 / Real.cosh (250 * x) ^ 2 - 1000 / Real.cosh (250 * y) ^ 2 =
        1000 * (1 / Real.cosh (250 * x) ^ 2 - 1 / Real.cosh (250 * y) ^ 2) := by ring
    rw [hfac, abs_mul, abs_of_pos (by norm_num)]
    have hs := abs_sech_sq_sub_le_fo (250 * x) (250 * y)
    have h2 : |250 * x - 250 * y| = 250 * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    have hle : |1 / Real.cosh (250 * x) ^ 2 - 1 / Real.cosh (250 * y) ^ 2| ≤ 250 * |x - y| :=
      hs.trans_eq h2
    calc 1000 * |1 / Real.cosh (250 * x) ^ 2 - 1 / Real.cosh (250 * y) ^ 2|
        ≤ 1000 * (250 * |x - y|) := by gcongr
      _ = 250000 * |x - y| := by ring
  rw [isSmoothPerformativeRisk_iff]
  exact ⟨hcont, by norm_num, by norm_num, hG, hH⟩

private lemma foCe_performativeOpt : performativeOpt foCeX foCeLoss foCeD = 0 := by
  symm
  apply eq_performativeOpt_of_isPerformativelyOptimal foCeX_isDecisionSet foCe_standing
    foCe_isMixtureDominant (by norm_num)
  rw [isPerformativelyOptimal_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro x _
  change performativeRisk foCeLoss foCeD 0 ≤ performativeRisk foCeLoss foCeD x
  rw [foCe_performativeRisk 0, foCe_performativeRisk x]
  have h0 : foCePsi 0 = 0 := by simp [foCePsi]
  have hx : 0 ≤ foCePsi (250 * x) := Real.log_nonneg (Real.one_le_cosh _)
  rw [mul_zero, h0, mul_zero]; positivity

private lemma foCe_hasFiniteGradVariance {lam σ : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hσ : 0 < σ) (η : ℕ → ℝ) (n : ℕ → ℕ) (x₁ : ℝ) {p₀ : Measure ℝ}
    (hp₀ : IsFiniteFirstMomentProb p₀) :
    HasFiniteGradVariance foCeX lam foCeD foCeA foCeLoss η n x₁ p₀ σ := by
  refine hasFiniteGradVariance_of_uniform hlam₀ hlam₁ foCe_standing.prob_D η n x₁ hp₀ hσ
    fun p hp m x _ ↦ ?_
  have _ := hp.isProbabilityMeasure
  have hgx_const : ∀ z : ℝ, gradX foCeLoss x z = 4 * Real.tanh (250 * x) - 9 / 100 := fun z ↦ by
    rw [gradX_def]
    simpa using (foCeLoss_gradX x z).hasGradientAt.gradient
  have hgz_const : ∀ z : ℝ, gradZ foCeLoss x z = 9 := fun z ↦ by
    rw [gradZ_def]
    simpa using (foCeLoss_gradZ x z).hasGradientAt.gradient
  have hfg_const : ∀ z : ℝ, foGradEst lam m foCeA foCeLoss x z =
      4 * Real.tanh (250 * x) - 9 / 100 + (1 - lam ^ m) * ((1 / 100 : ℝ) * 9) := fun z ↦ by
    rw [foGradEst_def, hgx_const z, hgz_const z, foCeA_adjoint_apply]; rfl
  have hexp : foExpectedGrad lam m foCeA foCeLoss p x =
      4 * Real.tanh (250 * x) - 9 / 100 + (1 - lam ^ m) * ((1 / 100 : ℝ) * 9) := by
    rw [foExpectedGrad_def]
    simp only [hfg_const, integral_const, probReal_univ, one_smul]
  have hint0 : ∫ z, ‖foGradEst lam m foCeA foCeLoss x z -
      foExpectedGrad lam m foCeA foCeLoss p x‖ ^ 2 ∂p = 0 := by
    simp only [hfg_const, hexp, sub_self, norm_zero, sq, mul_zero, integral_zero]
  rw [hint0]
  exact sq_nonneg σ

theorem exists_counterexample_lemma_bounded_gradient :
    ∃ (X : Set ℝ) (r R : ℝ) (ℓ : ℝ → ℝ → ℝ) (D : ℝ → Measure ℝ) (P : Measure ℝ)
      (A : ℝ →L[ℝ] ℝ) (L β ξ γ G H σ lam η₁ : ℝ) (n : ℕ) (x₁ : ℝ) (p₀ : Measure ℝ),
      IsDecisionSet X r R ∧
      StandingAssumptions X ℓ D L β ξ γ ∧
      0 < ξ - 2 * γ * β ∧
      IsMixtureDominant X ℓ D ∧
      IsSmoothPerformativeRisk ℓ D G H ∧
      IsLocationScaleFamily D P A ∧
      HasFiniteGradVariance X lam D A ℓ (fun _ ↦ η₁) (fun _ ↦ n) x₁ p₀ σ ∧
      0 ≤ lam ∧ lam < 1 ∧ 0 < η₁ ∧ 1 ≤ n ∧ x₁ ∈ X ∧ IsFiniteFirstMomentProb p₀ ∧
      (let p₁ := transitionIter lam D n p₀ x₁
       let rhs := L * (lam ^ n * maxWasserstein1 X D p₀ +
         lam ^ n * γ * η₁ * L * (1 + ‖A‖) * lam / (1 - lam) ^ 2)
       rhs ^ 2 < ‖foExpectedGrad lam n A ℓ p₁ x₁ - gradient (performativeRisk ℓ D) x₁‖ ^ 2 ∧
       rhs ^ 2 <
         ‖gradient (foEpochRisk lam D n p₀ ℓ) x₁ - gradient (performativeRisk ℓ D) x₁‖ ^ 2) := by
  refine ⟨foCeX, 1 / 25000, 1 / 25000, foCeLoss, foCeD, Measure.dirac 0, foCeA,
    10, 1000, 980, 1 / 100, 10001 / 10, 250000, 1 / 50, 1 / 2, 1 / 2000, 1, 0, foCeD 0,
    foCeX_isDecisionSet, foCe_standing, by norm_num, foCe_isMixtureDominant,
    foCe_isSmoothPerformativeRisk, foCe_isLocationScale,
    foCe_hasFiniteGradVariance (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ 1 / 2000) (fun _ ↦ 1) 0 (foCe_standing.prob_D 0),
    by norm_num, by norm_num, by norm_num, le_rfl, ⟨by norm_num, by norm_num⟩,
    foCe_standing.prob_D 0, ?_⟩
  have hp0 : foCeD 0 = Measure.dirac 0 := by simp [foCeD]
  have hp1 : transitionIter (1 / 2) foCeD 1 (foCeD 0) 0 = Measure.dirac 0 := by
    have hfp := transitionIter_fixedPoint (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) foCeD 1 (0 : ℝ)
    exact hfp.trans hp0
  have hmaxW : maxWasserstein1 foCeX foCeD (foCeD 0) ≤ 1 / 2500000 := by
    rw [maxWasserstein1_def]
    refine csSup_le ⟨wasserstein1 (foCeD 0) (foCeD 0), 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [foCeX, Set.mem_Icc] at hx
    rw [hp0]
    change wasserstein1 (Measure.dirac 0) (Measure.dirac ((1 / 100 : ℝ) * x)) ≤ 1 / 2500000
    rw [wasserstein1_dirac_dirac, Real.dist_eq, zero_sub, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have hax : |x| ≤ 1 / 25000 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hWnn : 0 ≤ maxWasserstein1 foCeX foCeD (foCeD 0) := maxWasserstein1_nonneg _ _ _
  have hpr0 : gradient (performativeRisk foCeLoss foCeD) 0 = 0 := by
    have heq : performativeRisk foCeLoss foCeD = fun x ↦ (2 : ℝ) / 125 * foCePsi (250 * x) :=
      funext foCe_performativeRisk
    have hd : HasDerivAt (performativeRisk foCeLoss foCeD) 0 0 := by
      rw [heq]
      have hmul : HasDerivAt (fun x : ℝ ↦ 250 * x) 250 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 250
      have hc := (hasDerivAt_foCePsi (250 * 0)).comp (0 : ℝ) hmul
      simpa using (hc.const_mul ((2 : ℝ) / 125)).congr_deriv (by simp)
    exact hd.hasGradientAt.gradient
  have hgx0 : gradX foCeLoss 0 0 = -9 / 100 := by
    rw [gradX_def]
    have hg : gradient (fun x' ↦ foCeLoss x' 0) 0 = 4 * Real.tanh (250 * 0) - 9 / 100 :=
      (foCeLoss_gradX 0 0).hasGradientAt.gradient
    rw [hg]; norm_num
  have hgz0 : gradZ foCeLoss 0 0 = 9 := by
    rw [gradZ_def]
    simpa using (foCeLoss_gradZ 0 0).hasGradientAt.gradient
  have hfoE : foExpectedGrad (1 / 2) 1 foCeA foCeLoss (Measure.dirac 0) 0 = -9 / 200 := by
    rw [foExpectedGrad_def, integral_dirac]
    rw [foGradEst_def, hgx0, hgz0, foCeA_adjoint_apply]
    norm_num
  have hgradEp : gradient (foEpochRisk (1 / 2) foCeD 1 (foCeD 0) foCeLoss) 0 = -9 / 200 := by
    rw [gradient_foEpochRisk foCe_standing foCe_isLocationScale (by norm_num) (by norm_num) 1
      (foCe_standing.prob_D 0) 0, hp1, hp0, integral_dirac, integral_dirac,
      hgx0, hgz0, foCeA_adjoint_apply]
    norm_num
  have hrhs_le : (10 * ((1 / 2 : ℝ) ^ 1 * maxWasserstein1 foCeX foCeD (foCeD 0) +
      (1 / 2 : ℝ) ^ 1 * (1 / 100) * (1 / 2000) * 10 * (1 + ‖foCeA‖) * (1 / 2) /
        (1 - 1 / 2) ^ 2)) ≤ 1 / 100 := by
    rw [norm_foCeA]
    nlinarith
  have hrhs_nn : 0 ≤ 10 * ((1 / 2 : ℝ) ^ 1 * maxWasserstein1 foCeX foCeD (foCeD 0) +
      (1 / 2 : ℝ) ^ 1 * (1 / 100) * (1 / 2000) * 10 * (1 + ‖foCeA‖) * (1 / 2) /
        (1 - 1 / 2) ^ 2) := by
    rw [norm_foCeA]; positivity
  have hsq_lt : (1 / 100 : ℝ) ^ 2 < (-9 / 200 : ℝ) ^ 2 := by norm_num
  have hsq_rhs : (10 * ((1 / 2 : ℝ) ^ 1 * maxWasserstein1 foCeX foCeD (foCeD 0) +
      (1 / 2 : ℝ) ^ 1 * (1 / 100) * (1 / 2000) * 10 * (1 + ‖foCeA‖) * (1 / 2) /
        (1 - 1 / 2) ^ 2)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hrhs_nn hrhs_le 2
  dsimp only
  rw [hp1, hfoE, hgradEp, hpr0, sub_zero, Real.norm_eq_abs, sq_abs]
  exact ⟨hsq_rhs.trans_lt hsq_lt, hsq_rhs.trans_lt hsq_lt⟩


private lemma foCe_maxWasserstein1_le :
    maxWasserstein1 foCeX foCeD (foCeD 0) ≤ 1 / 2500000 := by
  have hp0 : foCeD 0 = Measure.dirac 0 := by simp [foCeD]
  rw [maxWasserstein1_def]
  refine csSup_le ⟨wasserstein1 (foCeD 0) (foCeD 0), 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [foCeX, Set.mem_Icc] at hx
  rw [hp0]
  change wasserstein1 (Measure.dirac 0) (Measure.dirac ((1 / 100 : ℝ) * x)) ≤ 1 / 2500000
  rw [wasserstein1_dirac_dirac, Real.dist_eq, zero_sub, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
  have hax : |x| ≤ 1 / 25000 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma foCe_gradX_zero : gradX foCeLoss 0 0 = -9 / 100 := by
  rw [gradX_def]
  have hg : gradient (fun x' ↦ foCeLoss x' 0) 0 = 4 * Real.tanh (250 * 0) - 9 / 100 :=
    (foCeLoss_gradX 0 0).hasGradientAt.gradient
  rw [hg]; norm_num

private lemma foCe_gradZ_zero : gradZ foCeLoss 0 0 = 9 := by
  rw [gradZ_def]
  simpa using (foCeLoss_gradZ 0 0).hasGradientAt.gradient

private lemma foCe_foGradEst_zero :
    foGradEst (1 / 2) 1 foCeA foCeLoss 0 0 = -9 / 200 := by
  rw [foGradEst_def, foCe_gradX_zero, foCe_gradZ_zero, foCeA_adjoint_apply]
  norm_num

private lemma foCe_oneStep_dirac_mse {η₀ : ℝ} (hη₀_nn : 0 ≤ η₀)
    (hη₀_ub : η₀ * (9 / 200) ≤ 1 / 25000) :
    (∫ ω, ‖foIter foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCeD 0) 1 ω -
          performativeOpt foCeX foCeLoss foCeD‖ ^ 2
        ∂foPathLaw foCeX foCeX_isDecisionSet.nonempty foCeX_isDecisionSet.isClosed
          foCeX_isDecisionSet.convex foCeLoss foCeD 10 1000 980 (1 / 100) foCe_standing
          (measurable_D_of_isLocationScaleFamily foCe_isLocationScale) (1 / 2)
          (by norm_num) (by norm_num) foCeA (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCeD 0) 1) =
      (9 / 200 * η₀) ^ 2 := by
  have hDmeas := measurable_D_of_isLocationScaleFamily foCe_isLocationScale
  have hp0 : foCeD 0 = Measure.dirac 0 := by simp [foCeD]
  rw [foCe_performativeOpt]
  have hint1 := integrable_norm_foIter_sub_sq foCeX_isDecisionSet foCe_standing hDmeas
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) foCeA
    (fun _ ↦ η₀) (fun _ ↦ 1) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ foCeX)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ foCeX) (foCe_standing.prob_D 0) (0 + 1)
  have hsucc := integral_foPathLaw_succ foCeX_isDecisionSet.nonempty foCeX_isDecisionSet.isClosed
    foCeX_isDecisionSet.convex foCe_standing hDmeas (by norm_num) (by norm_num) foCeA
    (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCe_standing.prob_D 0) 0 hint1
  change ∫ ω, ‖foIter foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCeD 0)
      (0 + 1) ω - 0‖ ^ 2 ∂foPathLaw foCeX foCeX_isDecisionSet.nonempty
      foCeX_isDecisionSet.isClosed foCeX_isDecisionSet.convex foCeLoss foCeD 10 1000 980
      (1 / 100) foCe_standing hDmeas (1 / 2) (by norm_num) (by norm_num) foCeA (fun _ ↦ η₀)
      (fun _ ↦ 1) 0 (foCeD 0) (0 + 1) = _
  rw [hsucc]
  have hdir0 : ∀ ω₀ : foHistSpace ℝ 0,
      foNextDist foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ η₀) (fun _ ↦ 1) 0
        (foCeD 0) 0 ω₀ = Measure.dirac 0 := by
    intro ω₀
    rw [foNextDist_def, foIter_zero]
    have hfp := transitionIter_fixedPoint (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) foCeD 1 (0 : ℝ)
    exact hfp.trans hp0
  have hmem : (0 - η₀ • (-9 / 200 : ℝ)) ∈ foCeX := by
    simp only [foCeX, Set.mem_Icc, smul_eq_mul]
    constructor <;> linarith
  have hproj : projSet foCeX (0 - η₀ • (-9 / 200 : ℝ)) = 9 / 200 * η₀ := by
    rw [projSet_eq_self_of_mem hmem]
    simp only [smul_eq_mul]; ring
  have hpt : (fun ω₀ : foHistSpace ℝ 0 ↦ ∫ z, ‖foIter foCeX (1 / 2) foCeD foCeA foCeLoss
      (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCeD 0) (0 + 1) (ω₀, z) - 0‖ ^ 2
        ∂foNextDist foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ η₀) (fun _ ↦ 1) 0
          (foCeD 0) 0 ω₀) = fun _ ↦ (9 / 200 * η₀) ^ 2 := by
    ext ω₀
    rw [hdir0 ω₀, integral_dirac]
    simp only [foIter_succ, foIter_zero, sub_zero, foCe_foGradEst_zero, hproj, Real.norm_eq_abs,
      sq_abs]
  have _ := isProbabilityMeasure_foPathLaw foCeX_isDecisionSet.nonempty
    foCeX_isDecisionSet.isClosed foCeX_isDecisionSet.convex foCe_standing hDmeas
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) foCeA
    (fun _ ↦ η₀) (fun _ ↦ 1) 0 (foCe_standing.prob_D 0) 0
  rw [hpt, integral_const, probReal_univ, one_smul]

/-- **Counterexample to printed Theorem 2 (`thm:fo_convergence`)**:
on the 1D smooth strongly convex instance `foCeX`, `foCeLoss`, `foCeD`, `foCeA`, all standing,
mixture-dominance, smoothness, location-scale, and finite-variance assumptions hold, together
with `0 < η ≤ α / (2 G^2)` and Theorem 2's printed logarithmic epoch-length bound for `n = 1`,
yet at `T = 0` (`x₁ = 0 = x*`, `p₀ = D(0)`), the one-epoch MSE strictly exceeds the printed RHS
`(1 / (1 + η α)) E‖x₁ - x*‖^2 + 4 η^2 σ^2 / (1 + η α)`. -/
theorem exists_counterexample_thm_fo_convergence :
    ∃ (X : Set ℝ) (r R : ℝ) (ℓ : ℝ → ℝ → ℝ) (D : ℝ → Measure ℝ) (P : Measure ℝ)
      (A : ℝ →L[ℝ] ℝ) (L β ξ γ G H σ lam η_c : ℝ) (n_c T : ℕ) (x₁ : ℝ) (p₀ : Measure ℝ)
      (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
      (_ : 0 < ξ - 2 * γ * β) (_ : IsMixtureDominant X ℓ D)
      (_ : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
      (_ : HasFiniteGradVariance X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ σ)
      (hlam₀ : 0 < lam) (hlam₁ : lam < 1),
      0 < η_c ∧ η_c ≤ (ξ - 2 * γ * β) / (2 * G ^ 2) ∧
      1 ≤ n_c ∧ x₁ ∈ X ∧ IsFiniteFirstMomentProb p₀ ∧
      Real.log (L * (maxWasserstein1 X D p₀ + γ * η_c * L * (1 + ‖A‖) * lam / (1 - lam) ^ 2) /
        (Real.sqrt ((ξ - 2 * γ * β) * η_c) * σ)) / Real.log (1 / lam) ≤ (n_c : ℝ) ∧
      (1 / (1 + η_c * (ξ - 2 * γ * β))) *
          (∫ ω₀, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T ω₀ -
                performativeOpt X ℓ D‖ ^ 2
            ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
              (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀.le hlam₁.le A
              (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ T) +
          4 * η_c ^ 2 * σ ^ 2 / (1 + η_c * (ξ - 2 * γ * β)) <
        ∫ ω, ‖foIter X lam D A ℓ (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1) ω -
              performativeOpt X ℓ D‖ ^ 2
          ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
            (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀.le hlam₁.le A
            (fun _ ↦ η_c) (fun _ ↦ n_c) x₁ p₀ (T + 1) := by
  refine ⟨foCeX, 1 / 25000, 1 / 25000, foCeLoss, foCeD, Measure.dirac 0, foCeA,
    10, 1000, 980, 1 / 100, 10001 / 10, 250000, 1 / 50, 1 / 2, 1 / 2100, 1, 0, 0, foCeD 0,
    foCeX_isDecisionSet, foCe_standing, by norm_num, foCe_isMixtureDominant,
    foCe_isSmoothPerformativeRisk, foCe_isLocationScale,
    foCe_hasFiniteGradVariance (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ 1 / 2100) (fun _ ↦ 1) 0 (foCe_standing.prob_D 0),
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    ⟨by norm_num, by norm_num⟩, foCe_standing.prob_D 0, ?_, ?_⟩
  · have hW_nn : 0 ≤ maxWasserstein1 foCeX foCeD (foCeD 0) := maxWasserstein1_nonneg _ _ _
    have hW_le := foCe_maxWasserstein1_le
    set num := (10 : ℝ) * (maxWasserstein1 foCeX foCeD (foCeD 0) +
      (1 / 100) * (1 / 2100) * 10 * (1 + ‖foCeA‖) * (1 / 2) / (1 - 1 / 2) ^ 2)
    set den := Real.sqrt ((980 - 2 * (1 / 100) * 1000) * (1 / 2100)) * (1 / 50)
    have hnum_pos : 0 < num := by dsimp [num]; rw [norm_foCeA]; positivity
    have hnum_le : num ≤ 1 / 500 := by dsimp [num]; rw [norm_foCeA]; linarith
    have hden_ge : 1 / 100 ≤ den := by
      dsimp [den]
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((980 - 2 * (1 / 100) * 1000) * (1 / 2100)) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      nlinarith
    have hratio_le : num / den ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hlog_le : Real.log (num / den) ≤ 0 := Real.log_nonpos (by positivity) hratio_le
    have hlog_den : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    exact (div_nonpos_of_nonpos_of_nonneg hlog_le hlog_den.le).trans (by norm_num)
  · have hlaw0 : (∫ ω₀, ‖foIter foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ 1 / 2100)
          (fun _ ↦ 1) 0 (foCeD 0) 0 ω₀ - performativeOpt foCeX foCeLoss foCeD‖ ^ 2
        ∂foPathLaw foCeX foCeX_isDecisionSet.nonempty foCeX_isDecisionSet.isClosed
          foCeX_isDecisionSet.convex foCeLoss foCeD 10 1000 980 (1 / 100) foCe_standing
          (measurable_D_of_isLocationScaleFamily foCe_isLocationScale) (1 / 2)
          (by norm_num) (by norm_num) foCeA (fun _ ↦ 1 / 2100) (fun _ ↦ 1) 0
          (foCeD 0) 0) = 0 := by
      simp only [foIter_zero, foCe_performativeOpt, sub_self, norm_zero, sq, mul_zero,
        integral_zero]
    have hmse1 := foCe_oneStep_dirac_mse (η₀ := 1 / 2100) (by norm_num) (by norm_num)
    rw [hlaw0, hmse1]
    norm_num

/-- **Counterexample to printed Corollary 2 (`cor:main_fo`) on Algorithm 2**:
with the same 1D instance `foCeX`, `foCeLoss`, `foCeD`, `foCeA`, `σ = 1/500`,
`ηSup k = (α / (2 G^2)) * 2^(-k)`, `ε = 2 * ηSup 1 * σ^2 / α`, and `R₀ = (11/20) * ε`,
the printed formula `K = ⌈1 + log₂(2 η₁ σ² / (α ε))⌉` gives `K = 1` and `T₁ = 1`, `n = 1`
satisfies Theorem 2's printed epoch-length bound, yet the final MSE strictly exceeds `ε`. -/
theorem exists_counterexample_cor_main_fo :
    ∃ (X : Set ℝ) (r R : ℝ) (ℓ : ℝ → ℝ → ℝ) (D : ℝ → Measure ℝ) (P : Measure ℝ)
      (A : ℝ →L[ℝ] ℝ) (L β ξ γ G H σ lam ε R₀ : ℝ) (x₁ : ℝ) (p₀ : Measure ℝ)
      (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
      (_ : 0 < ξ - 2 * γ * β) (_ : IsMixtureDominant X ℓ D)
      (_ : IsSmoothPerformativeRisk ℓ D G H) (hLS : IsLocationScaleFamily D P A)
      (_ : HasFiniteGradVariance X lam D A ℓ
        (fun _ ↦ (((ξ - 2 * γ * β) / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ 1)) (fun _ ↦ 1) x₁ p₀ σ)
      (hlam₀ : 0 < lam) (hlam₁ : lam < 1),
      x₁ ∈ X ∧ IsFiniteFirstMomentProb p₀ ∧
      0 < ε ∧ ‖x₁ - performativeOpt X ℓ D‖ ^ 2 < R₀ ∧
      (let α := ξ - 2 * γ * β
       let ηSup : ℕ → ℝ := fun k ↦ (α / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k
       let TSup : ℕ → ℕ := fun k ↦
         if k ≤ 1 then max 1 (Nat.ceil (2 / (α * ηSup 1) * Real.log (2 * R₀ / ε)))
         else max 1 (Nat.ceil (2 * Real.log 4 / (α * ηSup k)))
       let K := Nat.ceil (1 + Real.logb 2 (2 * ηSup 1 * σ ^ 2 / (α * ε)))
       1 ≤ K ∧
       Real.log (L * (maxWasserstein1 X D p₀ + γ * ηSup 1 * L * (1 + ‖A‖) * lam / (1 - lam) ^ 2) /
         (Real.sqrt (α * ηSup 1) * σ)) / Real.log (1 / lam) ≤ 1 ∧
       ε < ∫ ω, ‖foIter X lam D A ℓ (fun _ ↦ ηSup 1) (fun _ ↦ 1) x₁ p₀
             (superEpochStart TSup K) ω - performativeOpt X ℓ D‖ ^ 2
           ∂foPathLaw X hX.nonempty hX.isClosed hX.convex ℓ D L β ξ γ hStand
             (measurable_D_of_isLocationScaleFamily hLS) lam hlam₀.le hlam₁.le A
             (fun _ ↦ ηSup 1) (fun _ ↦ 1) x₁ p₀ (superEpochStart TSup K)) := by
  let α₀ : ℝ := 980 - 2 * (1 / 100) * 1000
  let η₁ : ℝ := (α₀ / (2 * (10001 / 10 : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 1
  let σ₀ : ℝ := 1 / 500
  let ε₀ : ℝ := 2 * η₁ * σ₀ ^ 2 / α₀
  let R₀₀ : ℝ := (11 / 20 : ℝ) * ε₀
  have hα₀_eq : α₀ = 960 := by dsimp [α₀]; norm_num
  have hη₁_eq : η₁ = 24000 / 100020001 := by dsimp [η₁, α₀]; norm_num
  have hη₁_pos : 0 < η₁ := by rw [hη₁_eq]; norm_num
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; rw [hα₀_eq]; positivity
  refine ⟨foCeX, 1 / 25000, 1 / 25000, foCeLoss, foCeD, Measure.dirac 0, foCeA,
    10, 1000, 980, 1 / 100, 10001 / 10, 250000, σ₀, 1 / 2, ε₀, R₀₀, 0, foCeD 0,
    foCeX_isDecisionSet, foCe_standing, by norm_num, foCe_isMixtureDominant,
    foCe_isSmoothPerformativeRisk, foCe_isLocationScale,
    foCe_hasFiniteGradVariance (by norm_num) (by norm_num) (by dsimp [σ₀]; norm_num)
      (fun _ ↦ η₁) (fun _ ↦ 1) 0 (foCe_standing.prob_D 0),
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, foCe_standing.prob_D 0,
    hε₀_pos, ?_, ?_⟩
  · rw [foCe_performativeOpt, sub_zero, norm_zero, sq, mul_zero]
    dsimp [R₀₀]; positivity
  · dsimp only
    have hK_val : Nat.ceil (1 + Real.logb 2 (2 * η₁ * σ₀ ^ 2 / (α₀ * ε₀))) = 1 := by
      have harg : 2 * η₁ * σ₀ ^ 2 / (α₀ * ε₀) = 1 := by
        dsimp [ε₀]; rw [hα₀_eq]; field_simp [hη₁_pos.ne']; norm_num [σ₀]
      rw [harg, Real.logb_one, add_zero]
      norm_num
    have hT1_val : max 1 (Nat.ceil (2 / (α₀ * η₁) * Real.log (2 * R₀₀ / ε₀))) = 1 := by
      have hratio : 2 * R₀₀ / ε₀ = 11 / 10 := by
        dsimp [R₀₀]; field_simp [hε₀_pos.ne']; ring
      rw [hratio]
      have hlog_pos : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
      have hlog_le : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
        linarith
      have hprod_le : 2 / (α₀ * η₁) * Real.log (11 / 10 : ℝ) ≤ 1 := by
        rw [hα₀_eq, hη₁_eq]
        have hcoef : (2 : ℝ) / (960 * (24000 / 100020001)) ≤ 9 := by norm_num
        nlinarith
      have hceil_le1 : Nat.ceil (2 / (α₀ * η₁) * Real.log (11 / 10 : ℝ)) ≤ 1 :=
        Nat.ceil_le.mpr (by exact_mod_cast hprod_le)
      omega
    have hK_eq : Nat.ceil (1 + Real.logb 2 (2 * ((980 - 2 * (1 / 100) * 1000) /
        (2 * (10001 / 10) ^ 2) * (1 / 2) ^ 1) * σ₀ ^ 2 /
        ((980 - 2 * (1 / 100) * 1000) * ε₀))) = 1 := hK_val
    refine ⟨by omega, ?_, ?_⟩
    · have hW_nn : 0 ≤ maxWasserstein1 foCeX foCeD (foCeD 0) := maxWasserstein1_nonneg _ _ _
      have hW_le := foCe_maxWasserstein1_le
      set num := (10 : ℝ) * (maxWasserstein1 foCeX foCeD (foCeD 0) +
        (1 / 100) * η₁ * 10 * (1 + ‖foCeA‖) * (1 / 2) / (1 - 1 / 2) ^ 2)
      set den := Real.sqrt (α₀ * η₁) * σ₀
      have hnum_pos : 0 < num := by dsimp [num]; rw [norm_foCeA]; positivity
      have hnum_le : num ≤ 6 / 10000 := by
        dsimp [num]; rw [norm_foCeA, hη₁_eq]; linarith
      have hden_ge : 9 / 10000 ≤ den := by
        dsimp [den, σ₀]
        have hsq : 9 / 20 ≤ Real.sqrt (α₀ * η₁) := by
          rw [Real.le_sqrt (by norm_num) (by rw [hα₀_eq]; positivity)]
          rw [hα₀_eq, hη₁_eq]; norm_num
        nlinarith
      have hratio_le : num / den ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hlog_le : Real.log (num / den) ≤ 0 := Real.log_nonpos (by positivity) hratio_le
      have hlog_den : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
      exact (div_nonpos_of_nonpos_of_nonneg hlog_le hlog_den.le).trans (by norm_num)
    · have hstart : superEpochStart (fun k ↦
          if k ≤ 1 then max 1 (Nat.ceil (2 / (α₀ * η₁) * Real.log (2 * R₀₀ / ε₀)))
          else max 1 (Nat.ceil (2 * Real.log 4 / (α₀ * (α₀ / (2 * (10001 / 10) ^ 2) *
            (1 / 2) ^ k))))) 1 = 1 := by
        rw [superEpochStart_succ, superEpochStart_zero, zero_add]
        simpa using hT1_val
      have hη₁_bound : η₁ * (9 / 200) ≤ 1 / 25000 := by rw [hη₁_eq]; norm_num
      have hmse := foCe_oneStep_dirac_mse (η₀ := η₁) hη₁_pos.le hη₁_bound
      have hlt : ε₀ < (9 / 200 * η₁) ^ 2 := by
        dsimp [ε₀, σ₀]
        rw [hα₀_eq, hη₁_eq]; norm_num
      change ε₀ < ∫ ω, ‖foIter foCeX (1 / 2) foCeD foCeA foCeLoss (fun _ ↦ η₁) (fun _ ↦ 1) 0
          (foCeD 0) (superEpochStart _ (Nat.ceil _)) ω - performativeOpt foCeX foCeLoss foCeD‖ ^ 2
        ∂_
      rw [hK_eq, hstart]
      exact hlt.trans_eq hmse.symm

/-- **Counterexample showing Corollary 2's printed `K` fails even for the exact Theorem 2
one-step contraction recursion**:
for `α = 1`, `G = 1`, `σ = 1`, `ηSup k = (α / (2 G^2)) * 2^(-k)` (`η₁ = 1/4`), `ε = 1/2`, `R₀ = 1`,
the printed formula `K = ⌈1 + log₂(2 η₁ σ² / (α ε))⌉` evaluates to `K = 1`, `T₁ ≥ 1`, and the
exact equality sequence `e (t + 1) = (1 / (1 + η₁ α)) * e t + 4 η₁^2 σ^2 / (1 + η₁ α)`
starting from `e 0 = 0 < R₀` satisfies `ε < e (superEpochStart TSup K)`. -/
theorem exists_counterexample_stepDecay_recursion :
    ∃ (α G σ ε R₀ : ℝ) (e : ℕ → ℝ),
      0 < α ∧ α ≤ G ∧ 0 < σ ∧ 0 < ε ∧ 0 ≤ e 0 ∧ e 0 < R₀ ∧
      (let ηSup : ℕ → ℝ := fun k ↦ (α / (2 * G ^ 2)) * (1 / 2 : ℝ) ^ k
       let TSup : ℕ → ℕ := fun k ↦
         if k ≤ 1 then max 1 (Nat.ceil (2 / (α * ηSup 1) * Real.log (2 * R₀ / ε)))
         else max 1 (Nat.ceil (2 * Real.log 4 / (α * ηSup k)))
       let K := Nat.ceil (1 + Real.logb 2 (2 * ηSup 1 * σ ^ 2 / (α * ε)))
       1 ≤ K ∧
       (∀ k, 1 ≤ k → k ≤ K → ∀ t < TSup k,
         e (superEpochStart TSup (k - 1) + t + 1) ≤
           (1 / (1 + ηSup k * α)) * e (superEpochStart TSup (k - 1) + t) +
             4 * ηSup k ^ 2 * σ ^ 2 / (1 + ηSup k * α)) ∧
       ε < e (superEpochStart TSup K)) := by
  let e : ℕ → ℝ := fun t ↦ 1 - (4 / 5 : ℝ) ^ t
  refine ⟨1, 1, 1, 1 / 2, 1, e, by norm_num, le_rfl, by norm_num, by norm_num,
    by dsimp [e]; norm_num, by dsimp [e]; norm_num, ?_⟩
  dsimp only
  have hK_val : Nat.ceil (1 + Real.logb 2 (2 * (1 / (2 * 1 ^ 2) * (1 / 2 : ℝ) ^ 1) * 1 ^ 2 /
      (1 * (1 / 2)))) = 1 := by
    norm_num
  have hT1_ge4 : 4 ≤ max 1 (Nat.ceil (2 / (1 * (1 / (2 * 1 ^ 2) * (1 / 2 : ℝ) ^ 1)) *
      Real.log (2 * 1 / (1 / 2 : ℝ)))) := by
    have h4 : (2 * 1 / (1 / 2 : ℝ)) = 4 := by norm_num
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith
      calc Real.exp (1 : ℝ) = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by ring_nf
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (Real.exp_pos _).le zero_le_two
        _ = 4 := by norm_num
    have hcoef : (2 : ℝ) / (1 * (1 / (2 * 1 ^ 2) * (1 / 2 : ℝ) ^ 1)) = 8 := by norm_num
    rw [h4, hcoef]
    have hge8 : (4 : ℝ) ≤ 8 * Real.log 4 := by linarith
    have hceil : 4 ≤ Nat.ceil (8 * Real.log 4) := by exact_mod_cast hge8.trans (Nat.le_ceil _)
    exact hceil.trans (le_max_right 1 _)
  refine ⟨by rw [hK_val], fun k hk1 hkK t _ ↦ ?_, ?_⟩
  · have hk_eq : k = 1 := by omega
    rw [hk_eq, Nat.sub_self, superEpochStart_zero, zero_add]
    dsimp [e]
    rw [pow_succ']
    norm_num
    linarith
  · rw [hK_val, superEpochStart_succ, superEpochStart_zero, zero_add]
    simp only [le_rfl, ite_true]
    dsimp [e]
    have hpow : (4 / 5 : ℝ) ^ (max 1 (Nat.ceil (2 / (1 * (1 / (2 * 1 ^ 2) * (1 / 2 : ℝ) ^ 1)) *
        Real.log (2 * 1 / (1 / 2 : ℝ))))) ≤ (4 / 5 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hT1_ge4
    linarith [show (4 / 5 : ℝ) ^ 4 = 256 / 625 by norm_num]

end Counterexamples

end Papers.arxiv_2204_08281
