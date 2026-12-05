module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothNewton
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2204_00406.Defs
public import Papers.arxiv_2204_00406.NaturalResidualAndConjugate
public import Papers.arxiv_2204_00406.SubproblemNewton
public import Papers.arxiv_2204_00406.SubproblemObjective

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Optimization.FirstOrder.SemismoothCalculus
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Section 6 Models, Joint Standing-Assumptions Witness, and Formalization Notes

Formalizes the concrete composite optimization models from Section 6 of `arXiv:2204.00406` (`v1`),
constructs an unconditional non-degenerate witness satisfying all standing assumptions, and
formalizes counterexamples and analytical checks for the formalization notes on `spp_article.tex`:

* **Section 6.2 (`spp_article.tex:660-684`)**: Sparse `ℓ₁`-regularized logistic regression
  (`logisticLoss`, `logisticLossConjReal`, `l1NormEReal`, `logisticRegressionProblem`), exact
  derivatives, `1/4`-smoothness, Fenchel conjugate on `(-1, 0)` and boundary values at `0` and `-1`,
  essential smoothness, soft-thresholding proximal operator, Clarke Jacobian diagonal element, and
  verification of `MainAssumptions` and `OrderConjugateAssumptions` (`ν = 1`).
* **Section 6.3 (`spp_article.tex:762-799`)**: Sparse Student-t regression (`studentTLoss`,
  `studentTRegressionProblem`), exact derivatives, sharp second-derivative lower bound `-(4 ν̂)⁻¹`
  attained at `b ± √(3 ν̂)`, `(4 ν̂)⁻¹`-weak convexity, `(2 / ν̂)`-smoothness, cubic first-order
  optimality equivalence (`eqn:foc_fstar`), `C²` conjugate properties via `conjugateDeriv_c2`, and
  verification of `MainAssumptions` and `OrderConjugateAssumptions` (`ν = 1`).
* **Joint non-degeneracy witness & formalization notes**: `exists_nondegenerate_snspp_assumptions`,
  `logisticLoss_fenchelConjugate_literal_false` (`spp_article.tex:671-676`),
  `exists_ssn_residual_without_galerkin_ascent` (`alg:semismooth_newton` / `thm:ssn_convergence`),
  and `appendixB_nu3_le_zero_of_step_bound` (`spp_article.tex:1251`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Private Calculus and Semismoothness Helpers -/

private lemma isStronglySemismoothWrtAt_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} {x : E} (hG : ContDiffAt ℝ 2 G x) :
    Optimization.IsStronglySemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  obtain ⟨K₀, U₀, hU₀, hLip₀⟩ := (hG.of_le (by norm_num)).exists_lipschitzOnWith
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  obtain ⟨K, U, hU, hLip⟩ := hfd.exists_lipschitzOnWith
  have hev_c2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G y := hG.eventually (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hev_c2)
  rw [Optimization.isStronglySemismoothWrtAt_iff]
  refine ⟨⟨K₀, U₀, hU₀, hLip₀⟩, Optimization.isCompactUSCAt_clarkeJacobian hU₀ hLip₀,
    ⟨fderiv ℝ G x, (hG.differentiableAt (by norm_num)).hasFDerivAt.hasRightDirDerivAt⟩,
    (K : ℝ), K.coe_nonneg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h (hh : dist h 0 < r) M hM
  rw [dist_zero_right] at hh
  have hxh_mem : x + h ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
  have hc2_xh : ContDiffAt ℝ 2 G (x + h) := (hball hxh_mem).2
  have hc1_xh : ContDiffAt ℝ 1 G (x + h) := hc2_xh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [hc1_xh.clarkeJacobian_eq_singleton, Set.mem_singleton_iff] at hM
  subst hM
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • h ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  have hcont_fd : ContinuousOn (fun t : ℝ ↦ fderiv ℝ G (x + t • h) h) (Icc 0 1) := by
    have hline : Continuous (fun t : ℝ ↦ x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hfd_cont : ContinuousOn (fderiv ℝ G) (Metric.ball x r) := fun y hy ↦ by
      have hc2_y : ContDiffAt ℝ 2 G y := (hball hy).2
      exact ((hc2_y.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).fderiv_right (m := (0 : ℕ∞))
        (by norm_num)).continuousAt.continuousWithinAt
    exact (hfd_cont.comp hline.continuousOn hseg).clm_apply continuousOn_const
  have hint_g :
      IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ G (x + t • h) h) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hcont_fd.integrableOn_Icc
  have hftc : G (x + h) - G x = ∫ t in (0 : ℝ)..1, fderiv ℝ G (x + t • h) h := by
    have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ G (x + s • h)) (fderiv ℝ G (x + t • h) h) t := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hl : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      have hc2_t : ContDiffAt ℝ 2 G (x + t • h) := (hball (hseg t ht)).2
      exact ((hc2_t.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t hl
    simpa [one_smul, zero_smul, add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g).symm
  have hsub_int : G (x + h) - G x - fderiv ℝ G (x + h) h =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ G (x + t • h) h - fderiv ℝ G (x + h) h) := by
    have hconst : ∫ _t in (0 : ℝ)..1, fderiv ℝ G (x + h) h = fderiv ℝ G (x + h) h := by simp
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const, ← hftc, hconst]
  rw [hsub_int]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖fderiv ℝ G (x + t • h) h - fderiv ℝ G (x + h) h‖ ≤ (K : ℝ) * ‖h‖ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hlip_t := (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ (hball (hseg t ht01)).1 _
      (hball hxh_mem).1
    rw [dist_eq_norm, dist_eq_norm] at hlip_t
    have hdiff : (x + t • h) - (x + h) = (t - 1) • h := by rw [sub_smul, one_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hlip_t
    have habs : |t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht01.1], by linarith [ht01.2]⟩
    calc ‖fderiv ℝ G (x + t • h) h - fderiv ℝ G (x + h) h‖
        = ‖(fderiv ℝ G (x + t • h) - fderiv ℝ G (x + h)) h‖ := by simp
      _ ≤ ‖fderiv ℝ G (x + t • h) - fderiv ℝ G (x + h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * (|t - 1| * ‖h‖)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hlip_t (norm_nonneg h)
      _ ≤ ((K : ℝ) * (1 * ‖h‖)) * ‖h‖ := by gcongr
      _ = (K : ℝ) * ‖h‖ ^ 2 := by ring
  simpa [sub_zero, norm_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma hasLipschitzGrad_fin1_of_deriv2 {f f' f'' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x, |f'' x| ≤ L) :
    TauCeti.HasLipschitzGrad L (fun w : EuclideanSpace ℝ (Fin 1) ↦ f (w 0))
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ f' (w 0)) := by
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun w ↦ w 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun w ↦ ?_, fun y z ↦ ?_⟩
  · refine ((hf (w 0)).comp_hasFDerivAt w proj.hasFDerivAt).congr_fderiv ?_
    ext v
    have hproj : proj v = v 0 := rfl
    simp only [smul_apply, hproj, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  · have hnorm_g : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ f' (y 0)) -
        (WithLp.toLp 2 fun _ : Fin 1 ↦ f' (z 0))‖ = |f' (y 0) - f' (z 0)| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hnorm_w : ‖y - z‖ = |y 0 - z 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm_g, hnorm_w]
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hf' x).hasDerivWithinAt) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hbound x)
      convex_univ (Set.mem_univ (z 0)) (Set.mem_univ (y 0))

private lemma convexOn_fin1_of_deriv2_nonneg {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hnonneg : ∀ x, 0 ≤ f'' x) :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 1) ↦ f (w 0)) := by
  have hmono : Monotone f' :=
    monotone_of_deriv_nonneg (fun x ↦ (hf' x).differentiableAt)
      (fun x ↦ by rw [(hf' x).deriv]; exact hnonneg x)
  have hconv : ConvexOn ℝ Set.univ f :=
    MonotoneOn.convexOn_of_deriv convex_univ
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
      (fun x _ y _ hxy ↦ by rw [(hf x).deriv, (hf y).deriv]; exact hmono hxy)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa using hconv.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab

/-! ### Section 6.2: Sparse `ℓ₁`-Logistic Regression (`spp_article.tex:660-684`) -/

/-- Scalar logistic loss `f_log(z) = log(1 + exp(-z))` (`spp_article.tex:667`). -/
@[expose] def logisticLoss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-z))

/-- Unfolded definition of `logisticLoss`. -/
theorem logisticLoss_def (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp (-z)) := rfl

@[simp, grind =]
theorem logisticLoss_apply (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp (-z)) := rfl

/-- First derivative `f_log'(z) = -(1 + exp z)⁻¹` (`spp_article.tex:667`). -/
theorem hasDerivAt_logisticLoss (z : ℝ) :
    HasDerivAt logisticLoss (-(1 + Real.exp z)⁻¹) z := by
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (-w)) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_neg z).exp).const_add (1 : ℝ)
  have h2 : HasDerivAt logisticLoss (-Real.exp (-z) / (1 + Real.exp (-z))) z := by
    unfold logisticLoss; exact h1.log hpos.ne'
  refine h2.congr_deriv ?_
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd1 : (1 + Real.exp (-z)) ≠ 0 := hpos.ne'
  have hd2 : (1 + Real.exp z) ≠ 0 := by positivity
  field_simp [hd1, hd2]
  linarith

/-- Second derivative `f_log''(z) = exp z / (1 + exp z)^2`. -/
theorem hasDerivAt_deriv_logisticLoss (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -(1 + Real.exp w)⁻¹) (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have hpos : 0 < 1 + Real.exp z := by positivity
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp w) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add (1 : ℝ)
  exact ((h1.inv hpos.ne').neg).congr_deriv (by ring)

/-- Uniform bounds `0 ≤ f_log''(z) ≤ 1 / 4`. -/
theorem secondDeriv_logisticLoss_bounds (z : ℝ) :
    0 ≤ Real.exp z / (1 + Real.exp z) ^ 2 ∧ Real.exp z / (1 + Real.exp z) ^ 2 ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp z)]

/-- Convexity of `w ↦ logisticLoss (w 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem convexOn_logisticLoss :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 1) ↦ logisticLoss (w 0)) :=
  convexOn_fin1_of_deriv2_nonneg hasDerivAt_logisticLoss hasDerivAt_deriv_logisticLoss
    fun z ↦ (secondDeriv_logisticLoss_bounds z).1

/-- `1/4`-Lipschitz smoothness of `w ↦ logisticLoss (w 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasLipschitzGrad_logisticLoss :
    TauCeti.HasLipschitzGrad (1 / 4 : ℝ)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ logisticLoss (w 0))
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ -(1 + Real.exp (w 0))⁻¹) :=
  hasLipschitzGrad_fin1_of_deriv2 (by norm_num) hasDerivAt_logisticLoss
    hasDerivAt_deriv_logisticLoss fun z ↦ by
      have hb := secondDeriv_logisticLoss_bounds z
      rw [abs_of_nonneg hb.1]
      exact hb.2

/-- Real formula for the Fenchel conjugate of `logisticLoss` on `(-1, 0)`:
`f_log*(z) = -z * log(-z) + (1 + z) * log(1 + z)` (`spp_article.tex:673`). -/
@[expose] def logisticLossConjReal (z : ℝ) : ℝ :=
  -z * Real.log (-z) + (1 + z) * Real.log (1 + z)

/-- Unfolded definition of `logisticLossConjReal`. -/
theorem logisticLossConjReal_def (z : ℝ) :
    logisticLossConjReal z = -z * Real.log (-z) + (1 + z) * Real.log (1 + z) := rfl

@[simp, grind =]
theorem logisticLossConjReal_apply (z : ℝ) :
    logisticLossConjReal z = -z * Real.log (-z) + (1 + z) * Real.log (1 + z) := rfl

/-- Exact Fenchel conjugate value `f_log*(z) = logisticLossConjReal (z 0)` for `z 0 ∈ (-1, 0)`
(`spp_article.tex:673`). -/
theorem fenchelConjugate_logisticLoss_eq_of_mem_Ioo {z : EuclideanSpace ℝ (Fin 1)}
    (hz0 : -1 < z 0) (hz1 : z 0 < 0) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) z = (logisticLossConjReal (z 0) : EReal) := by
  have h1z : 0 < 1 + z 0 := by linarith
  have hnz : 0 < -z 0 := by linarith
  have hz0_ne : z 0 ≠ 0 := hz1.ne
  let t₀ : ℝ := Real.log ((1 + z 0) / (-z 0))
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ t₀
  have hexp : Real.exp t₀ = (1 + z 0) / (-z 0) := Real.exp_log (div_pos h1z hnz)
  have hgrad_eq : (WithLp.toLp 2 fun _ : Fin 1 ↦ -(1 + Real.exp (w₀ 0))⁻¹) = z := by
    ext i; fin_cases i
    change -(1 + Real.exp t₀)⁻¹ = z 0
    rw [hexp]
    have hsum : 1 + (1 + z 0) / (-z 0) = (-z 0)⁻¹ := by field_simp [hnz.ne', hz0_ne]; ring
    rw [hsum, inv_inv, neg_neg]
  have hconj := TauCeti.fenchelConjugate_coe_grad_eq
    (g := fun w : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ -(1 + Real.exp (w 0))⁻¹)
    convexOn_logisticLoss (hasLipschitzGrad_logisticLoss.hasFDerivAt w₀)
  rw [hgrad_eq] at hconj
  rw [hconj, EReal.coe_eq_coe_iff]
  have hinner : ⟪w₀, z⟫_ℝ = t₀ * z 0 := by simp [w₀, PiLp.inner_apply]; ring
  have hlog_t₀ : t₀ = Real.log (1 + z 0) - Real.log (-z 0) := Real.log_div h1z.ne' hnz.ne'
  have hloss : logisticLoss t₀ = -Real.log (1 + z 0) := by
    rw [logisticLoss_apply, Real.exp_neg, hexp, inv_div]
    have hsum : 1 + (-z 0) / (1 + z 0) = (1 + z 0)⁻¹ := by field_simp [h1z.ne']; ring
    rw [hsum, Real.log_inv]
  rw [hinner]
  change t₀ * z 0 - logisticLoss t₀ = logisticLossConjReal (z 0)
  rw [hloss, hlog_t₀, logisticLossConjReal_apply]
  ring

/-- Boundary conjugate value `f_log*(0) = 0`. -/
theorem fenchelConjugate_logisticLoss_zero :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) 0 = 0 := by
  have hub : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) 0 ≤ 0 := by
    refine TauCeti.fenchelConjugate_le (innerₗ _) fun w ↦ ?_
    rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
      ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos, logisticLoss_apply]
    exact Real.log_nonneg (by linarith [Real.exp_pos (-w 0)])
  have hfin0 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun u ↦ (logisticLoss (u 0) : EReal)) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top 0) hub
  refine le_antisymm hub ?_
  rw [← EReal.coe_toReal hfin0 (TauCeti.fenchelConjugate_coe_ne_bot _ 0), ← EReal.coe_zero,
    EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ -logisticLoss t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have h2 := (Real.continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto.comp h1
    rw [add_zero, Real.log_one] at h2
    simpa [logisticLoss_apply] using h2.neg
  obtain ⟨t, ht⟩ := (hlim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))).exists
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
    (fun u ↦ (logisticLoss (u 0) : EReal)) w 0
  rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
    ← EReal.coe_toReal hfin0 (TauCeti.fenchelConjugate_coe_ne_bot _ 0),
    EReal.coe_le_coe_iff] at hsub
  change -ε < -logisticLoss t at ht
  linarith

/-- Boundary conjugate value `f_log*(-1) = 0`. -/
theorem fenchelConjugate_logisticLoss_neg_one :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) = 0 := by
  let zNeg1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)
  have hshift (w : EuclideanSpace ℝ (Fin 1)) :
      ⟪w, zNeg1⟫_ℝ - logisticLoss (w 0) = -logisticLoss (-w 0) := by
    have hin : ⟪w, zNeg1⟫_ℝ = -w 0 := by simp [zNeg1, PiLp.inner_apply]
    rw [hin, logisticLoss_apply, logisticLoss_apply, neg_neg]
    have hpos : 0 < 1 + Real.exp (-w 0) := by positivity
    have heq : 1 + Real.exp (w 0) = Real.exp (w 0) * (1 + Real.exp (-w 0)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [heq, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    ring
  refine (le_antisymm ?_ ?_).trans fenchelConjugate_logisticLoss_zero
  · refine TauCeti.fenchelConjugate_le (innerₗ _) fun w ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hshift w]
    simpa [innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 1))) (fun u ↦ (logisticLoss (u 0) : EReal)) (-w) 0
  · refine TauCeti.fenchelConjugate_le (innerₗ _) fun w ↦ ?_
    rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg]
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun u ↦ (logisticLoss (u 0) : EReal)) (-w) zNeg1
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hshift (-w)] at hsub
    simpa using hsub

/-- Outside `[-1, 0]`, `f_log*(z) = ⊤`. -/
theorem fenchelConjugate_logisticLoss_eq_top_of_not_mem_Icc {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ∉ Set.Icc (-1 : ℝ) 0) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) z = ⊤ := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot =>
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun u ↦ (logisticLoss (u 0) : EReal)) 0 z
    rw [innerₗ_apply_apply, inner_zero_left, ← EReal.coe_sub] at hsub
    exact (EReal.bot_lt_coe _).trans_le hsub
  | top => exact (not_lt_of_ge le_top hc).elim
  | coe c =>
    rcases hz with hlt_neg1 | hgt_zero
    · have hslope : 0 < -(z 0 + 1) := by linarith
      let t : ℝ := max 1 ((c + Real.log 2 + 1) / (-(z 0 + 1)))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ -t
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun u ↦ (logisticLoss (u 0) : EReal)) w z
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
      have hval : c < ⟪w, z⟫_ℝ - logisticLoss (w 0) := by
        have hin : ⟪w, z⟫_ℝ = -t * z 0 := by simp [w, PiLp.inner_apply]; ring
        have hloss : logisticLoss (w 0) ≤ t + Real.log 2 := by
          change Real.log (1 + Real.exp (- -t)) ≤ t + Real.log 2
          rw [neg_neg]
          calc Real.log (1 + Real.exp t) ≤ Real.log (Real.exp t * 2) :=
                Real.log_le_log (by positivity) (by linarith [Real.one_le_exp ht_pos.le])
            _ = t + Real.log 2 := by
                rw [Real.log_mul (Real.exp_pos t).ne' (by norm_num), Real.log_exp]
        have hmul : c + Real.log 2 + 1 ≤ t * (-(z 0 + 1)) :=
          (div_le_iff₀ hslope).1 (le_max_right _ _)
        rw [hin]; linarith
      exact (EReal.coe_lt_coe_iff.mpr hval).trans_le hsub
    · let t : ℝ := max 1 ((c + Real.log 2 + 1) / z 0)
      let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ t
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun u ↦ (logisticLoss (u 0) : EReal)) w z
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
      have hval : c < ⟪w, z⟫_ℝ - logisticLoss (w 0) := by
        have hin : ⟪w, z⟫_ℝ = t * z 0 := by simp [w, PiLp.inner_apply]; ring
        have hloss : logisticLoss (w 0) ≤ Real.log 2 := by
          change Real.log (1 + Real.exp (-t)) ≤ Real.log 2
          have ht0 : -t ≤ 0 := by linarith [le_max_left (1 : ℝ) ((c + Real.log 2 + 1) / z 0)]
          exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr ht0])
        have hmul : c + Real.log 2 + 1 ≤ t * z 0 := (div_le_iff₀ hgt_zero).1 (le_max_right _ _)
        rw [hin]; linarith
      exact (EReal.coe_lt_coe_iff.mpr hval).trans_le hsub

/-- Effective domain `dom(f_log*) = {z | z 0 ∈ [-1, 0]}`. -/
theorem effDomConj_logisticLoss :
    {z : EuclideanSpace ℝ (Fin 1) | TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun w ↦ (logisticLoss (w 0) : EReal)) z ≠ ⊤} =
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 0} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hne ↦ by_contra fun hnot ↦
    hne (fenchelConjugate_logisticLoss_eq_top_of_not_mem_Icc hnot), ?_⟩
  rintro ⟨hz0, hz1⟩
  rcases hz0.eq_or_lt with h0 | h0'
  · have hz_eq : z = WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ) := by
      ext i; fin_cases i; exact h0.symm
    rw [hz_eq, fenchelConjugate_logisticLoss_neg_one]; exact EReal.coe_ne_top 0
  · rcases hz1.eq_or_lt with h1 | h1'
    · have hz_eq : z = 0 := by ext i; fin_cases i; exact h1
      rw [hz_eq, fenchelConjugate_logisticLoss_zero]; exact EReal.coe_ne_top 0
    · rw [fenchelConjugate_logisticLoss_eq_of_mem_Ioo h0' h1']; exact EReal.coe_ne_top _

/-- Interior effective domain `int(dom(f_log*)) = {z | z 0 ∈ (-1, 0)}`. -/
theorem intDomConj_logisticLoss :
    interior {z : EuclideanSpace ℝ (Fin 1) |
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) z ≠ ⊤} =
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0} := by
  rw [effDomConj_logisticLoss]
  have hpre : {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 0} =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Set.Icc (-1 : ℝ) 0 := rfl
  have hpre_open : {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0} =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Set.Ioo (-1 : ℝ) 0 := rfl
  rw [hpre, hpre_open]
  refine subset_antisymm ?_
    (interior_maximal (Set.preimage_mono Ioo_subset_Icc_self)
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)))
  intro z hz
  have hcont : Continuous
      (fun t : ℝ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ t : EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hmem0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 : EuclideanSpace ℝ (Fin 1)) = z := by
    ext i; fin_cases i; rfl
  let U : Set ℝ := (fun t : ℝ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ t : EuclideanSpace ℝ (Fin 1))) ⁻¹'
    interior ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Set.Icc (-1 : ℝ) 0)
  have hsubU : U ⊆ Set.Icc (-1 : ℝ) 0 := fun _ ht ↦
    (interior_subset ht : (WithLp.toLp 2 fun _ : Fin 1 ↦ _ : EuclideanSpace ℝ (Fin 1)) ∈
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Set.Icc (-1 : ℝ) 0)
  have hz_int : z 0 ∈ interior (Set.Icc (-1 : ℝ) 0) :=
    mem_interior.mpr ⟨U, hsubU, hcont.isOpen_preimage _ isOpen_interior,
      by simpa [U, Set.mem_preimage, hmem0] using hz⟩
  rwa [interior_Icc] at hz_int

/-- First derivative of `logisticLossConjReal` on `(-1, 0)` (`spp_article.tex:679`). -/
theorem hasDerivAt_logisticLossConjReal {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) :
    HasDerivAt logisticLossConjReal (Real.log (1 + z) - Real.log (-z)) z := by
  have h1z : 0 < 1 + z := by linarith
  have hnz : 0 < -z := by linarith
  have hz_ne : z ≠ 0 := hz1.ne
  have d1 : HasDerivAt (fun y : ℝ ↦ -y * Real.log (-y))
      (-1 * Real.log (-z) + (-z) * (-(-z)⁻¹)) z :=
    ((hasDerivAt_neg z).mul ((hasDerivAt_neg z).log (by linarith : (-z) ≠ 0))).congr_deriv (by ring)
  have d2 : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
      (1 * Real.log (1 + z) + (1 + z) * (1 + z)⁻¹) z := by
    have hid1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 z := by
      simpa using (hasDerivAt_id z).const_add (1 : ℝ)
    exact (hid1.mul (hid1.log h1z.ne')).congr_deriv (by ring)
  refine (d1.add d2).congr_deriv ?_
  field_simp [hnz.ne', h1z.ne', hz_ne]
  ring

/-- Second derivative of `logisticLossConjReal` on `(-1, 0)`: `-(z^2 + z)⁻¹`
(`spp_article.tex:679`). -/
theorem hasDerivAt_deriv_logisticLossConjReal {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y) - Real.log (-y)) (-(z ^ 2 + z)⁻¹) z := by
  have h1z : 0 < 1 + z := by linarith
  have hnz : 0 < -z := by linarith
  have hz_ne : z ≠ 0 := hz1.ne
  have d1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + z)⁻¹ z := by
    have hid1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 z := by
      simpa using (hasDerivAt_id z).const_add (1 : ℝ)
    simpa using hid1.log h1z.ne'
  have d2 : HasDerivAt (fun y : ℝ ↦ Real.log (-y)) (-(-z)⁻¹) z :=
    ((hasDerivAt_neg z).log (by linarith : (-z) ≠ 0)).congr_deriv (by ring)
  refine (d1.sub d2).congr_deriv ?_
  rw [inv_neg, neg_neg, ← one_div, ← one_div, ← one_div,
    div_sub_div _ _ h1z.ne' hz_ne, ← neg_div]
  congr 1 <;> ring

/-- Sharp lower bound `4 ≤ -(z^2 + z)⁻¹` on `(-1, 0)` (`spp_article.tex:679`). -/
theorem four_le_secondDeriv_logisticLossConjReal {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) :
    4 ≤ -(z ^ 2 + z)⁻¹ := by
  have hpos : 0 < -(z ^ 2 + z) := by nlinarith
  rw [← inv_neg, le_inv_comm₀ (by norm_num) hpos]
  nlinarith [sq_nonneg (2 * z + 1)]

/-- `logisticLossConjReal` is `C²` at every `z ∈ (-1, 0)`. -/
theorem contDiffAt_logisticLossConjReal {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) :
    ContDiffAt ℝ 2 logisticLossConjReal z :=
  (contDiff_neg.contDiffAt.mul (contDiff_neg.contDiffAt.log (by linarith : (-z) ≠ 0))).add
    ((contDiff_const.add contDiff_id).contDiffAt.mul
      ((contDiff_const.add contDiff_id).contDiffAt.log (by linarith : (1 + z) ≠ 0)))

/-- Exact Fréchet gradient of `(f_log* z).toReal` on `int(dom(f_log*))`. -/
theorem hasGradientAt_logisticLossConj {z : EuclideanSpace ℝ (Fin 1)}
    (hz0 : -1 < z 0) (hz1 : z 0 < 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.log (1 + z 0) - Real.log (-z 0)) z := by
  have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal) =ᶠ[𝓝 z]
      fun y ↦ logisticLossConjReal (y 0) := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo (-1 : ℝ) 0} :=
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
    filter_upwards [hopen.mem_nhds ⟨hz0, hz1⟩] with y ⟨hy0, hy1⟩
    rw [fenchelConjugate_logisticLoss_eq_of_mem_Ioo hy0 hy1, EReal.toReal_coe]
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun y ↦ y 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasDerivAt_logisticLossConjReal hz0 hz1).comp_hasFDerivAt z
    proj.hasFDerivAt).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  have hproj : proj v = v 0 := rfl
  simp only [hproj, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Essential smoothness (`IsRockafellarEssentiallySmooth`) of `f_log*` (`spp_article.tex:681`). -/
theorem isRockafellarEssentiallySmooth_logisticLossConj :
    VariationalAnalysis.IsRockafellarEssentiallySmooth
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal))) := by
  rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, intDomConj_logisticLoss]
  refine ⟨⟨WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ), by simp; norm_num⟩,
    fun z ⟨hz0, hz1⟩ ↦ (hasGradientAt_logisticLossConj hz0 hz1).differentiableAt, ?_⟩
  intro z hz u hu hlim
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo (-1 : ℝ) 0} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hcl : closure {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo (-1 : ℝ) 0} ⊆
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (-1 : ℝ) 0} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).closure_subset_iff.mpr
      (Set.preimage_mono Ioo_subset_Icc_self)
  have hz_mem : z 0 ∈ Set.Icc (-1 : ℝ) 0 := hcl hz.1
  have hz_not : ¬ (-1 < z 0 ∧ z 0 < 0) := by
    have h2 := hz.2; rw [hopen.interior_eq] at h2; exact h2
  have hgrad_u (k : ℕ) :
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal) (u k)‖ =
        |Real.log (1 + u k 0) - Real.log (-u k 0)| := by
    rw [(hasGradientAt_logisticLossConj (hu k).1 (hu k).2).gradient, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  simp_rw [hgrad_u]
  have hlim0 : Tendsto (fun k : ℕ ↦ u k 0) atTop (𝓝 (z 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto z).comp hlim
  have hbnd : z 0 = -1 ∨ z 0 = 0 := by
    rcases hz_mem.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · rcases hz_mem.2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ hz_not
  rcases hbnd with hneg1 | hzero
  · have hlim_neg1 : Tendsto (fun k : ℕ ↦ u k 0) atTop (𝓝 (-1)) := hneg1 ▸ hlim0
    have h1 : Tendsto (fun k ↦ 1 + u k 0) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim_neg1,
        Filter.Eventually.of_forall fun k ↦ by
          simp only [Set.mem_Ioi]; have := (hu k).1; linarith⟩
    have h2 : Tendsto (fun k ↦ -Real.log (-u k 0)) atTop (𝓝 0) :=
      (((Real.continuousAt_log (by norm_num : (-(-1 : ℝ)) ≠ 0)).tendsto.comp
        hlim_neg1.neg).neg).trans_eq (by simp)
    have h3 : Tendsto (fun k ↦ Real.log (1 + u k 0) - Real.log (-u k 0)) atTop atBot := by
      simpa [sub_eq_add_neg] using (Real.tendsto_log_nhdsGT_zero.comp h1).atBot_add h2
    exact tendsto_abs_atBot_atTop.comp h3
  · have hlim_zero : Tendsto (fun k : ℕ ↦ u k 0) atTop (𝓝 0) := hzero ▸ hlim0
    have h1 : Tendsto (fun k ↦ -u k 0) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hlim_zero.neg,
        Filter.Eventually.of_forall fun k ↦ by
          simp only [Set.mem_Ioi]; have := (hu k).2; linarith⟩
    have h2 : Tendsto (fun k ↦ Real.log (1 + u k 0)) atTop (𝓝 0) :=
      ((Real.continuousAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add hlim_zero)).trans_eq (by simp)
    have hneg_log : Tendsto (fun k ↦ -Real.log (-u k 0)) atTop atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    have h3 : Tendsto (fun k ↦ Real.log (1 + u k 0) - Real.log (-u k 0)) atTop atTop := by
      simpa [sub_eq_add_neg, add_comm] using hneg_log.atTop_add h2
    exact tendsto_abs_atTop_atTop.comp h3

/-- Local Lipschitzness and `1`-order semismoothness of `∇ f_log*` on `(-1, 0)`. -/
theorem logisticLoss_conj_locallyLipschitz_and_stronglySemismooth :
    LocallyLipschitzOn
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0}
      (gradient fun y : EuclideanSpace ℝ (Fin 1) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal) ∧
    ∀ z ∈ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0},
      Optimization.IsOrderSemismoothWrtAt 1
        (gradient fun y : EuclideanSpace ℝ (Fin 1) ↦
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
            (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal)
        (VariationalAnalysis.clarkeJacobian
          (gradient fun y : EuclideanSpace ℝ (Fin 1) ↦
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
              (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal)) z := by
  set g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    gradient fun y : EuclideanSpace ℝ (Fin 1) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) y).toReal
  have hc2_at : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0},
      ContDiffAt ℝ 2 g z := by
    intro z ⟨hz0, hz1⟩
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo (-1 : ℝ) 0} :=
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
    have hev : g =ᶠ[𝓝 z] fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ Real.log (1 + y 0) - Real.log (-y 0) := by
      filter_upwards [hopen.mem_nhds ⟨hz0, hz1⟩] with y ⟨hy0, hy1⟩
      exact (hasGradientAt_logisticLossConj hy0 hy1).gradient
    let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      { toFun := fun y ↦ y 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
    have hlog1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + y 0)) z :=
      ((contDiff_const.add contDiff_id).contDiffAt.log (by linarith : (1 + z 0) ≠ 0)).comp z
        proj.contDiff.contDiffAt
    have hlog2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.log (-y 0)) z :=
      (contDiff_neg.contDiffAt.log (by linarith : (-z 0) ≠ 0)).comp z proj.contDiff.contDiffAt
    let toLpEquiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hpair : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ Real.log (1 + y 0) - Real.log (-y 0)) z :=
      toLpEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
        (contDiffAt_pi.2 fun _ ↦ hlog1.sub hlog2)
    exact hpair.congr_of_eventuallyEq hev
  refine ⟨fun z hz ↦ ?_, fun z hz ↦
    Optimization.isOrderSemismoothWrtAt_one_iff.2
      (isStronglySemismoothWrtAt_of_contDiffAt (hc2_at z hz))⟩
  obtain ⟨K, t, ht, hLip⟩ := ((hc2_at z hz).of_le (by norm_num)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

/-! ### `ℓ₁` Regularizer, Soft Thresholding, and Logistic Regression Bundle -/

/-- Extended-real `ℓ₁` penalty `φ(x) = λ ∑_j |x_j|` (`spp_article.tex:667`). -/
@[expose] def l1NormEReal {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * ∑ j : Fin n, |x j| : ℝ) : EReal)

/-- Unfolded definition of `l1NormEReal`. -/
theorem l1NormEReal_def {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1NormEReal lam x = ((lam * ∑ j : Fin n, |x j| : ℝ) : EReal) := rfl

@[simp, grind =]
theorem l1NormEReal_apply {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1NormEReal lam x = ((lam * ∑ j : Fin n, |x j| : ℝ) : EReal) := rfl

/-- `l1NormEReal lam` is proper, convex (`0 ≤ lam`), and lower semicontinuous. -/
theorem l1NormEReal_proper_convex_lsc {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.IsProper (l1NormEReal (n := n) lam) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | l1NormEReal lam p.1 ≤ p.2} ∧
      LowerSemicontinuous (l1NormEReal (n := n) lam) := by
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j|) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).add ih
  refine ⟨TauCeti.isProper_coe _, fun p hp q hq a b ha hb hab ↦ ?_,
    (EReal.continuous_coe_iff.mpr (continuous_const.mul hsum_cont)).lowerSemicontinuous⟩
  simp only [Set.mem_ofPred_eq, l1NormEReal_apply, EReal.coe_le_coe_iff, Prod.smul_fst,
    Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul, PiLp.add_apply,
    PiLp.smul_apply] at hp hq ⊢
  have hsum_le : ∑ j : Fin n, |a * p.1 j + b * q.1 j| ≤
      a * ∑ j : Fin n, |p.1 j| + b * ∑ j : Fin n, |q.1 j| := by
    calc ∑ j : Fin n, |a * p.1 j + b * q.1 j|
        ≤ ∑ j : Fin n, (a * |p.1 j| + b * |q.1 j|) :=
          Finset.sum_le_sum fun j _ ↦ by
            calc |a * p.1 j + b * q.1 j| ≤ |a * p.1 j| + |b * q.1 j| := abs_add_le _ _
              _ = a * |p.1 j| + b * |q.1 j| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ j : Fin n, |p.1 j| + b * ∑ j : Fin n, |q.1 j| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hlam]

/-- Exact proximal operator `prox_{α (λ ‖·‖₁)}(x) = softThreshold (α * λ) x`
(`spp_article.tex:683`). -/
theorem proximalMap_l1NormEReal {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (l1NormEReal lam) α x = EuclideanSpace.softThreshold ((α : ℝ) * lam) x := by
  obtain ⟨hprop, hconv, hlsc⟩ := l1NormEReal_proper_convex_lsc (n := n) hlam
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hα,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hα]
  set p := EuclideanSpace.softThreshold ((α : ℝ) * lam) x
  have hr : l1NormEReal lam p = ((lam * ∑ j : Fin n, |p j| : ℝ) : EReal) := rfl
  rw [TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ (EuclideanSpace ℝ (Fin n))) hr]
  intro w
  rw [innerₗ_apply_apply, l1NormEReal_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hgap : (1 / 2 : ℝ) * ‖x - p‖ ^ 2 + ((α : ℝ) * lam) * ∑ j : Fin n, |p j| +
      (1 / 2 : ℝ) * ‖w - p‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x - w‖ ^ 2 + ((α : ℝ) * lam) * ∑ j : Fin n, |w j| :=
    EuclideanSpace.proximal_gap_softThreshold (mul_nonneg α.coe_nonneg hlam) x w
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hsq : ‖x - w‖ ^ 2 - ‖x - p‖ ^ 2 - ‖w - p‖ ^ 2 = 2 * ⟪x - p, p - w⟫_ℝ := by
    have heq : x - w = (x - p) + (p - w) := by abel
    rw [heq, norm_add_sq_real, norm_sub_rev w p]
    ring
  have hmul : (α : ℝ) * (lam * ∑ j : Fin n, |p j| - lam * ∑ j : Fin n, |w j|) ≤
      ⟪x - p, p - w⟫_ℝ := by
    have h3 : ((α : ℝ) * lam) * ∑ j : Fin n, |p j| - ((α : ℝ) * lam) * ∑ j : Fin n, |w j| ≤
        (1 / 2 : ℝ) * (‖x - w‖ ^ 2 - ‖x - p‖ ^ 2 - ‖w - p‖ ^ 2) := by linarith
    rw [hsq] at h3
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hdiv
  have hinner : (α : ℝ)⁻¹ * ⟪x - p, p - w⟫_ℝ =
      ⟪p, (α : ℝ)⁻¹ • (x - p)⟫_ℝ - ⟪w, (α : ℝ)⁻¹ • (x - p)⟫_ℝ := by
    rw [real_inner_comm (p - w) (x - p), inner_sub_left, mul_sub, real_inner_smul_right,
      real_inner_smul_right]
  rw [innerₗ_apply_apply]
  linarith

/-- Diagonal Clarke generalized Jacobian representative `D = Diag(d_j)` of `softThreshold μ` with
`d_j = 0` if `|x_j| ≤ μ` and `d_j = 1` if `|x_j| > μ` (correcting the `spp_article.tex:683` typo
`|x_i| > μ` to `|x_i| > λ`). -/
def softThresholdDiagCLM {n : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Optimization.piLpBlockDiagCLM fun j : Fin n ↦
    (if |x j| ≤ μ then (0 : ℝ) else 1) • ContinuousLinearMap.id ℝ ℝ

private lemma hasFDerivAt_softThreshold_seq {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    HasFDerivAt (EuclideanSpace.softThreshold μ) (softThresholdDiagCLM μ x)
      (WithLp.toLp 2 fun j : Fin n ↦
        if |x j| ≤ μ then (1 - 1 / ((k : ℝ) + 2)) * x j else x j) := by
  let uk : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦
    if |x j| ≤ μ then (1 - 1 / ((k : ℝ) + 2)) * x j else x j
  have hcoord (j : Fin n) : HasDerivAt (Real.softThreshold μ)
      (if |x j| ≤ μ then 0 else 1) (uk j) := by
    by_cases hj : |x j| ≤ μ
    · simp only [uk, hj, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hfac_lt : |1 - 1 / ((k : ℝ) + 2)| < 1 := by
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).2 (by linarith)
          linarith
        · have : 0 < 1 / ((k : ℝ) + 2) := div_pos one_pos hk_pos
          linarith
      have hlt : |(1 - 1 / ((k : ℝ) + 2)) * x j| < μ := by
        rw [abs_mul]
        rcases (abs_nonneg (x j)).eq_or_lt with hx0 | hxpos
        · rw [← hx0, mul_zero]; exact hμ
        · calc |1 - 1 / ((k : ℝ) + 2)| * |x j| < 1 * |x j| :=
                mul_lt_mul_of_pos_right hfac_lt hxpos
            _ ≤ μ := by linarith
      exact (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
            exact Real.softThreshold_of_abs_le hy.le)
    · simp only [uk, hj, ↓reduceIte]
      rcases lt_abs.mp (lt_of_not_ge hj) with hpos | hneg
      · simpa using ((hasDerivAt_id (x j)).sub_const μ).congr_of_eventuallyEq
          (by filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hpos] with y hy
              exact Real.softThreshold_of_ge hμ.le hy.le)
      · have hneg' : x j < -μ := by linarith
        simpa using ((hasDerivAt_id (x j)).add_const μ).congr_of_eventuallyEq
          (by filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hneg'] with y hy
              exact Real.softThreshold_of_le_neg hμ.le hy.le)
  let eqv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ fun j : Fin n ↦
      Real.softThreshold μ (v j))
      (ContinuousLinearMap.pi fun j : Fin n ↦
        (if |x j| ≤ μ then (0 : ℝ) else 1) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
            eqv.toContinuousLinearMap)) uk := by
    rw [hasFDerivAt_pi]
    intro j
    have hcomp := (hcoord j).comp_hasFDerivAt uk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        eqv.toContinuousLinearMap).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [eqv]
  refine (eqv.symm.toContinuousLinearMap.hasFDerivAt.comp uk hpi).congr_fderiv ?_
  ext v j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
    smul_apply, ContinuousLinearMap.proj_apply, PiLp.continuousLinearEquiv_apply, smul_eq_mul,
    softThresholdDiagCLM, Optimization.piLpBlockDiagCLM_apply, ContinuousLinearMap.id_apply, eqv]

/-- Membership `softThresholdDiagCLM μ x ∈ ∂ (softThreshold μ)(x)` for `0 < μ`. -/
theorem softThresholdDiagCLM_mem_clarkeJacobian {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    softThresholdDiagCLM μ x ∈
      VariationalAnalysis.clarkeJacobian (EuclideanSpace.softThreshold μ) x := by
  refine VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _ ?_
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun j : Fin n ↦
      if |x j| ≤ μ then (1 - 1 / ((k : ℝ) + 2)) * x j else x j
  refine ⟨u, ?_, fun k ↦ (hasFDerivAt_softThreshold_seq hμ x k).differentiableAt, ?_⟩
  · have hpi : Tendsto (fun k : ℕ ↦ fun j : Fin n ↦
        if |x j| ≤ μ then (1 - 1 / ((k : ℝ) + 2)) * x j else x j) atTop (𝓝 x.ofLp) := by
      rw [tendsto_pi_nhds]
      intro j
      by_cases hj : |x j| ≤ μ
      · simp only [hj, ↓reduceIte]
        have hsub : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc]
          norm_num
        have hmul : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * x j) atTop
            (𝓝 ((1 - 0) * x j)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hsub).mul_const (x j)
        simpa only [sub_zero, one_mul] using hmul
      · simp [hj]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto x.ofLp).comp hpi
  · exact tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun k ↦
      (hasFDerivAt_softThreshold_seq hμ x k).fderiv)

/-- Strong semismoothness (`ν = 1`) of `EuclideanSpace.softThreshold μ` (`spp_article.tex:683`). -/
theorem softThreshold_isStronglySemismoothWrtAt {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.IsStronglySemismoothWrtAt (EuclideanSpace.softThreshold μ)
      (VariationalAnalysis.clarkeJacobian (EuclideanSpace.softThreshold μ)) x := by
  let segSet : Fin 3 → Set ℝ := fun
    | 0 => {y | y ≤ -μ}
    | 1 => {y | -μ ≤ y ∧ y ≤ μ}
    | 2 => {y | μ ≤ y}
  let segLin : Fin 3 → ℝ →L[ℝ] ℝ := fun
    | 0 => ContinuousLinearMap.id ℝ ℝ
    | 1 => 0
    | 2 => ContinuousLinearMap.id ℝ ℝ
  let segConst : Fin 3 → ℝ := fun
    | 0 => μ
    | 1 => 0
    | 2 => -μ
  let P : (Fin n → Fin 3) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun s ↦ {y | ∀ j : Fin n, y j ∈ segSet (s j)}
  let A : (Fin n → Fin 3) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Optimization.piLpBlockDiagCLM fun j : Fin n ↦ segLin (s j)
  let b : (Fin n → Fin 3) → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ WithLp.toLp 2 fun j : Fin n ↦ segConst (s j)
  refine Optimization.isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    (EuclideanSpace.continuous_softThreshold μ) (P := P) (fun s ↦ ?_) (fun s ↦ ?_) ?_ A b
    (fun s y hy ↦ ?_) x
  · have heq : P s = ⋂ j : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) ⁻¹' segSet (s j) := by
      ext y; simp [P]
    rw [heq]
    refine isClosed_iInter fun j ↦ IsClosed.preimage (PiLp.continuous_apply 2 _ j) ?_
    generalize hs : s j = i
    fin_cases i
    · exact isClosed_le continuous_id continuous_const
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_le continuous_id continuous_const)
    · exact isClosed_le continuous_const continuous_id
  · intro u hu v hv a c ha hc _ j
    have huj := hu j; have hvj := hv j
    generalize hs : s j = i
    rw [hs] at huj hvj
    fin_cases i
    · change a * u j + c * v j ≤ -μ
      have hu0 : u j ≤ -μ := huj; have hv0 : v j ≤ -μ := hvj; nlinarith
    · exact ⟨by change -μ ≤ a * u j + c * v j; have hu1 := huj.1; have hv1 := hvj.1; nlinarith,
        by change a * u j + c * v j ≤ μ; have hu2 := huj.2; have hv2 := hvj.2; nlinarith⟩
    · change μ ≤ a * u j + c * v j
      have hu0 : μ ≤ u j := huj; have hv0 : μ ≤ v j := hvj; nlinarith
  · ext y
    simp only [mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun j ↦ if y j ≤ -μ then 0 else if y j ≤ μ then 1 else 2, fun j ↦ ?_⟩
    dsimp only
    split_ifs with h1 h2
    · exact h1
    · exact ⟨lt_of_not_ge h1 |>.le, h2⟩
    · exact lt_of_not_ge h2 |>.le
  · ext j
    have hyj := hy j
    simp only [EuclideanSpace.softThreshold_apply, PiLp.add_apply, A, b,
      Optimization.piLpBlockDiagCLM_apply]
    generalize hs : s j = i
    rw [hs] at hyj
    fin_cases i
    · exact Real.softThreshold_of_le_neg hμ hyj
    · change Real.softThreshold μ (y j) = (0 : ℝ →L[ℝ] ℝ) (y j) + 0
      rw [Real.softThreshold_of_abs_le (abs_le.2 hyj), zero_apply, zero_add]
    · change Real.softThreshold μ (y j) = ContinuousLinearMap.id ℝ ℝ (y j) + (-μ)
      rw [Real.softThreshold_of_ge hμ hyj, ContinuousLinearMap.id_apply, sub_eq_add_neg]

private lemma isOrderSemismoothWrtAt_proximalMap_l1NormEReal {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (α : ℝ≥0) (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.IsOrderSemismoothWrtAt 1 (TauCeti.proximalMap (l1NormEReal (n := n) lam) α)
      (VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap (l1NormEReal (n :=
        n) lam) α)) x := by
  have heq : TauCeti.proximalMap (l1NormEReal (n := n) lam) α =
      EuclideanSpace.softThreshold (J := Fin n) ((α : ℝ) * lam) :=
    funext (proximalMap_l1NormEReal (n := n) hlam hα)
  rw [heq]
  exact Optimization.isOrderSemismoothWrtAt_one_iff.2
    (softThreshold_isStronglySemismoothWrtAt (mul_nonneg α.coe_nonneg hlam) x)

/-- `CompositeProblem` instance for sparse `ℓ₁`-logistic regression (`spp_article.tex:664-667`). -/
def logisticRegressionProblem {N n : ℕ} (hN : 0 < N) (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) : CompositeProblem N n (fun _ ↦ 1) where
  N_pos := hN
  A i := Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ b i * a i j
  f _ z := logisticLoss (z 0)
  gradF _ z := WithLp.toLp 2 fun _ : Fin 1 ↦ -(1 + Real.exp (z 0))⁻¹
  f_hasFDerivAt _ z := hasLipschitzGrad_logisticLoss.hasFDerivAt z
  gradF_continuous _ := hasLipschitzGrad_logisticLoss.continuous_grad
  phi := l1NormEReal lam
  phi_proper := (l1NormEReal_proper_convex_lsc hlam).1
  phi_convex := (l1NormEReal_proper_convex_lsc hlam).2.1
  phi_lsc := (l1NormEReal_proper_convex_lsc hlam).2.2

/-- Verification of `MainAssumptions` and `OrderConjugateAssumptions` (`ν = 1`) for sparse
`ℓ₁`-logistic regression (`spp_article.tex:669-683`) for any `0 < lam`. -/
theorem logisticRegression_assumptions {N n : ℕ} (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (MA : MainAssumptions (logisticRegressionProblem hN a b hlam.le))
      (OCA : OrderConjugateAssumptions (logisticRegressionProblem hN a b hlam.le) MA),
      OCA.nu = 1 := by
  let P := logisticRegressionProblem hN a b hlam.le
  let MA : MainAssumptions P :=
    { L := fun _ ↦ (1 / 4 : ℝ≥0)
      gamma := fun _ ↦ 0
      L_add_gamma_pos := fun _ ↦ by norm_num
      gamma_nonneg := fun _ ↦ le_rfl
      f_smooth := fun _ ↦ hasLipschitzGrad_logisticLoss
      f_weakConvex := fun _ ↦ by
        rw [NonsmoothOptimization.isWeaklyConvex_iff]
        change ConvexOn ℝ Set.univ
          (fun w : EuclideanSpace ℝ (Fin 1) ↦ logisticLoss (w 0) + 0 / 2 * ‖w‖ ^ 2)
        simpa only [zero_div, zero_mul, add_zero] using convexOn_logisticLoss
      psiStar := 0
      psi_lower := fun x _ ↦ by
        rw [psiObjReal_apply, fFull_apply]
        have hf_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x) :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg
              (by linarith [Real.exp_pos (-((P.A i).toEuclideanLin x 0))]))
        have hphi_nn : 0 ≤ (P.phi x).toReal := by
          change 0 ≤ ((lam * ∑ j : Fin n, |x j| : ℝ) : EReal).toReal
          rw [EReal.toReal_coe]
          exact mul_nonneg hlam.le (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        linarith
      prox_semismooth := fun α hα x ↦
        (isOrderSemismoothWrtAt_proximalMap_l1NormEReal hlam.le α hα x).isSemismoothWrtAt }
  have hhat_eq (i : Fin N) :
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ (hatFI P MA.gamma i w : EReal)) =
        fun w ↦ (logisticLoss (w 0) : EReal) := by
    ext w; simp [hatFI_apply, P, MA, logisticRegressionProblem]
  have hconj_eq (i : Fin N) :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) := by rw [hhat_eq i]
  have hint_eq (i : Fin N) :
      intDomConj P MA.gamma i = {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo (-1 : ℝ) 0} := by
    rw [intDomConj_def, effDomConj_def, hconj_eq i]
    exact intDomConj_logisticLoss
  obtain ⟨hloc, hord⟩ := logisticLoss_conj_locallyLipschitz_and_stronglySemismooth
  refine ⟨MA, {
    conj_essSmooth :=
      fun i ↦ by rw [hconj_eq i]; exact isRockafellarEssentiallySmooth_logisticLossConj
    intDom_nonempty := fun i ↦ by
      rw [hint_eq i]
      exact ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ), by simp; norm_num⟩
    gradConj_locLip := fun i ↦ by rw [hint_eq i, hconj_eq i]; exact hloc
    gradConj_semismooth := fun i z hz ↦ by
      rw [hint_eq i] at hz; rw [hconj_eq i]; exact (hord z hz).isSemismoothWrtAt
    nu := 1
    nu_pos := zero_lt_one
    nu_le_one := le_rfl
    prox_orderSemismooth := fun α hα x ↦
      isOrderSemismoothWrtAt_proximalMap_l1NormEReal hlam.le α hα x
    gradConj_orderSemismooth := fun i z hz ↦ by
      rw [hint_eq i] at hz; rw [hconj_eq i]; exact hord z hz
  }, rfl⟩

/-! ### Section 6.3: Sparse Student-t Regression (`spp_article.tex:762-799`) -/

/-- Scalar Student-t maximum-likelihood loss `f_std(z) = log(1 + ν̂⁻¹ * (z - b)^2)`
(`spp_article.tex:780`). -/
@[expose] def studentTLoss (nuHat b z : ℝ) : ℝ := Real.log (1 + nuHat⁻¹ * (z - b) ^ 2)

/-- Unfolded definition of `studentTLoss`. -/
theorem studentTLoss_def (nuHat b z : ℝ) :
    studentTLoss nuHat b z = Real.log (1 + nuHat⁻¹ * (z - b) ^ 2) := rfl

@[simp, grind =]
theorem studentTLoss_apply (nuHat b z : ℝ) :
    studentTLoss nuHat b z = Real.log (1 + nuHat⁻¹ * (z - b) ^ 2) := rfl

/-- First derivative `f_std'(z) = 2 * (z - b) / (ν̂ + (b - z)^2)` (`spp_article.tex:782`). -/
theorem hasDerivAt_studentTLoss {nuHat : ℝ} (hnu : 0 < nuHat) (b z : ℝ) :
    HasDerivAt (studentTLoss nuHat b) (2 * (z - b) / (nuHat + (b - z) ^ 2)) z := by
  have hpos : 0 < 1 + nuHat⁻¹ * (z - b) ^ 2 := by positivity
  have hden : nuHat + (b - z) ^ 2 ≠ 0 := by positivity
  have hsub : HasDerivAt (fun w : ℝ ↦ w - b) 1 z := by
    simpa using (hasDerivAt_id z).sub_const b
  have hsq : HasDerivAt (fun w : ℝ ↦ (w - b) ^ 2) (2 * (z - b)) z := by
    simpa [Function.comp_def] using ((hasDerivAt_pow 2 (z - b)).comp z hsub).congr_deriv (by ring)
  have harg : HasDerivAt (fun w : ℝ ↦ 1 + nuHat⁻¹ * (w - b) ^ 2)
      (nuHat⁻¹ * (2 * (z - b))) z := by
    simpa using (hsq.const_mul nuHat⁻¹).const_add (1 : ℝ)
  rw [show studentTLoss nuHat b = fun w ↦ Real.log (1 + nuHat⁻¹ * (w - b) ^ 2) from
    funext (studentTLoss_def nuHat b)]
  refine (harg.log hpos.ne').congr_deriv ?_
  field_simp [hnu.ne', hpos.ne', hden]
  ring

/-- Second derivative `f_std''(z) = 2 * (ν̂ - (b - z)^2) / (ν̂ + (b - z)^2)^2`
(`spp_article.tex:782`). -/
theorem hasDerivAt_deriv_studentTLoss {nuHat : ℝ} (hnu : 0 < nuHat) (b z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 2 * (w - b) / (nuHat + (b - w) ^ 2))
      (2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2) z := by
  have hden : nuHat + (b - z) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun w : ℝ ↦ 2 * (w - b)) 2 z := by
    simpa using ((hasDerivAt_id z).sub_const b).const_mul (2 : ℝ)
  have hden_d : HasDerivAt (fun w : ℝ ↦ nuHat + (b - w) ^ 2) (-2 * (b - z)) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ b - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub b
    have h2 : HasDerivAt (fun w : ℝ ↦ (b - w) ^ 2) (-2 * (b - z)) z := by
      simpa [Function.comp_def] using ((hasDerivAt_pow 2 (b - z)).comp z h1).congr_deriv (by ring)
    exact h2.const_add nuHat
  refine (hnum.div hden_d hden).congr_deriv ?_
  field_simp [hden]
  ring

/-- Sharp lower bound `-(4 ν̂)⁻¹ ≤ f_std''(z)` (`spp_article.tex:784`). -/
theorem neg_inv_four_mul_le_secondDeriv_studentTLoss {nuHat : ℝ} (hnu : 0 < nuHat) (b z : ℝ) :
    -(4 * nuHat)⁻¹ ≤ 2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2 := by
  have hsq : 0 ≤ (3 * nuHat - (b - z) ^ 2) ^ 2 / (4 * nuHat * (nuHat + (b - z) ^ 2) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid : 2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2 - -(4 * nuHat)⁻¹ =
      (3 * nuHat - (b - z) ^ 2) ^ 2 / (4 * nuHat * (nuHat + (b - z) ^ 2) ^ 2) := by
    have h1 : nuHat ≠ 0 := hnu.ne'
    have h2 : nuHat + (b - z) ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  linarith

/-- Attainment of the minimum second derivative `-(4 ν̂)⁻¹` at `z = b ± √(3 ν̂)`
(`spp_article.tex:784`). -/
theorem secondDeriv_studentTLoss_eq_neg_inv_four_mul {nuHat : ℝ} (hnu : 0 < nuHat) (b : ℝ) :
    2 * (nuHat - (b - (b + Real.sqrt (3 * nuHat))) ^ 2) /
        (nuHat + (b - (b + Real.sqrt (3 * nuHat))) ^ 2) ^ 2 = -(4 * nuHat)⁻¹ ∧
      2 * (nuHat - (b - (b - Real.sqrt (3 * nuHat))) ^ 2) /
        (nuHat + (b - (b - Real.sqrt (3 * nuHat))) ^ 2) ^ 2 = -(4 * nuHat)⁻¹ := by
  have hsq : Real.sqrt (3 * nuHat) ^ 2 = 3 * nuHat := Real.sq_sqrt (by positivity)
  have h1 : nuHat ≠ 0 := hnu.ne'
  refine ⟨?_, ?_⟩
  · have heq : (b - (b + Real.sqrt (3 * nuHat))) ^ 2 = 3 * nuHat := by
      calc (b - (b + Real.sqrt (3 * nuHat))) ^ 2 = Real.sqrt (3 * nuHat) ^ 2 := by ring
        _ = 3 * nuHat := hsq
    rw [heq]; field_simp [h1]; ring
  · have heq : (b - (b - Real.sqrt (3 * nuHat))) ^ 2 = 3 * nuHat := by
      calc (b - (b - Real.sqrt (3 * nuHat))) ^ 2 = Real.sqrt (3 * nuHat) ^ 2 := by ring
        _ = 3 * nuHat := hsq
    rw [heq]; field_simp [h1]; ring

/-- Upper bound `|f_std''(z)| ≤ 2 / ν̂`. -/
theorem abs_secondDeriv_studentTLoss_le {nuHat : ℝ} (hnu : 0 < nuHat) (b z : ℝ) :
    |2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2| ≤ 2 / nuHat := by
  have hden_pos : 0 < nuHat + (b - z) ^ 2 := by positivity
  have habs_num : |2 * (nuHat - (b - z) ^ 2)| ≤ 2 * (nuHat + (b - z) ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |nuHat - (b - z) ^ 2| ≤ nuHat + (b - z) ^ 2 := by
      rw [abs_le]; refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (b - z)]
    linarith
  calc |2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2|
      = |2 * (nuHat - (b - z) ^ 2)| / (nuHat + (b - z) ^ 2) ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
    _ ≤ (2 * (nuHat + (b - z) ^ 2)) / (nuHat + (b - z) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right habs_num (sq_nonneg _)
    _ = 2 / (nuHat + (b - z) ^ 2) := by field_simp [hden_pos.ne']
    _ ≤ 2 / nuHat := div_le_div_of_nonneg_left (by norm_num) hnu (by linarith [sq_nonneg (b - z)])

/-- `(4 ν̂)⁻¹`-weak convexity of `w ↦ studentTLoss nuHat b (w 0)` (`spp_article.tex:784`). -/
theorem isWeaklyConvex_studentTLoss {nuHat : ℝ} (hnu : 0 < nuHat) (b : ℝ) :
    NonsmoothOptimization.IsWeaklyConvex ((4 * nuHat)⁻¹)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ studentTLoss nuHat b (w 0)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦
      studentTLoss nuHat b (w 0) + (4 * nuHat)⁻¹ / 2 * ‖w‖ ^ 2) =
      fun w : EuclideanSpace ℝ (Fin 1) ↦
        studentTLoss nuHat b (w 0) + (4 * nuHat)⁻¹ / 2 * (w 0) ^ 2 := by
    ext w; rw [EuclideanSpace.real_norm_sq_eq]; simp
  rw [heq]
  refine convexOn_fin1_of_deriv2_nonneg
    (f := fun z ↦ studentTLoss nuHat b z + (4 * nuHat)⁻¹ / 2 * z ^ 2)
    (f' := fun z ↦ 2 * (z - b) / (nuHat + (b - z) ^ 2) + (4 * nuHat)⁻¹ * z)
    (f'' := fun z ↦ 2 * (nuHat - (b - z) ^ 2) / (nuHat + (b - z) ^ 2) ^ 2 + (4 * nuHat)⁻¹)
    (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
  · have hq : HasDerivAt (fun w : ℝ ↦ (4 * nuHat)⁻¹ / 2 * w ^ 2) ((4 * nuHat)⁻¹ * z) z := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow 2 z).const_mul ((4 * nuHat)⁻¹ / 2)
    exact (hasDerivAt_studentTLoss hnu b z).add hq
  · have hq : HasDerivAt (fun w : ℝ ↦ (4 * nuHat)⁻¹ * w) ((4 * nuHat)⁻¹) z := by
      simpa using (hasDerivAt_id z).const_mul (4 * nuHat)⁻¹
    exact (hasDerivAt_deriv_studentTLoss hnu b z).add hq
  · linarith [neg_inv_four_mul_le_secondDeriv_studentTLoss hnu b z]

/-- `(2 / ν̂)`-Lipschitz smoothness of `w ↦ studentTLoss nuHat b (w 0)`. -/
theorem hasLipschitzGrad_studentTLoss {nuHat : ℝ} (hnu : 0 < nuHat) (b : ℝ) :
    TauCeti.HasLipschitzGrad (2 / nuHat)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ studentTLoss nuHat b (w 0))
      (fun w : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * (w 0 - b) / (nuHat + (b - w 0) ^ 2)) :=
  hasLipschitzGrad_fin1_of_deriv2 (by positivity) (hasDerivAt_studentTLoss hnu b)
    (hasDerivAt_deriv_studentTLoss hnu b) (abs_secondDeriv_studentTLoss_le hnu b)

/-- Cubic first-order optimality equivalence (`eqn:foc_fstar`, `spp_article.tex:789-792`):
`x - f_std'(z) - γ z = 0 ↔`
`-γ z^3 + (x + 2 γ b) z^2 + (-2 b x - 2 - γ ν̂ - γ b^2) z + (x ν̂ + x b^2 + 2 b) = 0`. -/
theorem studentT_cubic_foc_iff {nuHat : ℝ} (hnu : 0 < nuHat) (b γ x z : ℝ) :
    x - 2 * (z - b) / (nuHat + (b - z) ^ 2) - γ * z = 0 ↔
      -γ * z ^ 3 + (x + 2 * γ * b) * z ^ 2 + (-2 * b * x - 2 - γ * nuHat - γ * b ^ 2) * z +
        (x * nuHat + x * b ^ 2 + 2 * b) = 0 := by
  have hden : nuHat + (b - z) ^ 2 ≠ 0 := by positivity
  have hident : -γ * z ^ 3 + (x + 2 * γ * b) * z ^ 2 +
      (-2 * b * x - 2 - γ * nuHat - γ * b ^ 2) * z + (x * nuHat + x * b ^ 2 + 2 * b) =
      (x - 2 * (z - b) / (nuHat + (b - z) ^ 2) - γ * z) * (nuHat + (b - z) ^ 2) := by
    field_simp [hden]; ring
  rw [hident, mul_eq_zero]
  exact (or_iff_left hden).symm

/-- `C²` conjugate properties of `z ↦ studentTLoss nuHat b (z 0) + (γ / 2) * ‖z‖^2` for
`γ > (4 ν̂)⁻¹` via `conjugateDeriv_c2` (`spp_article.tex:794-798`). -/
theorem studentTHat_conjugate_c2 {nuHat : ℝ} (hnu : 0 < nuHat) (b : ℝ) {γ : ℝ}
    (hγ : (4 * nuHat)⁻¹ < γ) :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun w ↦ studentTLoss nuHat b (w 0) + (γ / 2) * ‖w‖ ^ 2
    let hStar : EuclideanSpace ℝ (Fin 1) → EReal :=
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) (fun w ↦ (h w : EReal))
    let hStarR : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (hStar x).toReal
    (∀ x, hStar x ≠ ⊤) ∧
      VariationalAnalysis.IsRockafellarEssentiallySmooth hStar ∧
      LocallyLipschitzOn Set.univ (gradient hStarR) ∧
      ∀ z : EuclideanSpace ℝ (Fin 1),
        Optimization.IsOrderSemismoothWrtAt 1 (gradient hStarR)
          (VariationalAnalysis.clarkeJacobian (gradient hStarR)) z := by
  intro h hStar hStarR
  have hμ : 0 < γ - (4 * nuHat)⁻¹ := sub_pos.mpr hγ
  have hstr : StrongConvexOn Set.univ (γ - (4 * nuHat)⁻¹) h := by
    rw [strongConvexOn_iff_convex]
    refine (NonsmoothOptimization.isWeaklyConvex_iff.mp
      (isWeaklyConvex_studentTLoss hnu b)).congr fun w _ ↦ ?_
    simp only [h]; ring
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun w ↦ w 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have hc3 : ContDiff ℝ 3 h :=
    ((contDiff_const.add (contDiff_const.mul ((proj.contDiff.sub contDiff_const).pow 2))).log
      fun w ↦ by positivity).add (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ)))
  obtain ⟨zStar, hfin, hc2_star, hmax_real, _, hgrad_eq, _⟩ :=
    conjugateDeriv_c2 hμ hstr (hc3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hdom_univ : {x : EuclideanSpace ℝ (Fin 1) | hStar x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hfin x).2
  have hint_univ : interior {x : EuclideanSpace ℝ (Fin 1) | hStar x ≠ ⊤} = Set.univ := by
    rw [hdom_univ, interior_univ]
  have hess_star : VariationalAnalysis.IsRockafellarEssentiallySmooth hStar := by
    rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, hint_univ, frontier_univ]
    exact ⟨Set.univ_nonempty, fun x _ ↦ (hc2_star.differentiable (by norm_num) x),
      fun _ hmem ↦ False.elim hmem⟩
  have hgrad_h_c2 : ContDiff ℝ 2 (gradient h) := by
    have hfd : ContDiff ℝ 2 (fderiv ℝ h) :=
      hc3.fderiv_right (m := (2 : ℕ∞)) (by norm_num : ((2 : WithTop ℕ∞) + 1) ≤ 3)
    have heq : gradient h =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearEquiv ∘
          fderiv ℝ h :=
      funext fun w ↦ (InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp hfd
  have hdiff_h : Differentiable ℝ h :=
    (hc3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num)
  have hinv_grad (x : EuclideanSpace ℝ (Fin 1)) : gradient h (gradient hStarR x) = x := by
    have hx_max := (hmax_real x (zStar x)).1 rfl
    rw [← hgrad_eq x] at hx_max
    have hmin : IsMinOn (fun w ↦ h w - ⟪x, w⟫_ℝ) Set.univ (gradient hStarR x) := by
      rw [isMinOn_univ_iff]; intro w
      have := isMaxOn_univ_iff.1 hx_max w; linarith
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, w⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x) (gradient hStarR x) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, w⟫_ℝ) =
          ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x) :=
        funext fun w ↦ (InnerProductSpace.toDual_apply_apply).symm
      rw [heq]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x).hasFDerivAt
    have hlmin : IsLocalMin (fun w ↦ h w - ⟪x, w⟫_ℝ) (gradient hStarR x) :=
      Filter.Eventually.of_forall fun w ↦ hmin (Set.mem_univ w)
    have h0 := hlmin.hasFDerivAt_eq_zero
      (((hdiff_h (gradient hStarR x)).hasGradientAt.hasFDerivAt).sub hlin)
    exact (InnerProductSpace.toDual ℝ _).injective (sub_eq_zero.mp (by
      simpa [toDual_gradient] using h0))
  have hcoerc (z v : EuclideanSpace ℝ (Fin 1)) :
      (γ - (4 * nuHat)⁻¹) * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator h z v, v⟫_ℝ := by
    set q : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ h w - ((γ - (4 * nuHat)⁻¹) / 2) * ‖w‖ ^ 2
    have hq_conv : ConvexOn ℝ Set.univ q := strongConvexOn_iff_convex.1 hstr
    have hq_diff : ∀ w, DifferentiableAt ℝ q w := fun w ↦
      (hdiff_h w).sub ((differentiableAt_id.norm_sq (𝕜 := ℝ)).const_mul ((γ - (4 * nuHat)⁻¹) / 2))
    have hq_grad (w : EuclideanSpace ℝ (Fin 1)) :
        gradient q w = gradient h w - (γ - (4 * nuHat)⁻¹) • w := by
      have hquad := ((TauCeti.hasGradientAt_norm_sq_sub
        (0 : EuclideanSpace ℝ (Fin 1)) w).hasFDerivAt).const_mul ((γ - (4 * nuHat)⁻¹) / 2)
      have hfd1 := ((hdiff_h w).hasGradientAt.hasFDerivAt).sub hquad
      have hfd2 : HasFDerivAt q
          (InnerProductSpace.toDual ℝ _ (gradient h w - (γ - (4 * nuHat)⁻¹) • w)) w := by
        refine (hfd1.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
        · simp [q]
        · ext u; simp [sub_zero, smul_smul]
      exact hfd2.hasGradientAt.gradient.trans (LinearIsometryEquiv.symm_apply_apply _ _)
    have hq_grad_deriv : HasFDerivAt (gradient q)
        (TauCeti.hessianOperator h z -
          (γ - (4 * nuHat)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) z := by
      rw [show gradient q = fun w ↦ gradient h w - (γ - (4 * nuHat)⁻¹) • w from funext hq_grad]
      have hh : HasFDerivAt (gradient h) (TauCeti.hessianOperator h z) z := by
        rw [← TauCeti.fderiv_gradient]
        exact (hgrad_h_c2.differentiable (by norm_num) z).hasFDerivAt
      exact hh.sub ((hasFDerivAt_id z).const_smul (γ - (4 * nuHat)⁻¹))
    have hge := (ConvexOn.isPositive_of_hasFDerivAt_gradient hq_conv Filter.univ_mem
      (Filter.Eventually.of_forall hq_diff) hq_grad_deriv).2 v
    change 0 ≤ ⟪(TauCeti.hessianOperator h z -
      (γ - (4 * nuHat)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v, v⟫_ℝ at hge
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hge
    linarith
  have hgrad_star_c2 : ContDiff ℝ 2 (gradient hStarR) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    set z := gradient hStarR x
    let e := TauCeti.continuousLinearEquivOfCoercive hμ (hcoerc z)
    have hc2_z : ContDiffAt ℝ 2 h z :=
      (hc3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    have hgrad_c2 : ContDiffAt ℝ 2 (gradient h) z := hgrad_h_c2.contDiffAt
    have hfd_h : HasFDerivAt (gradient h) (e : _ →L[ℝ] _) z := by
      rw [TauCeti.coe_continuousLinearEquivOfCoercive]
      exact hc2_z.hasStrictFDerivAt_gradient.hasFDerivAt
    have hloc_inv : ContDiffAt ℝ 2 (hgrad_c2.localInverse hfd_h (by norm_num)) (gradient h z) :=
      hgrad_c2.to_localInverse hfd_h (by norm_num)
    rw [hinv_grad x] at hloc_inv
    have hstr_z : HasStrictFDerivAt (gradient h) (e : _ →L[ℝ] _) z := by
      rw [TauCeti.coe_continuousLinearEquivOfCoercive]; exact hc2_z.hasStrictFDerivAt_gradient
    have hcont_star : ContinuousAt (gradient hStarR) x := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ hStarR) := hc2_star.fderiv_right (m :=
        (1 : ℕ∞)) (by norm_num)
      have heq : gradient hStarR =
          ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearEquiv ∘
            fderiv ℝ hStarR :=
        funext fun w ↦ (InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp
        hfd).continuous.continuousAt
    have hpulled : ∀ᶠ w in 𝓝 x,
        hgrad_c2.localInverse hfd_h (by norm_num) (gradient h (gradient hStarR w)) =
          gradient hStarR w :=
      hcont_star.eventually hstr_z.eventually_left_inverse
    exact hloc_inv.congr_of_eventuallyEq (hpulled.mono fun w hw ↦ by rwa [hinv_grad w,
      eq_comm] at hw)
  refine ⟨fun x ↦ (hfin x).2, hess_star, fun x _ ↦ ?_, fun z ↦
    Optimization.isOrderSemismoothWrtAt_one_iff.2
      (isStronglySemismoothWrtAt_of_contDiffAt hgrad_star_c2.contDiffAt)⟩
  obtain ⟨K, t, ht, hLip⟩ := (hgrad_star_c2.contDiffAt.of_le (by norm_num)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

/-- `CompositeProblem` instance for sparse Student-t regression (`eqn:tstudent_problem`,
`spp_article.tex:775-778`). -/
def studentTRegressionProblem {N n : ℕ} (hN : 0 < N) {nuHat : ℝ} (hnu : 0 < nuHat)
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    CompositeProblem N n (fun _ ↦ 1) where
  N_pos := hN
  A i := Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ a i j
  f i z := studentTLoss nuHat (b i) (z 0)
  gradF i z := WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * (z 0 - b i) / (nuHat + (b i - z 0) ^ 2)
  f_hasFDerivAt i z := (hasLipschitzGrad_studentTLoss hnu (b i)).hasFDerivAt z
  gradF_continuous i := (hasLipschitzGrad_studentTLoss hnu (b i)).continuous_grad
  phi := l1NormEReal lam
  phi_proper := (l1NormEReal_proper_convex_lsc hlam).1
  phi_convex := (l1NormEReal_proper_convex_lsc hlam).2.1
  phi_lsc := (l1NormEReal_proper_convex_lsc hlam).2.2

/-- Verification of `MainAssumptions` and `OrderConjugateAssumptions` (`ν = 1`, `𝒟_i = ℝ`) for
sparse Student-t regression (`spp_article.tex:780-798`) whenever `0 < nuHat`, `0 < lam`, and
`γ > (4 ν̂)⁻¹`. -/
theorem studentTRegression_assumptions {N n : ℕ} (hN : 0 < N) {nuHat : ℝ} (hnu : 0 < nuHat)
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ} (hγ : (4 * nuHat)⁻¹ < γ) :
    ∃ (MA : MainAssumptions (studentTRegressionProblem hN hnu a b hlam.le))
      (OCA : OrderConjugateAssumptions (studentTRegressionProblem hN hnu a b hlam.le) MA),
      OCA.nu = 1 := by
  let P := studentTRegressionProblem hN hnu a b hlam.le
  have hγ_pos : 0 < γ := lt_trans (by positivity) hγ
  have hL_coe : ((Real.toNNReal (2 / nuHat) : ℝ≥0) : ℝ) = 2 / nuHat :=
    Real.coe_toNNReal _ (div_nonneg (by norm_num) hnu.le)
  let MA : MainAssumptions P :=
    { L := fun _ ↦ Real.toNNReal (2 / nuHat)
      gamma := fun _ ↦ γ
      L_add_gamma_pos := fun _ ↦ by
        rw [hL_coe]; have hLpos : 0 < 2 / nuHat := div_pos (by norm_num) hnu; linarith
      gamma_nonneg := fun _ ↦ hγ_pos.le
      f_smooth := fun i ↦ by
        rw [hL_coe]; exact hasLipschitzGrad_studentTLoss hnu (b i)
      f_weakConvex := fun i ↦ (isWeaklyConvex_studentTLoss hnu (b i)).mono hγ.le
      psiStar := 0
      psi_lower := fun x _ ↦ by
        rw [psiObjReal_apply, fFull_apply]
        have hf_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x) :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by
              have harg : 0 ≤ nuHat⁻¹ * ((P.A i).toEuclideanLin x 0 - b i) ^ 2 :=
                mul_nonneg (inv_nonneg.mpr hnu.le) (sq_nonneg _)
              linarith))
        have hphi_nn : 0 ≤ (P.phi x).toReal := by
          change 0 ≤ ((lam * ∑ j : Fin n, |x j| : ℝ) : EReal).toReal
          rw [EReal.toReal_coe]
          exact mul_nonneg hlam.le (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        linarith
      prox_semismooth := fun α hα x ↦
        (isOrderSemismoothWrtAt_proximalMap_l1NormEReal hlam.le α hα x).isSemismoothWrtAt }
  have hhat_eq (i : Fin N) :
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ (hatFI P MA.gamma i w : EReal)) =
        fun w ↦ ((studentTLoss nuHat (b i) (w 0) + (γ / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by
    ext w; simp [hatFI_apply, P, MA, studentTRegressionProblem]
  have hconj_eq (i : Fin N) :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ ((studentTLoss nuHat (b i) (w 0) + (γ / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) := by
    rw [hhat_eq i]
  have hint_eq (i : Fin N) : intDomConj P MA.gamma i = Set.univ := by
    rw [intDomConj_def, effDomConj_def, hconj_eq i]
    have hdom : {z : EuclideanSpace ℝ (Fin 1) |
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun w ↦ ((studentTLoss nuHat (b i) (w 0) + (γ / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) z ≠ ⊤} =
        Set.univ :=
      Set.eq_univ_of_forall fun z ↦ (studentTHat_conjugate_c2 hnu (b i) hγ).1 z
    rw [hdom, interior_univ]
  refine ⟨MA, {
    conj_essSmooth := fun i ↦ by rw [hconj_eq i]; exact (studentTHat_conjugate_c2 hnu (b i) hγ).2.1
    intDom_nonempty := fun i ↦ by rw [hint_eq i]; exact Set.univ_nonempty
    gradConj_locLip := fun i ↦ by
      rw [hint_eq i, hconj_eq i]; exact (studentTHat_conjugate_c2 hnu (b i) hγ).2.2.1
    gradConj_semismooth := fun i z _ ↦ by
      rw [hconj_eq i]; exact ((studentTHat_conjugate_c2 hnu (b i) hγ).2.2.2 z).isSemismoothWrtAt
    nu := 1
    nu_pos := zero_lt_one
    nu_le_one := le_rfl
    prox_orderSemismooth := fun α hα x ↦
      isOrderSemismoothWrtAt_proximalMap_l1NormEReal hlam.le α hα x
    gradConj_orderSemismooth := fun i z _ ↦ by
      rw [hconj_eq i]; exact (studentTHat_conjugate_c2 hnu (b i) hγ).2.2.2 z
  }, rfl⟩

/-! ### Unconditional Non-Degenerate Witness and Formalization Note Counterexamples -/

/-- Unconditional non-degenerate witness (`N = 2`, `n = 2`, `A_0 ≠ 0`, `A_1 ≠ 0`, `λ = 1 > 0`)
inhabiting `CompositeProblem`, `MainAssumptions`, `ConjugateAssumptions`, and
`OrderConjugateAssumptions` (`ν = 1`) simultaneously without any unproved assumptions. -/
theorem exists_nondegenerate_snspp_assumptions :
    ∃ (P : CompositeProblem 2 2 (fun _ ↦ 1)) (MA : MainAssumptions P)
      (OCA : OrderConjugateAssumptions P MA),
      P.A 0 ≠ 0 ∧ P.A 1 ≠ 0 ∧ OCA.nu = 1 := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let b : Fin 2 → ℝ := ![1, -1]
  obtain ⟨MA, OCA, hnu⟩ := logisticRegression_assumptions (by norm_num : 0 < 2) a b zero_lt_one
  refine ⟨logisticRegressionProblem (by norm_num : 0 < 2) a b zero_le_one, MA, OCA, ?_, ?_, hnu⟩
  · intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [logisticRegressionProblem, a, b] at h
  · intro h1
    have h := congrFun (congrFun h1 0) 1
    simp [logisticRegressionProblem, a, b] at h

/-- **Formalization Note 1 (`spp_article.tex:671-676`, equation (6.3))**:
Equation (6.3) writes `f_log*(z) = -z log(-z) + (1+z) log(1+z)` for `-1 < z < 0` and `+∞`
"otherwise", whereas at the boundary points `z = 0` and `z = -1` the Fenchel conjugate equals `0`
(`fenchelConjugate_logisticLoss_zero`, `fenchelConjugate_logisticLoss_neg_one`), not `+∞`. -/
theorem logisticLoss_fenchelConjugate_literal_false :
    ¬ (∀ z : EuclideanSpace ℝ (Fin 1), z 0 ∉ Set.Ioo (-1 : ℝ) 0 →
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (logisticLoss (w 0) : EReal)) z = ⊤) := by
  intro hall
  have h0 := hall 0 (by simp)
  rw [fenchelConjugate_logisticLoss_zero] at h0
  exact EReal.coe_ne_top (0 : ℝ) h0

/-- **Formalization Note 2 (`spp_article.tex:449` / `alg:semismooth_newton` &
`thm:ssn_convergence`)**:
For `H = diag(1, 100)` (`1`-strongly positive definite and symmetric on `ℝ²`), `g = (1/8, 1)`, and
`d = (1/4, -1/100)`, the norm residual criterion `‖H d + g‖ ≤ min (1/2) (‖g‖ ^ (1 + 1))` holds
with `γ = 1/2` and `τ = 1`, yet `0 < ⟪g, d⟫` (an ascent direction). This demonstrates why
`alg:semismooth_newton` requires CG Galerkin orthogonality `⟪(W + η_j I) d^j + 𝒱(ξ^j), d^j⟫ ≤ 0`.
-/
theorem exists_ssn_residual_without_galerkin_ascent :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g d : EuclideanSpace ℝ (Fin 2)),
      (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
      (∀ v, ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) ∧
      ‖H d + g‖ ≤ min (1 / 2 : ℝ) (‖g‖ ^ (1 + (1 : ℝ))) ∧
      0 < ⟪g, d⟫_ℝ := by
  obtain ⟨H, g, d, hsymm, hcoerc, hres, hasc⟩ :=
    Optimization.exists_ascent_of_unguarded_min_pow_fin2
  exact ⟨H, g, d, hsymm, fun v ↦ by simpa using hcoerc v, hres, hasc⟩

/-- **Appendix B step-size bound check (`spp_article.tex:1251` in `proof:thm:general_case`)**:
Confirms that `α⁻¹ ≥ (MBar + LBar) * m / (m - (1 - ηBar)) + LBar * m / √(2 b)` in
`spp_article.tex:1251` implies nonpositivity `ν³ ≤ 0` of the Appendix B coefficient. -/
theorem appendixB_nu3_le_zero_of_step_bound {m b : ℕ} {ηBar LBar MBar α : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hη0 : 0 < ηBar) (hη1 : ηBar < 1)
    (hL : 0 < LBar) (hM : 0 ≤ MBar) (hα : 0 < α)
    (hstep : α⁻¹ ≥ (MBar + LBar) * (m : ℝ) / ((m : ℝ) - (1 - ηBar)) +
      LBar * (m : ℝ) / Real.sqrt (2 * (b : ℝ))) :
    (1 - ηBar) / (2 * (m : ℝ) * α) + MBar / 2 + LBar / 2 +
      LBar * ((m : ℝ) - 1) / (2 * Real.sqrt (2 * (b : ℝ))) +
      LBar * ηBar / (2 * Real.sqrt (2 * (b : ℝ))) - 1 / (2 * α) ≤ 0 := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hden1 : 0 < (m : ℝ) - (1 - ηBar) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (b : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hstep hden1.le
  have h1 : ((m : ℝ) - (1 - ηBar)) * ((MBar + LBar) * (m : ℝ) / ((m : ℝ) - (1 - ηBar)) +
      LBar * (m : ℝ) / Real.sqrt (2 * (b : ℝ))) =
      (MBar + LBar) * (m : ℝ) +
        LBar * (m : ℝ) * ((m : ℝ) - (1 - ηBar)) / Real.sqrt (2 * (b : ℝ)) := by
    field_simp [hden1.ne', hsqrt_pos.ne']
  rw [h1] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤
    2 * (m : ℝ)))
  have h2 : ((m : ℝ) - (1 - ηBar)) * α⁻¹ * (2 * (m : ℝ))⁻¹ =
      1 / (2 * α) - (1 - ηBar) / (2 * (m : ℝ) * α) := by
    field_simp [hm_pos.ne', hα.ne']
  have h3 : ((MBar + LBar) * (m : ℝ) +
      LBar * (m : ℝ) * ((m : ℝ) - (1 - ηBar)) / Real.sqrt (2 * (b : ℝ))) * (2 * (m : ℝ))⁻¹ =
      MBar / 2 + LBar / 2 + LBar * ((m : ℝ) - 1) / (2 * Real.sqrt (2 * (b : ℝ))) +
        LBar * ηBar / (2 * Real.sqrt (2 * (b : ℝ))) := by
    field_simp [hm_pos.ne', hsqrt_pos.ne']
    ring
  rw [h2, h3] at hmul2
  linarith

end Papers.arxiv_2204_00406
