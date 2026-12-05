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

public import Papers.arxiv_2204_00406.SubproblemNewton

import PaperLib.Optimization.FirstOrder.SemismoothCalculus
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Necessity of Sublevel Containment for Subproblem Semismooth Newton Convergence

Constructs an explicit `N = 1, n = 1, b = 1` composite optimization instance (`boundaryTrapProblem`)
demonstrating that the sublevel containment assumption
`hsub : {ζ | subprobUEreal P MA.gamma α κ x v ζ ≤ (subprobU P MA.gamma α κ x v (ξ 0) : EReal)}`
`⊆ domainD P MA.gamma κ` in `SubproblemNewton.ssn_subprob_convergence` (Theorem 4.4 /
 of `arXiv:2204.00406`v1, `spp_article.tex:464-497`) is genuinely
necessary.

## Main declarations

* `Papers.arxiv_2204_00406.boundaryTrapCenter`,
  `Papers.arxiv_2204_00406.boundaryTrapLoss`,
  `Papers.arxiv_2204_00406.boundaryTrapGrad`,
  `Papers.arxiv_2204_00406.boundaryTrapProblem`
* `Papers.arxiv_2204_00406.fenchelConjugate_boundaryTrapLoss_of_norm_le_one`,
  `Papers.arxiv_2204_00406.fenchelConjugate_boundaryTrapLoss_of_one_lt_norm`,
  `Papers.arxiv_2204_00406.effDomConj_boundaryTrapProblem`,
  `Papers.arxiv_2204_00406.intDomConj_boundaryTrapProblem`
* `Papers.arxiv_2204_00406.boundaryTrap_mainAssumptions`,
  `Papers.arxiv_2204_00406.boundaryTrap_orderConjugateAssumptions`
* `Papers.arxiv_2204_00406.exists_compositeProblem_ssn_boundary_trap_without_sublevel`

## Formalization Notes

* In `thm:ssn_convergence` (`spp_article.tex:464-497`), when the open interior conjugate domain
  `𝒟 = domainD P MA.gamma κ` is a proper subset of `ℝ^{m_S}`, the proof claims uniform bounds on
  `λ_max(W_j + η_j I)` along the iterates (`spp_article.tex:493-496`), which requires the initial
  sublevel set `{ζ | 𝒰(ζ) ≤ 𝒰(ξ^0)}` to remain inside `𝒟`.
* In `boundaryTrapProblem`, `f_0(w) = √(1 + ‖w - c‖²)` with `c = (-3, 0)`, `A_0 = 0`, and `φ ≡ 0`,
  so `f_0*` has closed unit ball effective domain, open unit ball interior domain `𝒟 = B(0, 1)`,
  and `C^∞` essentially smooth conjugate, satisfying all of `(A1)–(A5)` and `(Ã3)–(Ã5)` (`ν = 1`).
  Starting from `ξ^0_0 = (-1/2, √(3/4 - 2⁻²⁰))` (`1 - ‖ξ^0_0‖² = 2⁻²⁰`), every exact
  regularized Newton step (`r^j = 0`, Galerkin equality `0 ≤ 0`) exits `B(0, 1)` at Armijo
  exponent `ℓ = 0`, accepts `ℓ = 1` (`β_j = 1/2`), shrinks `√(1 - ‖ξ^j_0‖²)` geometrically by
  at least `6/7`, drives `‖𝒱(ξ^j)‖ → +∞`, and converges to the boundary `‖ζ‖ = 1` outside `𝒟`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Private Calculus, Norm, and Semismoothness Helpers -/

private lemma fin2_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma fin2_coord_abs_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  have hsq : z i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [fin2_norm_sq]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq.1 (by simpa [sq_abs] using hsq)).trans_eq (abs_of_nonneg (norm_nonneg z))

private lemma hasFDerivAt_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c x : E) :
    HasFDerivAt (fun w : E ↦ ‖w - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
  have hsub : HasFDerivAt (fun w : E ↦ w - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hin := (hsub.inner ℝ hsub).congr_of_eventuallyEq
    (.of_forall fun w : E ↦ (real_inner_self_eq_norm_sq (w - c)).symm)
  refine hin.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [real_inner_comm v (x - c), two_mul]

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
  have hc1_xh : ContDiffAt ℝ 1 G (x + h) :=
    (hball hxh_mem).2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [hc1_xh.clarkeJacobian_eq_singleton, Set.mem_singleton_iff] at hM
  subst hM
  let φ : E → F := fun y ↦ G y - fderiv ℝ G (x + h) y
  have hseg_sub : segment ℝ x (x + h) ⊆ Metric.ball x r :=
    (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hxh_mem
  have hderiv_φ : ∀ y ∈ segment ℝ x (x + h),
      HasFDerivWithinAt φ (fderiv ℝ G y - fderiv ℝ G (x + h)) (segment ℝ x (x + h)) y :=
    fun y hy ↦ (((hball (hseg_sub hy)).2.differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.sub
      (fderiv ℝ G (x + h)).hasFDerivAt).hasFDerivWithinAt
  have hbound_φ : ∀ y ∈ segment ℝ x (x + h),
      ‖fderiv ℝ G y - fderiv ℝ G (x + h)‖ ≤ (K : ℝ) * ‖h‖ := fun y hy ↦ by
    have hy_mem := hy
    rw [segment_eq_image] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hlip_y := (lipschitzOnWith_iff_dist_le_mul.1 hLip) _
      (hball (hseg_sub hy_mem)).1 _ (hball hxh_mem).1
    rw [dist_eq_norm, dist_eq_norm] at hlip_y
    have hdiff : ((1 - θ) • x + θ • (x + h)) - (x + h) = (-(1 - θ)) • h := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonpos (neg_nonpos.2 (sub_nonneg.2 hθ.2)), neg_neg]
      at hlip_y
    have hle : 1 - θ ≤ 1 := by linarith [hθ.1]
    exact hlip_y.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg h) hle) K.coe_nonneg)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv_φ hbound_φ
    (convex_segment x (x + h)) (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  have hφ_eq : φ (x + h) - φ x = G (x + h) - G x - fderiv ℝ G (x + h) h := by
    simp only [φ, map_add]
    abel
  have hnorm_sub : ‖(x + h) - x‖ = ‖h‖ := by rw [add_sub_cancel_left]
  rw [hφ_eq, hnorm_sub] at hmv
  exact hmv.trans_eq (by ring)

/-! ### Concrete Loss, Problem, Conjugate, and Standing Assumptions -/

/-- Center `c = (-3, 0) ∈ ℝ²` of the boundary-trap loss. -/
@[expose] def boundaryTrapCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-3 : ℝ), 0]

/-- Unfolded definition of `boundaryTrapCenter`. -/
theorem boundaryTrapCenter_def :
    boundaryTrapCenter = WithLp.toLp 2 ![(-3 : ℝ), 0] := rfl

@[simp, grind =]
theorem boundaryTrapCenter_apply (i : Fin 2) :
    boundaryTrapCenter i = ![(-3 : ℝ), 0] i := rfl

private lemma inner_boundaryTrapCenter (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪boundaryTrapCenter, z⟫_ℝ = -3 * z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [boundaryTrapCenter]
  ring

private lemma norm_sq_boundaryTrapCenter :
    ‖boundaryTrapCenter‖ ^ 2 = 9 := by
  rw [fin2_norm_sq]
  simp [boundaryTrapCenter]
  norm_num

/-- Smooth convex loss `f₀(w) = √(1 + ‖w - c‖²)` on `ℝ²`. -/
@[expose] def boundaryTrapLoss (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2)

/-- Unfolded definition of `boundaryTrapLoss`. -/
theorem boundaryTrapLoss_def (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryTrapLoss w = Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2) := rfl

@[simp, grind =]
theorem boundaryTrapLoss_apply (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryTrapLoss w = Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2) := rfl

/-- Exact gradient `∇ f₀(w) = (1 + ‖w - c‖²)^(-1/2) • (w - c)`. -/
@[expose] def boundaryTrapGrad (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2))⁻¹ • (w - boundaryTrapCenter)

/-- Unfolded definition of `boundaryTrapGrad`. -/
theorem boundaryTrapGrad_def (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryTrapGrad w =
      (Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2))⁻¹ • (w - boundaryTrapCenter) := rfl

@[simp, grind =]
theorem boundaryTrapGrad_apply (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryTrapGrad w =
      (Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2))⁻¹ • (w - boundaryTrapCenter) := rfl

/-- `boundaryTrapLoss` has exact Fréchet gradient `boundaryTrapGrad` everywhere on `ℝ²`. -/
theorem hasFDerivAt_boundaryTrapLoss (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt boundaryTrapLoss (innerSL ℝ (boundaryTrapGrad w)) w := by
  have hpos : 1 + ‖w - boundaryTrapCenter‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y - boundaryTrapCenter‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - boundaryTrapCenter)) w :=
    (hasFDerivAt_norm_sq_sub boundaryTrapCenter w).const_add 1
  have hsqrt := h1.sqrt hpos
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [boundaryTrapGrad_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  ring

/-- `boundaryTrapLoss` has `1`-Lipschitz gradient `boundaryTrapGrad` on `ℝ²`. -/
theorem hasLipschitzGrad_boundaryTrapLoss :
    TauCeti.HasLipschitzGrad 1 boundaryTrapLoss boundaryTrapGrad := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, hasFDerivAt_boundaryTrapLoss, fun x y ↦ ?_⟩
  let D : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun w ↦
      (-(Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2)) ^ 3)⁻¹ •
          (innerSL ℝ (w - boundaryTrapCenter)).smulRight (w - boundaryTrapCenter) +
        (Real.sqrt (1 + ‖w - boundaryTrapCenter‖ ^ 2))⁻¹ •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt boundaryTrapGrad (D w) w := fun w ↦ by
    set u := w - boundaryTrapCenter
    set r := Real.sqrt (1 + ‖u‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖z - boundaryTrapCenter‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ u) w :=
      (hasFDerivAt_norm_sq_sub boundaryTrapCenter w).const_add 1
    have hr_fd : HasFDerivAt (fun z ↦ Real.sqrt (1 + ‖z - boundaryTrapCenter‖ ^ 2))
        (r⁻¹ • innerSL ℝ u) w := by
      refine (h1.sqrt (by positivity)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    have hinv_fd : HasFDerivAt (fun z ↦ (Real.sqrt (1 + ‖z - boundaryTrapCenter‖ ^ 2))⁻¹)
        ((-(r ^ 3)⁻¹) • innerSL ℝ u) w := by
      have h0 := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt w hr_fd
      refine h0.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    have hu_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - boundaryTrapCenter)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w :=
      (hasFDerivAt_id w).sub_const boundaryTrapCenter
    have hsmul := hinv_fd.smul hu_fd
    refine hsmul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [D, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, u, r]
    module
  have hbound : ∀ w : EuclideanSpace ℝ (Fin 2), ‖D w‖ ≤ 1 := fun w ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [one_mul]
    set u := w - boundaryTrapCenter
    set r := Real.sqrt (1 + ‖u‖ ^ 2)
    have hr_sq : r ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_ge1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖u‖])
    have hr_pos : 0 < r := by linarith
    have hnorm_sq : ‖D w h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      have hDw : D w h = r⁻¹ • h + ((-(r ^ 3)⁻¹) * ⟪u, h⟫_ℝ) • u := by
        simp only [D, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, u, r]
        module
      rw [hDw, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
        Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right]
      have hid : (r⁻¹ * ‖h‖) ^ 2 +
          2 * (r⁻¹ * ((-(r ^ 3)⁻¹ * ⟪u, h⟫_ℝ) * ⟪h, u⟫_ℝ)) +
          (|-(r ^ 3)⁻¹ * ⟪u, h⟫_ℝ| * ‖u‖) ^ 2 =
          r⁻¹ ^ 2 * ‖h‖ ^ 2 - (r ^ 3)⁻¹ ^ 2 * ⟪u, h⟫_ℝ ^ 2 * (2 * r ^ 2 - ‖u‖ ^ 2) := by
        simp_rw [mul_pow, sq_abs]
        rw [real_inner_comm h u]
        field_simp [hr_pos.ne']
        ring
      rw [hid]
      have hterm2 : 0 ≤ (r ^ 3)⁻¹ ^ 2 * ⟪u, h⟫_ℝ ^ 2 * (2 * r ^ 2 - ‖u‖ ^ 2) := by
        have h2r : 0 ≤ 2 * r ^ 2 - ‖u‖ ^ 2 := by linarith [hr_sq, sq_nonneg ‖u‖]
        positivity
      have hr_inv_le : r⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, inv_le_one₀ (sq_pos_of_pos hr_pos)]
        linarith [hr_sq, sq_nonneg ‖u‖]
      have hmul_le : r⁻¹ ^ 2 * ‖h‖ ^ 2 ≤ 1 * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hr_inv_le (sq_nonneg ‖h‖)
      linarith
    simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.1 hnorm_sq
  simpa using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hderiv w).hasFDerivWithinAt) (fun w _ ↦ hbound w)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- `boundaryTrapLoss` is convex on `ℝ²`. -/
theorem convexOn_boundaryTrapLoss : ConvexOn ℝ Set.univ boundaryTrapLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [boundaryTrapLoss_apply, smul_eq_mul]
  set u := x - boundaryTrapCenter
  set v := y - boundaryTrapCenter
  have huv_eq : (a • x + b • y) - boundaryTrapCenter = a • u + b • v := by
    have hab1 : a + b - 1 = 0 := by linarith
    calc (a • x + b • y) - boundaryTrapCenter
        = a • (x - boundaryTrapCenter) + b • (y - boundaryTrapCenter) +
            (a + b - 1) • boundaryTrapCenter := by module
      _ = a • u + b • v := by rw [hab1, zero_smul, add_zero]
  rw [huv_eq]
  have hrhs_nn : 0 ≤ a * Real.sqrt (1 + ‖u‖ ^ 2) + b * Real.sqrt (1 + ‖v‖ ^ 2) := by positivity
  refine Real.sqrt_le_iff.2 ⟨hrhs_nn, ?_⟩
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right]
  have hcs : 1 + ⟪u, v⟫_ℝ ≤ Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2) := by
    have h1 : (1 + ⟪u, v⟫_ℝ) ^ 2 ≤ (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
      have hinner := abs_real_inner_le_norm u v
      have hle : 1 + ⟪u, v⟫_ℝ ≤ 1 + ‖u‖ * ‖v‖ := by linarith [(abs_le.1 hinner).2]
      have hge : -(1 + ‖u‖ * ‖v‖) ≤ 1 + ⟪u, v⟫_ℝ := by
        linarith [(abs_le.1 hinner).1, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      have hsq1 : (1 + ⟪u, v⟫_ℝ) ^ 2 ≤ (1 + ‖u‖ * ‖v‖) ^ 2 :=
        sq_le_sq' hge hle
      have hsq2 : (1 + ‖u‖ * ‖v‖) ^ 2 ≤ (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
        have hdiff : (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) - (1 + ‖u‖ * ‖v‖) ^ 2 =
            (‖u‖ - ‖v‖) ^ 2 := by ring
        linarith [sq_nonneg (‖u‖ - ‖v‖)]
      exact hsq1.trans hsq2
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h1
  have hab_sq : a ^ 2 + b ^ 2 + 2 * a * b = 1 := by
    have : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    linarith
  have hmul_ab : 2 * a * b * (1 + ⟪u, v⟫_ℝ) ≤
      2 * a * b * (Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  linarith

/-- Concrete `N = 1, n = 1, m = ![2]` composite problem exhibiting the boundary trap. -/
@[expose] def boundaryTrapProblem : CompositeProblem 1 1 (fun _ ↦ 2) where
  N_pos := Nat.one_pos
  A _ := 0
  f _ := boundaryTrapLoss
  gradF _ := boundaryTrapGrad
  f_hasFDerivAt _ := hasFDerivAt_boundaryTrapLoss
  gradF_continuous _ := hasLipschitzGrad_boundaryTrapLoss.continuous_grad
  phi _ := 0
  phi_proper := TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
  phi_convex := by
    intro p hp q hq a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp))
      (mul_nonneg hb (EReal.coe_nonneg.1 hq)))
  phi_lsc := continuous_const.lowerSemicontinuous

/-- Unfolded definition of `boundaryTrapProblem`. -/
theorem boundaryTrapProblem_def :
    boundaryTrapProblem = {
      N_pos := Nat.one_pos
      A := fun _ ↦ 0
      f := fun _ ↦ boundaryTrapLoss
      gradF := fun _ ↦ boundaryTrapGrad
      f_hasFDerivAt := fun _ ↦ hasFDerivAt_boundaryTrapLoss
      gradF_continuous := fun _ ↦ hasLipschitzGrad_boundaryTrapLoss.continuous_grad
      phi := fun _ ↦ 0
      phi_proper := TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
      phi_convex := by
        intro p hp q hq a b ha hb _
        simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
        exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp))
          (mul_nonneg hb (EReal.coe_nonneg.1 hq)))
      phi_lsc := continuous_const.lowerSemicontinuous
    } := rfl

/-- Exact Fenchel conjugate `f₀*(z) = ⟪c, z⟫ - √(1 - ‖z‖²)` on the closed unit ball `‖z‖ ≤ 1`. -/
theorem fenchelConjugate_boundaryTrapLoss_of_norm_le_one {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ 1) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (boundaryTrapLoss w : EReal)) z =
      ((⟪boundaryTrapCenter, z⟫_ℝ - Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : EReal) := by
  rcases lt_or_eq_of_le hz with hz_lt | hz_eq
  · have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    set s := Real.sqrt (1 - ‖z‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 h1z
    have hs_sq : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1z.le
    let w₀ : EuclideanSpace ℝ (Fin 2) := boundaryTrapCenter + s⁻¹ • z
    have hnorm_w₀ : 1 + ‖w₀ - boundaryTrapCenter‖ ^ 2 = (s⁻¹) ^ 2 := by
      have hsub : w₀ - boundaryTrapCenter = s⁻¹ • z := by simp [w₀]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)]
      field_simp [hs_pos.ne']
      linarith
    have hsqrt_w₀ : Real.sqrt (1 + ‖w₀ - boundaryTrapCenter‖ ^ 2) = s⁻¹ := by
      rw [hnorm_w₀, Real.sqrt_sq (inv_nonneg.2 hs_pos.le)]
    have hgrad_w₀ : boundaryTrapGrad w₀ = z := by
      rw [boundaryTrapGrad_apply, hsqrt_w₀, inv_inv]
      have hsub : w₀ - boundaryTrapCenter = s⁻¹ • z := by simp [w₀]
      rw [hsub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    have hconj := TauCeti.fenchelConjugate_coe_grad_eq convexOn_boundaryTrapLoss
      (hasFDerivAt_boundaryTrapLoss w₀)
    rw [hgrad_w₀] at hconj
    rw [hconj, EReal.coe_eq_coe_iff, boundaryTrapLoss_apply, hsqrt_w₀]
    have hin : ⟪w₀, z⟫_ℝ = ⟪boundaryTrapCenter, z⟫_ℝ + s⁻¹ * ‖z‖ ^ 2 := by
      simp only [w₀, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hin]
    field_simp [hs_pos.ne']
    linarith
  · have hsqrt0 : Real.sqrt (1 - ‖z‖ ^ 2) = 0 := by simp [hz_eq]
    rw [hsqrt0, sub_zero]
    set fStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (boundaryTrapLoss w : EReal))
    have hub : fStar z ≤ (⟪boundaryTrapCenter, z⟫_ℝ : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ _) fun w ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, boundaryTrapLoss_apply]
      set u := w - boundaryTrapCenter
      have hw_eq : w = boundaryTrapCenter + u := by simp [u]
      have hcs : ⟪u, z⟫_ℝ ≤ ‖u‖ := by
        simpa [hz_eq] using real_inner_le_norm u z
      have hu_le : ‖u‖ ≤ Real.sqrt (1 + ‖u‖ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg u)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hin : ⟪w, z⟫_ℝ = ⟪boundaryTrapCenter, z⟫_ℝ + ⟪u, z⟫_ℝ := by
        conv_lhs => rw [hw_eq]
        exact inner_add_left _ _ _
      linarith
    have hfin : fStar z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hub
    have hbot : fStar z ≠ ⊥ := TauCeti.fenchelConjugate_coe_ne_bot _ z
    refine le_antisymm hub ?_
    rw [← EReal.coe_toReal hfin hbot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := ε⁻¹
    have ht_pos : 0 < t := inv_pos.2 hε
    let w : EuclideanSpace ℝ (Fin 2) := boundaryTrapCenter + t • z
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun u ↦ (boundaryTrapLoss u : EReal)) w z
    change ((⟪w, z⟫_ℝ - boundaryTrapLoss w : ℝ) : EReal) ≤ fStar z at hsub
    rw [← EReal.coe_toReal hfin hbot, EReal.coe_le_coe_iff] at hsub
    have hin : ⟪w, z⟫_ℝ = ⟪boundaryTrapCenter, z⟫_ℝ + t := by
      simp [w, inner_add_left, real_inner_smul_left, hz_eq]
    have hloss : boundaryTrapLoss w = Real.sqrt (1 + t ^ 2) := by
      have hsub_w : w - boundaryTrapCenter = t • z := by simp [w]
      rw [boundaryTrapLoss_apply, hsub_w, norm_smul, Real.norm_of_nonneg ht_pos.le, hz_eq,
        mul_one]
    have hsqrt_lt : Real.sqrt (1 + t ^ 2) < t + ε := by
      rw [Real.sqrt_lt' (by positivity)]
      have hte : t * ε = 1 := inv_mul_cancel₀ hε.ne'
      nlinarith [sq_pos_of_pos hε]
    rw [hin, hloss] at hsub
    linarith

/-- Outside the closed unit ball (`1 < ‖z‖`), `f₀*(z) = ⊤`. -/
theorem fenchelConjugate_boundaryTrapLoss_of_one_lt_norm {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 1 < ‖z‖) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (boundaryTrapLoss w : EReal)) z = ⊤ := by
  set fStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun w ↦ (boundaryTrapLoss w : EReal))
  by_contra hne
  have hbot : fStar z ≠ ⊥ := TauCeti.fenchelConjugate_coe_ne_bot _ z
  set M : ℝ := (fStar z).toReal + 1
  have hδ : 0 < ‖z‖ - 1 := sub_pos.2 hz
  let t : ℝ := max 0 ((M + 1 - ⟪boundaryTrapCenter, z⟫_ℝ) / (‖z‖ - 1))
  have ht_nn : 0 ≤ t := le_max_left _ _
  have ht_ge : (M + 1 - ⟪boundaryTrapCenter, z⟫_ℝ) / (‖z‖ - 1) ≤ t := le_max_right _ _
  let w : EuclideanSpace ℝ (Fin 2) := boundaryTrapCenter + t • z
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun u ↦ (boundaryTrapLoss u : EReal)) w z
  change ((⟪w, z⟫_ℝ - boundaryTrapLoss w : ℝ) : EReal) ≤ fStar z at hsub
  rw [← EReal.coe_toReal hne hbot, EReal.coe_le_coe_iff] at hsub
  have hin : ⟪w, z⟫_ℝ = ⟪boundaryTrapCenter, z⟫_ℝ + t * ‖z‖ ^ 2 := by
    simp [w, inner_add_left, real_inner_smul_left]
  have hloss : boundaryTrapLoss w ≤ 1 + t * ‖z‖ := by
    have hsub_w : w - boundaryTrapCenter = t • z := by simp [w]
    rw [boundaryTrapLoss_apply, hsub_w, norm_smul, Real.norm_of_nonneg ht_nn]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hmul_ge : M + 1 - ⟪boundaryTrapCenter, z⟫_ℝ ≤ t * (‖z‖ - 1) :=
    (div_le_iff₀ hδ).1 ht_ge
  have hmul_z : t * (‖z‖ - 1) ≤ t * ‖z‖ * (‖z‖ - 1) := by
    have h1 : t * (‖z‖ - 1) ≤ (t * ‖z‖) * (‖z‖ - 1) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht_nn hz.le) hδ.le
    simpa [mul_assoc] using h1
  have hdiff : t * ‖z‖ ^ 2 - t * ‖z‖ = t * ‖z‖ * (‖z‖ - 1) := by ring
  linarith

/-- Effective domain `effDomConj` of `boundaryTrapProblem` is the closed unit ball. -/
theorem effDomConj_boundaryTrapProblem (γ : Fin 1 → ℝ) (hγ : γ 0 = 0) (i : Fin 1) :
    effDomConj boundaryTrapProblem γ i =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  ext z
  rw [mem_effDomConj_iff, Metric.mem_closedBall, dist_zero_right]
  have hhat : (fun w ↦ (hatFI boundaryTrapProblem γ 0 w : EReal)) =
      fun w ↦ (boundaryTrapLoss w : EReal) := by
    ext w
    simp [hatFI_apply, boundaryTrapProblem, hγ]
  change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun w ↦ (hatFI boundaryTrapProblem γ 0 w : EReal)) z ≠ ⊤ ↔ ‖z‖ ≤ 1
  rw [hhat]
  by_cases hz : ‖z‖ ≤ 1
  · simp only [hz, iff_true]
    rw [fenchelConjugate_boundaryTrapLoss_of_norm_le_one hz]
    exact EReal.coe_ne_top _
  · simp only [hz, iff_false, not_not]
    exact fenchelConjugate_boundaryTrapLoss_of_one_lt_norm (lt_of_not_ge hz)

/-- Interior domain `intDomConj` of `boundaryTrapProblem` is the open unit ball. -/
theorem intDomConj_boundaryTrapProblem (γ : Fin 1 → ℝ) (hγ : γ 0 = 0) (i : Fin 1) :
    intDomConj boundaryTrapProblem γ i =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [intDomConj_def, effDomConj_boundaryTrapProblem γ hγ i, interior_closedBall 0 one_ne_zero]

private lemma proximalMap_zero_eq_id {n : ℕ} {α : ℝ≥0} (hα : 0 < α) :
    TauCeti.proximalMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal)) α = id := by
  funext z
  exact (TauCeti.proximalMap_eq_self_iff_isMinOn
    (TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩)
    (fun p hp q hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
      exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp))
        (mul_nonneg hb (EReal.coe_nonneg.1 hq))))
    continuous_const.lowerSemicontinuous hα z).2 (fun _ _ ↦ (le_rfl : (0 : EReal) ≤ 0))

private lemma boundaryTrap_prox_orderSemismooth {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.IsOrderSemismoothWrtAt 1 (TauCeti.proximalMap boundaryTrapProblem.phi α)
      (VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap boundaryTrapProblem.phi α)) x := by
  have hprox : TauCeti.proximalMap boundaryTrapProblem.phi α = id := by
    change TauCeti.proximalMap (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) α = id
    exact proximalMap_zero_eq_id hα
  rw [hprox]
  have hcj : VariationalAnalysis.clarkeJacobian (id : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1)) =
      fun _ ↦ {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))} := by
    ext y M
    rw [contDiff_id.contDiffAt.clarkeJacobian_eq_singleton, fderiv_id]
  rw [hcj]
  have haff : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) y + (0 : EuclideanSpace ℝ (Fin 1))) =
      id := by
    ext y; simp
  have hoss := Optimization.isOrderSemismoothWrtAt_affine zero_lt_one
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 x
  rw [haff] at hoss
  exact hoss

/-- Verification of `MainAssumptions` (`(A1)–(A3)`) for `boundaryTrapProblem`. -/
@[expose] def boundaryTrap_mainAssumptions : MainAssumptions boundaryTrapProblem where
  L _ := 1
  gamma _ := 0
  L_add_gamma_pos _ := by norm_num
  gamma_nonneg _ := le_rfl
  f_smooth _ := hasLipschitzGrad_boundaryTrapLoss
  f_weakConvex _ :=
    NonsmoothOptimization.isWeaklyConvex_iff.2
      (convexOn_boundaryTrapLoss.congr fun z _ ↦ by simp [boundaryTrapProblem])
  psiStar := 0
  psi_lower x _ := by
    rw [psiObjReal_apply, fFull_apply]
    have hphi : (boundaryTrapProblem.phi x).toReal = 0 := rfl
    have hf : 0 ≤ boundaryTrapLoss ((boundaryTrapProblem.A 0).toEuclideanLin x) :=
      Real.sqrt_nonneg _
    rw [hphi, add_zero]
    simp only [boundaryTrapProblem, Nat.cast_one, inv_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    exact hf
  prox_semismooth _ hα x := by exact (boundaryTrap_prox_orderSemismooth hα x).isSemismoothWrtAt

private noncomputable def conjRealSmooth (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪boundaryTrapCenter, z⟫_ℝ - Real.sqrt (1 - ‖z‖ ^ 2)

private lemma conjRealSmooth_contDiffAt {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiffAt ℝ ⊤ conjRealSmooth z := by
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  have hlin : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪boundaryTrapCenter, y⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) boundaryTrapCenter).contDiff
  have hsq : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) :=
    contDiff_const.sub (contDiff_id.norm_sq (𝕜 := ℝ))
  exact hlin.contDiffAt.sub (hsq.contDiffAt.sqrt h1z)

private lemma hasFDerivAt_conjRealSmooth {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasFDerivAt conjRealSmooth
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (boundaryTrapCenter + (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z)) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪boundaryTrapCenter, y⟫_ℝ)
      (innerSL ℝ boundaryTrapCenter) z :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) boundaryTrapCenter).hasFDerivAt
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    simpa using hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) z
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖y‖ ^ 2))
      (-(Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • innerSL ℝ z) z := by
    have h0 := (hnorm_sq.const_sub 1).sqrt h1z_pos.ne'
    refine h0.congr_fderiv ?_
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul]
    ring
  refine (hlin.sub hsqrt).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

private lemma conj_toReal_eventuallyEq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
      y).toReal) =ᶠ[𝓝 z] conjRealSmooth := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hhat : (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal)) =
      fun w ↦ (boundaryTrapLoss w : EReal) := by
    ext w
    simp [hatFI_apply, boundaryTrapProblem, boundaryTrap_mainAssumptions]
  rw [hhat, fenchelConjugate_boundaryTrapLoss_of_norm_le_one hy.le, EReal.toReal_coe]
  rfl

private lemma gradient_conj_eq_on_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
      y).toReal) z =
      boundaryTrapCenter + (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z :=
  ((hasFDerivAt_conjRealSmooth hz).congr_of_eventuallyEq
    (conj_toReal_eventuallyEq hz)).hasGradientAt.gradient.trans
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _)

private lemma contDiffAt_boundaryTrap_conjGrad {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiffAt ℝ 2 (gradient fun y ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
      y).toReal) z := by
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ (fun y ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
      y).toReal)) z :=
    ((conjRealSmooth_contDiffAt hz).congr_of_eventuallyEq
      (conj_toReal_eventuallyEq hz)).fderiv_right (m := (2 : ℕ∞)) (by norm_num)
  have heq : (gradient fun y : EuclideanSpace ℝ (Fin 2) ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
      y).toReal) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv ∘
        fderiv ℝ (fun y ↦ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
          y).toReal) :=
    funext fun w ↦ (InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hfd

/-- Verification of `OrderConjugateAssumptions` (`(A4)–(A5)`, `(Ã3)–(Ã5)` with `ν = 1`)
for `boundaryTrapProblem`. -/
@[expose] def boundaryTrap_orderConjugateAssumptions :
    OrderConjugateAssumptions boundaryTrapProblem boundaryTrap_mainAssumptions where
  conj_essSmooth i := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    set g : EuclideanSpace ℝ (Fin 2) → EReal := TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
    have hint_eq : interior {x : EuclideanSpace ℝ (Fin 2) | g x ≠ ⊤} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [g, intDomConj_def, effDomConj_def] using
        intDomConj_boundaryTrapProblem boundaryTrap_mainAssumptions.gamma rfl 0
    rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, hint_eq,
      frontier_ball 0 one_ne_zero]
    refine ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, fun z hz ↦ ?_, fun x hx u hu hlim ↦ ?_⟩
    · exact ((conjRealSmooth_contDiffAt hz).differentiableAt (by norm_num)).congr_of_eventuallyEq
        (conj_toReal_eventuallyEq hz)
    · rw [Metric.mem_sphere, dist_zero_right] at hx
      have hgrad_ev : (fun k ↦ ‖gradient (fun z ↦ (g z).toReal) (u k)‖) =
          fun k ↦ ‖boundaryTrapCenter + (Real.sqrt (1 - ‖u k‖ ^ 2))⁻¹ • u k‖ := by
        ext k
        rw [gradient_conj_eq_on_ball (hu k)]
      rw [hgrad_ev]
      have hnorm_lim : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 1) := by
        simpa [hx] using hlim.norm
      have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (1 - ‖u k‖ ^ 2)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, .of_forall fun k ↦ ?_⟩
        · have h0 : Tendsto (fun k ↦ Real.sqrt (1 - ‖u k‖ ^ 2)) atTop
              (𝓝 (Real.sqrt (1 - 1 ^ 2))) :=
            (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt.tendsto.comp
              hnorm_lim
          simpa using h0
        · have huk := hu k
          rw [Metric.mem_ball, dist_zero_right] at huk
          exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (u k)])
      have hinv_lim : Tendsto (fun k ↦ (Real.sqrt (1 - ‖u k‖ ^ 2))⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp hsqrt_lim
      have hprod_lim : Tendsto (fun k ↦ (Real.sqrt (1 - ‖u k‖ ^ 2))⁻¹ * ‖u k‖ -
          ‖boundaryTrapCenter‖) atTop atTop :=
        (Filter.Tendsto.atTop_mul_pos zero_lt_one hinv_lim hnorm_lim).atTop_add
          tendsto_const_nhds
      refine tendsto_atTop_mono (fun k ↦ ?_) hprod_lim
      have h1 := norm_sub_norm_le ((Real.sqrt (1 - ‖u k‖ ^ 2))⁻¹ • u k) (-boundaryTrapCenter)
      rw [norm_neg, sub_neg_eq_add, add_comm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h1
      exact h1
  intDom_nonempty i := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0]
    exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  gradConj_locLip i z hz := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0] at hz
    obtain ⟨K, t, ht, hLip⟩ :=
      ((contDiffAt_boundaryTrap_conjGrad hz).of_le (by norm_num)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩
  gradConj_semismooth i z hz := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0] at hz
    exact (Optimization.isOrderSemismoothWrtAt_one_iff.2
      (isStronglySemismoothWrtAt_of_contDiffAt
        (contDiffAt_boundaryTrap_conjGrad hz))).isSemismoothWrtAt
  nu := 1
  nu_pos := zero_lt_one
  nu_le_one := le_rfl
  prox_orderSemismooth _ hα x := by exact boundaryTrap_prox_orderSemismooth hα x
  gradConj_orderSemismooth i z hz := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0] at hz
    exact Optimization.isOrderSemismoothWrtAt_one_iff.2
      (isStronglySemismoothWrtAt_of_contDiffAt (contDiffAt_boundaryTrap_conjGrad hz))

private lemma moreauEnvMetric_zero_eq_zero {n : ℕ} :
    moreauEnvMetric (scaleEReal (1 : ℝ) (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal)))
      1 1 0 = 0 := by
  have hphi_zero : scaleEReal (1 : ℝ) (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal)) =
      fun _ ↦ (0 : EReal) := by
    ext x
    simp
  rw [hphi_zero, moreauEnvMetric_def]
  simp_rw [Matrix.weightedNorm_one]
  have h0 : (iInf fun y : EuclideanSpace ℝ (Fin n) ↦
      (0 : EReal) + (((1 / (2 * (1 : ℝ))) * ‖0 - y‖ ^ 2 : ℝ) : EReal)) = (0 : EReal) := by
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · refine (iInf_le _ 0).trans_eq ?_
      simp
    · rw [zero_add, EReal.coe_nonneg]
      positivity
  rw [h0, EReal.toReal_zero]

private lemma subprobU_boundaryTrap
    {ζ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))} (hζ : ‖ζ 0‖ < 1) :
    subprobU boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1
        (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 0 ζ =
      -3 * ζ 0 0 - Real.sqrt (1 - ‖ζ 0‖ ^ 2) := by
  rw [subprobU_def, subprobUEreal_apply]
  have hz0 : subprobZ boundaryTrapProblem 1 (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 0 ζ = 0 := by
    ext i
    simp [subprobZ_apply, batchAdjointCLM_apply, boundaryTrapProblem]
  have hhat : (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal)) =
      fun w ↦ (boundaryTrapLoss w : EReal) := by
    ext w
    simp [hatFI_apply, boundaryTrapProblem, boundaryTrap_mainAssumptions]
  have hphi : boundaryTrapProblem.phi = fun _ ↦ (0 : EReal) := rfl
  rw [hz0, hphi, Nat.cast_one, NNReal.coe_one, moreauEnvMetric_zero_eq_zero, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, hhat,
    fenchelConjugate_boundaryTrapLoss_of_norm_le_one hζ.le]
  simp only [mul_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, div_one, sub_self, EReal.coe_zero, add_zero, EReal.toReal_coe]
  rw [inner_boundaryTrapCenter]

private lemma subprobV_boundaryTrap
    {ζ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    (hζ : ζ ∈ domainD boundaryTrapProblem boundaryTrap_mainAssumptions.gamma
      (fun _ : Fin 1 ↦ (0 : Fin 1))) (j : Fin 1) :
    subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1
        (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 0 ζ j =
      boundaryTrapCenter + (Real.sqrt (1 - ‖ζ 0‖ ^ 2))⁻¹ • ζ 0 := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hball : ζ 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hmem := (mem_domainD_iff _ _ _ _).1 hζ 0
    rwa [intDomConj_boundaryTrapProblem _ rfl 0] at hmem
  rw [subprobV_apply]
  have hgrad := gradient_conj_eq_on_ball hball
  simp only [boundaryTrapProblem, map_zero, LinearMap.zero_apply, sub_zero]
  exact hgrad

private noncomputable def boundaryTrapJacOp (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) ^ 3 • (innerSL ℝ z).smulRight z

private lemma hasFDerivAt_conjGrad_on_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        boundaryTrapCenter + (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y)
      (boundaryTrapJacOp z) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  set s := Real.sqrt (1 - ‖z‖ ^ 2)
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs_pos : 0 < s := Real.sqrt_pos.2 h1z_pos
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    simpa using hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) z
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ z) z := by
    refine (hnorm_sq.const_sub 1).congr_fderiv ?_
    ext v
    simp
  have hs_fd : HasFDerivAt (fun y ↦ Real.sqrt (1 - ‖y‖ ^ 2))
      ((-s⁻¹) • innerSL ℝ z) z := by
    refine (h1.sqrt h1z_pos.ne').congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hinv_fd : HasFDerivAt (fun y ↦ (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹)
      ((s⁻¹) ^ 3 • innerSL ℝ z) z := by
    have h0 := (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt z hs_fd
    refine h0.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsmul := hinv_fd.smul (hasFDerivAt_id z)
  refine (hsmul.const_add boundaryTrapCenter).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [boundaryTrapJacOp, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, s]
  module

private lemma contDiffAt_conjGrad_on_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        boundaryTrapCenter + (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) :=
    contDiff_const.sub (contDiff_id.norm_sq (𝕜 := ℝ))
  have hs : ContDiffAt ℝ 2 (fun y ↦ Real.sqrt (1 - ‖y‖ ^ 2)) z := hsq.contDiffAt.sqrt h1z
  have hs0 : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by nlinarith [norm_nonneg z])
  exact contDiffAt_const.add ((hs.inv hs0).smul contDiffAt_id)

private lemma mem_hatSurrogateJac_boundaryTrap
    {ζ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))}
    (hζ : ζ ∈ domainD boundaryTrapProblem boundaryTrap_mainAssumptions.gamma
      (fun _ : Fin 1 ↦ (0 : Fin 1))) :
    Optimization.depBlockDiagCLM (fun _ : Fin 1 ↦ boundaryTrapJacOp (ζ 0)) ∈
      hatSurrogateJac boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1
        (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 0 ζ := by
  have hball : ζ 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hmem := (mem_domainD_iff _ _ _ _).1 hζ 0
    rwa [intDomConj_boundaryTrapProblem _ rfl 0] at hmem
  rw [mem_hatSurrogateJac_iff]
  refine ⟨fun _ ↦ boundaryTrapJacOp (ζ 0), ContinuousLinearMap.id ℝ _, fun j ↦ ?_, ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    set g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ boundaryTrapCenter + (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y
    have hs_g₂ : HasStrictFDerivAt g₂ (boundaryTrapJacOp (ζ 0)) (ζ 0) :=
      (contDiffAt_conjGrad_on_ball hball).hasStrictFDerivAt
        (hasFDerivAt_conjGrad_on_ball hball) (by norm_num)
    have hev : (gradient fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
        y).toReal) =ᶠ[𝓝 (ζ 0)] g₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      exact gradient_conj_eq_on_ball hy
    have hs_g₁ : HasStrictFDerivAt (gradient fun y ↦ (TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (hatFI boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 0 w : EReal))
        y).toReal) (boundaryTrapJacOp (ζ 0)) (ζ 0) :=
      hs_g₂.congr_of_eventuallyEq hev.symm
    rw [hs_g₁.clarkeJacobian_eq_singleton]
    exact Set.mem_singleton _
  · have hphi : boundaryTrapProblem.phi = fun _ ↦ (0 : EReal) := rfl
    rw [hphi, proximalMap_zero_eq_id zero_lt_one,
      contDiff_id.contDiffAt.clarkeJacobian_eq_singleton, fderiv_id]
    exact Set.mem_singleton _
  · have hbf : batchForwardCLM boundaryTrapProblem (fun _ : Fin 1 ↦ (0 : Fin 1)) = 0 := by
      ext u j i
      simp [batchForwardCLM_apply, boundaryTrapProblem]
    ext v
    simp [hbf]

private noncomputable def boundaryTrapNewtonVec (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c_z : ℝ := -(s ^ 2 + (3 * s / (1 + s / 4)) * z 0) / (1 + s ^ 3 / 4)
  (3 * s / (1 + s / 4)) • e₀ + c_z • z

private lemma boundaryTrapNewtonVec_eq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let s : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
    let c_z : ℝ := -(s ^ 2 + (3 * s / (1 + s / 4)) * z 0) / (1 + s ^ 3 / 4)
    (boundaryTrapJacOp z + (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (boundaryTrapNewtonVec z) +
      (boundaryTrapCenter + s⁻¹ • z) = 0 ∧
    ⟪z, boundaryTrapNewtonVec z⟫_ℝ =
      s ^ 2 * (3 * z 0 * s - 1 + s ^ 2) / (1 + s ^ 3 / 4) ∧
    ‖boundaryTrapNewtonVec z‖ ^ 2 =
      (3 * s / (1 + s / 4)) ^ 2 + 2 * (3 * s / (1 + s / 4)) * c_z * z 0 +
        c_z ^ 2 * (1 - s ^ 2) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  set s : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  have hs_sq : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hnorm_z : ‖z‖ ^ 2 = 1 - s ^ 2 := by linarith
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [fin2_norm_sq]
    simp [e₀]
  have he₀_in : ⟪z, e₀⟫_ℝ = z 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hc_eq : boundaryTrapCenter = (-3 : ℝ) • e₀ := by
    ext i
    fin_cases i <;> simp [boundaryTrapCenter, e₀]
  set r : ℝ := 3 * s / (1 + s / 4)
  set c_z : ℝ := -(s ^ 2 + r * z 0) / (1 + s ^ 3 / 4)
  have hd_eq : boundaryTrapNewtonVec z = r • e₀ + c_z • z := rfl
  have h1s4 : 1 + s / 4 ≠ 0 := by positivity
  have h1s34 : 1 + s ^ 3 / 4 ≠ 0 := by positivity
  have hin : ⟪z, boundaryTrapNewtonVec z⟫_ℝ =
      s ^ 2 * (3 * z 0 * s - 1 + s ^ 2) / (1 + s ^ 3 / 4) := by
    rw [hd_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_in, hnorm_z]
    simp only [r, c_z]
    field_simp [h1s4, h1s34]
    ring
  have hnorm_d : ‖boundaryTrapNewtonVec z‖ ^ 2 =
      r ^ 2 + 2 * r * c_z * z 0 + c_z ^ 2 * (1 - s ^ 2) := by
    rw [hd_eq, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, he₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, hnorm_z, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm z e₀, he₀_in]
    ring
  refine ⟨?_, hin, hnorm_d⟩
  have hop : (boundaryTrapJacOp z + (1 / 4 : ℝ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (boundaryTrapNewtonVec z) +
      (boundaryTrapCenter + s⁻¹ • z) =
      ((s⁻¹ + 1 / 4) * r - 3) • e₀ +
      ((s⁻¹ + 1 / 4) * c_z + (s⁻¹) ^ 3 * ⟪z, boundaryTrapNewtonVec z⟫_ℝ + s⁻¹) • z := by
    simp only [boundaryTrapJacOp, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, hc_eq]
    rw [hd_eq]
    module
  rw [hop]
  have hcoeff1 : (s⁻¹ + 1 / 4) * r - 3 = 0 := by
    simp only [r]
    field_simp [hs_pos.ne', h1s4]
    ring
  have hcoeff2 : (s⁻¹ + 1 / 4) * c_z + (s⁻¹) ^ 3 * ⟪z, boundaryTrapNewtonVec z⟫_ℝ + s⁻¹ = 0 := by
    rw [hin]
    simp only [r, c_z]
    field_simp [hs_pos.ne', h1s4, h1s34]
    ring
  rw [hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]

private lemma boundaryTrap_one_step {z : EuclideanSpace ℝ (Fin 2)}
    (hs_pos : 0 < Real.sqrt (1 - ‖z‖ ^ 2))
    (hs_le : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 / 1024)
    (hx₀_ge : -(52 / 100 : ℝ) ≤ z 0)
    (hx₀_le : z 0 ≤ -(48 / 100 : ℝ)) :
    let d : EuclideanSpace ℝ (Fin 2) := boundaryTrapNewtonVec z
    let z' : EuclideanSpace ℝ (Fin 2) := z + (1 / 2 : ℝ) • d
    1 < ‖z + d‖ ∧
    0 < Real.sqrt (1 - ‖z'‖ ^ 2) ∧
    Real.sqrt (1 - ‖z'‖ ^ 2) ≤ (6 / 7 : ℝ) * Real.sqrt (1 - ‖z‖ ^ 2) ∧
    |z' 0 - z 0| ≤ (3 / 2 : ℝ) * Real.sqrt (1 - ‖z‖ ^ 2) ∧
    -3 * z' 0 - Real.sqrt (1 - ‖z'‖ ^ 2) ≤
      (-3 * z 0 - Real.sqrt (1 - ‖z‖ ^ 2)) +
        (1 / 4 : ℝ) * (1 / 2 : ℝ) * ⟪boundaryTrapCenter +
          (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z, d⟫_ℝ := by
  set s : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 hs_pos).le
  have hnorm_z : ‖z‖ ^ 2 = 1 - s ^ 2 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith [sq_pos_of_pos hs_pos])
  obtain ⟨_, hin_eq, hnorm_d_eq⟩ := boundaryTrapNewtonVec_eq hz_ball
  set d : EuclideanSpace ℝ (Fin 2) := boundaryTrapNewtonVec z
  set r : ℝ := 3 * s / (1 + s / 4)
  set c_z : ℝ := -(s ^ 2 + r * z 0) / (1 + s ^ 3 / 4)
  have h1s4_ge : (1 : ℝ) ≤ 1 + s / 4 := le_add_of_nonneg_right (by positivity)
  have hr_ge : (299 / 100 : ℝ) * s ≤ r := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (299 / 100 : ℝ) * (1 + s / 4) ≤ 3 := by linarith
    calc (299 / 100 : ℝ) * s * (1 + s / 4)
        = s * ((299 / 100 : ℝ) * (1 + s / 4)) := by ring
      _ ≤ s * 3 := mul_le_mul_of_nonneg_left h1 hs_pos.le
      _ = 3 * s := by ring
  have hr_le : r ≤ 3 * s := by
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) h1s4_ge
  have hr_nn : 0 ≤ r := by linarith
  have hs_sq_le : s ^ 2 ≤ (1 / 1024 : ℝ) * s := by
    simpa [sq] using mul_le_mul_of_nonneg_right hs_le hs_pos.le
  have h1s34_ge : (1 : ℝ) ≤ 1 + s ^ 3 / 4 := le_add_of_nonneg_right (by positivity)
  have h1s34_le : 1 + s ^ 3 / 4 ≤ 1 + 1 / 1000000 := by
    have h1 : s ^ 3 ≤ (1 / 1024 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
    linarith
  have hnum_ge : (143 / 100 : ℝ) * s ≤ -(s ^ 2 + r * z 0) := by
    have hrz_le : r * z 0 ≤ (299 / 100 : ℝ) * s * (-(48 / 100 : ℝ)) :=
      calc r * z 0 ≤ r * (-(48 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hx₀_le hr_nn
        _ ≤ ((299 / 100 : ℝ) * s) * (-(48 / 100 : ℝ)) :=
            mul_le_mul_of_nonpos_right hr_ge (by norm_num)
    linarith
  have hnum_le : -(s ^ 2 + r * z 0) ≤ (156 / 100 : ℝ) * s := by
    have hrz_ge : (3 * s) * (-(52 / 100 : ℝ)) ≤ r * z 0 :=
      calc (3 * s) * (-(52 / 100 : ℝ)) ≤ r * (-(52 / 100 : ℝ)) :=
            mul_le_mul_of_nonpos_right hr_le (by norm_num)
        _ ≤ r * z 0 := mul_le_mul_of_nonneg_left hx₀_ge hr_nn
    linarith [sq_nonneg s]
  have hcz_ge : (142 / 100 : ℝ) * s ≤ c_z := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (142 / 100 : ℝ) * (1 + s ^ 3 / 4) ≤ 143 / 100 := by linarith
    have h2 : (142 / 100 : ℝ) * s * (1 + s ^ 3 / 4) ≤ (143 / 100 : ℝ) * s :=
      calc (142 / 100 : ℝ) * s * (1 + s ^ 3 / 4)
          = s * ((142 / 100 : ℝ) * (1 + s ^ 3 / 4)) := by ring
        _ ≤ s * (143 / 100 : ℝ) := mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ = (143 / 100 : ℝ) * s := by ring
    exact h2.trans hnum_ge
  have hcz_le : c_z ≤ (156 / 100 : ℝ) * s := by
    rw [div_le_iff₀ (by positivity)]
    exact hnum_le.trans (le_mul_of_one_le_right (by positivity) h1s34_ge)
  have hcz_nn : 0 ≤ c_z := by linarith
  have hin_ge : -(101 / 100 : ℝ) * s ^ 2 ≤ ⟪z, d⟫_ℝ := by
    rw [hin_eq, le_div_iff₀ (by positivity)]
    have hnum : -(101 / 100 : ℝ) * (1 + s ^ 3 / 4) ≤ 3 * z 0 * s - 1 + s ^ 2 := by
      have h1 : (-(52 / 100 : ℝ)) * s ≤ z 0 * s := mul_le_mul_of_nonneg_right hx₀_ge hs_pos.le
      have h2 : s ^ 3 ≤ (1 / 1024 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
      linarith [sq_nonneg s]
    have hmul := mul_le_mul_of_nonneg_left hnum (sq_nonneg s)
    dsimp only [s] at hmul ⊢
    linarith
  have hin_le : ⟪z, d⟫_ℝ ≤ -(99 / 100 : ℝ) * s ^ 2 := by
    rw [hin_eq, div_le_iff₀ (by positivity)]
    have hnum : 3 * z 0 * s - 1 + s ^ 2 ≤ -(99 / 100 : ℝ) * (1 + s ^ 3 / 4) := by
      have h1 : z 0 * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le
      have h2 : s ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      have h3 : s ^ 3 ≤ (1 / 1024 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnum (sq_nonneg s)
    dsimp only [s] at hmul ⊢
    linarith
  have hnd_ge : (6 : ℝ) * s ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [hnorm_d_eq]
    dsimp only [s]
    have hr2 : ((299 / 100 : ℝ) * s) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr_ge 2
    have hmid : 2 * (3 * s) * ((156 / 100 : ℝ) * s) * (-(52 / 100 : ℝ)) ≤
        2 * r * c_z * z 0 := by
      have hrc_le : 2 * r * c_z ≤ 2 * (3 * s) * ((156 / 100 : ℝ) * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hcz_le hcz_nn (by positivity)
      have h1 : 2 * r * c_z * (-(52 / 100 : ℝ)) ≤ 2 * r * c_z * z 0 :=
        mul_le_mul_of_nonneg_left hx₀_ge (by positivity)
      have h2 : 2 * (3 * s) * ((156 / 100 : ℝ) * s) * (-(52 / 100 : ℝ)) ≤
          2 * r * c_z * (-(52 / 100 : ℝ)) :=
        mul_le_mul_of_nonpos_right hrc_le (by norm_num)
      exact h2.trans h1
    have hcz2 : ((142 / 100 : ℝ) * s) ^ 2 * (1 - (1 / 1024 : ℝ) ^ 2) ≤ c_z ^ 2 * (1 - s ^ 2) := by
      have h1 : ((142 / 100 : ℝ) * s) ^ 2 ≤ c_z ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcz_ge 2
      have hs2_le : s ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      have h2 : 1 - (1 / 1024 : ℝ) ^ 2 ≤ 1 - s ^ 2 := by linarith
      exact mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  have hexit : 1 < ‖z + d‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_add_sq_real, hnorm_z]
    linarith [sq_pos_of_pos hs_pos]
  set z' : EuclideanSpace ℝ (Fin 2) := z + (1 / 2 : ℝ) • d
  have hnd_le : ‖d‖ ^ 2 ≤ (74 / 10 : ℝ) * s ^ 2 := by
    rw [hnorm_d_eq]
    dsimp only [s]
    have hr2 : r ^ 2 ≤ (3 * s) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
    have hmid : 2 * r * c_z * z 0 ≤
        2 * ((299 / 100 : ℝ) * s) * ((142 / 100 : ℝ) * s) * (-(48 / 100 : ℝ)) := by
      have hrc_ge : 2 * ((299 / 100 : ℝ) * s) * ((142 / 100 : ℝ) * s) ≤ 2 * r * c_z :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_ge (by norm_num)) hcz_ge
          (by positivity) (by positivity)
      have h1 : 2 * r * c_z * z 0 ≤ 2 * r * c_z * (-(48 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx₀_le (by positivity)
      have h2 : 2 * r * c_z * (-(48 / 100 : ℝ)) ≤
          2 * ((299 / 100 : ℝ) * s) * ((142 / 100 : ℝ) * s) * (-(48 / 100 : ℝ)) :=
        mul_le_mul_of_nonpos_right hrc_ge (by norm_num)
      exact h1.trans h2
    have hcz2 : c_z ^ 2 * (1 - s ^ 2) ≤ ((156 / 100 : ℝ) * s) ^ 2 := by
      have h1 : c_z ^ 2 ≤ ((156 / 100 : ℝ) * s) ^ 2 := pow_le_pow_left₀ hcz_nn hcz_le 2
      have h2 : 1 - s ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg s)
      exact (mul_le_mul h1 h2 (by linarith [hnorm_z, sq_nonneg ‖z‖]) (by positivity)).trans_eq
        (mul_one _)
    linarith
  have hs'_sq_eq : 1 - ‖z'‖ ^ 2 = s ^ 2 - ⟪z, d⟫_ℝ - (1 / 4 : ℝ) * ‖d‖ ^ 2 := by
    dsimp only [z']
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_right, hnorm_z]
    ring
  have hs'_sq_ge : (1 / 8 : ℝ) * s ^ 2 ≤ 1 - ‖z'‖ ^ 2 := by
    linarith
  have hs'_sq_le : 1 - ‖z'‖ ^ 2 ≤ (36 / 49 : ℝ) * s ^ 2 := by
    have hs'_low : 1 - ‖z'‖ ^ 2 ≤
        s ^ 2 + (101 / 100 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * ((6 : ℝ) * s ^ 2) := by
      linarith
    linarith [sq_pos_of_pos hs_pos]
  have hs'_pos : 0 < Real.sqrt (1 - ‖z'‖ ^ 2) :=
    Real.sqrt_pos.2 (by linarith [sq_pos_of_pos hs_pos])
  have hs'_le : Real.sqrt (1 - ‖z'‖ ^ 2) ≤ (6 / 7 : ℝ) * s := by
    calc Real.sqrt (1 - ‖z'‖ ^ 2)
        ≤ Real.sqrt (((6 / 7 : ℝ) * s) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = (6 / 7 : ℝ) * s := Real.sqrt_sq (by positivity)
  have hd0_eq : d 0 = r + c_z * z 0 := by
    dsimp only [s, r, c_z]
    simp [d, boundaryTrapNewtonVec]
  have hd0_ge : (217 / 100 : ℝ) * s ≤ d 0 := by
    rw [hd0_eq]
    have h1 : (156 / 100 : ℝ) * s * (-(52 / 100 : ℝ)) ≤ c_z * z 0 :=
      calc ((156 / 100 : ℝ) * s) * (-(52 / 100 : ℝ)) ≤ c_z * (-(52 / 100 : ℝ)) :=
            mul_le_mul_of_nonpos_right hcz_le (by norm_num)
        _ ≤ c_z * z 0 := mul_le_mul_of_nonneg_left hx₀_ge hcz_nn
    linarith
  have hd0_le : d 0 ≤ 3 * s := by
    rw [hd0_eq]
    have h1 : c_z * z 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcz_nn (by linarith)
    linarith
  have hz'0_diff : z' 0 - z 0 = (1 / 2 : ℝ) * d 0 := by
    simp [z']
  have habs_diff : |z' 0 - z 0| ≤ (3 / 2 : ℝ) * s := by
    rw [hz'0_diff, abs_of_nonneg (by linarith)]
    linarith
  have harm : -3 * z' 0 - Real.sqrt (1 - ‖z'‖ ^ 2) ≤
      (-3 * z 0 - s) +
        (1 / 4 : ℝ) * (1 / 2 : ℝ) * ⟪boundaryTrapCenter + s⁻¹ • z, d⟫_ℝ := by
    have hin_Vd : ⟪boundaryTrapCenter + s⁻¹ • z, d⟫_ℝ =
        -3 * d 0 + s⁻¹ * ⟪z, d⟫_ℝ := by
      rw [inner_add_left, inner_boundaryTrapCenter, real_inner_smul_left]
    have hin_Vd_ge : -(1001 / 100 : ℝ) * s ≤ ⟪boundaryTrapCenter + s⁻¹ • z, d⟫_ℝ := by
      rw [hin_Vd]
      have h1 : s⁻¹ * (-(101 / 100 : ℝ) * s ^ 2) ≤ s⁻¹ * ⟪z, d⟫_ℝ :=
        mul_le_mul_of_nonneg_left hin_ge (inv_nonneg.2 hs_pos.le)
      have h2 : s⁻¹ * (-(101 / 100 : ℝ) * s ^ 2) = -(101 / 100 : ℝ) * s := by
        field_simp [hs_pos.ne']
      linarith
    have hz'0_eq : z' 0 = z 0 + (1 / 2 : ℝ) * d 0 := by simp [z']
    rw [hz'0_eq]
    linarith [hs'_pos]
  exact ⟨hexit, hs'_pos, hs'_le, habs_diff, harm⟩

private noncomputable def trapS0 : ℝ := 1 / 1024

private abbrev TrapE := PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))

private abbrev trapK : Fin 1 → Fin 1 := fun _ ↦ 0

private noncomputable def trapZ0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt (3 / 4 - trapS0 ^ 2)]

private noncomputable def trapZSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => trapZ0
  | j + 1 => trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)

private noncomputable def trapXi (j : ℕ) : TrapE :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ trapZSeq j

private noncomputable def trapD (j : ℕ) : TrapE :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ boundaryTrapNewtonVec (trapZSeq j)

private noncomputable def trapW (j : ℕ) : TrapE →L[ℝ] TrapE :=
  Optimization.depBlockDiagCLM (fun _ : Fin 1 ↦ boundaryTrapJacOp (trapZSeq j))

private lemma trapXi_apply (j : ℕ) : trapXi j 0 = trapZSeq j := rfl

private lemma trapXi_add_smul_trapD_apply (j : ℕ) (c : ℝ) :
    (trapXi j + c • trapD j) 0 = trapZSeq j + c • boundaryTrapNewtonVec (trapZSeq j) := by
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  rfl

private lemma trapXi_add_trapD_apply (j : ℕ) :
    (trapXi j + trapD j) 0 = trapZSeq j + boundaryTrapNewtonVec (trapZSeq j) := by
  rw [WithLp.ofLp_add, Pi.add_apply]
  rfl

private lemma trapZ0_norm_sq : ‖trapZ0‖ ^ 2 = 1 - trapS0 ^ 2 := by
  rw [fin2_norm_sq]
  simp only [trapZ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.sq_sqrt (by norm_num [trapS0])]
  ring

private lemma trapZ0_sqrt_eq : Real.sqrt (1 - ‖trapZ0‖ ^ 2) = trapS0 := by
  rw [trapZ0_norm_sq, sub_sub_cancel, Real.sqrt_sq (by norm_num [trapS0])]

private lemma trapZSeq_inv (j : ℕ) :
    0 < Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ∧
    Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ≤ (6 / 7 : ℝ) ^ j * trapS0 ∧
    -(1 / 2 : ℝ) - (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) ≤ trapZSeq j 0 ∧
    trapZSeq j 0 ≤ -(1 / 2 : ℝ) + (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) := by
  induction j with
  | zero =>
    change 0 < Real.sqrt (1 - ‖trapZ0‖ ^ 2) ∧ Real.sqrt (1 - ‖trapZ0‖ ^ 2) ≤ 1 * trapS0 ∧
      -(1 / 2 : ℝ) - (21 / 2 : ℝ) * trapS0 * (1 - 1) ≤ trapZ0 0 ∧
      trapZ0 0 ≤ -(1 / 2 : ℝ) + (21 / 2 : ℝ) * trapS0 * (1 - 1)
    rw [trapZ0_sqrt_eq]
    have hs0_pos : (0 : ℝ) < trapS0 := by norm_num [trapS0]
    refine ⟨hs0_pos, (one_mul trapS0).symm.le, ?_, ?_⟩ <;> simp [trapZ0]
  | succ j ih =>
    obtain ⟨hs_pos, hs_le, hx_ge, hx_le⟩ := ih
    have hs0_nn : (0 : ℝ) ≤ trapS0 := by norm_num [trapS0]
    have hs0_eq : (trapS0 : ℝ) = 1 / 1024 := rfl
    have h67_le1 : (6 / 7 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h67_nn : 0 ≤ (6 / 7 : ℝ) ^ j := by positivity
    have hs_1024 : Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ≤ 1 / 1024 := by
      have h1 : (6 / 7 : ℝ) ^ j * trapS0 ≤ 1 * trapS0 := mul_le_mul_of_nonneg_right h67_le1 hs0_nn
      linarith
    have hs0_bound : (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) ≤ (21 / 2 : ℝ) * trapS0 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self (1 : ℝ) h67_nn)
    have hx_52 : -(52 / 100 : ℝ) ≤ trapZSeq j 0 := by linarith
    have hx_48 : trapZSeq j 0 ≤ -(48 / 100 : ℝ) := by linarith
    obtain ⟨_, hs'_pos, hs'_le, habs_diff, _⟩ :=
      boundaryTrap_one_step hs_pos hs_1024 hx_52 hx_48
    have hstep_bound : (3 / 2 : ℝ) * Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ≤
        (3 / 2 : ℝ) * ((6 / 7 : ℝ) ^ j * trapS0) :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    have hpow_id : (1 - (6 / 7 : ℝ) ^ (j + 1)) =
        (1 - (6 / 7 : ℝ) ^ j) + (1 / 7 : ℝ) * (6 / 7 : ℝ) ^ j := by
      rw [pow_succ']; ring
    have hlin_id : (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ (j + 1)) =
        (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) +
        (3 / 2 : ℝ) * ((6 / 7 : ℝ) ^ j * trapS0) := by
      rw [hpow_id]; ring
    have hdiff := abs_le.1 habs_diff
    change 0 < Real.sqrt (1 - ‖trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)‖ ^ 2) ∧
      Real.sqrt (1 - ‖trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)‖ ^ 2) ≤
        (6 / 7 : ℝ) ^ (j + 1) * trapS0 ∧
      -(1 / 2 : ℝ) - (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ (j + 1)) ≤
        (trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)) 0 ∧
      (trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)) 0 ≤
        -(1 / 2 : ℝ) + (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ (j + 1))
    refine ⟨hs'_pos, hs'_le.trans ?_, by linarith [hdiff.1], by linarith [hdiff.2]⟩
    calc (6 / 7 : ℝ) * Real.sqrt (1 - ‖trapZSeq j‖ ^ 2)
        ≤ (6 / 7 : ℝ) * ((6 / 7 : ℝ) ^ j * trapS0) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = (6 / 7 : ℝ) ^ (j + 1) * trapS0 := by rw [pow_succ']; ring

private lemma trapZSeq_mem_ball (j : ℕ) :
    trapZSeq j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hpos : 0 < 1 - ‖trapZSeq j‖ ^ 2 := Real.sqrt_pos.1 (trapZSeq_inv j).1
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)

private lemma trapXi_mem_domainD (j : ℕ) :
    trapXi j ∈ domainD boundaryTrapProblem boundaryTrap_mainAssumptions.gamma trapK := by
  rw [mem_domainD_iff]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [intDomConj_boundaryTrapProblem _ rfl 0]
  exact trapZSeq_mem_ball j

private lemma trapV_norm_ge (j : ℕ) :
    (1 / 8 : ℝ) * (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ - 3 ≤
      ‖subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j)‖ := by
  have hnorm0 :
      ‖subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0
          (trapXi j) 0‖ ≤
        ‖subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0
          (trapXi j)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (subprobV _ _ _ _ _ _ _))]
    refine Real.sqrt_le_sqrt ?_
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
  have hV0 := subprobV_boundaryTrap (trapXi_mem_domainD j) 0
  rw [trapXi_apply] at hV0
  have htri := norm_sub_norm_le
    ((Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ • trapZSeq j) (-boundaryTrapCenter)
  rw [norm_neg, sub_neg_eq_add, add_comm, ← hV0, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at htri
  have hc_norm : ‖boundaryTrapCenter‖ = 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_boundaryTrapCenter,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcoord0 : |trapZSeq j 0| ≤ ‖trapZSeq j‖ := fin2_coord_abs_le_norm (trapZSeq j) 0
  have hz0_ge : (1 / 8 : ℝ) ≤ ‖trapZSeq j‖ := by
    have h1 := (trapZSeq_inv j).2.2.2
    have h67 : 0 ≤ (6 / 7 : ℝ) ^ j := by positivity
    have hs0_eq : (trapS0 : ℝ) = 1 / 1024 := rfl
    have hsb : (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) ≤ (21 / 2 : ℝ) * trapS0 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self (1 : ℝ) h67)
    have hneg : trapZSeq j 0 ≤ -(1 / 8 : ℝ) := by linarith
    linarith [neg_le_abs (trapZSeq j 0)]
  have hmul_ge := mul_le_mul_of_nonneg_left hz0_ge (inv_nonneg.2 (trapZSeq_inv j).1.le)
  exact (by linarith : (1 / 8 : ℝ) * (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ - 3 ≤
    (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ * ‖trapZSeq j‖ - ‖boundaryTrapCenter‖).trans
    (htri.trans hnorm0)

private lemma trapV_ge_one (j : ℕ) :
    1 ≤ ‖subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0
      (trapXi j)‖ := by
  have hpos_s : 0 < Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) := (trapZSeq_inv j).1
  have hinv_ge : (1024 : ℝ) ≤ (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hpos_s]
    have h67 : (6 / 7 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hle : Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ≤ trapS0 :=
      (trapZSeq_inv j).2.1.trans (mul_le_of_le_one_left (by norm_num [trapS0]) h67)
    simpa [trapS0] using hle
  linarith [trapV_norm_ge j]

private lemma trap_lin_zero (j : ℕ) :
    (trapW j + ((1 / 2 : ℝ) * min (1 / 2) ‖subprobV boundaryTrapProblem
        boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j)‖) •
        ContinuousLinearMap.id ℝ TrapE) (trapD j) +
      subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j) =
        0 := by
  have hmin1 : min (1 / 2 : ℝ) ‖subprobV boundaryTrapProblem
      boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j)‖ = 1 / 2 :=
    min_eq_left (by linarith [trapV_ge_one j])
  rw [hmin1]
  have hquarter : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [hquarter]
  obtain ⟨h0, _, _⟩ := boundaryTrapNewtonVec_eq (trapZSeq_mem_ball j)
  refine PiLp.ext fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hw0 : ((trapW j + (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ TrapE) (trapD j)) 0 =
      (boundaryTrapJacOp (trapZSeq j) +
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (boundaryTrapNewtonVec (trapZSeq j)) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
    have hadd : (trapW j (trapD j) + (1 / 4 : ℝ) • trapD j) 0 =
        (trapW j (trapD j)) 0 + (1 / 4 : ℝ) • (trapD j 0) := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
    have hdiag : (trapW j (trapD j)) 0 =
        boundaryTrapJacOp (trapZSeq j) (boundaryTrapNewtonVec (trapZSeq j)) := by
      rw [trapW, Optimization.depBlockDiagCLM_apply]
      rfl
    rw [hadd, hdiag]
    rfl
  have hV0 := subprobV_boundaryTrap (trapXi_mem_domainD j) 0
  rw [trapXi_apply] at hV0
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply, hw0, hV0]
  exact h0

private lemma trap_armijo_eq_one (j : ℕ) :
    subprobArmijoExp boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1
      trapK 0 0 (1 / 4) (1 / 2) (trapXi j) (trapD j) = 1 := by
  obtain ⟨hs_pos, hs_le, hx_ge, hx_le⟩ := trapZSeq_inv j
  have hs0_nn : (0 : ℝ) ≤ trapS0 := by norm_num [trapS0]
  have hs0_eq : (trapS0 : ℝ) = 1 / 1024 := rfl
  have h67_le1 : (6 / 7 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h67_nn : 0 ≤ (6 / 7 : ℝ) ^ j := by positivity
  have hs_1024 : Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ≤ 1 / 1024 := by
    have h1 : (6 / 7 : ℝ) ^ j * trapS0 ≤ 1 * trapS0 := mul_le_mul_of_nonneg_right h67_le1 hs0_nn
    linarith
  have hs0_bound : (21 / 2 : ℝ) * trapS0 * (1 - (6 / 7 : ℝ) ^ j) ≤ (21 / 2 : ℝ) * trapS0 :=
    mul_le_of_le_one_right (by positivity) (sub_le_self (1 : ℝ) h67_nn)
  obtain ⟨hexit, hs'_pos, _, _, harm⟩ :=
    boundaryTrap_one_step hs_pos hs_1024 (by linarith) (by linarith)
  have hstep0_0 : (trapXi j + (1 / 2 : ℝ) ^ 0 • trapD j) 0 =
      trapZSeq j + boundaryTrapNewtonVec (trapZSeq j) := by
    rw [pow_zero, one_smul, trapXi_add_trapD_apply]
  have hstep1_0 : (trapXi j + (1 / 2 : ℝ) ^ 1 • trapD j) 0 =
      trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j) := by
    rw [pow_one, trapXi_add_smul_trapD_apply]
  let armPred : ℕ → Prop := fun ℓ ↦
    trapXi j + (1 / 2 : ℝ) ^ ℓ • trapD j ∈
      domainD boundaryTrapProblem boundaryTrap_mainAssumptions.gamma trapK ∧
    subprobU boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0
      (trapXi j + (1 / 2 : ℝ) ^ ℓ • trapD j) ≤
      subprobU boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j) +
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ *
          ⟪subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j),
            trapD j⟫_ℝ
  have hnot0 : ¬ armPred 0 := by
    rintro ⟨hdom0, _⟩
    have hmem0 := (mem_domainD_iff _ _ _ _).1 hdom0 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0, Metric.mem_ball,
      dist_zero_right, hstep0_0] at hmem0
    linarith
  have hz'_norm_lt : ‖(trapXi j + (1 / 2 : ℝ) ^ 1 • trapD j) 0‖ < 1 := by
    rw [hstep1_0]
    have hpos : 0 < 1 - ‖trapZSeq j + (1 / 2 : ℝ) • boundaryTrapNewtonVec (trapZSeq j)‖ ^ 2 :=
      Real.sqrt_pos.1 hs'_pos
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
  have hok1 : armPred 1 := by
    refine ⟨(mem_domainD_iff _ _ _ _).2 fun i ↦ ?_, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [intDomConj_boundaryTrapProblem _ rfl 0, Metric.mem_ball, dist_zero_right]
      exact hz'_norm_lt
    · have hz_norm_lt : ‖trapXi j 0‖ < 1 := by
        rw [trapXi_apply]
        simpa [Metric.mem_ball, dist_zero_right] using trapZSeq_mem_ball j
      rw [subprobU_boundaryTrap hz'_norm_lt, subprobU_boundaryTrap hz_norm_lt, hstep1_0,
        trapXi_apply]
      have hin_eq :
          ⟪subprobV boundaryTrapProblem boundaryTrap_mainAssumptions.gamma 1 trapK 0 0 (trapXi j),
            trapD j⟫_ℝ =
          ⟪boundaryTrapCenter + (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹ • trapZSeq j,
            boundaryTrapNewtonVec (trapZSeq j)⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          subprobV_boundaryTrap (trapXi_mem_domainD j) 0, trapXi_apply]
        rfl
      rw [hin_eq, pow_one]
      exact harm
  classical
  have hex : ∃ ℓ : ℕ, armPred ℓ := ⟨1, hok1⟩
  rw [subprobArmijoExp_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_eq_iff hex).2 ⟨hok1, fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    exact hnot0⟩

/-- Failure of Theorem 4.4 (`thm:ssn_convergence`, `spp_article.tex:464-497`) without the
sublevel-set containment hypothesis `hsub` when `𝒟 ≠ ℝ^{m_S}`: on `boundaryTrapProblem`
(`N = 1, n = 1, b = 1`, `𝒟 = B(0, 1)`), `MA` (`MainAssumptions`) and `OCA`
(`OrderConjugateAssumptions`, `ν = 1`) hold, and there exist an initial iterate
`ξ 0 ∈ domainD` and an exact regularized semismooth Newton sequence (`r^j = 0`, Galerkin
equality `0 ≤ 0`) with Armijo backtracking (`γHat = 1/4`, `ρ = 1/2`, `τ₁ = τ₂ = 1/2`) such that:
1. every iterate stays inside `domainD` (`‖ξ j 0‖ < 1`),
2. `‖𝒱(ξ j)‖ → +∞` as `j → ∞`, and
3. `ξ` fails to converge to any point of `domainD` (approaching the boundary `‖ζ‖ = 1` where
   `∇ f_0*` blows up). -/
theorem exists_compositeProblem_ssn_boundary_trap_without_sublevel :
    ∃ (ξ d : ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (W : ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))),
      let κ : Fin 1 → Fin 1 := fun _ ↦ 0
      let MA := boundaryTrap_mainAssumptions
      let OCA := boundaryTrap_orderConjugateAssumptions
      OCA.nu = 1 ∧
      ξ 0 ∈ domainD boundaryTrapProblem MA.gamma κ ∧
      (∀ j, W j ∈ hatSurrogateJac boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)) ∧
      (∀ j, ‖(W j + ((1 / 2 : ℝ) * min (1 / 2)
          ‖subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)‖) •
          ContinuousLinearMap.id ℝ
            (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))) (d j) +
        subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)‖ ≤
        min (1 / 2) (‖subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)‖ ^ (1 + (1 : ℝ)))) ∧
      (∀ j, ⟪(W j + ((1 / 2 : ℝ) * min (1 / 2)
          ‖subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)‖) •
          ContinuousLinearMap.id ℝ
            (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))) (d j) +
        subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j), d j⟫_ℝ ≤ 0) ∧
      (∀ j, ξ (j + 1) = ξ j + (1 / 2 : ℝ) ^ (subprobArmijoExp boundaryTrapProblem MA.gamma 1
        κ 0 0 (1 / 4) (1 / 2) (ξ j) (d j)) • d j) ∧
      (∀ j, ξ j ∈ domainD boundaryTrapProblem MA.gamma κ) ∧
      Tendsto (fun j ↦ ‖subprobV boundaryTrapProblem MA.gamma 1 κ 0 0 (ξ j)‖) atTop atTop ∧
      ¬ ∃ hatXi, hatXi ∈ domainD boundaryTrapProblem MA.gamma κ ∧
        Tendsto ξ atTop (𝓝 hatXi) := by
  have hs_tend : Tendsto (fun j ↦ Real.sqrt (1 - ‖trapZSeq j‖ ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ (trapZSeq_inv j).1.le) (fun j ↦ (trapZSeq_inv j).2.1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      trapS0
  refine ⟨trapXi, trapD, trapW, rfl, trapXi_mem_domainD 0,
    fun j ↦ mem_hatSurrogateJac_boundaryTrap (trapXi_mem_domainD j),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, trapXi_mem_domainD, ?_, ?_⟩
  · rw [trap_lin_zero j, norm_zero]
    positivity
  · rw [trap_lin_zero j, inner_zero_left]
  · rw [trap_armijo_eq_one j]
    refine PiLp.ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [pow_one, trapXi_add_smul_trapD_apply]
    rfl
  · have hinv_tend : Tendsto (fun j ↦ (Real.sqrt (1 - ‖trapZSeq j‖ ^ 2))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hs_tend,
        .of_forall fun j ↦ (trapZSeq_inv j).1⟩)
    exact tendsto_atTop_mono trapV_norm_ge
      ((hinv_tend.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)).atTop_add tendsto_const_nhds)
  · rintro ⟨hatXi, hhat_dom, hlim⟩
    have hmem0 := (mem_domainD_iff _ _ _ _).1 hhat_dom 0
    rw [intDomConj_boundaryTrapProblem _ rfl 0, Metric.mem_ball, dist_zero_right] at hmem0
    have hnorm_lim : Tendsto (fun j ↦ ‖trapZSeq j‖ ^ 2) atTop (𝓝 (‖hatXi 0‖ ^ 2)) := by
      have h0 : Tendsto (fun j ↦ trapXi j 0) atTop (𝓝 (hatXi 0)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) 0)
          |>.continuousAt.tendsto.comp hlim
      simpa [trapXi_apply] using (h0.norm.pow 2)
    have h1s_lim : Tendsto (fun j ↦ ‖trapZSeq j‖ ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun j ↦ 1 - Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ^ 2) atTop
          (𝓝 (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hs_tend.pow 2)
      have heq : (fun j ↦ 1 - Real.sqrt (1 - ‖trapZSeq j‖ ^ 2) ^ 2) =
          fun j ↦ ‖trapZSeq j‖ ^ 2 := by
        ext j
        have hlt : ‖trapZSeq j‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using trapZSeq_mem_ball j
        rw [Real.sq_sqrt (by nlinarith [norm_nonneg (trapZSeq j)])]
        ring
      rw [heq] at h0
      simpa using h0
    have heq_norm : ‖hatXi 0‖ ^ 2 = 1 := tendsto_nhds_unique hnorm_lim h1s_lim
    have hlt_sq : ‖hatXi 0‖ ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ hmem0 (norm_nonneg _) (by norm_num : 2 ≠ 0)
    linarith

end Papers.arxiv_2204_00406
