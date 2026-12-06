module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v1),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15235.Assumptions

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong

/-!
# One-Step Equivalence Between Online Mirror Descent and Reparameterized OGD (`arXiv:2205.15235v1`)

This module proves Lemma 1 and Remark 2 of Ghai–Lu–
Hazan (`arXiv:2205.15235v1`, Section 4): starting from matching iterates `x_t = q(u_t)`, a single
step of Online Mirror Descent (`omdStep`) on `K` and a single step of reparameterized Online
Gradient Descent (`ogdStep`) on `K'` stay `O(G^4 G_F^{3/2} η^{3/2})`-close in Euclidean norm, and
`O(G^3 G_F^2 η^2)`-close when neither step requires projection onto the boundary.

## Main declarations

- `Papers.arxiv_2205_15235.omdStep_norm_sub_le`: one-step OMD displacement bound
  `‖omdStep S.K S.R f η x_t - x_t‖ ≤ η * G_F`.
- `Papers.arxiv_2205_15235.ogdStep_norm_sub_le`: one-step reparameterized OGD displacement bound
  `‖ogdStep S.K' (fun u ↦ f (S.q u)) η u_t - u_t‖ ≤ η * G * G_F`.
- `Papers.arxiv_2205_15235.one_step_equivalence`: quantitative Lemma 1 bound
  `‖omdStep S.K S.R f η x_t - S.q (ogdStep S.K' (fun u ↦ f (S.q u)) η u_t)‖`
  at most `3 * G ^ 4 * G_F ^ (3/2) * η ^ (3/2)`.
- `Papers.arxiv_2205_15235.one_step_equivalence_of_boundedLoss`: specialization of
  `one_step_equivalence` to round `t < T` under `BoundedLossAndDiameter`.
- `unprojected_one_step_equivalence`: quantitative Remark 2 `O(G^3 G_F^2 η^2)` closeness bound
  when neither update requires
  projection.

## Source correspondence

- `analysis.tex` (§4, ): `omdStep_norm_sub_le`, `ogdStep_norm_sub_le`,
  `one_step_equivalence`, `one_step_equivalence_of_boundedLoss`.
- `analysis.tex` (§4, ): `unprojected_one_step_equivalence`.

## Formalization Notes

- `analysis.tex:31`: the displayed proximal objective for `x_{t+1}` omits the `1/η` scaling factor
  in front of `ε(x)` (which is `O(G G_F^3 η^3)`, so `(1/η) ε(x) = O(G G_F^3 η^2)`).
- `analysis.tex:33, 44, 60`: the proof writes `q(u_{t+1}) = argmin_{x ∈ K̄_t} ...` over the
  Euclidean ball `K̄_t` rather than the non-convex image `q(K'_t)`. We compare the strongly convex
  proximal objectives directly on `S.K` and `S.K'` via their minimizers `x⁺` and `u⁺` and the
  pullback point `S.qInv x⁺ ∈ S.K'`.
- `analysis.tex:54`: writes `∇² R(x_t) = J_q⁻¹(x_t) J_q⁻¹(x_t)ᵀ` instead of
  `J_q⁻¹(x_t)ᵀ J_q⁻¹(x_t)`; we use `ReparamJacobian.inner_hessianOperator_left_eq_norm_sq`.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

section Helpers

private lemma add_smul_mem_segment_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x h : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩

private lemma integral_one_sub_mul_id_unit :
    ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
  rw [show (fun t : ℝ ↦ (1 - t) * t) = fun t : ℝ ↦ t - t ^ 2 by funext t; ring,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 1)]
  simp only [integral_id, integral_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  norm_num

private lemma norm_taylorRemainder2_le_sixth_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    {x h : E} (hseg : segment ℝ x (x + h) ⊆ U)
    {M : ℝ} (hM : ∀ z ∈ segment ℝ x (x + h), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M) :
    ‖ContDiff.taylorRemainder2 f x h‖ ≤ (1 / 6 : ℝ) * M * ‖h‖ ^ 3 := by
  rw [ContDiff.taylorRemainder2_eq_integral_of_contDiffOn hU (hf.of_le (by norm_num)) hseg]
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖ ≤
        (1 - t) * t * (M * ‖h‖ ^ 3) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht0 : 0 ≤ t := ht.1.le
    rw [norm_smul, Real.norm_of_nonneg h1t]
    let γ : ℝ → E := fun s ↦ x + s • (t • h)
    have hγ_seg : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ segment ℝ x (x + h) := by
      intro s hs
      have hst : s * t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 ht0, (mul_le_mul_of_nonneg_right hs.2 ht0).trans (by simpa using ht.2)⟩
      simpa only [γ, smul_smul] using add_smul_mem_segment_add hst
    have hγ : ∀ s : ℝ, HasDerivAt γ (t • h) s := fun s ↦ by
      have h1 := ((hasDerivAt_id s).smul_const (t • h)).const_add x
      simpa only [γ, id_eq, one_smul] using h1
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ((fderiv ℝ (fderiv ℝ f)) ∘ γ)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s) (t • h)) (Icc 0 1) s := by
      intro s hs
      have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) (γ s) :=
        (((hf.contDiffAt (hU.mem_nhds (hseg (hγ_seg s hs)))).fderiv_right (m := 2)
          (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (hdiff2.hasFDerivAt.comp_hasDerivAt s (hγ s)).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s) (t • h)‖ ≤ M * (t * ‖h‖) := by
      intro s hs
      have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s) (t • h)‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s)‖ * ‖t • h‖ :=
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s)).le_opNorm (t • h)
      have h2 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ s)‖ ≤ M :=
        hM (γ s) (hγ_seg s (Ico_subset_Icc_self hs))
      rw [norm_smul, Real.norm_of_nonneg ht0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg ht0 (norm_nonneg h)))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
      (right_mem_Icc.mpr zero_le_one)
    simp only [Function.comp_apply, γ, one_smul, zero_smul, add_zero, sub_zero, mul_one] at hmvt
    let D : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x
    have hdiff : fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h = D h h := by
      simp [D]
    rw [hdiff]
    have hDhh : ‖D h h‖ ≤ t * (M * ‖h‖ ^ 3) := by
      calc
        ‖D h h‖ ≤ ‖D h‖ * ‖h‖ := (D h).le_opNorm h
        _ ≤ (‖D‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (D.le_opNorm h) (norm_nonneg h)
        _ ≤ ((M * (t * ‖h‖)) * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmvt (norm_nonneg h)) (norm_nonneg h)
        _ = t * (M * ‖h‖ ^ 3) := by ring
    exact (mul_le_mul_of_nonneg_left hDhh h1t).trans_eq (by ring)
  calc
    ‖∫ t in (0 : ℝ)..1,
        (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h)‖
        ≤ ∫ t in (0 : ℝ)..1, (1 - t) * t * (M * ‖h‖ ^ 3) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
            ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * t * (M * ‖h‖ ^ 3)
              ).intervalIntegrable 0 1)
    _ = (1 / 6 : ℝ) * M * ‖h‖ ^ 3 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_id_unit]
        ring

private lemma bregmanDivergence_eq_half_inner_hessianOperator_add_taylorRemainder2
    {d : ℕ} (R : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence R x y =
      (1 / 2 : ℝ) * ⟪x - y, TauCeti.hessianOperator R y (x - y)⟫_ℝ +
        ContDiff.taylorRemainder2 R y (x - y) := by
  rw [bregmanDivergence_def, ContDiff.taylorRemainder2_def, add_sub_cancel,
    real_inner_comm, TauCeti.inner_hessianOperator_left]
  ring

private lemma norm_sq_sub_norm_sq_eq_inner_add_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H) :
    ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a + b, a - b⟫_ℝ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

private noncomputable def omdApproxObj {d : ℕ}
    (R f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x_t x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient f x_t, x - x_t⟫_ℝ + η⁻¹ * bregmanDivergence R x x_t

private noncomputable def ogdApproxObj {d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (u_t u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient (fun z ↦ f (q z)) u_t, u - u_t⟫_ℝ + (2 * η)⁻¹ * ‖u - u_t‖ ^ 2

private lemma abs_omdApproxObj_sub_ogdApproxObj_le {d : ℕ}
    {S : ReparamJacobian d} {G G_F η : ℝ} (hL : ReparamLipschitz S G) (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u_t u : EuclideanSpace ℝ (Fin d)}
    (hu_t : u_t ∈ S.K') (hu : u ∈ S.K')
    (hf_diff : DifferentiableAt ℝ f (S.q u_t))
    (hf_grad : ‖gradient f (S.q u_t)‖ ≤ G_F) :
    |omdApproxObj S.R f η (S.q u_t) (S.q u) - ogdApproxObj S.q f η u_t u| ≤
      (1 / 2 : ℝ) * G ^ 2 * G_F * ‖S.q u - S.q u_t‖ ^ 2 +
        η⁻¹ * ((1 / 6 : ℝ) * G * ‖S.q u - S.q u_t‖ ^ 3) +
        (2 * η)⁻¹ * ((‖u - u_t‖ + G * ‖S.q u - S.q u_t‖) *
          ((G / 2) * ‖S.q u - S.q u_t‖ ^ 2)) := by
  set x_t := S.q u_t
  set x := S.q u
  have hx_t : x_t ∈ S.K := S.mapsTo_q hu_t
  have hx : x ∈ S.K := S.mapsTo_q hu
  set v := fderiv ℝ S.qInv x_t (x - x_t)
  set r₁ := Convex.taylorRemainder S.qInv x x_t
  have hr₁_eq : r₁ = (u - u_t) - v := by
    change Convex.taylorRemainder S.qInv x x_t = (u - u_t) - v
    rw [Convex.taylorRemainder_def, S.leftInvOn hu, S.leftInvOn hu_t]
  have hr₁_norm : ‖r₁‖ ≤ (G / 2) * ‖x - x_t‖ ^ 2 :=
    Convex.norm_taylorRemainder_le_of_convex S.U_open S.qInv_contDiffOn S.K_convex
      S.K_subset_U hL.qInv_d2_le hx hx_t
  have hv_norm : ‖v‖ ≤ G * ‖x - x_t‖ :=
    ((fderiv ℝ S.qInv x_t).le_opNorm (x - x_t)).trans
      (mul_le_mul_of_nonneg_right (hL.qInv_fderiv_le x_t hx_t) (norm_nonneg _))
  have hlin_id :
      ⟪gradient f x_t, x - x_t⟫_ℝ - ⟪gradient (fun z ↦ f (S.q z)) u_t, u - u_t⟫_ℝ =
        -⟪gradient f x_t, fderiv ℝ S.q u_t r₁⟫_ℝ := by
    rw [gradient_comp_eq_adjoint hf_diff (S.q_differentiableAt hu_t),
      ContinuousLinearMap.adjoint_inner_left]
    have hu_split : u - u_t = v + r₁ := by rw [hr₁_eq]; abel
    have hqv : fderiv ℝ S.q u_t v = x - x_t := by
      have hcomp := DFunLike.congr_fun (S.fderiv_q_comp_qInv x_t hx_t) (x - x_t)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simpa only [v, x_t, S.leftInvOn hu_t] using hcomp
    rw [hu_split, map_add, hqv, inner_add_right]
    ring
  have hr₁_span : r₁ ∈ vectorSpan ℝ S.K' := by
    change Convex.taylorRemainder S.qInv x x_t ∈ vectorSpan ℝ S.K'
    rw [Convex.taylorRemainder_def]
    exact S.qInv_sub_fderiv_mem_vectorSpan hx hx_t
  have hlin_bound :
      |⟪gradient f x_t, x - x_t⟫_ℝ - ⟪gradient (fun z ↦ f (S.q z)) u_t, u - u_t⟫_ℝ| ≤
        (1 / 2 : ℝ) * G ^ 2 * G_F * ‖x - x_t‖ ^ 2 := by
    rw [hlin_id, abs_neg]
    have hGF_nn : 0 ≤ G_F := (norm_nonneg _).trans hf_grad
    calc
      |⟪gradient f x_t, fderiv ℝ S.q u_t r₁⟫_ℝ|
          ≤ ‖gradient f x_t‖ * ‖fderiv ℝ S.q u_t r₁‖ := abs_real_inner_le_norm _ _
      _ ≤ G_F * (G * ‖r₁‖) :=
          mul_le_mul hf_grad (hL.norm_fderiv_q_apply_le_of_mem_vectorSpan hu_t hr₁_span)
            (norm_nonneg _) hGF_nn
      _ ≤ G_F * (G * ((G / 2) * ‖x - x_t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr₁_norm hL.G_pos.le) hGF_nn
      _ = (1 / 2 : ℝ) * G ^ 2 * G_F * ‖x - x_t‖ ^ 2 := by ring
  have hquad_id :
      η⁻¹ * bregmanDivergence S.R x x_t - (2 * η)⁻¹ * ‖u - u_t‖ ^ 2 =
        η⁻¹ * ContDiff.taylorRemainder2 S.R x_t (x - x_t) -
          (2 * η)⁻¹ * ⟪(u - u_t) + v, r₁⟫_ℝ := by
    have hhess_norm : ⟪x - x_t, TauCeti.hessianOperator S.R x_t (x - x_t)⟫_ℝ = ‖v‖ ^ 2 := by
      simpa only [x_t, v] using S.inner_hessianOperator_eq_norm_sq hu_t (x - x_t)
    rw [bregmanDivergence_eq_half_inner_hessianOperator_add_taylorRemainder2,
      hhess_norm, mul_add, ← mul_assoc]
    have hhalf : η⁻¹ * (1 / 2 : ℝ) = (2 * η)⁻¹ := by
      field_simp [hη.ne']
    have hdiff : ‖v‖ ^ 2 - ‖u - u_t‖ ^ 2 = -⟪(u - u_t) + v, r₁⟫_ℝ := by
      rw [← neg_sub (‖u - u_t‖ ^ 2) (‖v‖ ^ 2),
        norm_sq_sub_norm_sq_eq_inner_add_sub (u - u_t) v, ← hr₁_eq]
    rw [hhalf, add_sub_right_comm, ← mul_sub, hdiff]
    ring
  have hseg_U : segment ℝ x_t (x_t + (x - x_t)) ⊆ S.U := by
    rw [add_sub_cancel]
    exact (S.K_convex.segment_subset hx_t hx).trans S.K_subset_U
  have hrem2_bound :
      |ContDiff.taylorRemainder2 S.R x_t (x - x_t)| ≤ (1 / 6 : ℝ) * G * ‖x - x_t‖ ^ 3 := by
    have h := norm_taylorRemainder2_le_sixth_of_contDiffOn S.U_open S.R_contDiffOn hseg_U
      (fun z hz ↦ hL.R_d3_le z (by
        rw [add_sub_cancel] at hz
        exact S.K_convex.segment_subset hx_t hx hz))
    simpa only [Real.norm_eq_abs] using h
  have hpol_bound :
      |⟪(u - u_t) + v, r₁⟫_ℝ| ≤
        (‖u - u_t‖ + G * ‖x - x_t‖) * ((G / 2) * ‖x - x_t‖ ^ 2) := by
    calc
      |⟪(u - u_t) + v, r₁⟫_ℝ| ≤ ‖(u - u_t) + v‖ * ‖r₁‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖u - u_t‖ + ‖v‖) * ‖r₁‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (‖u - u_t‖ + G * ‖x - x_t‖) * ((G / 2) * ‖x - x_t‖ ^ 2) :=
          mul_le_mul (add_le_add_right hv_norm _) hr₁_norm (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (mul_nonneg hL.G_pos.le (norm_nonneg _)))
  have hsplit_obj :
      omdApproxObj S.R f η x_t x - ogdApproxObj S.q f η u_t u =
        (⟪gradient f x_t, x - x_t⟫_ℝ - ⟪gradient (fun z ↦ f (S.q z)) u_t, u - u_t⟫_ℝ) +
          (η⁻¹ * ContDiff.taylorRemainder2 S.R x_t (x - x_t) -
            (2 * η)⁻¹ * ⟪(u - u_t) + v, r₁⟫_ℝ) := by
    rw [← hquad_id]
    simp only [omdApproxObj, ogdApproxObj]
    ring
  rw [hsplit_obj]
  have htri1 := abs_add_le
    (⟪gradient f x_t, x - x_t⟫_ℝ - ⟪gradient (fun z ↦ f (S.q z)) u_t, u - u_t⟫_ℝ)
    (η⁻¹ * ContDiff.taylorRemainder2 S.R x_t (x - x_t) -
      (2 * η)⁻¹ * ⟪(u - u_t) + v, r₁⟫_ℝ)
  have htri2 := abs_sub
    (η⁻¹ * ContDiff.taylorRemainder2 S.R x_t (x - x_t))
    ((2 * η)⁻¹ * ⟪(u - u_t) + v, r₁⟫_ℝ)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hη), abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos two_pos hη))] at htri2
  have h1 := mul_le_mul_of_nonneg_left hrem2_bound (inv_nonneg.mpr hη.le)
  have h2 := mul_le_mul_of_nonneg_left hpol_bound (inv_nonneg.mpr (mul_pos two_pos hη).le)
  linarith

private lemma two_mul_eta_mul_rpow_three_halves_sq
    {G G_F η : ℝ} (hG : 0 < G) (hGF : 0 ≤ G_F) (hη : 0 < η) :
    (2 * η) * ((7 / 3 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2) ≤
      (3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) ^ 2 := by
  have hGF_rpow : (G_F ^ ((3 : ℝ) / 2)) ^ 2 = G_F ^ 3 := by
    rw [← Real.rpow_natCast (G_F ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hGF]
    norm_num
  have hη_rpow : (η ^ ((3 : ℝ) / 2)) ^ 2 = η ^ 3 := by
    rw [← Real.rpow_natCast (η ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hη.le]
    norm_num
  have hrhs :
      (3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) ^ 2 =
        9 * G ^ 8 * G_F ^ 3 * η ^ 3 := by
    calc
      (3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) ^ 2
          = 9 * (G ^ 4) ^ 2 * (G_F ^ ((3 : ℝ) / 2)) ^ 2 * (η ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = 9 * G ^ 8 * G_F ^ 3 * η ^ 3 := by rw [hGF_rpow, hη_rpow]; ring
  rw [hrhs]
  have hlhs : (2 * η) * ((7 / 3 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2) =
      (14 / 3 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 3 := by ring
  rw [hlhs]
  have hnonneg : 0 ≤ G ^ 8 * G_F ^ 3 * η ^ 3 := by positivity
  nlinarith

private lemma fderiv_gradient_norm_le {d : ℕ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hRz : ContDiffAt ℝ 3 R z) {G : ℝ}
    (hR3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z‖ ≤ G) :
    ‖fderiv ℝ (fderiv ℝ (gradient R)) z‖ ≤ G := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
  have hgrad_fun : gradient R = fun y ↦ e (fderiv ℝ R y) := by
    funext y
    exact ((InnerProductSpace.toDual ℝ _).eq_symm_apply.2 toDual_gradient).symm
  have hR2 : ContDiffAt ℝ 2 (fderiv ℝ R) z := hRz.fderiv_right (by norm_num)
  have hf1 :
      fderiv ℝ (gradient R) = fun y ↦ e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ R) y) := by
    funext y
    rw [hgrad_fun]
    exact e.comp_fderiv (f := fderiv ℝ R) (x := y)
  have hf2 : fderiv ℝ (fderiv ℝ (gradient R)) z =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (EuclideanSpace ℝ (Fin d))
        e.toContinuousLinearMap).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z) := by
    rw [hf1]
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (EuclideanSpace ℝ (Fin d))
      e.toContinuousLinearMap).hasFDerivAt.comp z
      (hR2.hasFDerivAt_fderiv le_rfl) |>.fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hR3) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((norm_nonneg _).trans hR3) (norm_nonneg v)) fun w ↦ ?_
  rw [hf2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z v w)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z v w‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z v‖ * ‖w‖ :=
          (fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z v).le_opNorm w
    _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ (fderiv ℝ R)) z).le_opNorm v) (norm_nonneg w)
    _ ≤ (G * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR3 (norm_nonneg v)) (norm_nonneg w)
    _ = G * ‖v‖ * ‖w‖ := by ring

end Helpers

section OneStep

variable {d : ℕ}

/-- One-step OMD displacement bound: under `ReparamJacobian` and `ReparamLipschitz`, if
`x_t ∈ S.K`, `0 < η`, and `‖gradient f x_t‖ ≤ G_F`, then a single proximal OMD update
`omdStep S.K S.R f η x_t` moves at most distance `η * G_F` from `x_t`. -/
theorem omdStep_norm_sub_le {S : ReparamJacobian d} {G G_F η : ℝ}
    (hL : ReparamLipschitz S G) (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x_t : EuclideanSpace ℝ (Fin d)}
    (hx_t : x_t ∈ S.K) (hf_grad : ‖gradient f x_t‖ ≤ G_F) :
    ‖omdStep S.K S.R f η x_t - x_t‖ ≤ η * G_F := by
  have hxPlus : omdStep S.K S.R f η x_t ∈ S.K :=
    Optimization.bregmanProx_mem _ _ _ S.K_compact S.K_nonempty S.R_continuousOn
  have hmin :
      IsMinOn (Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t) S.K
        (omdStep S.K S.R f η x_t) :=
    Optimization.isMinOn_bregmanProx _ _ _ S.K_compact S.K_nonempty S.R_continuousOn
  have hbound := Optimization.norm_sub_le_of_isMinOn_bregmanProxObj hL.R_strongConvex zero_lt_one
    (inv_pos.mpr hη) hxPlus hx_t hmin (S.R_differentiableAt hxPlus) (S.R_differentiableAt hx_t)
  have hdual : ‖innerSL ℝ (gradient f x_t)‖ = ‖gradient f x_t‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
      (gradient f x_t)
  rw [hdual, one_mul, div_inv_eq_mul, mul_comm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hf_grad hη.le)

/-- One-step reparameterized OGD displacement bound: under `ReparamJacobian` and
`ReparamLipschitz`, if `u_t ∈ S.K'`, `0 < η`, and `f` is differentiable at `S.q u_t` with
`‖gradient f (S.q u_t)‖ ≤ G_F`, then a single Euclidean OGD update
`ogdStep S.K' (fun u ↦ f (S.q u)) η u_t` moves at most distance `η * G * G_F` from `u_t`. -/
theorem ogdStep_norm_sub_le {S : ReparamJacobian d} {G G_F η : ℝ}
    (hL : ReparamLipschitz S G) (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u_t : EuclideanSpace ℝ (Fin d)}
    (hu_t : u_t ∈ S.K') (hf_diff : DifferentiableAt ℝ f (S.q u_t))
    (hf_grad : ‖gradient f (S.q u_t)‖ ≤ G_F) :
    ‖ogdStep S.K' (fun u ↦ f (S.q u)) η u_t - u_t‖ ≤ η * G * G_F := by
  set g := gradient (fun u ↦ f (S.q u)) u_t
  set uPlus := ogdStep S.K' (fun u ↦ f (S.q u)) η u_t
  have hK'cl : IsClosed S.K' := S.K'_compact.isClosed
  have hvi : ⟪(u_t - η • g) - uPlus, u_t - uPlus⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero S.K'_nonempty hK'cl S.K'_convex (u_t - η • g) hu_t
  have hvi_rew : ‖uPlus - u_t‖ ^ 2 + η * ⟪g, uPlus - u_t⟫_ℝ ≤ 0 := by
    have h1 : (u_t - η • g) - uPlus = -(uPlus - u_t) - η • g := by abel
    have h2 : u_t - uPlus = -(uPlus - u_t) := by abel
    rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, real_inner_smul_left, inner_neg_right] at hvi
    linarith
  have huPlus : uPlus ∈ S.K' := Optimization.convexProj_mem S.K'_nonempty hK'cl S.K'_convex _
  have hspan : uPlus - u_t ∈ vectorSpan ℝ S.K' := vsub_mem_vectorSpan ℝ huPlus hu_t
  have hg_eq : g = (fderiv ℝ S.q u_t).adjoint (gradient f (S.q u_t)) :=
    gradient_comp_eq_adjoint hf_diff (S.q_differentiableAt hu_t)
  have hGF_nn : 0 ≤ G_F := (norm_nonneg _).trans hf_grad
  have hinner_abs : |⟪g, uPlus - u_t⟫_ℝ| ≤ G_F * (G * ‖uPlus - u_t‖) := by
    rw [hg_eq, ContinuousLinearMap.adjoint_inner_left]
    calc
      |⟪gradient f (S.q u_t), fderiv ℝ S.q u_t (uPlus - u_t)⟫_ℝ|
          ≤ ‖gradient f (S.q u_t)‖ * ‖fderiv ℝ S.q u_t (uPlus - u_t)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ G_F * (G * ‖uPlus - u_t‖) :=
          mul_le_mul hf_grad (hL.norm_fderiv_q_apply_le_of_mem_vectorSpan hu_t hspan)
            (norm_nonneg _) hGF_nn
  have hsq : ‖uPlus - u_t‖ ^ 2 ≤ (η * G * G_F) * ‖uPlus - u_t‖ := by
    have hneg_le : -⟪g, uPlus - u_t⟫_ℝ ≤ |⟪g, uPlus - u_t⟫_ℝ| := neg_le_abs _
    have hmul := mul_le_mul_of_nonneg_left (hneg_le.trans hinner_abs) hη.le
    linarith
  by_cases h0 : ‖uPlus - u_t‖ = 0
  · rw [h0]
    exact mul_nonneg (mul_nonneg hη.le hL.G_pos.le) hGF_nn
  · have hpos : 0 < ‖uPlus - u_t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- One-step algorithmic equivalence between Online Mirror Descent and reparameterized Online
Gradient Descent: under `ReparamJacobian` and `ReparamLipschitz`, if `u_t ∈ S.K'`, `x_t = S.q u_t`,
`0 < η`, and `f` is differentiable at `x_t` with `‖gradient f x_t‖ ≤ G_F`, then a single proximal
OMD update `x⁺ = omdStep S.K S.R f η x_t` and a single reparameterized OGD update
`u⁺ = ogdStep S.K' (fun u ↦ f (S.q u)) η u_t` satisfy
`‖x⁺ - S.q u⁺‖ ≤ 3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)`. -/
theorem one_step_equivalence {S : ReparamJacobian d} {G G_F η : ℝ}
    (hL : ReparamLipschitz S G) (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u_t : EuclideanSpace ℝ (Fin d)}
    (hu_t : u_t ∈ S.K') (hf_diff : DifferentiableAt ℝ f (S.q u_t))
    (hf_grad : ‖gradient f (S.q u_t)‖ ≤ G_F) :
    ‖omdStep S.K S.R f η (S.q u_t) -
        S.q (ogdStep S.K' (fun u ↦ f (S.q u)) η u_t)‖ ≤
      3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) := by
  set x_t := S.q u_t
  set xPlus := omdStep S.K S.R f η x_t
  set uPlus := ogdStep S.K' (fun u ↦ f (S.q u)) η u_t
  set xBar := S.q uPlus
  set uStar := S.qInv xPlus
  have hx_t : x_t ∈ S.K := S.mapsTo_q hu_t
  have hxPlus : xPlus ∈ S.K :=
    Optimization.bregmanProx_mem _ _ _ S.K_compact S.K_nonempty S.R_continuousOn
  have huPlus : uPlus ∈ S.K' :=
    Optimization.convexProj_mem S.K'_nonempty S.K'_compact.isClosed S.K'_convex _
  have hxBar : xBar ∈ S.K := S.mapsTo_q huPlus
  have huStar : uStar ∈ S.K' := S.mapsTo_qInv hxPlus
  have hq_uStar : S.q uStar = xPlus := S.rightInvOn hxPlus
  have hGF_nn : 0 ≤ G_F := (norm_nonneg _).trans hf_grad
  have hG_pos : 0 < G := hL.G_pos
  have hG_ge1 : 1 ≤ G := hL.one_lt_G.le
  -- Step 1: Localize displacements of `xPlus`, `uPlus`, `xBar`, and `uStar`.
  have hxPlus_dist : ‖xPlus - x_t‖ ≤ η * G_F :=
    omdStep_norm_sub_le hL hη hx_t hf_grad
  have huPlus_dist : ‖uPlus - u_t‖ ≤ η * G * G_F :=
    ogdStep_norm_sub_le hL hη hu_t hf_diff hf_grad
  have hxBar_dist : ‖xBar - x_t‖ ≤ η * G ^ 2 * G_F := by
    calc
      ‖S.q uPlus - S.q u_t‖ ≤ G * ‖uPlus - u_t‖ := hL.q_lipschitz uPlus huPlus u_t hu_t
      _ ≤ G * (η * G * G_F) := mul_le_mul_of_nonneg_left huPlus_dist hG_pos.le
      _ = η * G ^ 2 * G_F := by ring
  have huStar_dist : ‖uStar - u_t‖ ≤ η * G * G_F := by
    have hu_t_eq : S.qInv x_t = u_t := S.leftInvOn hu_t
    calc
      ‖S.qInv xPlus - u_t‖ = ‖S.qInv xPlus - S.qInv x_t‖ := by rw [hu_t_eq]
      _ ≤ G * ‖xPlus - x_t‖ := hL.qInv_lipschitz hxPlus hx_t
      _ ≤ G * (η * G_F) := mul_le_mul_of_nonneg_left hxPlus_dist hG_pos.le
      _ = η * G * G_F := by ring
  have hxPlus_dist' : ‖xPlus - x_t‖ ≤ η * G ^ 2 * G_F := by
    have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG_ge1
    calc
      ‖xPlus - x_t‖ ≤ η * G_F := hxPlus_dist
      _ = η * 1 * G_F := by ring
      _ ≤ η * G ^ 2 * G_F := by gcongr
  -- Step 2: Strong-convexity variational bound on `omdApproxObj` and minimality of `ogdApproxObj`.
  have hsc_omd :
      StrongConvexOn S.K η⁻¹
        (Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t) := by
    simpa only [mul_one] using
      Optimization.strongConvexOn_bregmanProxObj (innerSL ℝ (gradient f x_t)) x_t
        hL.R_strongConvex (inv_pos.mpr hη).le
  have hmin_omd :
      IsMinOn (Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t) S.K xPlus :=
    Optimization.isMinOn_bregmanProx _ _ _ S.K_compact S.K_nonempty S.R_continuousOn
  have hderiv_omd :
      HasFDerivWithinAt
        (Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t)
        (innerSL ℝ (gradient f x_t) +
          η⁻¹ • (fderiv ℝ S.R xPlus - fderiv ℝ S.R x_t)) S.K xPlus :=
    Optimization.hasFDerivWithinAt_bregmanProxObj _ _ _
      (S.R_differentiableAt hxPlus).hasFDerivAt.hasFDerivWithinAt
  have hvi_omd :
      0 ≤ (innerSL ℝ (gradient f x_t) +
            η⁻¹ • (fderiv ℝ S.R xPlus - fderiv ℝ S.R x_t)) (xBar - xPlus) :=
    (Optimization.isMinOn_bregmanProxObj_iff_variational
      (strongConvexOn_zero.mp (hL.R_strongConvex.mono zero_le_one))
      (inv_pos.mpr hη).le hxPlus
      (S.R_differentiableAt hxPlus).hasFDerivAt.hasFDerivWithinAt).mp hmin_omd xBar hxBar
  have hquad_omd :
      (1 / (2 * η)) * ‖xBar - xPlus‖ ^ 2 ≤
        omdApproxObj S.R f η x_t xBar - omdApproxObj S.R f η x_t xPlus := by
    have htan := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc_omd hxPlus hxBar hderiv_omd
    have hhalf : η⁻¹ / 2 = 1 / (2 * η) := by field_simp [hη.ne']
    rw [hhalf] at htan
    have hobj_sub :
        Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t xBar -
          Optimization.bregmanProxObj S.R (innerSL ℝ (gradient f x_t)) η⁻¹ x_t xPlus =
        omdApproxObj S.R f η x_t xBar - omdApproxObj S.R f η x_t xPlus := by
      simp only [Optimization.bregmanProxObj_def, omdApproxObj, innerSL_apply_apply,
        inner_sub_right]
      ring
    linarith
  have hmin_ogd :
      IsMinOn
        (Optimization.bregmanProxObj (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
          (innerSL ℝ (gradient (fun u ↦ f (S.q u)) u_t)) η⁻¹ u_t)
        S.K' uPlus := by
    change IsMinOn
      (Optimization.bregmanProxObj (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ (gradient (fun u ↦ f (S.q u)) u_t)) η⁻¹ u_t)
      S.K' (ogdStep S.K' (fun u ↦ f (S.q u)) η u_t)
    rw [ogdStep_eq_bregmanProx S.K'_nonempty S.K'_compact.isClosed S.K'_convex _ hη u_t]
    exact Optimization.isMinOn_bregmanProx _ _ _ S.K'_compact S.K'_nonempty
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  have h0_ogd : 0 ≤ ogdApproxObj S.q f η u_t uStar - ogdApproxObj S.q f η u_t uPlus := by
    have hle := hmin_ogd huStar
    change Optimization.bregmanProxObj (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ (gradient (fun u ↦ f (S.q u)) u_t)) η⁻¹ u_t uPlus ≤
      Optimization.bregmanProxObj (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ (gradient (fun u ↦ f (S.q u)) u_t)) η⁻¹ u_t uStar at hle
    rw [Optimization.bregmanProxObj_half_norm_sq, Optimization.bregmanProxObj_half_norm_sq] at hle
    have hhalf : η⁻¹ / 2 = (2 * η)⁻¹ := by field_simp [hη.ne']
    simp only [ogdApproxObj, innerSL_apply_apply, inner_sub_right] at hle ⊢
    rw [hhalf] at hle
    linarith
  -- Step 3: Bound objective approximation error at `uPlus` and `uStar`.
  have herr_template :
      ∀ {u : EuclideanSpace ℝ (Fin d)}, u ∈ S.K' →
        ‖u - u_t‖ ≤ η * G * G_F → ‖S.q u - x_t‖ ≤ η * G ^ 2 * G_F →
        |omdApproxObj S.R f η x_t (S.q u) - ogdApproxObj S.q f η u_t u| ≤
          (7 / 6 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
    intro u hu hu_d hx_d
    have hraw := abs_omdApproxObj_sub_ogdApproxObj_le hL hη hu_t hu hf_diff hf_grad
    have hp1 : (1 / 2 : ℝ) * G ^ 2 * G_F * ‖S.q u - x_t‖ ^ 2 ≤
        (1 / 2 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
      have hsq1 : ‖S.q u - x_t‖ ^ 2 ≤ (η * G ^ 2 * G_F) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_d 2
      have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG_ge1
      calc
        (1 / 2 : ℝ) * G ^ 2 * G_F * ‖S.q u - x_t‖ ^ 2
            ≤ (1 / 2 : ℝ) * G ^ 2 * G_F * (η * G ^ 2 * G_F) ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * (1 * G ^ 6) * G_F ^ 3 * η ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * (G ^ 2 * G ^ 6) * G_F ^ 3 * η ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by ring
    have hp2 : η⁻¹ * ((1 / 6 : ℝ) * G * ‖S.q u - x_t‖ ^ 3) ≤
        (1 / 6 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
      have hcub : ‖S.q u - x_t‖ ^ 3 ≤ (η * G ^ 2 * G_F) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_d 3
      have h1 : η⁻¹ * ((1 / 6 : ℝ) * G * ‖S.q u - x_t‖ ^ 3) ≤
          η⁻¹ * ((1 / 6 : ℝ) * G * (η * G ^ 2 * G_F) ^ 3) := by gcongr
      have h2 : η⁻¹ * ((1 / 6 : ℝ) * G * (η * G ^ 2 * G_F) ^ 3) =
          (1 / 6 : ℝ) * (1 * G ^ 7) * G_F ^ 3 * η ^ 2 := by
        field_simp [hη.ne']
      have h3 : (1 / 6 : ℝ) * (1 * G ^ 7) * G_F ^ 3 * η ^ 2 ≤
          (1 / 6 : ℝ) * (G * G ^ 7) * G_F ^ 3 * η ^ 2 := by gcongr
      linarith [show (1 / 6 : ℝ) * (G * G ^ 7) * G_F ^ 3 * η ^ 2 =
        (1 / 6 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 by ring]
    have hp3 : (2 * η)⁻¹ * ((‖u - u_t‖ + G * ‖S.q u - x_t‖) *
        ((G / 2) * ‖S.q u - x_t‖ ^ 2)) ≤ (1 / 2 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
      have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG_ge1
      have hsum_u : ‖u - u_t‖ + G * ‖S.q u - x_t‖ ≤ 2 * (η * G ^ 3 * G_F) := by
        have h1 : η * G * G_F = η * (1 * G) * G_F := by ring
        have h2 : η * (1 * G) * G_F ≤ η * (G ^ 2 * G) * G_F := by gcongr
        have h3 : G * ‖S.q u - x_t‖ ≤ G * (η * G ^ 2 * G_F) := by gcongr
        linarith [show η * (G ^ 2 * G) * G_F = η * G ^ 3 * G_F by ring,
          show G * (η * G ^ 2 * G_F) = η * G ^ 3 * G_F by ring]
      have hsq2 : (G / 2) * ‖S.q u - x_t‖ ^ 2 ≤ (G / 2) * (η * G ^ 2 * G_F) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_d 2
        gcongr
      have hprod :
          (‖u - u_t‖ + G * ‖S.q u - x_t‖) * ((G / 2) * ‖S.q u - x_t‖ ^ 2) ≤
            (2 * (η * G ^ 3 * G_F)) * ((G / 2) * (η * G ^ 2 * G_F) ^ 2) :=
        mul_le_mul hsum_u hsq2 (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (mul_pos two_pos hη).le)
      have hsimp :
          (2 * η)⁻¹ * ((2 * (η * G ^ 3 * G_F)) * ((G / 2) * (η * G ^ 2 * G_F) ^ 2)) =
            (1 / 2 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
        field_simp [hη.ne']
      linarith
    linarith
  have herr_uPlus := herr_template huPlus huPlus_dist hxBar_dist
  have herr_uStar := herr_template huStar huStar_dist (by rw [hq_uStar]; exact hxPlus_dist')
  rw [hq_uStar] at herr_uStar
  have hquad_le : (1 / (2 * η)) * ‖xBar - xPlus‖ ^ 2 ≤
      (7 / 3 : ℝ) * G ^ 8 * G_F ^ 3 * η ^ 2 := by
    have h1 := (abs_le.mp herr_uPlus).2
    have h2 := (abs_le.mp herr_uStar).1
    linarith
  have hnorm_sq : ‖xPlus - xBar‖ ^ 2 ≤
      (3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [norm_sub_rev xPlus xBar]
    have hmul := mul_le_mul_of_nonneg_left hquad_le (mul_pos two_pos hη).le
    have hcancel : (2 * η) * ((1 / (2 * η)) * ‖xBar - xPlus‖ ^ 2) = ‖xBar - xPlus‖ ^ 2 := by
      field_simp [hη.ne']
    rw [hcancel] at hmul
    exact hmul.trans (two_mul_eta_mul_rpow_three_halves_sq hG_pos hGF_nn hη)
  calc
    ‖xPlus - xBar‖ = Real.sqrt (‖xPlus - xBar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)) ^ 2) :=
        Real.sqrt_le_sqrt hnorm_sq
    _ = 3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) :=
        Real.sqrt_sq (by positivity)

/-- Specialization of `one_step_equivalence` to round `t < T` under
`BoundedLossAndDiameter S.K S.R f T G_F D`. -/
theorem one_step_equivalence_of_boundedLoss {S : ReparamJacobian d} {G G_F D η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    (hL : ReparamLipschitz S G) (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hη : 0 < η) {t : ℕ} (ht : t < T) {u_t : EuclideanSpace ℝ (Fin d)} (hu_t : u_t ∈ S.K') :
    ‖omdStep S.K S.R (f t) η (S.q u_t) -
        S.q (ogdStep S.K' (fun u ↦ f t (S.q u)) η u_t)‖ ≤
      3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) :=
  one_step_equivalence hL hη hu_t (hB.losses_diff t ht _ (S.mapsTo_q hu_t))
    (hB.losses_grad_le t ht _ (S.mapsTo_q hu_t))

/-- Unprojected one-step `O(η ^ 2)` closeness: under `ReparamJacobian` and `ReparamLipschitz`,
when neither the Euclidean OGD step `u_t - η • ∇(f ∘ q)(u_t) ∈ S.K'` nor the mirror step
`∇R(y_unproj) = ∇R(x_t) - η • ∇f(x_t)` (`y_unproj ∈ S.K`) requires boundary projection, the
one-step distance `‖omdStep S.K S.R f η (S.q u_t) - S.q (ogdStep S.K' (fun u ↦ f (S.q u)) η u_t)‖`
is at most `G ^ 3 * G_F ^ 2 * η ^ 2`. -/
theorem unprojected_one_step_equivalence {S : ReparamJacobian d} {G G_F η : ℝ}
    (hL : ReparamLipschitz S G) (hη : 0 < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {u_t : EuclideanSpace ℝ (Fin d)}
    (hu_t : u_t ∈ S.K') (hf_diff : DifferentiableAt ℝ f (S.q u_t))
    (hf_grad : ‖gradient f (S.q u_t)‖ ≤ G_F)
    (hu_unproj : u_t - η • gradient (fun u ↦ f (S.q u)) u_t ∈ S.K')
    {y_unproj : EuclideanSpace ℝ (Fin d)} (hy_unproj : y_unproj ∈ S.K)
    (hmirror : gradient S.R y_unproj = gradient S.R (S.q u_t) - η • gradient f (S.q u_t)) :
    ‖omdStep S.K S.R f η (S.q u_t) -
        S.q (ogdStep S.K' (fun u ↦ f (S.q u)) η u_t)‖ ≤
      G ^ 3 * G_F ^ 2 * η ^ 2 := by
  set x_t := S.q u_t
  set xPlus := omdStep S.K S.R f η x_t
  set uPlus := ogdStep S.K' (fun u ↦ f (S.q u)) η u_t
  have hx_t : x_t ∈ S.K := S.mapsTo_q hu_t
  have hG_pos : 0 < G := hL.G_pos
  have hG_ge1 : 1 ≤ G := hL.one_lt_G.le
  have hGF_nn : 0 ≤ G_F := (norm_nonneg _).trans hf_grad
  -- Identify the unprojected OGD and OMD updates.
  have huPlus_eq : uPlus = u_t - η • gradient (fun u ↦ f (S.q u)) u_t :=
    Optimization.convexProj_eq_self_of_mem S.K'_convex hu_unproj
  have hxPlus_eq : xPlus = y_unproj := by
    refine Optimization.bregmanProx_eq_of_isMinOn hL.R_strongConvex zero_lt_one (inv_pos.mpr hη)
      hy_unproj ?_
    rw [Optimization.isMinOn_bregmanProxObj_iff_variational
      (strongConvexOn_zero.mp (hL.R_strongConvex.mono zero_le_one))
      (inv_pos.mpr hη).le hy_unproj
      (S.R_differentiableAt hy_unproj).hasFDerivAt.hasFDerivWithinAt]
    intro z _
    have hgrad_y : fderiv ℝ S.R y_unproj = innerSL ℝ (gradient S.R y_unproj) :=
      toDual_gradient.symm
    have hgrad_x : fderiv ℝ S.R x_t = innerSL ℝ (gradient S.R x_t) :=
      toDual_gradient.symm
    rw [hgrad_y, hgrad_x, hmirror]
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    have hcancel : η⁻¹ * (η * ⟪gradient f x_t, z - y_unproj⟫_ℝ) =
        ⟪gradient f x_t, z - y_unproj⟫_ℝ := by
      field_simp [hη.ne']
    linarith
  have hxPlus_mem : xPlus ∈ S.K := hxPlus_eq ▸ hy_unproj
  have huPlus_mem : uPlus ∈ S.K' := huPlus_eq ▸ hu_unproj
  set uStar := S.qInv xPlus
  have huStar_mem : uStar ∈ S.K' := S.mapsTo_qInv hxPlus_mem
  have hq_uStar : S.q uStar = xPlus := S.rightInvOn hxPlus_mem
  have hx_dist : ‖xPlus - x_t‖ ≤ η * G_F := omdStep_norm_sub_le hL hη hx_t hf_grad
  -- First-order Taylor remainder of `S.qInv` at `x_t`.
  set r_qInv := Convex.taylorRemainder S.qInv xPlus x_t
  have hr_qInv_norm : ‖r_qInv‖ ≤ (1 / 2 : ℝ) * G * G_F ^ 2 * η ^ 2 := by
    have h1 : ‖r_qInv‖ ≤ (G / 2) * ‖xPlus - x_t‖ ^ 2 :=
      Convex.norm_taylorRemainder_le_of_convex S.U_open S.qInv_contDiffOn S.K_convex
        S.K_subset_U hL.qInv_d2_le hxPlus_mem hx_t
    have h2 : ‖xPlus - x_t‖ ^ 2 ≤ (η * G_F) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_dist 2
    calc
      ‖r_qInv‖ ≤ (G / 2) * ‖xPlus - x_t‖ ^ 2 := h1
      _ ≤ (G / 2) * (η * G_F) ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * G * G_F ^ 2 * η ^ 2 := by ring
  -- First-order Taylor remainder of `gradient S.R` at `x_t`.
  set e_R := Convex.taylorRemainder (gradient S.R) xPlus x_t
  have hgradR_c2 : ContDiffOn ℝ 2 (gradient S.R) S.U := fun z hz ↦
    ((S.R_contDiffOn.contDiffAt (S.U_open.mem_nhds hz)).gradient_right (m := 2)
      (by norm_num)).contDiffWithinAt
  have he_R_norm : ‖e_R‖ ≤ (1 / 2 : ℝ) * G * G_F ^ 2 * η ^ 2 := by
    have h1 : ‖e_R‖ ≤ (G / 2) * ‖xPlus - x_t‖ ^ 2 :=
      Convex.norm_taylorRemainder_le_of_convex S.U_open hgradR_c2 S.K_convex S.K_subset_U
        (fun z hz ↦ fderiv_gradient_norm_le (S.R_contDiffAt_three hz) (hL.R_d3_le z hz))
        hxPlus_mem hx_t
    have h2 : ‖xPlus - x_t‖ ^ 2 ≤ (η * G_F) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_dist 2
    calc
      ‖e_R‖ ≤ (G / 2) * ‖xPlus - x_t‖ ^ 2 := h1
      _ ≤ (G / 2) * (η * G_F) ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * G * G_F ^ 2 * η ^ 2 := by ring
  -- Relate `uStar - uPlus` to `r_qInv - J_q(u_t)ᵀ e_R` in `vectorSpan ℝ S.K'`.
  let J := fderiv ℝ S.q u_t
  let Jinv := fderiv ℝ S.qInv x_t
  have hadj_id : J.adjoint.comp Jinv.adjoint = ContinuousLinearMap.id ℝ _ := by
    rw [← ContinuousLinearMap.adjoint_comp,
      show Jinv ∘SL J = fderiv ℝ S.qInv (S.q u_t) ∘SL fderiv ℝ S.q u_t from rfl,
      S.fderiv_qInv_comp_q u_t hu_t, ContinuousLinearMap.adjoint_id]
  have hhess_x :
      TauCeti.hessianOperator S.R x_t (xPlus - x_t) = -η • gradient f x_t - e_R := by
    have hrem : e_R = gradient S.R xPlus - gradient S.R x_t -
        TauCeti.hessianOperator S.R x_t (xPlus - x_t) := by
      change Convex.taylorRemainder (gradient S.R) xPlus x_t = _
      rw [Convex.taylorRemainder_def, TauCeti.fderiv_gradient]
    rw [show TauCeti.hessianOperator S.R x_t (xPlus - x_t) =
        (gradient S.R xPlus - gradient S.R x_t) - e_R by rw [hrem]; abel,
      hxPlus_eq, hmirror, sub_sub_cancel_left, neg_smul]
  have hJinv_step : Jinv (xPlus - x_t) = (uPlus - u_t) - J.adjoint e_R := by
    have h1 := congr_arg J.adjoint hhess_x
    have hadj_app :
        J.adjoint ((fderiv ℝ S.qInv (S.q u_t)).adjoint
          (fderiv ℝ S.qInv (S.q u_t) (xPlus - x_t))) = Jinv (xPlus - x_t) :=
      DFunLike.congr_fun hadj_id (Jinv (xPlus - x_t))
    rw [S.hessianOperator_eq_adjoint_comp hu_t, ContinuousLinearMap.comp_apply, hadj_app] at h1
    have hu_step : uPlus - u_t = -(η • J.adjoint (gradient f x_t)) := by
      rw [huPlus_eq, gradient_comp_eq_adjoint hf_diff (S.q_differentiableAt hu_t),
        sub_sub_cancel_left]
    rw [h1, map_sub, neg_smul, map_neg, map_smul, ← hu_step]
  have huStar_lin : uStar - u_t = Jinv (xPlus - x_t) + r_qInv := by
    have hrem : r_qInv = uStar - u_t - Jinv (xPlus - x_t) := by
      change Convex.taylorRemainder S.qInv xPlus x_t = _
      rw [Convex.taylorRemainder_def, S.leftInvOn hu_t]
    rw [hrem]; abel
  set w := uStar - uPlus
  have hw_eq : w = r_qInv - J.adjoint e_R := by
    have hsub : w = (uStar - u_t) - (uPlus - u_t) := by dsimp [w]; abel
    rw [hsub, huStar_lin, hJinv_step]; abel
  have hw_span : w ∈ vectorSpan ℝ S.K' := vsub_mem_vectorSpan ℝ huStar_mem huPlus_mem
  have hJw : ‖J w‖ ≤ G * ‖w‖ := hL.norm_fderiv_q_apply_le_of_mem_vectorSpan hu_t hw_span
  have hw_sq : ‖w‖ ^ 2 ≤ (‖r_qInv‖ + G * ‖e_R‖) * ‖w‖ := by
    calc
      ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      _ = ⟪w, r_qInv - J.adjoint e_R⟫_ℝ := congrArg (⟪w, ·⟫_ℝ) hw_eq
      _ = ⟪w, r_qInv⟫_ℝ - ⟪J w, e_R⟫_ℝ := by
          rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖w‖ * ‖r_qInv‖ + ‖J w‖ * ‖e_R‖ := by
          have h1 := real_inner_le_norm w r_qInv
          have h2 := neg_le_abs ⟪J w, e_R⟫_ℝ |>.trans (abs_real_inner_le_norm (J w) e_R)
          linarith
      _ ≤ ‖w‖ * ‖r_qInv‖ + (G * ‖w‖) * ‖e_R‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hJw (norm_nonneg e_R)) _
      _ = (‖r_qInv‖ + G * ‖e_R‖) * ‖w‖ := by ring
  have hw_norm : ‖w‖ ≤ G ^ 2 * G_F ^ 2 * η ^ 2 := by
    have hcoef_le : ‖r_qInv‖ + G * ‖e_R‖ ≤ G ^ 2 * G_F ^ 2 * η ^ 2 := by
      have hG2 : G ≤ G ^ 2 := by nlinarith
      have h1 : ‖r_qInv‖ ≤ (1 / 2 : ℝ) * G ^ 2 * G_F ^ 2 * η ^ 2 :=
        hr_qInv_norm.trans (by
          have hmul : G * (G_F ^ 2 * η ^ 2) ≤ G ^ 2 * (G_F ^ 2 * η ^ 2) :=
            mul_le_mul_of_nonneg_right hG2 (by positivity)
          linarith)
      have h2 : G * ‖e_R‖ ≤ (1 / 2 : ℝ) * G ^ 2 * G_F ^ 2 * η ^ 2 :=
        (mul_le_mul_of_nonneg_left he_R_norm hG_pos.le).trans_eq (by ring)
      linarith
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      rw [sq] at hw_sq
      exact (le_of_mul_le_mul_right hw_sq hw_pos).trans hcoef_le
  calc
    ‖xPlus - S.q uPlus‖ = ‖S.q uStar - S.q uPlus‖ := by rw [hq_uStar]
    _ ≤ G * ‖w‖ := hL.q_lipschitz uStar huStar_mem uPlus huPlus_mem
    _ ≤ G * (G ^ 2 * G_F ^ 2 * η ^ 2) := mul_le_mul_of_nonneg_left hw_norm hG_pos.le
    _ = G ^ 3 * G_F ^ 2 * η ^ 2 := by ring

end OneStep

end Papers.arxiv_2205_15235
