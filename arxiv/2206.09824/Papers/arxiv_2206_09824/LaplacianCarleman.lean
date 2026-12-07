module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Papers.arxiv_2206_09824.PointwiseCarlemanDefs
import Papers.arxiv_2206_09824.SmoothDomainBridge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient

/-!
# All-$\beta > 0$ Carleman Estimate for the Euclidean Laplacian

Establishes the global integral Carleman estimate for the Euclidean Laplacian $\Delta$ on smooth
bounded domains $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) for **every** exponent $\beta > 0$
and $\lambda \ge 1$. Because the symmetric Rellich–Carleman identity cancels the dimension
parameter $d$ in the leading gradient and zero-order coefficients, no lower threshold
$\beta \ge \beta_0$ is required for $A = \mathrm{Id}$.

## Main declarations

* `integral_carleman_laplacian_all_beta`: all-$\beta > 0$ global integral Carleman estimate for
  $\Delta$ with boundary Cauchy terms on smooth bounded domains $\Omega \subset \mathbb{R}^d$
  ($d \ge 1$).

## Source correspondence

Supports the Laplacian ($A = \mathrm{Id}$) regime in Section 4 of
`main.tex` (`arXiv:2206.09824v1`), enabling Theorem 4.1 Parts 2–3,
Theorem 4.2, and Remark 4.2 to hold for every $\beta > 1$ as stated at `main.tex:1109`.

## Formalization Notes

None (uses $\mathbf{x}_0 \notin \overline{\Omega}$; see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section LaplacianPointwise

variable {d : ℕ}

private lemma lc_integrable_volume_of_continuousOn_closure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

private lemma laplacian_grad_symm_cancel
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hv : ContDiffAt ℝ 2 v x) :
    2 * ⟪gradient (fun y ↦ ⟪y - x₀, gradient v y⟫_ℝ) x, gradient v x⟫_ℝ -
      ⟪gradient (fun y ↦ ‖gradient v y‖ ^ 2) x, x - x₀⟫_ℝ = 2 * ‖gradient v x‖ ^ 2 := by
  have hgrad_cd : ContDiffAt ℝ 1 (gradient v) x := hv.gradient_right (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x := hgrad_cd.differentiableAt one_ne_zero
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  have hf1_diff : DifferentiableAt ℝ (fun y ↦ ⟪y - x₀, gradient v y⟫_ℝ) x :=
    hsub_diff.inner ℝ hgrad_diff
  have hf2_diff : DifferentiableAt ℝ (fun y ↦ ‖gradient v y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖gradient v y‖ ^ 2) = fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hgrad_diff.inner ℝ hgrad_diff
  have hinner_grad : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : DifferentiableAt ℝ f x)
      (ξ : EuclideanSpace ℝ (Fin d)), ⟪gradient f x, ξ⟫_ℝ = fderiv ℝ f x ξ := by
    intro f hf ξ
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := gradient f x) (y := ξ), hfd]
  have hfd1 :
      fderiv ℝ (fun y ↦ ⟪y - x₀, gradient v y⟫_ℝ) x (gradient v x) =
        ⟪x - x₀, fderiv ℝ (gradient v) x (gradient v x)⟫_ℝ + ‖gradient v x‖ ^ 2 := by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y - x₀, gradient v y⟫_ℝ)
        (fderivInnerCLM ℝ (x - x₀, gradient v x) ∘SL
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
            (fderiv ℝ (gradient v) x))) x :=
      ((hasFDerivAt_id x).sub_const x₀).inner ℝ hgrad_diff.hasFDerivAt
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hfd2 :
      fderiv ℝ (fun y ↦ ‖gradient v y‖ ^ 2) x (x - x₀) =
        2 * ⟪gradient v x, fderiv ℝ (gradient v) x (x - x₀)⟫_ℝ := by
    have heq : (fun y ↦ ‖gradient v y‖ ^ 2) = fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    have h : HasFDerivAt (fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ)
        (fderivInnerCLM ℝ (gradient v x, gradient v x) ∘SL
          ((fderiv ℝ (gradient v) x).prod (fderiv ℝ (gradient v) x))) x :=
      hgrad_diff.hasFDerivAt.inner ℝ hgrad_diff.hasFDerivAt
    rw [heq, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply]
    rw [real_inner_comm (fderiv ℝ (gradient v) x (x - x₀)) (gradient v x)]
    ring
  have hsym_cross :
      ⟪x - x₀, fderiv ℝ (gradient v) x (gradient v x)⟫_ℝ =
        ⟪gradient v x, fderiv ℝ (gradient v) x (x - x₀)⟫_ℝ := by
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    have hfd2_diff : DifferentiableAt ℝ (fderiv ℝ v) x :=
      (hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hgrad_fd :
        fderiv ℝ (gradient v) x =
          L.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x) := by
      have hcomp : HasFDerivAt (fun y ↦ L (fderiv ℝ v y))
          (L.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x)) x :=
        L.toContinuousLinearMap.hasFDerivAt.comp x hfd2_diff.hasFDerivAt
      exact hcomp.fderiv
    have h_eval : ∀ a b : EuclideanSpace ℝ (Fin d),
        ⟪a, fderiv ℝ (gradient v) x b⟫_ℝ = fderiv ℝ (fderiv ℝ v) x b a := by
      intro a b
      rw [hgrad_fd, ContinuousLinearMap.comp_apply, real_inner_comm]
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (L (fderiv ℝ (fderiv ℝ v) x b)) a = _
      simp [L]
    have hsym := hv.isSymmSndFDerivAt (by simp)
    rw [h_eval, h_eval, hsym.eq (gradient v x) (x - x₀)]
  rw [hinner_grad _ hf1_diff, hinner_grad _ hf2_diff, hfd1, hfd2, hsym_cross]
  ring

private lemma divVec_rellich_laplacian
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hv : ContDiffAt ℝ 2 v x) :
    TauCeti.PDE.divVec
        (fun y ↦ (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y -
          ‖gradient v y‖ ^ 2 • (y - x₀)) x =
      2 * ⟪x - x₀, gradient v x⟫_ℝ * Laplacian.laplacian v x +
        (2 - (d : ℝ)) * ‖gradient v x‖ ^ 2 := by
  have hgrad_cd : ContDiffAt ℝ 1 (gradient v) x := hv.gradient_right (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x := hgrad_cd.differentiableAt one_ne_zero
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  let V₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y
  let V₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ‖gradient v y‖ ^ 2 • (y - x₀)
  have hf1_diff : DifferentiableAt ℝ (fun y ↦ 2 * ⟪y - x₀, gradient v y⟫_ℝ) x :=
    (hsub_diff.inner ℝ hgrad_diff).const_mul 2
  have hf2_diff : DifferentiableAt ℝ (fun y ↦ ‖gradient v y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖gradient v y‖ ^ 2) = fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hgrad_diff.inner ℝ hgrad_diff
  have hV₁_diff : DifferentiableAt ℝ V₁ x := hf1_diff.smul hgrad_diff
  have hV₂_diff : DifferentiableAt ℝ V₂ x := hf2_diff.smul hsub_diff
  have hV₂_neg_diff : DifferentiableAt ℝ (fun y ↦ (-1 : ℝ) • V₂ y) x :=
    (differentiableAt_const (-1 : ℝ)).smul hV₂_diff
  have hneg : TauCeti.PDE.divVec (fun y ↦ (-1 : ℝ) • V₂ y) x = -TauCeti.PDE.divVec V₂ x := by
    rw [TauCeti.PDE.divVec_smul_fun (differentiableAt_const (-1 : ℝ)) hV₂_diff]
    simp
  have hsub : TauCeti.PDE.divVec (fun y ↦ V₁ y - V₂ y) x =
      TauCeti.PDE.divVec V₁ x - TauCeti.PDE.divVec V₂ x := by
    have heq : (fun y ↦ V₁ y - V₂ y) = fun y ↦ V₁ y + ((-1 : ℝ) • V₂ y) := by
      ext y; simp [sub_eq_add_neg]
    rw [heq, TauCeti.PDE.divVec_add hV₁_diff hV₂_neg_diff, hneg]
    ring
  have hdiv1 : TauCeti.PDE.divVec V₁ x =
      2 * ⟪gradient (fun y ↦ ⟪y - x₀, gradient v y⟫_ℝ) x, gradient v x⟫_ℝ +
        2 * ⟪x - x₀, gradient v x⟫_ℝ * Laplacian.laplacian v x := by
    have hgconst : gradient (fun y ↦ 2 * ⟪y - x₀, gradient v y⟫_ℝ) x =
        (2 : ℝ) • gradient (fun y ↦ ⟪y - x₀, gradient v y⟫_ℝ) x :=
      TauCeti.gradient_const_smul (2 : ℝ)
    rw [TauCeti.PDE.divVec_smul_fun hf1_diff hgrad_diff, hgconst, real_inner_smul_left,
      TauCeti.PDE.divVec_gradient_eq_laplacian hv]
  have hdiv2 : TauCeti.PDE.divVec V₂ x =
      ⟪gradient (fun y ↦ ‖gradient v y‖ ^ 2) x, x - x₀⟫_ℝ +
        ‖gradient v x‖ ^ 2 * (d : ℝ) := by
    rw [TauCeti.PDE.divVec_smul_fun hf2_diff hsub_diff, divVec_radial_sub x₀ x]
  have hcancel := laplacian_grad_symm_cancel (x₀ := x₀) hv
  change TauCeti.PDE.divVec (fun y ↦ V₁ y - V₂ y) x = _
  rw [hsub, hdiv1, hdiv2]
  linarith

private lemma laplacian_carleman_div_W0 {lam β : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiffAt ℝ 2 v x) :
    let W₀ := fun y ↦
      (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y -
        ‖gradient v y‖ ^ 2 • (y - x₀) +
        (((d : ℝ) - β - 2) * v y) • gradient v y +
        (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)
    TauCeti.PDE.divVec W₀ x + β * ‖gradient v x‖ ^ 2 +
        lam ^ 2 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 =
      (2 * ⟪x - x₀, gradient v x⟫_ℝ + ((d : ℝ) - β - 2) * v x) *
        (Laplacian.laplacian v x +
          lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x) := by
  intro W₀
  have hgrad_v_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_cd.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  have hv_diff : DifferentiableAt ℝ v x := hv_cd.differentiableAt (by decide)
  let V₁₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y - ‖gradient v y‖ ^ 2 • (y - x₀)
  let V₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (((d : ℝ) - β - 2) * v y) • gradient v y
  let V₄ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)
  have hV₁₂_diff : DifferentiableAt ℝ V₁₂ x := by
    have h1 := ((hsub_diff.inner ℝ hgrad_v_diff).const_mul 2).smul hgrad_v_diff
    have h2 : DifferentiableAt ℝ (fun y ↦ ‖gradient v y‖ ^ 2 • (y - x₀)) x := by
      have heq : (fun y ↦ ‖gradient v y‖ ^ 2 • (y - x₀)) =
          fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ • (y - x₀) :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact (hgrad_v_diff.inner ℝ hgrad_v_diff).smul hsub_diff
    exact h1.sub h2
  have hV₃_diff : DifferentiableAt ℝ V₃ x := (hv_diff.const_mul _).smul hgrad_v_diff
  have hrp_diff : DifferentiableAt ℝ (fun y ↦ (carlemanRadius x₀ y) ^ (-2 * β - 2)) x :=
    (contDiffAt_carlemanRadius_rpow hxne (-2 * β - 2)).differentiableAt (by simp)
  have hrp_vec_diff : DifferentiableAt ℝ
      (fun y ↦ (carlemanRadius x₀ y) ^ (-2 * β - 2) • (y - x₀)) x :=
    hrp_diff.smul hsub_diff
  have hV₄_eq : V₄ = fun y ↦ (lam ^ 2 * β ^ 2 * v y ^ 2) •
      ((carlemanRadius x₀ y) ^ (-2 * β - 2) • (y - x₀)) := by
    ext y; dsimp only [V₄]; rw [smul_smul]; ring_nf
  have hv_sq_diff : DifferentiableAt ℝ (fun y ↦ lam ^ 2 * β ^ 2 * v y ^ 2) x :=
    (hv_diff.pow 2).const_mul (lam ^ 2 * β ^ 2)
  have hV₄_diff : DifferentiableAt ℝ V₄ x := by
    rw [hV₄_eq]
    exact hv_sq_diff.smul hrp_vec_diff
  have hdiv_V3 : TauCeti.PDE.divVec V₃ x =
      ((d : ℝ) - β - 2) * ‖gradient v x‖ ^ 2 +
        ((d : ℝ) - β - 2) * v x * Laplacian.laplacian v x := by
    have hgv_const : gradient (fun y ↦ ((d : ℝ) - β - 2) * v y) x =
        ((d : ℝ) - β - 2) • gradient v x :=
      TauCeti.gradient_const_smul ((d : ℝ) - β - 2)
    rw [TauCeti.PDE.divVec_smul_fun (hv_diff.const_mul _) hgrad_v_diff, hgv_const,
      real_inner_smul_left, real_inner_self_eq_norm_sq,
      TauCeti.PDE.divVec_gradient_eq_laplacian hv_cd]
  have hdiv_V4 : TauCeti.PDE.divVec V₄ x =
      2 * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x *
          ⟪x - x₀, gradient v x⟫_ℝ +
        (-2 * β - 2 + (d : ℝ)) * lam ^ 2 * β ^ 2 *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
    have hgv2 : gradient (fun y ↦ lam ^ 2 * β ^ 2 * v y ^ 2) x =
        (2 * lam ^ 2 * β ^ 2 * v x) • gradient v x := by
      have hsq : HasGradientAt (fun y ↦ v y ^ 2) ((2 * v x) • gradient v x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hf := hv_diff.hasFDerivAt.pow 2
        convert hf using 1
        ext ξ
        simp only [smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply,
          (hasGradientAt_iff_hasFDerivAt.mp hv_diff.hasGradientAt).fderiv,
          real_inner_smul_left]
        ring
      have hmul : gradient (fun y ↦ (lam ^ 2 * β ^ 2) * v y ^ 2) x =
          (lam ^ 2 * β ^ 2) • gradient (fun y ↦ v y ^ 2) x :=
        TauCeti.gradient_const_smul (lam ^ 2 * β ^ 2)
      rw [hmul, hsq.gradient, smul_smul]
      congr 1; ring
    rw [hV₄_eq, TauCeti.PDE.divVec_smul_fun (f := fun y ↦ lam ^ 2 * β ^ 2 * v y ^ 2)
        hv_sq_diff hrp_vec_diff,
      divVec_rpow_smul_radial_sub hxne (-2 * β - 2), hgv2, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (gradient v x) (x - x₀)]
    ring
  have hW₀_eq : W₀ = fun y ↦ (V₁₂ y + V₃ y) + V₄ y := rfl
  have hV123_diff : DifferentiableAt ℝ (fun y ↦ V₁₂ y + V₃ y) x := hV₁₂_diff.add hV₃_diff
  rw [hW₀_eq, TauCeti.PDE.divVec_add hV123_diff hV₄_diff,
    TauCeti.PDE.divVec_add hV₁₂_diff hV₃_diff,
    divVec_rellich_laplacian hv_cd, hdiv_V3, hdiv_V4]
  ring

private lemma laplacian_negHalfWeight_eq {lam β : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀) :
    Laplacian.laplacian (carlemanNegHalfWeight lam β x₀) x =
      lam * β * carlemanNegHalfWeight lam β x₀ x * (carlemanRadius x₀ x) ^ (-β - 2) *
        ((d : ℝ) - β - 2 + lam * β * (carlemanRadius x₀ x) ^ (-β)) := by
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have h1 := divVec_elliptic_carlemanNegHalfWeight lam β hxne
    (A := fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    contDiff_const.contDiffAt
  simp only [ContinuousLinearMap.id_apply] at h1
  rw [ellipticDivOp_id ((contDiffAt_carlemanNegHalfWeight lam β hxne).of_le (by simp))] at h1
  rw [h1, divVec_radial_sub x₀ x, real_inner_self_eq_norm_sq, ← carlemanRadius_def]
  have hr21 : (carlemanRadius x₀ x) ^ (-β - 4) * (carlemanRadius x₀ x) ^ 2 =
      (carlemanRadius x₀ x) ^ (-β - 2) := by
    rw [← Real.rpow_natCast (carlemanRadius x₀ x) 2, ← Real.rpow_add hr_pos]
    congr 1; ring
  have hr22 : (carlemanRadius x₀ x) ^ (-2 * β - 4) * (carlemanRadius x₀ x) ^ 2 =
      (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [← Real.rpow_natCast (carlemanRadius x₀ x) 2, ← Real.rpow_add hr_pos]
    congr 1; ring
  have hr23 : (carlemanRadius x₀ x) ^ (-β - 2) * (carlemanRadius x₀ x) ^ (-β) =
      (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  calc lam * β * carlemanNegHalfWeight lam β x₀ x *
        ((-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4) +
            lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4)) * (carlemanRadius x₀ x) ^ 2 +
          (carlemanRadius x₀ x) ^ (-β - 2) * (d : ℝ))
      = lam * β * carlemanNegHalfWeight lam β x₀ x *
          (-(β + 2) * ((carlemanRadius x₀ x) ^ (-β - 4) * (carlemanRadius x₀ x) ^ 2) +
            lam * β * ((carlemanRadius x₀ x) ^ (-2 * β - 4) * (carlemanRadius x₀ x) ^ 2) +
            (carlemanRadius x₀ x) ^ (-β - 2) * (d : ℝ)) := by ring
    _ = lam * β * carlemanNegHalfWeight lam β x₀ x *
          (-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 2) +
            lam * β * ((carlemanRadius x₀ x) ^ (-β - 2) * (carlemanRadius x₀ x) ^ (-β)) +
            (carlemanRadius x₀ x) ^ (-β - 2) * (d : ℝ)) := by rw [hr21, hr22, hr23]
    _ = _ := by ring

private lemma laplacian_conjugation_split {lam β : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    carlemanHalfWeight lam β x₀ x * Laplacian.laplacian u x =
      lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
          (2 * ⟪x - x₀, gradient v x⟫_ℝ + ((d : ℝ) - β - 2) * v x) +
        (Laplacian.laplacian v x +
          lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x) := by
  intro v
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hv_cd : ContDiffAt ℝ 2 v x :=
    ((contDiffAt_carlemanHalfWeight lam β hxne).of_le (by simp)).mul hu
  have hgrad_v_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_cd.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hv_diff : DifferentiableAt ℝ v x := hv_cd.differentiableAt (by decide)
  have hw_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (carlemanNegHalfWeight lam β x₀) y :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hxne) fun y hy ↦
      contDiffAt_carlemanNegHalfWeight lam β hy
  have hu_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hv_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y :=
    (Filter.Eventually.and (isOpen_ne.mem_nhds hxne) hu_nhds).mono fun y ⟨hy, huy⟩ ↦
      ((contDiffAt_carlemanHalfWeight lam β hy).of_le (by simp)).mul huy
  have hu_eq : u = fun y ↦ carlemanNegHalfWeight lam β x₀ y * v y := by
    ext y; dsimp only [v]
    rw [← mul_assoc, mul_comm (carlemanNegHalfWeight lam β x₀ y),
      carlemanHalfWeight_mul_negHalfWeight, one_mul]
  have hev_grad : gradient u =ᶠ[𝓝 x]
      fun y ↦ v y • gradient (carlemanNegHalfWeight lam β x₀) y +
        carlemanNegHalfWeight lam β x₀ y • gradient v y := by
    filter_upwards [hw_nhds, hv_nhds] with y hwy hvy
    rw [hu_eq, gradient_mul (hwy.differentiableAt (by simp)) (hvy.differentiableAt (by decide))]
  have hF1_diff : DifferentiableAt ℝ
      (fun y ↦ v y • gradient (carlemanNegHalfWeight lam β x₀) y) x :=
    hv_diff.smul
      (((contDiffAt_carlemanNegHalfWeight lam β hxne).gradient_right
        (by norm_num)).differentiableAt one_ne_zero)
  have hF2_diff : DifferentiableAt ℝ
      (fun y ↦ carlemanNegHalfWeight lam β x₀ y • gradient v y) x :=
    ((contDiffAt_carlemanNegHalfWeight lam β hxne).differentiableAt (by simp)).smul hgrad_v_diff
  have hmul1 : carlemanHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x = 1 :=
    carlemanHalfWeight_mul_negHalfWeight lam β x₀ x
  have hr_split : (carlemanRadius x₀ x) ^ (-β - 2) * (carlemanRadius x₀ x) ^ (-β) =
      (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hcomm : ⟪gradient v x, x - x₀⟫_ℝ = ⟪x - x₀, gradient v x⟫_ℝ := real_inner_comm _ _
  rw [← TauCeti.PDE.divVec_gradient_eq_laplacian hu, divVec_congr_nhds hev_grad,
    TauCeti.PDE.divVec_add hF1_diff hF2_diff,
    TauCeti.PDE.divVec_smul_fun hv_diff
      (((contDiffAt_carlemanNegHalfWeight lam β hxne).gradient_right
        (by norm_num)).differentiableAt one_ne_zero),
    TauCeti.PDE.divVec_smul_fun
      ((contDiffAt_carlemanNegHalfWeight lam β hxne).differentiableAt (by simp))
      hgrad_v_diff,
    TauCeti.PDE.divVec_gradient_eq_laplacian
      ((contDiffAt_carlemanNegHalfWeight lam β hxne).of_le (by simp)),
    TauCeti.PDE.divVec_gradient_eq_laplacian hv_cd,
    gradient_carlemanNegHalfWeight lam β hxne, laplacian_negHalfWeight_eq hxne,
    real_inner_smul_right, real_inner_smul_left, hcomm]
  calc carlemanHalfWeight lam β x₀ x *
        (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
            ⟪x - x₀, gradient v x⟫_ℝ +
          v x * (lam * β * carlemanNegHalfWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-β - 2) *
            ((d : ℝ) - β - 2 + lam * β * (carlemanRadius x₀ x) ^ (-β))) +
          (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
            ⟪x - x₀, gradient v x⟫_ℝ +
            carlemanNegHalfWeight lam β x₀ x * Laplacian.laplacian v x))
      = (carlemanHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x) *
          (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * ⟪x - x₀, gradient v x⟫_ℝ +
            lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * ((d : ℝ) - β - 2) * v x +
            lam ^ 2 * β ^ 2 * ((carlemanRadius x₀ x) ^ (-β - 2) *
              (carlemanRadius x₀ x) ^ (-β)) * v x +
            Laplacian.laplacian v x) := by ring
    _ = _ := by rw [hmul1, hr_split]; ring

private lemma laplacian_carleman_pointwise_all_beta {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    let W₀ := fun y ↦
      (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y -
        ‖gradient v y‖ ^ 2 • (y - x₀) +
        (((d : ℝ) - β - 2) * v y) • gradient v y +
        (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)
    (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 ≥
      TauCeti.PDE.divVec (fun y ↦ (2 * lam * β) • W₀ y) x +
      (1 / 2 : ℝ) * lam * β ^ 2 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 +
      lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
  intro v W₀
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hv_cd : ContDiffAt ℝ 2 v x :=
    ((contDiffAt_carlemanHalfWeight lam β hxne).of_le (by simp)).mul hu
  have hgrad_v_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_cd.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  have hv_diff : DifferentiableAt ℝ v x := hv_cd.differentiableAt (by decide)
  have hV12_diff : DifferentiableAt ℝ
      (fun y ↦ (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y -
        ‖gradient v y‖ ^ 2 • (y - x₀)) x := by
    have h1 := ((hsub_diff.inner ℝ hgrad_v_diff).const_mul 2).smul hgrad_v_diff
    have h2 : DifferentiableAt ℝ (fun y ↦ ‖gradient v y‖ ^ 2 • (y - x₀)) x := by
      have heq : (fun y ↦ ‖gradient v y‖ ^ 2 • (y - x₀)) =
          fun y ↦ ⟪gradient v y, gradient v y⟫_ℝ • (y - x₀) :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact (hgrad_v_diff.inner ℝ hgrad_v_diff).smul hsub_diff
    exact h1.sub h2
  have hV3_diff : DifferentiableAt ℝ (fun y ↦ (((d : ℝ) - β - 2) * v y) • gradient v y) x :=
    (hv_diff.const_mul _).smul hgrad_v_diff
  have hrp_vec_diff : DifferentiableAt ℝ
      (fun y ↦ (carlemanRadius x₀ y) ^ (-2 * β - 2) • (y - x₀)) x :=
    ((contDiffAt_carlemanRadius_rpow hxne (-2 * β - 2)).differentiableAt (by simp)).smul hsub_diff
  have hV4_eq :
      (fun y ↦ (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)) =
        fun y ↦ (lam ^ 2 * β ^ 2 * v y ^ 2) •
          ((carlemanRadius x₀ y) ^ (-2 * β - 2) • (y - x₀)) := by
    ext y; rw [smul_smul]; ring_nf
  have hV4_diff : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀))
      x := by
    rw [hV4_eq]
    exact ((hv_diff.pow 2).const_mul (lam ^ 2 * β ^ 2)).smul hrp_vec_diff
  have hW₀_diff : DifferentiableAt ℝ W₀ x := (hV12_diff.add hV3_diff).add hV4_diff
  have hdiv_scaled :
      TauCeti.PDE.divVec (fun y ↦ (2 * lam * β) • W₀ y) x =
        (2 * lam * β) * TauCeti.PDE.divVec W₀ x := by
    have := TauCeti.PDE.divVec_smul_fun (differentiableAt_const (2 * lam * β)) hW₀_diff
    simpa using this
  have hdiv_W₀ := laplacian_carleman_div_W0 (lam := lam) (β := β) hxne hv_cd
  have hlap_u := laplacian_conjugation_split (lam := lam) (β := β) hxne hu
  set P₁ := lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
    (2 * ⟪x - x₀, gradient v x⟫_ℝ + ((d : ℝ) - β - 2) * v x)
  set P₂ := Laplacian.laplacian v x +
    lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x
  have hr_cancel : (carlemanRadius x₀ x) ^ (β + 2) * (carlemanRadius x₀ x) ^ (-β - 2) = 1 := by
    rw [← Real.rpow_add hr_pos, show (β + 2) + (-β - 2) = 0 by ring, Real.rpow_zero]
  have hid_cross :
      2 * (carlemanRadius x₀ x) ^ (β + 2) * P₁ * P₂ =
        (2 * lam * β) * TauCeti.PDE.divVec W₀ x +
          2 * lam * β ^ 2 * ‖gradient v x‖ ^ 2 +
          2 * lam ^ 3 * β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
    have hP1P2 :
        2 * (carlemanRadius x₀ x) ^ (β + 2) * P₁ * P₂ =
          (2 * lam * β) * ((carlemanRadius x₀ x) ^ (β + 2) * (carlemanRadius x₀ x) ^ (-β - 2)) *
            ((2 * ⟪x - x₀, gradient v x⟫_ℝ + ((d : ℝ) - β - 2) * v x) * P₂) := by
      dsimp only [P₁]; ring
    rw [hP1P2, hr_cancel, mul_one, ← hdiv_W₀]
    ring
  have hsq_p : 2 * P₁ * P₂ ≤ (P₁ + P₂) ^ 2 := by nlinarith [sq_nonneg P₁, sq_nonneg P₂]
  have hr_pos_pow : 0 ≤ (carlemanRadius x₀ x) ^ (β + 2) :=
    (Real.rpow_pos_of_pos hr_pos (β + 2)).le
  have hlhs_ge_v :
      TauCeti.PDE.divVec (fun y ↦ (2 * lam * β) • W₀ y) x +
          2 * lam * β ^ 2 * ‖gradient v x‖ ^ 2 +
          2 * lam ^ 3 * β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 ≤
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
          |Laplacian.laplacian u x| ^ 2 := by
    have h1 : (P₁ + P₂) ^ 2 = carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 := by
      rw [← hlap_u, mul_pow, carlemanHalfWeight_sq, sq_abs]
    rw [hdiv_scaled, ← hid_cross]
    calc 2 * (carlemanRadius x₀ x) ^ (β + 2) * P₁ * P₂
        = (carlemanRadius x₀ x) ^ (β + 2) * (2 * P₁ * P₂) := by ring
      _ ≤ (carlemanRadius x₀ x) ^ (β + 2) * (P₁ + P₂) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_p hr_pos_pow
      _ = (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |Laplacian.laplacian u x| ^ 2 := by rw [h1]; ring
  have hv_grad_eq :
      carlemanHalfWeight lam β x₀ x • gradient u x =
        gradient v x + (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀) := by
    have hv_g : gradient v x =
        carlemanHalfWeight lam β x₀ x • gradient u x -
          (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀) := by
      dsimp only [v]
      rw [gradient_mul ((contDiffAt_carlemanHalfWeight lam β hxne).differentiableAt (by simp))
          (hu.differentiableAt (by decide)),
        gradient_carlemanHalfWeight lam β hxne, smul_smul]
      have heq : (u x * (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
            carlemanHalfWeight lam β x₀ x)) • (x - x₀) =
          -(lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
            (carlemanHalfWeight lam β x₀ x * u x)) • (x - x₀) := by
        congr 1; ring
      rw [heq, neg_smul, add_comm]
      abel
    rw [hv_g, sub_add_cancel]
  have hgu_sq_le :
      carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 ≤
        2 * ‖gradient v x‖ ^ 2 +
          2 * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
    have htri : ‖gradient v x + (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) •
          (x - x₀)‖ ^ 2 ≤
        2 * ‖gradient v x‖ ^ 2 +
          2 * ‖(lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (gradient v x)
          ((lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀))) 2
      nlinarith [sq_nonneg (‖gradient v x‖ -
        ‖(lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀)‖)]
    have hvec2 :
        ‖(lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀)‖ ^ 2 =
          lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← carlemanRadius_def, mul_pow, mul_pow,
        mul_pow]
      have hrp : ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2 =
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 2)) 2,
          ← Real.rpow_natCast (carlemanRadius x₀ x) 2,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; norm_num; ring
      calc lam ^ 2 * β ^ 2 * ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * v x ^ 2 *
              (carlemanRadius x₀ x) ^ 2
          = lam ^ 2 * β ^ 2 *
              (((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2) * v x ^ 2 := by
            ring
        _ = _ := by rw [hrp]
    have hnorm_lhs :
        ‖carlemanHalfWeight lam β x₀ x • gradient u x‖ ^ 2 =
          carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (carlemanHalfWeight_pos lam β x₀ x), mul_pow,
        carlemanHalfWeight_sq]
    rw [← hnorm_lhs, hv_grad_eq]
    calc ‖gradient v x + (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀)‖ ^ 2
        ≤ 2 * ‖gradient v x‖ ^ 2 +
            2 * ‖(lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * v x) • (x - x₀)‖ ^ 2 := htri
      _ = _ := by rw [hvec2]; ring
  have hv_sq : v x ^ 2 = carlemanWeight lam β x₀ x * |u x| ^ 2 := by
    dsimp only [v]; rw [mul_pow, carlemanHalfWeight_sq, sq_abs]
  have hgu_scaled :
      (1 / 2 : ℝ) * lam * β ^ 2 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 ≤
        lam * β ^ 2 * ‖gradient v x‖ ^ 2 +
          lam ^ 3 * β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgu_sq_le
      (by positivity : 0 ≤ (1 / 2 : ℝ) * lam * β ^ 2)
    linarith
  have h1 : 0 ≤ lam * β ^ 2 * ‖gradient v x‖ ^ 2 := by positivity
  rw [hv_sq] at hgu_scaled
  rw [ge_iff_le]
  calc TauCeti.PDE.divVec (fun y ↦ (2 * lam * β) • W₀ y) x +
        (1 / 2 : ℝ) * lam * β ^ 2 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 +
        lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2
      ≤ TauCeti.PDE.divVec (fun y ↦ (2 * lam * β) • W₀ y) x +
          2 * lam * β ^ 2 * ‖gradient v x‖ ^ 2 +
          2 * lam ^ 3 * β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
          rw [hv_sq]; linarith
    _ ≤ (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
          |Laplacian.laplacian u x| ^ 2 := hlhs_ge_v

private lemma laplacian_carleman_flux_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {lam β : ℝ} (hlam : 1 ≤ lam) (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    let rmin := domainRMin Ω x₀
    let R := domainRMax Ω x₀
    let c₀ := |(d : ℝ) - β - 2|
    let C_flux :=
      12 * R * β * max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 +
        c₀ * β * max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 +
        2 * R * β ^ 3 * rmin ^ (-2 * β - 2) + 1
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    let W₀ := fun y ↦
      (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y - ‖gradient v y‖ ^ 2 • (y - x₀) +
        (((d : ℝ) - β - 2) * v y) • gradient v y +
        (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)
    ‖(2 * lam * β) • W₀ x‖ ≤ C_flux * carlemanWeight lam β x₀ x *
      (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
  intro rmin R c₀ C_flux v W₀
  have hrmin_pos : 0 < rmin := domainRMin_pos hΩ_bdd hΩ_ne hx₀
  have hR_pos : 0 < R := hrmin_pos.trans_le (domainRMin_le_domainRMax hΩ_bdd hΩ_ne x₀)
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hrmin_le : rmin ≤ carlemanRadius x₀ x := domainRMin_le x₀ hx
  have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ_bdd x₀ hx
  have hr_neg_le : (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤ rmin ^ (-2 * β - 2) := by
    have hexp : -2 * β - 2 = -(2 * β + 2) := by ring
    rw [hexp, Real.rpow_neg hr_pos.le, Real.rpow_neg hrmin_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hrmin_pos (2 * β + 2))
      (Real.rpow_le_rpow hrmin_pos.le hrmin_le (by linarith))
  have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
  have hlam2_le3 : lam ^ 2 ≤ lam ^ 3 := by nlinarith
  have hv_sq : v x ^ 2 = carlemanWeight lam β x₀ x * |u x| ^ 2 := by
    dsimp only [v]; rw [mul_pow, carlemanHalfWeight_sq, sq_abs]
  have hgrad_v_sq :
      ‖gradient v x‖ ^ 2 ≤
        2 * carlemanWeight lam β x₀ x *
          (lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) * |u x| ^ 2 + ‖gradient u x‖ ^ 2) := by
    have hv_grad : gradient v x =
        carlemanHalfWeight lam β x₀ x •
          ((-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀) +
            gradient u x) := by
      dsimp only [v]
      rw [gradient_mul ((contDiffAt_carlemanHalfWeight lam β hxne).differentiableAt (by simp))
          (hu.contDiffAt.differentiableAt (by decide)),
        gradient_carlemanHalfWeight lam β hxne, smul_add, smul_smul]
      have hsc :
          (u x * (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
            carlemanHalfWeight lam β x₀ x)) • (x - x₀) =
          (carlemanHalfWeight lam β x₀ x *
            (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x)) • (x - x₀) := by
        congr 1; ring
      rw [hsc, ← smul_smul]
    rw [hv_grad, norm_smul, Real.norm_eq_abs, abs_of_pos (carlemanHalfWeight_pos lam β x₀ x),
      mul_pow, carlemanHalfWeight_sq]
    set vec1 := (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀)
    have htri : ‖vec1 + gradient u x‖ ^ 2 ≤ 2 * ‖vec1‖ ^ 2 + 2 * ‖gradient u x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le vec1 (gradient u x)) 2
      nlinarith [sq_nonneg (‖vec1‖ - ‖gradient u x‖)]
    have hvec1_sq :
        ‖vec1‖ ^ 2 = lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      dsimp only [vec1]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos hlam_pos, abs_of_pos hβ, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        mul_pow, mul_pow, mul_pow, sq_abs]
      have hrp : ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2 =
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 2)) 2,
          ← Real.rpow_natCast (carlemanRadius x₀ x) 2,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; norm_num; ring
      have hr_norm : ‖x - x₀‖ ^ 2 = (carlemanRadius x₀ x) ^ 2 := rfl
      rw [hr_norm]
      calc (lam * β) ^ 2 * ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * u x ^ 2 *
              (carlemanRadius x₀ x) ^ 2
          = lam ^ 2 * β ^ 2 *
              (((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2) *
              u x ^ 2 := by ring
        _ = _ := by rw [hrp]
    have hr_bound :
        lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
          lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) * |u x| ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_neg_le (by positivity)) (sq_nonneg _)
    calc carlemanWeight lam β x₀ x * ‖vec1 + gradient u x‖ ^ 2
        ≤ carlemanWeight lam β x₀ x * (2 * ‖vec1‖ ^ 2 + 2 * ‖gradient u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri hW_pos.le
      _ ≤ _ := by rw [hvec1_sq]; nlinarith
  have hgrad_v_lam :
      lam * ‖gradient v x‖ ^ 2 ≤
        2 * max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 * carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
    have hm1 : β ^ 2 * rmin ^ (-2 * β - 2) ≤ max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 :=
      le_max_left _ _
    have hm2 : (1 : ℝ) ≤ max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 := le_max_right _ _
    calc lam * ‖gradient v x‖ ^ 2
        ≤ lam * (2 * carlemanWeight lam β x₀ x *
            (lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) * |u x| ^ 2 + ‖gradient u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hgrad_v_sq hlam_pos.le
      _ = 2 * carlemanWeight lam β x₀ x *
            ((β ^ 2 * rmin ^ (-2 * β - 2)) * (lam ^ 3 * |u x| ^ 2) +
              1 * (lam * ‖gradient u x‖ ^ 2)) := by ring
      _ ≤ 2 * carlemanWeight lam β x₀ x *
            (max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 * (lam ^ 3 * |u x| ^ 2) +
              max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 * (lam * ‖gradient u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hm1 (by positivity))
            (mul_le_mul_of_nonneg_right hm2 (by positivity))) (by positivity)
      _ = _ := by ring
  have ht1 :
      2 * lam * β * ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x -
          ‖gradient v x‖ ^ 2 • (x - x₀)‖ ≤
        12 * R * β * max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 * carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
    have hV1 : ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x‖ ≤ 2 * R * ‖gradient v x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have hip : |⟪x - x₀, gradient v x⟫_ℝ| ≤ R * ‖gradient v x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr_le_R (norm_nonneg _))
      calc 2 * |⟪x - x₀, gradient v x⟫_ℝ| * ‖gradient v x‖
          ≤ 2 * (R * ‖gradient v x‖) * ‖gradient v x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hip two_pos.le) (norm_nonneg _)
        _ = 2 * R * ‖gradient v x‖ ^ 2 := by ring
    have hV2 : ‖‖gradient v x‖ ^ 2 • (x - x₀)‖ ≤ R * ‖gradient v x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc ‖gradient v x‖ ^ 2 * ‖x - x₀‖ ≤ ‖gradient v x‖ ^ 2 * R :=
            mul_le_mul_of_nonneg_left hr_le_R (sq_nonneg _)
        _ = R * ‖gradient v x‖ ^ 2 := by ring
    have hsub : ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x -
          ‖gradient v x‖ ^ 2 • (x - x₀)‖ ≤ 3 * R * ‖gradient v x‖ ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc 2 * lam * β * ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x -
            ‖gradient v x‖ ^ 2 • (x - x₀)‖
        ≤ 2 * lam * β * (3 * R * ‖gradient v x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 6 * R * β * (lam * ‖gradient v x‖ ^ 2) := by ring
      _ ≤ 6 * R * β * (2 * max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 *
            carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hgrad_v_lam (by positivity)
      _ = _ := by ring
  have ht2 :
      2 * lam * β * ‖(((d : ℝ) - β - 2) * v x) • gradient v x‖ ≤
        c₀ * β * max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 *
          carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
    have hamgm : 2 * lam * |v x| * ‖gradient v x‖ ≤ lam ^ 2 * v x ^ 2 + ‖gradient v x‖ ^ 2 := by
      nlinarith [sq_nonneg (lam * |v x| - ‖gradient v x‖), sq_abs (v x)]
    have hquad : lam ^ 2 * v x ^ 2 + ‖gradient v x‖ ^ 2 ≤
        max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 * carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
      have hm1 : 1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2) ≤
          max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 := le_max_left _ _
      have hm2 : (2 : ℝ) ≤ max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 := le_max_right _ _
      have hl1 : lam ^ 2 ≤ lam ^ 3 := hlam2_le3
      have h1 : lam ^ 2 * (carlemanWeight lam β x₀ x * |u x| ^ 2) ≤
          carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2) := by
        calc lam ^ 2 * (carlemanWeight lam β x₀ x * |u x| ^ 2)
            = carlemanWeight lam β x₀ x * (lam ^ 2 * |u x| ^ 2) := by ring
          _ ≤ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1 (sq_nonneg _)) hW_pos.le
      have h2 : carlemanWeight lam β x₀ x * (2 * lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) *
            |u x| ^ 2) ≤
          carlemanWeight lam β x₀ x * (2 * β ^ 2 * rmin ^ (-2 * β - 2) *
            (lam ^ 3 * |u x| ^ 2)) := by
        calc carlemanWeight lam β x₀ x *
              (2 * lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) * |u x| ^ 2)
            = carlemanWeight lam β x₀ x * (2 * β ^ 2 * rmin ^ (-2 * β - 2)) *
                (lam ^ 2 * |u x| ^ 2) := by ring
          _ ≤ carlemanWeight lam β x₀ x * (2 * β ^ 2 * rmin ^ (-2 * β - 2)) *
                (lam ^ 3 * |u x| ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1 (sq_nonneg _))
                (by positivity)
          _ = _ := by ring
      have h3 : carlemanWeight lam β x₀ x * (2 * ‖gradient u x‖ ^ 2) ≤
          carlemanWeight lam β x₀ x * (2 * (lam * ‖gradient u x‖ ^ 2)) := by
        calc carlemanWeight lam β x₀ x * (2 * ‖gradient u x‖ ^ 2)
            = 2 * carlemanWeight lam β x₀ x * (1 * ‖gradient u x‖ ^ 2) := by ring
          _ ≤ 2 * carlemanWeight lam β x₀ x * (lam * ‖gradient u x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam (sq_nonneg _))
                (by positivity)
          _ = _ := by ring
      have h_comb :
          lam ^ 2 * v x ^ 2 + ‖gradient v x‖ ^ 2 ≤
            carlemanWeight lam β x₀ x *
              ((1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) * (lam ^ 3 * |u x| ^ 2) +
                2 * (lam * ‖gradient u x‖ ^ 2)) := by
        rw [hv_sq]
        linarith [hgrad_v_sq]
      have h_max :
          (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) * (lam ^ 3 * |u x| ^ 2) +
              2 * (lam * ‖gradient u x‖ ^ 2) ≤
            max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 *
              (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
        have := add_le_add
          (mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ lam ^ 3 * |u x| ^ 2))
          (mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ lam * ‖gradient u x‖ ^ 2))
        linarith
      calc lam ^ 2 * v x ^ 2 + ‖gradient v x‖ ^ 2
          ≤ carlemanWeight lam β x₀ x * ((1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) *
              (lam ^ 3 * |u x| ^ 2) + 2 * (lam * ‖gradient u x‖ ^ 2)) := h_comb
        _ ≤ carlemanWeight lam β x₀ x * (max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 *
              (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_max hW_pos.le
        _ = _ := by ring
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc 2 * lam * β * ((c₀ * |v x|) * ‖gradient v x‖)
        = c₀ * β * (2 * lam * |v x| * ‖gradient v x‖) := by ring
      _ ≤ c₀ * β * (lam ^ 2 * v x ^ 2 + ‖gradient v x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ ≤ c₀ * β * (max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 *
            carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = _ := by ring
  have ht3 :
      2 * lam * β * ‖(lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2) •
          (x - x₀)‖ ≤
        2 * R * β ^ 3 * rmin ^ (-2 * β - 2) * carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
    have hsc_nn : 0 ≤ lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2 := by
      positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn, hv_sq]
    change 2 * lam * β * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) *
        (carlemanWeight lam β x₀ x * |u x| ^ 2) * carlemanRadius x₀ x) ≤ _
    have h1 : lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) *
          (carlemanWeight lam β x₀ x * |u x| ^ 2) * carlemanRadius x₀ x ≤
        lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) * (carlemanWeight lam β x₀ x * |u x| ^ 2) * R :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_neg_le (by positivity)) (by positivity))
        hr_le_R hr_pos.le (by positivity)
    calc 2 * lam * β * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) *
            (carlemanWeight lam β x₀ x * |u x| ^ 2) * carlemanRadius x₀ x)
        ≤ 2 * lam * β * (lam ^ 2 * β ^ 2 * rmin ^ (-2 * β - 2) *
            (carlemanWeight lam β x₀ x * |u x| ^ 2) * R) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * R * β ^ 3 * rmin ^ (-2 * β - 2) * carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2) := by ring
      _ ≤ _ := by
          have : 0 ≤ 2 * R * β ^ 3 * rmin ^ (-2 * β - 2) * carlemanWeight lam β x₀ x *
              (lam * ‖gradient u x‖ ^ 2) := by positivity
          linarith
  dsimp only [W₀]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri :
      ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x - ‖gradient v x‖ ^ 2 • (x - x₀) +
          (((d : ℝ) - β - 2) * v x) • gradient v x +
          (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2) • (x - x₀)‖ ≤
        ‖(2 * ⟪x - x₀, gradient v x⟫_ℝ) • gradient v x - ‖gradient v x‖ ^ 2 • (x - x₀)‖ +
          ‖(((d : ℝ) - β - 2) * v x) • gradient v x‖ +
          ‖(lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * v x ^ 2) •
            (x - x₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 * lam * β)
  have : 0 ≤ 1 * carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) :=
    by positivity
  dsimp only [C_flux]
  linarith

/-- Global integral Carleman estimate for the Euclidean Laplacian $\Delta$ on a smooth bounded
domain $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) holding for **every** $\beta > 0$ and all
$\lambda \ge 1$. -/
theorem integral_carleman_laplacian_all_beta (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) :
    ∀ {β : ℝ}, 0 < β →
      ∃ lam₀ > 0, ∃ C_vol > 0, ∃ C_bdry > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 u →
      ∫ x in Ω, carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 ≥
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) -
        C_bdry * (∫ x, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  intro β hβ
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ.isBounded hΩ_ne hx₀
  let rmin := domainRMin Ω x₀
  let R := domainRMax Ω x₀
  have hR_pos : 0 < R := hrmin_pos.trans_le (domainRMin_le_domainRMax hΩ.isBounded hΩ_ne x₀)
  have hR_pow_pos : 0 < R ^ (β + 2) := Real.rpow_pos_of_pos hR_pos (β + 2)
  have hrmin_neg_pos : 0 < rmin ^ (-2 * β - 2) := Real.rpow_pos_of_pos hrmin_pos (-2 * β - 2)
  let c₀ : ℝ := |(d : ℝ) - β - 2|
  let C_div : ℝ := 1 / R ^ (β + 2)
  let C_vol : ℝ := min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) / R ^ (β + 2)
  let C_flux : ℝ :=
    12 * R * β * max (β ^ 2 * rmin ^ (-2 * β - 2)) 1 +
      c₀ * β * max (1 + 2 * β ^ 2 * rmin ^ (-2 * β - 2)) 2 +
      2 * R * β ^ 3 * rmin ^ (-2 * β - 2) + 1
  refine ⟨1, one_pos, C_vol, by positivity, C_div * C_flux, by positivity,
    fun {lam} hlam {u} hu ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
  let W₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    (2 * ⟪y - x₀, gradient v y⟫_ℝ) • gradient v y - ‖gradient v y‖ ^ 2 • (y - x₀) +
      (((d : ℝ) - β - 2) * v y) • gradient v y +
      (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ y) ^ (-2 * β - 2) * v y ^ 2) • (y - x₀)
  let U_raw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (2 * lam * β) • W₀ y
  have hr3_pos : 0 < rmin / 3 := by positivity
  let bump : ContDiffBump x₀ := ⟨rmin / 3, 2 * rmin / 3, hr3_pos, by linarith⟩
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (1 - bump y) • U_raw y
  have hv_cd_at : ∀ y ≠ x₀, ContDiffAt ℝ 2 v y := fun y hy ↦
    ((contDiffAt_carlemanHalfWeight lam β hy).of_le (by simp)).mul hu.contDiffAt
  have hU_raw_cd : ∀ y ≠ x₀, ContDiffAt ℝ 1 U_raw y := fun y hy ↦ by
    have hvy := hv_cd_at y hy
    have hv1 : ContDiffAt ℝ 1 v y := hvy.of_le (by decide)
    have hgv : ContDiffAt ℝ 1 (gradient v) y := hvy.gradient_right (by norm_num)
    have hsub : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀) y :=
      (contDiffAt_id.sub contDiffAt_const).of_le le_top
    have h1 := ((contDiffAt_const (c := (2 : ℝ))).mul (hsub.inner ℝ hgv)).smul hgv
    have h2 : ContDiffAt ℝ 1 (fun z ↦ ‖gradient v z‖ ^ 2 • (z - x₀)) y := by
      have hsq : ContDiffAt ℝ 1 (fun z ↦ ‖gradient v z‖ ^ 2) y :=
        (hgv.inner ℝ hgv).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq _).symm)
      exact hsq.smul hsub
    have h3 := ((contDiffAt_const (c := (d : ℝ) - β - 2)).mul hv1).smul hgv
    have hrp1 : ContDiffAt ℝ 1 (fun z ↦ (carlemanRadius x₀ z) ^ (-2 * β - 2)) y :=
      (contDiffAt_carlemanRadius_rpow hy (-2 * β - 2)).of_le (by simp)
    have h4 := (((contDiffAt_const (c := lam ^ 2 * β ^ 2)).mul hrp1).mul
      (hv1.pow 2)).smul hsub
    exact (((h1.sub h2).add h3).add h4).const_smul (2 * lam * β)
  have hU_cd : ContDiff ℝ 1 U := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball x₀ (rmin / 3)
    · have hev : U =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        simp [U, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyne : y ≠ x₀ := by rintro rfl; exact hy (Metric.mem_ball_self hr3_pos)
      exact (contDiffAt_const.sub (bump.contDiff (n := 1)).contDiffAt).smul (hU_raw_cd y hyne)
  have hU_eq_raw_nhds : ∀ x ∈ closure Ω, U =ᶠ[𝓝 x] U_raw := fun x hx ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos)] with y hy
    have hx_dist : rmin ≤ dist x x₀ := by
      simpa [dist_eq_norm, carlemanRadius_def] using domainRMin_le x₀ hx
    have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
    rw [dist_comm x y] at htri
    have hy_not_cb : y ∉ Metric.closedBall x₀ (2 * rmin / 3) := by
      rw [Metric.mem_closedBall, not_le]; linarith [show dist y x < rmin / 3 from hy]
    have hbz : bump y = 0 := image_eq_zero_of_notMem_tsupport (bump.tsupport_eq.symm ▸ hy_not_cb)
    simp [U, hbz]
  have hpt : ∀ x ∈ closure Ω,
      carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 ≥
        C_div * TauCeti.PDE.divVec U x +
        C_vol * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
          lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by
    intro x hx
    have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ.isBounded x₀ hx
    have hr_pow_le : (carlemanRadius x₀ x) ^ (β + 2) ≤ R ^ (β + 2) :=
      Real.rpow_le_rpow hr_pos.le hr_le_R (by linarith)
    have hr_neg_ge : R ^ (-2 * β - 2) ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      have hexp : -2 * β - 2 = -(2 * β + 2) := by ring
      rw [hexp, Real.rpow_neg hR_pos.le, Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos (2 * β + 2))
        (Real.rpow_le_rpow hr_pos.le hr_le_R (by linarith))
    have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
    have hraw := laplacian_carleman_pointwise_all_beta hlam_pos hβ hxne hu.contDiffAt
    change (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
        |Laplacian.laplacian u x| ^ 2 ≥
      TauCeti.PDE.divVec U_raw x +
        (1 / 2 : ℝ) * lam * β ^ 2 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 +
        lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 at hraw
    rw [← divVec_congr_nhds (hU_eq_raw_nhds x hx)] at hraw
    have hm1 : min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) ≤ (1 / 2 : ℝ) * β ^ 2 :=
      min_le_left _ _
    have hm2 : min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) ≤ β ^ 4 * R ^ (-2 * β - 2) :=
      min_le_right _ _
    have hterm_u :
        min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) *
            (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2) ≤
          lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      have hc : min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) ≤
          β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
        hm2.trans (mul_le_mul_of_nonneg_left hr_neg_ge (by positivity))
      calc min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2)
          ≤ (β ^ 4 * (carlemanRadius x₀ x) ^ (-2 * β - 2)) *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    have hterm_g :
        min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) *
            (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) ≤
          (1 / 2 : ℝ) * lam * β ^ 2 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
      calc min ((1 / 2 : ℝ) * β ^ 2) (β ^ 4 * R ^ (-2 * β - 2)) *
              (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)
          ≤ ((1 / 2 : ℝ) * β ^ 2) *
              (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = _ := by ring
    have hlhs_le :
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |Laplacian.laplacian u x| ^ 2 ≤
          R ^ (β + 2) * (carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2) := by
      calc (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
              |Laplacian.laplacian u x| ^ 2
          = (carlemanRadius x₀ x) ^ (β + 2) *
              (carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2) := by ring
        _ ≤ R ^ (β + 2) * (carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2) :=
            mul_le_mul_of_nonneg_right hr_pow_le (by positivity)
    rw [ge_iff_le]
    dsimp only [C_div, C_vol]
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hR_pow_pos]
    linarith
  have hfl : ∀ x ∈ closure Ω,
      ‖U x‖ ≤ C_flux * carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
    intro x hx
    rw [(hU_eq_raw_nhds x hx).eq_of_nhds]
    exact laplacian_carleman_flux_bound hΩ.isBounded hΩ_ne hx₀ hlam hβ hu hx
  -- Integrate the pointwise inequality over `Ω` via Gauss–Green.
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hxne).continuousAt.continuousWithinAt
  have hgu_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu.continuous_fderiv (by decide))
  have hL_cont : Continuous (Laplacian.laplacian u) := by
    have heq : Laplacian.laplacian u = TauCeti.PDE.divVec (gradient u) :=
      funext fun y ↦ (TauCeti.PDE.divVec_gradient_eq_laplacian hu.contDiffAt).symm
    rw [heq]
    exact TauCeti.PDE.continuous_divVec (hu.gradient_right (by norm_num))
  have hE_cont : ContinuousOn
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      (closure Ω) :=
    hW_cont.mul ((continuous_const.mul (hu.continuous.abs.pow 2)).add
      (continuous_const.mul (hgu_cont.norm.pow 2))).continuousOn
  have hLHS_int : IntegrableOn
      (fun x ↦ carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2) Ω volume :=
    lc_integrable_volume_of_continuousOn_closure hΩ
      (hW_cont.mul (hL_cont.abs.pow 2).continuousOn)
  have hE_vol_int : IntegrableOn
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      Ω volume :=
    lc_integrable_volume_of_continuousOn_closure hΩ hE_cont
  have hdivU_int : IntegrableOn (TauCeti.PDE.divVec U) Ω volume :=
    lc_integrable_volume_of_continuousOn_closure hΩ
      (TauCeti.PDE.continuous_divVec hU_cd).continuousOn
  have hE_surf_int : Integrable
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hE_cont
  have hvol_ineq :
      C_div * (∫ x in Ω, TauCeti.PDE.divVec U x) +
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) ≤
      ∫ x in Ω, carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 := by
    have h1 :
        (∫ x in Ω, (C_div * TauCeti.PDE.divVec U x +
          C_vol * (carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)))) ≤
        ∫ x in Ω, carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 := by
      refine integral_mono_ae ((hdivU_int.const_mul C_div).add (hE_vol_int.const_mul C_vol))
        hLHS_int ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      calc C_div * TauCeti.PDE.divVec U x +
            C_vol * (carlemanWeight lam β x₀ x *
              (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
          = C_div * TauCeti.PDE.divVec U x +
              C_vol * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
                lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by ring
        _ ≤ carlemanWeight lam β x₀ x * |Laplacian.laplacian u x| ^ 2 :=
            hpt x (subset_closure hxΩ)
    rw [integral_add (hdivU_int.const_mul C_div) (hE_vol_int.const_mul C_vol),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hU_norm_int : Integrable (fun x ↦ ‖U x‖) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hU_cd.continuous.norm.continuousOn
  have hsurf_bound :
      (∫ x, ‖U x‖ ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      C_flux * (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hU_norm_int (hE_surf_int.const_mul C_flux) ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
    exact (hfl x (frontier_subset_closure hxF)).trans_eq (mul_assoc _ _ _)
  have hgg_lower := neg_integral_norm_surfaceMeasure_le_integral_divVec hd hΩ hU_cd
  have hdiv_lower :
      -C_flux * (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      ∫ x in Ω, TauCeti.PDE.divVec U x := by
    linarith
  have hdiv_scaled := mul_le_mul_of_nonneg_left hdiv_lower (by positivity : 0 ≤ C_div)
  rw [ge_iff_le]
  linarith

end LaplacianPointwise

end Papers.arxiv_2206_09824
