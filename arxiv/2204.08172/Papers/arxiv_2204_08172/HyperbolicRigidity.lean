module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_08172.SurfaceMetrics
public import Papers.arxiv_2204_08172.HyperbolicAdmissible
public import Papers.arxiv_2204_08172.HyperbolicJacobian
public import Papers.arxiv_2204_08172.LuoExtension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Global Rigidity of Hyperbolic Vertex Scaling on Polyhedral Surfaces

This module formalizes Section 4 of Xu and Zheng, *A new proof for global rigidity of vertex
scaling on polyhedral surfaces* (`arXiv:2204.08172v1`), establishing the global rigidity theorem
(Theorem `\ref{main theorem}`, hyperbolic case) without 3-dimensional hyperbolic tetrahedron
volumes:
1. Closedness of the inner-angle differential `1`-form
   $\alpha_i\,du_i + \alpha_j\,du_j + \alpha_k\,du_k$ on $\Omega^H_{ijk}(\widetilde{l})$ and local
   strict concavity of its line-integral potential $F^H_{ijk}$.
2. Global $C^1$-smooth concave extension $\widetilde{F}^H_{ijk} : \mathbb{R}^3 \to \mathbb{R}$ via
   Luo's extension theorem across the real-analytic boundary submanifolds $\partial V_\alpha$, with
   gradient $(\widetilde{\alpha}_i, \widetilde{\alpha}_j, \widetilde{\alpha}_k)$.
3. Global $C^1$-smooth convex surface energy
   $\widetilde{F}^H(u) = -\sum_{\triangle v_i v_j v_k \in F} \widetilde{F}^H_{ijk}(u_i, u_j, u_k) +
   2\pi \sum_{v \in V} u_v$ on $\mathbb{R}^V$ with gradient $\nabla \widetilde{F}^H =
   \widetilde{K}^H$ and strict convexity on the globally admissible locus.
4. Global rigidity: on any closed connected triangulated surface $(M, \mathcal{T})$, a hyperbolic
   discrete conformal factor (and hence the resulting piecewise hyperbolic metric) is uniquely
   determined by its combinatorial curvature $K^H$.

## Main declarations

* `Papers.arxiv_2204_08172.hyperScalingAngle`,
  `Papers.arxiv_2204_08172.isClosedContinuous1Form_hyperScalingAngle`,
  `Papers.arxiv_2204_08172.hyperTriExtPotential`,
  `Papers.arxiv_2204_08172.concaveOn_hyperTriExtPotential`,
  `Papers.arxiv_2204_08172.contDiffOn_hyperTriExtPotential`,
  `Papers.arxiv_2204_08172.hasFDerivAt_hyperTriExtPotential`: closedness of the hyperbolic angle
  `1`-form and $C^1$-smooth global concave extension $\widetilde{F}^H_{ijk}$ on $\mathbb{R}^3$.
* `Papers.arxiv_2204_08172.hyperSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.hyperCurvatureExt`,
  `Papers.arxiv_2204_08172.convexOn_hyperSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.contDiffOn_hyperSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.hasFDerivAt_hyperSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.hyperCurvatureExt_eq_phCurvature`: global $C^1$-smooth convex surface
  energy $\widetilde{F}^H$, extended combinatorial curvature $\widetilde{K}^H$, and agreement with
  `phCurvature` on admissible vertex scalings.
* `Papers.arxiv_2204_08172.hyperbolic_vertex_scaling_curvature_strictMono`,
  `Papers.arxiv_2204_08172.hyperbolic_vertex_scaling_global_rigidity`,
  `Papers.arxiv_2204_08172.hyperbolic_vertex_scaling_metric_unique`: strict monotonicity of
  hyperbolic combinatorial curvature and global rigidity of hyperbolic vertex scaling.
* `Papers.arxiv_2204_08172.hyperbolic_vertex_scaling_global_rigidity_witness`: non-degenerate
  intended-domain witness on `tetrahedronSurface` confirming joint satisfiability of all
  hypotheses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.08172v1`), Section 1
(Theorem , lines 91–93) and Section 4 (, lines 541–579):
* Single-triangle local potential $F_{ijk}$ and extended potential $\widetilde{F}_{ijk}$
  (`main.tex:543-566`): `isClosedContinuous1Form_hyperScalingAngle`, `hyperTriExtPotential`,
  `concaveOn_hyperTriExtPotential`, `contDiffOn_hyperTriExtPotential`,
  `hasFDerivAt_hyperTriExtPotential`.
* Global surface energy $\widetilde{F}$ and gradient $\nabla_{u_i} \widetilde{F} = \widetilde{K}_i$
  (`main.tex:567-575`): `hyperSurfaceExtEnergy`, `hyperCurvatureExt`,
  `convexOn_hyperSurfaceExtEnergy`, `contDiffOn_hyperSurfaceExtEnergy`,
  `hasFDerivAt_hyperSurfaceExtEnergy`, `hyperCurvatureExt_eq_phCurvature`.
* Global rigidity of hyperbolic vertex scaling (`main.tex:91-93`, `576-578`):
  `hyperbolic_vertex_scaling_curvature_strictMono`, `hyperbolic_vertex_scaling_global_rigidity`,
  `hyperbolic_vertex_scaling_metric_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Convex Set Filter
open scoped Topology Matrix

/-! ### 1. Single-Triangle Hyperbolic Angle `1`-Form and Global `C¹` Concave Extension -/

section SingleTriangleHyperbolicPotential

/-- Hyperbolic interior angle vector $(\alpha_0, \alpha_1, \alpha_2)$ as a function of vertex
conformal factors `u : Fin 3 → ℝ` for initial edge lengths `ltilde : Fin 3 → ℝ`. -/
noncomputable def hyperScalingAngle (ltilde u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i

lemma hyperScalingAngle_def (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    hyperScalingAngle ltilde u i = hyperAngle (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u i := rfl

private lemma hyperAdmissibleSpace_eq_triAdm {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    hyperAdmissibleSpace ltilde =
      {u | IsHyperTriAdmissible (fun _ ↦ 0) (hyperScalingEtaVec ltilde) u} := by
  ext u; exact mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl

/-- On `hyperAdmissibleSpace ltilde`, `hyperScalingAngle ltilde` is `C¹`-smooth. -/
theorem contDiffOn_hyperScalingAngle {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContDiffOn ℝ 1 (hyperScalingAngle ltilde) (hyperAdmissibleSpace ltilde) := by
  rw [hyperAdmissibleSpace_eq_triAdm hl, contDiffOn_pi]
  intro i
  exact (contDiffOn_hyperAngle (fun _ ↦ Or.inl rfl) (hyperScalingEtaVec ltilde) i).of_le
    (m := 1) (by simp)

/-- The hyperbolic angle `1`-form $\alpha_0\,du_0 + \alpha_1\,du_1 + \alpha_2\,du_2$ is closed and
continuous on `hyperAdmissibleSpace ltilde`. -/
theorem isClosedContinuous1Form_hyperScalingAngle {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    IsClosedContinuous1Form (hyperAdmissibleSpace ltilde) (hyperScalingAngle ltilde) := by
  refine isClosedContinuous1Form_of_contDiffOn_of_symm (isOpen_hyperAdmissibleSpace ltilde)
    (contDiffOn_hyperScalingAngle hl) fun z hz i j ↦ ?_
  have hz_adm : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) z :=
    (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mp hz
  have hpi : ∀ a b : Fin 3,
      fderiv ℝ (hyperScalingAngle ltilde) z (Pi.single b 1) a =
        hyperScalingJacobian ltilde z a b := fun a b ↦ by
    have hda : DifferentiableAt ℝ (hyperScalingAngle ltilde) z :=
      ((contDiffOn_hyperScalingAngle hl).differentiableOn one_ne_zero z hz).differentiableAt
        ((isOpen_hyperAdmissibleSpace ltilde).mem_nhds hz)
    have hproj : HasFDerivAt (fun v ↦ hyperScalingAngle ltilde v a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
          (fderiv ℝ (hyperScalingAngle ltilde) z)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt.comp z
        hda.hasFDerivAt
    rw [hyperScalingJacobian_apply_eq_fderiv_hyperAngle hl z a b]
    simp only [hyperScalingAngle_def, hyperScalingEtaVec_def] at hproj
    rw [hproj.fderiv]
    rfl
  rw [hpi i j, hpi j i]
  exact congrFun (congrFun (hyperScalingJacobian_isSymm hl hz_adm) j) i

private lemma strictAntiOn_of_hasDerivAt_neg {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, ∃ f', HasDerivAt f f' t ∧ f' < 0) :
    StrictAntiOn f (Icc a b) := by
  intro x hx y hy hxy
  let d : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo a b then (hf_deriv t ht).choose else 0
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f d hxy
    (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht ↦ by
      have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      dsimp only [d]; split_ifs; exact (hf_deriv t ht').choose_spec.1)
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hneg : d c < 0 := by
    dsimp only [d]; split_ifs; exact (hf_deriv c hc').choose_spec.2
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hslope
  nlinarith

private lemma strictConcaveOn_Icc_of_strictAntiOn_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf'_anti : StrictAntiOn f' (Icc a b)) :
    StrictConcaveOn ℝ (Icc a b) f := by
  refine ⟨convex_Icc a b, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hux : u * x + v * y ∈ Icc a b := convex_Icc a b hx hy hu.le hv.le huv
    have hsub1 : (u * x + v * y) - x = v * (y - x) := by
      calc (u * x + v * y) - x = (u + v - 1) * x + v * (y - x) := by ring
        _ = v * (y - x) := by rw [huv]; ring
    have hsub2 : y - (u * x + v * y) = u * (y - x) := by
      calc y - (u * x + v * y) = (1 - (u + v)) * y + u * (y - x) := by ring
        _ = u * (y - x) := by rw [huv]; ring
    have hlt1 : x < u * x + v * y := by
      have : 0 < v * (y - x) := mul_pos hv (sub_pos.mpr hlt)
      linarith
    have hlt2 : u * x + v * y < y := by
      have : 0 < u * (y - x) := mul_pos hu (sub_pos.mpr hlt)
      linarith
    have hcont : ContinuousOn f (Icc a b) :=
      fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hlt1
      (hcont.mono (Icc_subset_Icc hx.1 hux.2))
      (fun t ht ↦ hf_deriv t ⟨hx.1.trans ht.1.le, ht.2.le.trans hux.2⟩)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hlt2
      (hcont.mono (Icc_subset_Icc hux.1 hy.2))
      (fun t ht ↦ hf_deriv t ⟨hux.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
    have hc₁_mem : c₁ ∈ Icc a b := ⟨hx.1.trans hc₁.1.le, hc₁.2.le.trans hux.2⟩
    have hc₂_mem : c₂ ∈ Icc a b := ⟨hux.1.trans hc₂.1.le, hc₂.2.le.trans hy.2⟩
    have hfc : f' c₂ < f' c₁ := hf'_anti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
    have heq1 : f (u * x + v * y) - f x = f' c₁ * (v * (y - x)) := by
      calc f (u * x + v * y) - f x = f' c₁ * (u * x + v * y - x) :=
            (div_eq_iff (sub_ne_zero.mpr hlt1.ne')).mp hs₁.symm
        _ = f' c₁ * (v * (y - x)) := by rw [hsub1]
    have heq2 : f y - f (u * x + v * y) = f' c₂ * (u * (y - x)) := by
      calc f y - f (u * x + v * y) = f' c₂ * (y - (u * x + v * y)) :=
            (div_eq_iff (sub_ne_zero.mpr hlt2.ne')).mp hs₂.symm
        _ = f' c₂ * (u * (y - x)) := by rw [hsub2]
    have hpos : 0 < u * v * (y - x) * (f' c₁ - f' c₂) := by
      have : 0 < y - x := sub_pos.mpr hlt
      have : 0 < f' c₁ - f' c₂ := sub_pos.mpr hfc
      positivity
    simp only [smul_eq_mul]
    nlinarith [show f (u * x + v * y) - (u * f x + v * f y) =
      u * (f (u * x + v * y) - f x) - v * (f y - f (u * x + v * y)) by
        calc f (u * x + v * y) - (u * f x + v * f y)
            = (u + v) * f (u * x + v * y) - (u * f x + v * f y) := by rw [huv, one_mul]
          _ = u * (f (u * x + v * y) - f x) - v * (f y - f (u * x + v * y)) := by ring]
  · have huy : u * x + v * y ∈ Icc a b := convex_Icc a b hx hy hu.le hv.le huv
    have hsub1 : (u * x + v * y) - y = u * (x - y) := by
      calc (u * x + v * y) - y = (u + v - 1) * y + u * (x - y) := by ring
        _ = u * (x - y) := by rw [huv]; ring
    have hsub2 : x - (u * x + v * y) = v * (x - y) := by
      calc x - (u * x + v * y) = (1 - (u + v)) * x + v * (x - y) := by ring
        _ = v * (x - y) := by rw [huv]; ring
    have hlt1 : y < u * x + v * y := by
      have : 0 < u * (x - y) := mul_pos hu (sub_pos.mpr hgt)
      linarith
    have hlt2 : u * x + v * y < x := by
      have : 0 < v * (x - y) := mul_pos hv (sub_pos.mpr hgt)
      linarith
    have hcont : ContinuousOn f (Icc a b) :=
      fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hlt1
      (hcont.mono (Icc_subset_Icc hy.1 huy.2))
      (fun t ht ↦ hf_deriv t ⟨hy.1.trans ht.1.le, ht.2.le.trans huy.2⟩)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hlt2
      (hcont.mono (Icc_subset_Icc huy.1 hx.2))
      (fun t ht ↦ hf_deriv t ⟨huy.1.trans ht.1.le, ht.2.le.trans hx.2⟩)
    have hc₁_mem : c₁ ∈ Icc a b := ⟨hy.1.trans hc₁.1.le, hc₁.2.le.trans huy.2⟩
    have hc₂_mem : c₂ ∈ Icc a b := ⟨huy.1.trans hc₂.1.le, hc₂.2.le.trans hx.2⟩
    have hfc : f' c₂ < f' c₁ := hf'_anti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
    have heq1 : f (u * x + v * y) - f y = f' c₁ * (u * (x - y)) := by
      calc f (u * x + v * y) - f y = f' c₁ * (u * x + v * y - y) :=
            (div_eq_iff (sub_ne_zero.mpr hlt1.ne')).mp hs₁.symm
        _ = f' c₁ * (u * (x - y)) := by rw [hsub1]
    have heq2 : f x - f (u * x + v * y) = f' c₂ * (v * (x - y)) := by
      calc f x - f (u * x + v * y) = f' c₂ * (x - (u * x + v * y)) :=
            (div_eq_iff (sub_ne_zero.mpr hlt2.ne')).mp hs₂.symm
        _ = f' c₂ * (v * (x - y)) := by rw [hsub2]
    have hpos : 0 < u * v * (x - y) * (f' c₁ - f' c₂) := by
      have : 0 < x - y := sub_pos.mpr hgt
      have : 0 < f' c₁ - f' c₂ := sub_pos.mpr hfc
      positivity
    simp only [smul_eq_mul]
    nlinarith [show f (u * x + v * y) - (u * f x + v * f y) =
      v * (f (u * x + v * y) - f y) - u * (f x - f (u * x + v * y)) by
        calc f (u * x + v * y) - (u * f x + v * f y)
            = (u + v) * f (u * x + v * y) - (u * f x + v * f y) := by rw [huv, one_mul]
          _ = v * (f (u * x + v * y) - f y) - u * (f x - f (u * x + v * y)) := by ring]

private lemma strictConcaveOn_hyperTriLocal_ball {ltilde p : Fin 3 → ℝ} {r : ℝ}
    (hl : ∀ k, 0 < ltilde k) (hr : 0 < r) (hball : Metric.ball p r ⊆ hyperAdmissibleSpace ltilde) :
    StrictConcaveOn ℝ (Metric.ball p r) (lineIntegral1Form (hyperScalingAngle ltilde) p) := by
  have hprim := exists_hasFDerivAt_ball_of_isClosedContinuous1Form
    (isClosedContinuous1Form_hyperScalingAngle hl) hr hball
  refine ⟨convex_ball p r, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let w : Fin 3 → ℝ := y - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hxy.symm
  let g : ℝ → ℝ := fun t ↦ lineIntegral1Form (hyperScalingAngle ltilde) p (x + t • w)
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, hyperScalingAngle ltilde (x + t • w) i * w i
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ Metric.ball p r := fun t ht ↦
    (show (1 - t) • x + t • y = x + t • w by simp only [w]; module) ▸
      (convex_ball p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
      (((hasDerivAt_id' t).smul_const w).const_add x).congr_deriv (one_smul _ _)
    exact ((hprim (x + t • w) (hseg_ball t ht)).comp_hasDerivAt t hline).congr_deriv
      (oneFormCLM_apply _ _ _)
  have hg'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ d, HasDerivAt g' d t ∧ d < 0 := fun t ht ↦ by
    have hxt_adm : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2)
        (x + t • w) :=
      (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible hl).mp
        (hball (hseg_ball t (Ioo_subset_Icc_self ht)))
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
      (((hasDerivAt_id' t).smul_const w).const_add x).congr_deriv (one_smul _ _)
    have hterm : ∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ hyperScalingAngle ltilde (x + s • w) i * w i)
        ((∑ j : Fin 3, hyperScalingJacobian ltilde (x + t • w) i j * w j) * w i) t := by
      intro i
      have hfd := hasFDerivAt_hyperLengthAngle_hyperScalingEdgeLenOf hl hxt_adm i
      have hfun : (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i) =
          (fun v ↦ hyperScalingAngle ltilde v i) :=
        funext fun v ↦ hyperLengthAngle_hyperScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i
      rw [hfun] at hfd
      refine ((hfd.comp_hasDerivAt t hline).mul_const (w i)).congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine ⟨∑ i : Fin 3, (∑ j : Fin 3, hyperScalingJacobian ltilde (x + t • w) i j * w j) * w i,
      HasDerivAt.fun_sum fun i _ ↦ hterm i, ?_⟩
    have hquad : ∑ i : Fin 3,
        (∑ j : Fin 3, hyperScalingJacobian ltilde (x + t • w) i j * w j) * w i =
        dotProduct w (hyperScalingJacobian ltilde (x + t • w) *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hquad]
    exact hyperScalingJacobian_quadForm_neg hl hxt_adm hw
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp_continuousOn ((contDiffOn_hyperScalingAngle hl).continuousOn.comp
        (by fun_prop : Continuous fun s : ℝ ↦ x + s • w).continuousOn
        fun s hs ↦ hball (hseg_ball s hs)))).mul continuousOn_const
  have hg'_anti : StrictAntiOn g' (Icc 0 1) :=
    strictAntiOn_of_hasDerivAt_neg hg'_cont hg'_deriv
  have hg_sconc : StrictConcaveOn ℝ (Icc 0 1) g :=
    strictConcaveOn_Icc_of_strictAntiOn_deriv hg_deriv hg'_anti
  have hconc_pt := hg_sconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hpt : (a • (0 : ℝ) + b • (1 : ℝ)) = b := by simp
  have hx_pt : x + b • w = a • x + b • y := by
    simp only [w]
    calc x + b • (y - x) = (1 - b) • x + b • y := by module
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
  have hy_pt : x + (1 : ℝ) • w = y := by simp [w]
  have hx0_pt : x + (0 : ℝ) • w = x := by simp
  simpa only [g, hpt, hx_pt, hy_pt, hx0_pt] using hconc_pt

/-- Chosen admissible basepoint in `hyperAdmissibleSpace ltilde`. -/
noncomputable def hyperTriBasepoint {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    Fin 3 → ℝ :=
  (hyperAdmissibleSpace_nonempty hl).choose

lemma hyperTriBasepoint_mem {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    hyperTriBasepoint hl ∈ hyperAdmissibleSpace ltilde :=
  (hyperAdmissibleSpace_nonempty hl).choose_spec

/-- Globally extended single-triangle hyperbolic potential
$\widetilde{F}^H_{ijk} : \mathbb{R}^3 \to \mathbb{R}$ defined as the radial line integral of the
continuously extended interior angles $\widetilde{\alpha}_i$. -/
noncomputable def hyperTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) : ℝ :=
  lineIntegral1Form (hyperScalingAngleExt ltilde) (hyperTriBasepoint hl) u

lemma hyperTriExtPotential_def {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) :
    hyperTriExtPotential hl u =
      lineIntegral1Form (hyperScalingAngleExt ltilde) (hyperTriBasepoint hl) u := rfl

private lemma isAnalyticSubmanifold_frontier_hyperAdmissibleSpace {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hne : (frontier (hyperAdmissibleSpace ltilde) ∩ Set.univ).Nonempty) :
    TauCeti.IsAnalyticSubmanifold (3 - 1)
      (frontier (hyperAdmissibleSpace ltilde) ∩ Set.univ) := by
  refine TauCeti.isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold hne fun x hx ↦ ?_
  have hfr_eq : frontier (hyperAdmissibleSpace ltilde) =
      frontier (⋃ q : Fin 3, hyperDegenRegionV ltilde q) := by
    rw [← frontier_compl, compl_hyperAdmissibleSpace_eq_iUnion hl]
  have hx_fr : x ∈ frontier (⋃ q : Fin 3, hyperDegenRegionV ltilde q) := hfr_eq ▸ hx.1
  have hx_mem : x ∈ ⋃ q : Fin 3, hyperDegenRegionV ltilde q := by
    have hcl : IsClosed (⋃ q : Fin 3, hyperDegenRegionV ltilde q) :=
      isClosed_iUnion_of_finite fun q ↦ isClosed_hyperDegenRegionV hl q
    rw [hcl.frontier_eq] at hx_fr
    exact hx_fr.1
  rw [Set.mem_iUnion] at hx_mem
  obtain ⟨q, hxq⟩ := hx_mem
  let U : Set (Fin 3 → ℝ) :=
    (⋃ r ∈ ({r : Fin 3 | r ≠ q} : Finset (Fin 3)), hyperDegenRegionV ltilde r)ᶜ
  have hU_open : IsOpen U :=
    (isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_hyperDegenRegionV hl r).isOpen_compl
  have hxU : x ∈ U := by
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨r, hr_ne, hxr⟩ := hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_ne
    exact Set.disjoint_left.mp (hyperDegenRegionV_pairwise_disjoint hl hr_ne) hxr hxq
  have hinter_eq : (⋃ r : Fin 3, hyperDegenRegionV ltilde r) ∩ U =
      hyperDegenRegionV ltilde q ∩ U := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨r, hzr⟩, hzU⟩ ↦ ⟨?_, hzU⟩, fun ⟨hzq, hzU⟩ ↦ ⟨⟨q, hzq⟩, hzU⟩⟩
    by_cases hrq : r = q
    · exact hrq ▸ hzr
    · exfalso; exact hzU (Set.mem_iUnion₂.mpr ⟨r, by simp [hrq], hzr⟩)
  have hfr_inter : (frontier (hyperAdmissibleSpace ltilde) ∩ Set.univ) ∩ U =
      frontier (hyperDegenRegionV ltilde q) ∩ U := by
    rw [inter_univ, hfr_eq]
    have hcl_all : IsClosed (⋃ r : Fin 3, hyperDegenRegionV ltilde r) :=
      isClosed_iUnion_of_finite fun r ↦ isClosed_hyperDegenRegionV hl r
    have hcl_q : IsClosed (hyperDegenRegionV ltilde q) := isClosed_hyperDegenRegionV hl q
    rw [hcl_all.frontier_eq, hcl_q.frontier_eq]
    have hint_open : interior (⋃ r : Fin 3, hyperDegenRegionV ltilde r) ∩ U =
        interior (hyperDegenRegionV ltilde q) ∩ U := by
      rw [← hU_open.interior_eq, ← interior_inter, hinter_eq, interior_inter, hU_open.interior_eq]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hzU⟩
      refine ⟨⟨(hinter_eq.subset ⟨hz1, hzU⟩).1, fun hzi ↦ hz2 ?_⟩, hzU⟩
      exact (hint_open.symm.subset ⟨hzi, hzU⟩).1
    · rintro ⟨⟨hz1, hz2⟩, hzU⟩
      refine ⟨⟨(hinter_eq.symm.subset ⟨hz1, hzU⟩).1, fun hzi ↦ hz2 ?_⟩, hzU⟩
      exact (hint_open.subset ⟨hzi, hzU⟩).1
  refine ⟨U, hU_open, hxU, ?_⟩
  rw [hfr_inter]
  exact (isAnalyticSubmanifold_frontier_hyperDegenRegionV hl q).inter hU_open
    (hfr_inter ▸ ⟨x, hx, hxU⟩)

private theorem hyperTriExtPotential_spec {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ConcaveOn ℝ Set.univ (hyperTriExtPotential hl) ∧
      ContDiffOn ℝ 1 (hyperTriExtPotential hl) Set.univ ∧
      ∀ u : Fin 3 → ℝ, HasFDerivAt (hyperTriExtPotential hl)
        (oneFormCLM (hyperScalingAngleExt ltilde) u) u := by
  have hres := luo_concave_extension_analytic isOpen_univ convex_univ
    (subset_univ (hyperAdmissibleSpace ltilde)) (isOpen_hyperAdmissibleSpace ltilde)
    (isAnalyticSubmanifold_frontier_hyperAdmissibleSpace hl)
    (isClosedContinuous1Form_hyperScalingAngle hl)
    (fun p hp ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_hyperAdmissibleSpace ltilde) p hp
      exact ⟨Metric.ball p r, hball, Metric.isOpen_ball, convex_ball p r, Metric.mem_ball_self hr,
        (strictConcaveOn_hyperTriLocal_ball hl hr hball).concaveOn⟩)
    ((isContinuous1Form_def _ _).mpr fun i ↦ (continuous_hyperScalingAngleExt hl i).continuousOn)
    (fun x hx ↦ funext fun i ↦ hyperScalingAngleExt_of_mem_admissible hx i)
    (fun x hx y hy ↦ by
      have hx_compl : x ∈ (hyperAdmissibleSpace ltilde)ᶜ := hx.2
      rw [compl_hyperAdmissibleSpace_eq_iUnion hl, Set.mem_iUnion] at hx_compl
      obtain ⟨q, hxq⟩ := hx_compl
      have hy_compl : y ∈ Set.univ \ hyperAdmissibleSpace ltilde :=
        connectedComponentIn_subset _ x hy
      have hy_union : y ∈ ⋃ r : Fin 3, hyperDegenRegionV ltilde r := by
        have hy_c : y ∈ (hyperAdmissibleSpace ltilde)ᶜ := hy_compl.2
        rwa [compl_hyperAdmissibleSpace_eq_iUnion hl] at hy_c
      rw [Set.mem_iUnion] at hy_union
      obtain ⟨r, hyr⟩ := hy_union
      have hqr : r = q := by
        by_contra hne
        have hcov : connectedComponentIn (Set.univ \ hyperAdmissibleSpace ltilde) x ⊆
            (⋃ s ∈ ({s : Fin 3 | s ≠ q} : Finset (Fin 3)), hyperDegenRegionV ltilde s)ᶜ ∪
              (hyperDegenRegionV ltilde q)ᶜ := by
          intro z hz
          by_cases hzq : z ∈ hyperDegenRegionV ltilde q
          · refine Or.inl fun hmem ↦ ?_
            rw [Set.mem_iUnion₂] at hmem
            obtain ⟨s, hs_ne, hzs⟩ := hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_ne
            exact Set.disjoint_left.mp (hyperDegenRegionV_pairwise_disjoint hl hs_ne) hzs hzq
          · exact Or.inr hzq
        obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn _ _
          (isClosed_iUnion_of_finite fun s ↦ isClosed_iUnion_of_finite fun _ ↦
            isClosed_hyperDegenRegionV hl s).isOpen_compl
          (isClosed_hyperDegenRegionV hl q).isOpen_compl
          hcov
          ⟨x, mem_connectedComponentIn hx, fun hmem ↦ by
            rw [Set.mem_iUnion₂] at hmem
            obtain ⟨s, hs_ne, hxs⟩ := hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_ne
            exact Set.disjoint_left.mp (hyperDegenRegionV_pairwise_disjoint hl hs_ne) hxs hxq⟩
          ⟨y, hy, fun hyq ↦ Set.disjoint_left.mp
            (hyperDegenRegionV_pairwise_disjoint hl hne) hyr hyq⟩
        have hz_compl : z ∈ (hyperAdmissibleSpace ltilde)ᶜ :=
          (connectedComponentIn_subset _ x hz).2
        rw [compl_hyperAdmissibleSpace_eq_iUnion hl, Set.mem_iUnion] at hz_compl
        obtain ⟨s, hzs⟩ := hz_compl
        by_cases hsq : s = q
        · exact hz2 (hsq ▸ hzs)
        · exact hz1 (Set.mem_iUnion₂.mpr ⟨s, by simp [hsq], hzs⟩)
      subst hqr
      ext i
      by_cases hiq : i = r
      · subst hiq
        rw [hyperScalingAngleExt_of_mem_degenRegionV hl hyr,
          hyperScalingAngleExt_of_mem_degenRegionV hl hxq]
      · rw [hyperScalingAngleExt_of_mem_degenRegionV_of_ne hl hyr hiq,
          hyperScalingAngleExt_of_mem_degenRegionV_of_ne hl hxq hiq])
    (mem_univ (hyperTriBasepoint hl))
  exact ⟨hres.1, hres.2.1, fun u ↦ hres.2.2.1 u (mem_univ u)⟩

/-- $\widetilde{F}^H_{ijk}$ is globally concave on $\mathbb{R}^3$. -/
theorem concaveOn_hyperTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ConcaveOn ℝ Set.univ (hyperTriExtPotential hl) :=
  (hyperTriExtPotential_spec hl).1

/-- $\widetilde{F}^H_{ijk}$ is $C^1$-smooth on $\mathbb{R}^3$. -/
theorem contDiffOn_hyperTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContDiffOn ℝ 1 (hyperTriExtPotential hl) Set.univ :=
  (hyperTriExtPotential_spec hl).2.1

/-- The gradient of $\widetilde{F}^H_{ijk}$ at every $u \in \mathbb{R}^3$ is the extended angle
`1`-form $(\widetilde{\alpha}_0(u), \widetilde{\alpha}_1(u), \widetilde{\alpha}_2(u))$. -/
theorem hasFDerivAt_hyperTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) :
    HasFDerivAt (hyperTriExtPotential hl) (oneFormCLM (hyperScalingAngleExt ltilde) u) u :=
  (hyperTriExtPotential_spec hl).2.2 u

end SingleTriangleHyperbolicPotential

/-! ### 2. Global Hyperbolic Surface Energy and Global Rigidity -/

private noncomputable def triVertCLM {V : Type*} (g : Fin 3 ↪ V) :
    (V → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin 3 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (g k)

@[simp]
private lemma triVertCLM_apply {V : Type*} (g : Fin 3 ↪ V) (u : V → ℝ) :
    triVertCLM g u = triVert g u := rfl

private lemma convexOn_finsetSum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab

section SurfaceHyperbolicRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma face_ltilde_pos {T : TriangulatedSurface V} {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (f : T.faces) (k : Fin 3) :
    0 < triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde k := by
  let g := faceVerts f.1 (T.face_card f.1 f.2)
  have hg := image_faceVerts f.1 (T.face_card f.1 f.2)
  have h1 : g (k + 1) ∈ f.1 := hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
  have h2 : g (k + 2) ∈ f.1 := hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hne : g (k + 1) ≠ g (k + 2) := fun h ↦ by
    have hk := g.injective h
    fin_cases k <;> cases hk
  rw [triEdge_def]
  exact hl.pos_of_mem_face f.2 h1 h2 hne

/-- Extended combinatorial hyperbolic curvature
$\widetilde{K}^H_i(u) = 2\pi - \sum_{\triangle v_i v_j v_k \in F} \widetilde{\alpha}_i(u)$ at
vertex `i : V`. -/
noncomputable def hyperCurvatureExt (T : TriangulatedSurface V) (ltilde : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  2 * Real.pi -
    ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
      if faceVerts f.1 (T.face_card f.1 f.2) k = i then
        hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
      else 0

lemma hyperCurvatureExt_def (T : TriangulatedSurface V) (ltilde : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    hyperCurvatureExt T ltilde u i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 := rfl

/-- On any admissible hyperbolic vertex scaling `IsHyperVertexScaling T l ltilde u`, the extended
curvature `hyperCurvatureExt T ltilde u` equals `phCurvature T l`. -/
theorem hyperCurvatureExt_eq_phCurvature {T : TriangulatedSurface V}
    {ltilde l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T ltilde l u) :
    hyperCurvatureExt T ltilde u = phCurvature T l := by
  ext i
  rw [hyperCurvatureExt_def, h.phCurvature_eq i]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hki
  · have hadm := h.isHyperTriAdmissible f.2 _ (image_faceVerts f.1 (T.face_card f.1 f.2))
    have hmem : triVert (faceVerts f.1 (T.face_card f.1 f.2)) u ∈
        hyperAdmissibleSpace (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde) :=
      (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible (face_ltilde_pos h.1.isEdgePositive f)).mpr
        hadm
    exact hyperScalingAngleExt_of_mem_admissible hmem k
  · rfl

/-- Extended global hyperbolic surface energy
$\widetilde{F}^H(u) = -\sum_{\triangle v_i v_j v_k \in F} \widetilde{F}^H_{ijk}(u_i, u_j, u_k) +
2\pi \sum_{v \in V} u_v$ on `V → ℝ`. -/
noncomputable def hyperSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (u : V → ℝ) : ℝ :=
  -∑ f ∈ T.faces.attach,
    hyperTriExtPotential (face_ltilde_pos hl f)
      (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) +
    2 * Real.pi * ∑ v : V, u v

/-- $\widetilde{F}^H$ is globally convex on $\mathbb{R}^V$. -/
theorem convexOn_hyperSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) :
    ConvexOn ℝ Set.univ (hyperSurfaceExtEnergy T hl) := by
  have hfaces : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        -hyperTriExtPotential (face_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) := by
    refine convexOn_finsetSum fun f _ ↦ ?_
    let g := faceVerts f.1 (T.face_card f.1 f.2)
    have hcomp : ConcaveOn ℝ Set.univ
        (fun u : V → ℝ ↦ hyperTriExtPotential (face_ltilde_pos hl f) (triVert g u)) :=
      (concaveOn_hyperTriExtPotential (face_ltilde_pos hl f)).comp_linearMap
        (triVertCLM g).toLinearMap
    exact hcomp.neg
  have hlin : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) := by
    let L : (V → ℝ) →L[ℝ] ℝ :=
      (2 * Real.pi) • ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    have heq : (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) = L := by
      ext u; simp [L]
    rw [heq]
    exact L.toLinearMap.convexOn convex_univ
  have heq_tot : hyperSurfaceExtEnergy T hl =
      (fun u : V → ℝ ↦ ∑ f ∈ T.faces.attach,
        -hyperTriExtPotential (face_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) +
      (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) := by
    ext u; simp [hyperSurfaceExtEnergy, Finset.sum_neg_distrib]
  rw [heq_tot]
  exact hfaces.add hlin

/-- $\widetilde{F}^H$ is $C^1$-smooth on $\mathbb{R}^V$. -/
theorem contDiffOn_hyperSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) :
    ContDiffOn ℝ 1 (hyperSurfaceExtEnergy T hl) Set.univ := by
  have hfaces : ContDiffOn ℝ 1 (fun u : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        hyperTriExtPotential (face_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) Set.univ :=
    ContDiffOn.sum fun f _ ↦
      (contDiffOn_hyperTriExtPotential (face_ltilde_pos hl f)).comp
        (triVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).contDiff.contDiffOn
        (fun _ _ ↦ mem_univ _)
  have hlin : ContDiffOn ℝ 1 (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) Set.univ := by
    let L : (V → ℝ) →L[ℝ] ℝ :=
      (2 * Real.pi) • ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    have heq : (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) = L := by
      ext u; simp [L]
    rw [heq]
    exact L.contDiff.contDiffOn
  exact hfaces.neg.add hlin

/-- The gradient of $\widetilde{F}^H$ at every $u \in \mathbb{R}^V$ is the extended curvature
covector $w \mapsto \sum_{i \in V} \widetilde{K}^H_i(u) w_i$. -/
theorem hasFDerivAt_hyperSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (u : V → ℝ) :
    HasFDerivAt (hyperSurfaceExtEnergy T hl)
      (∑ i : V, hyperCurvatureExt T ltilde u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) u := by
  let projV : V → (V → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hfaces : HasFDerivAt (fun x : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        hyperTriExtPotential (face_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) x))
      (∑ f ∈ T.faces.attach,
        (oneFormCLM (hyperScalingAngleExt
          (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde))
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)).comp
          (triVertCLM (faceVerts f.1 (T.face_card f.1 f.2)))) u :=
    HasFDerivAt.fun_sum fun f _ ↦
      (hasFDerivAt_hyperTriExtPotential (face_ltilde_pos hl f) _).comp u
        (triVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).hasFDerivAt
  let Llin : (V → ℝ) →L[ℝ] ℝ := (2 * Real.pi) • ∑ i : V, projV i
  have hlin : HasFDerivAt (fun x : V → ℝ ↦ 2 * Real.pi * ∑ i : V, x i) Llin u := by
    have heq : (fun x : V → ℝ ↦ 2 * Real.pi * ∑ i : V, x i) = Llin := by ext x; simp [Llin, projV]
    rw [heq]; exact Llin.hasFDerivAt
  refine (hfaces.neg.add hlin).congr_fderiv ?_
  ext w
  simp only [add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, triVertCLM_apply,
    oneFormCLM_apply, Llin, smul_apply, projV, ContinuousLinearMap.proj_apply, smul_eq_mul,
    hyperCurvatureExt_def, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, neg_inj]
  have hswap : ∑ x : V, ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
      (if faceVerts f.1 (T.face_card f.1 f.2) k = x then
        hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k * w x
      else 0) =
      ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k *
          triVert (faceVerts f.1 (T.face_card f.1 f.2)) w k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    simp [triVert_def]
  exact hswap.symm

/-- **Strict monotonicity of hyperbolic combinatorial curvature**: if two distinct conformal factors
`u₁ ≠ u₂` produce hyperbolic vertex scalings `l₁, l₂` of the same initial discrete metric `ltilde`,
then $\sum_{i \in V} (K^H_i(l_1) - K^H_i(l_2))(u_{1,i} - u_{2,i}) > 0$. -/
theorem hyperbolic_vertex_scaling_curvature_strictMono (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsHyperVertexScaling T ltilde l₁ u₁)
    (h₂ : IsHyperVertexScaling T ltilde l₂ u₂)
    (hne : u₁ ≠ u₂) :
    0 < ∑ i : V, (phCurvature T l₁ i - phCurvature T l₂ i) * (u₁ i - u₂ i) := by
  let d : V → ℝ := u₁ - u₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, d v ≠ 0 := Function.ne_iff.mp hd_ne
  obtain ⟨f₀, hf₀, hv₀_f₀⟩ := T.vertex_in_face v₀
  let f₀_att : T.faces := ⟨f₀, hf₀⟩
  let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
  have hd_g₀ : triVert g₀ d ≠ 0 := by
    have hmem_img : v₀ ∈ Finset.univ.image g₀ :=
      (image_faceVerts f₀ (T.face_card f₀ hf₀)).symm ▸ hv₀_f₀
    obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.mp hmem_img
    exact fun h0 ↦ hv₀ (congrFun h0 k₀)
  have hu₂_adm : triVert g₀ u₂ ∈ hyperAdmissibleSpace (triEdge g₀ ltilde) :=
    (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible
      (face_ltilde_pos h₂.1.isEdgePositive f₀_att)).mpr
      (h₂.isHyperTriAdmissible hf₀ g₀ (image_faceVerts f₀ (T.face_card f₀ hf₀)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_hyperAdmissibleSpace (triEdge g₀ ltilde))
    (triVert g₀ u₂) hu₂_adm
  let δ : ℝ := min (1 / 2) (r / (2 * (‖triVert g₀ d‖ + 1)))
  have hδ_pos : 0 < δ := by
    have : 0 < ‖triVert g₀ d‖ + 1 := by positivity
    positivity
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) δ,
      triVert g₀ (u₂ + t • d) ∈ Metric.ball (triVert g₀ u₂) r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : triVert g₀ (u₂ + t • d) - triVert g₀ u₂ = t • triVert g₀ d := by
      ext k; rw [triVert_def, triVert_def, triVert_def]; simp
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
    have hδ_le : t ≤ r / (2 * (‖triVert g₀ d‖ + 1)) := ht.2.trans (min_le_right _ _)
    have hpos_den : 0 < 2 * (‖triVert g₀ d‖ + 1) := by positivity
    have hmul : t * (2 * (‖triVert g₀ d‖ + 1)) ≤ r := (le_div_iff₀ hpos_den).mp hδ_le
    nlinarith [norm_nonneg (triVert g₀ d)]
  let φ : ℝ → ℝ := fun t ↦ hyperSurfaceExtEnergy T h₂.1.isEdgePositive (u₂ + t • d)
  let φ' : ℝ → ℝ := fun t ↦
    ∑ i : V, hyperCurvatureExt T ltilde (u₂ + t • d) i * d i
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • d) d t :=
      (((hasDerivAt_id' t).smul_const d).const_add u₂).congr_deriv (one_smul _ _)
    refine ((hasFDerivAt_hyperSurfaceExtEnergy T h₂.1.isEdgePositive (u₂ + t • d)).comp_hasDerivAt
      t hline).congr_deriv ?_
    simp [φ']
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : u₂ + (a * s + b * t) • d = a • (u₂ + s • d) + b • (u₂ + t • d) := by
      ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc u₂ v + (a * s + b * t) * d v
          = (a + b) * u₂ v + (a * s + b * t) * d v := by rw [hab, one_mul]
        _ = a * (u₂ v + s * d v) + b * (u₂ v + t * d v) := by ring
    simpa only [φ, hpt, smul_eq_mul] using
      (convexOn_hyperSurfaceExtEnergy T h₂.1.isEdgePositive).2 (mem_univ _) (mem_univ _) ha hb hab
  have hφ'_mono : Monotone φ' := fun s t hst ↦ by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (hφ_conv.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hφ_deriv s)).trans
        (hφ_conv.slope_le_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hφ_deriv t))
  let ψ₀' : ℝ → ℝ := fun t ↦
    -∑ k : Fin 3, hyperScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k *
      triVert g₀ d k
  let R_rest : ℝ → ℝ := fun t ↦
    (-∑ f ∈ T.faces.attach.erase f₀_att,
      hyperTriExtPotential (face_ltilde_pos h₂.1.isEdgePositive f)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d))) +
      2 * Real.pi * ∑ i : V, (u₂ + t • d) i
  let R_rest' : ℝ → ℝ := fun t ↦
    (-∑ f ∈ T.faces.attach.erase f₀_att,
      ∑ k : Fin 3, hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
        triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k) +
      2 * Real.pi * ∑ i : V, d i
  have hR_conv : ConvexOn ℝ Set.univ R_rest := by
    have hsum_er : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦
        ∑ f ∈ T.faces.attach.erase f₀_att,
          -hyperTriExtPotential (face_ltilde_pos h₂.1.isEdgePositive f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) :=
      convexOn_finsetSum fun f _ ↦
        ((concaveOn_hyperTriExtPotential (face_ltilde_pos h₂.1.isEdgePositive f)).comp_linearMap
          (triVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).toLinearMap).neg
    have hlin : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦ 2 * Real.pi * ∑ i : V, u i) := by
      let L : (V → ℝ) →L[ℝ] ℝ :=
        (2 * Real.pi) • ∑ i : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
      have heq : (fun u : V → ℝ ↦ 2 * Real.pi * ∑ i : V, u i) = L := by ext u; simp [L]
      rw [heq]; exact L.toLinearMap.convexOn convex_univ
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : u₂ + (a * s + b * t) • d = a • (u₂ + s • d) + b • (u₂ + t • d) := by
      ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc u₂ v + (a * s + b * t) * d v
          = (a + b) * u₂ v + (a * s + b * t) * d v := by rw [hab, one_mul]
        _ = a * (u₂ v + s * d v) + b * (u₂ v + t * d v) := by ring
    have hc := (hsum_er.add hlin).2 (mem_univ (u₂ + s • d)) (mem_univ (u₂ + t • d)) ha hb hab
    rw [← hpt] at hc
    simpa only [R_rest, Finset.sum_neg_distrib, Pi.add_apply, smul_eq_mul] using hc
  have hR_deriv : ∀ t : ℝ, HasDerivAt R_rest (R_rest' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • d) d t :=
      (((hasDerivAt_id' t).smul_const d).const_add u₂).congr_deriv (one_smul _ _)
    have hsum : HasDerivAt (fun s : ℝ ↦
        ∑ f ∈ T.faces.attach.erase f₀_att,
          hyperTriExtPotential (face_ltilde_pos h₂.1.isEdgePositive f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + s • d)))
        (∑ f ∈ T.faces.attach.erase f₀_att,
          ∑ k : Fin 3, hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
            triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k) t := by
      refine HasDerivAt.fun_sum fun f _ ↦ ?_
      exact ((hasFDerivAt_hyperTriExtPotential
        (face_ltilde_pos h₂.1.isEdgePositive f) _).comp_hasDerivAt
        t ((triVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).hasFDerivAt.comp_hasDerivAt
          t hline)).congr_deriv (by simp [oneFormCLM_apply])
    let Llin : (V → ℝ) →L[ℝ] ℝ :=
      (2 * Real.pi) • ∑ i : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * ∑ i : V, (u₂ + s • d) i)
        (2 * Real.pi * ∑ i : V, d i) t := by
      have heq : (fun s : ℝ ↦ 2 * Real.pi * ∑ i : V, (u₂ + s • d) i) =
          fun s ↦ Llin (u₂ + s • d) := funext fun s ↦ by simp [Llin]
      rw [heq]
      exact (Llin.hasFDerivAt.comp_hasDerivAt t hline).congr_deriv (by simp [Llin])
    exact hsum.neg.add hlin
  have hR'_mono : Monotone R_rest' := fun s t hst ↦ by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (hR_conv.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hR_deriv s)).trans
        (hR_conv.slope_le_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hR_deriv t))
  have hψ₀'_deriv : ∀ t ∈ Ioo (0 : ℝ) δ, ∃ d₀, HasDerivAt ψ₀' d₀ t ∧ 0 < d₀ := by
    intro t ht
    have hball_t := hball (hseg_ball t (Ioo_subset_Icc_self ht))
    have hadm_t : IsHyperTriAdmissible (fun _ ↦ 0)
        (fun k ↦ 2 * Real.sinh (triEdge g₀ ltilde k / 2) ^ 2) (triVert g₀ (u₂ + t • d)) :=
      (mem_hyperAdmissibleSpace_iff_isHyperTriAdmissible
        (face_ltilde_pos h₂.1.isEdgePositive f₀_att)).mp hball_t
    have hcont_seg : Continuous fun s : ℝ ↦ triVert g₀ (u₂ + s • d) :=
      (triVertCLM g₀).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hev : ψ₀' =ᶠ[𝓝 t] fun s : ℝ ↦
        -∑ k : Fin 3, hyperScalingAngle (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
          triVert g₀ d k := by
      have hopen_t : ∀ᶠ s in 𝓝 t,
          triVert g₀ (u₂ + s • d) ∈ hyperAdmissibleSpace (triEdge g₀ ltilde) :=
        ((isOpen_hyperAdmissibleSpace (triEdge g₀ ltilde)).preimage hcont_seg).mem_nhds hball_t
      filter_upwards [hopen_t] with s hs
      simp only [ψ₀', hyperScalingAngleExt_of_mem_admissible hs, hyperScalingAngle_def]
    have hline : HasDerivAt (fun s : ℝ ↦ triVert g₀ (u₂ + s • d)) (triVert g₀ d) t :=
      ((triVertCLM g₀).hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id' t).smul_const d).const_add u₂).congr_deriv (one_smul _ _))).congr_deriv
        rfl
    have hterm : ∀ k : Fin 3, HasDerivAt
        (fun s : ℝ ↦ hyperScalingAngle (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
          triVert g₀ d k)
        ((∑ j : Fin 3, hyperScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k) t := by
      intro k
      have hfd := hasFDerivAt_hyperLengthAngle_hyperScalingEdgeLenOf
        (face_ltilde_pos h₂.1.isEdgePositive f₀_att) hadm_t k
      have hfun : (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf (triEdge g₀ ltilde) v) k) =
          (fun v ↦ hyperScalingAngle (triEdge g₀ ltilde) v k) :=
        funext fun v ↦ hyperLengthAngle_hyperScalingEdgeLenOf_eq
          (fun m ↦ (face_ltilde_pos h₂.1.isEdgePositive f₀_att m).le) v k
      rw [hfun] at hfd
      refine ((hfd.comp_hasDerivAt t hline).mul_const (triVert g₀ d k)).congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rfl
    have hsum_d := (HasDerivAt.fun_sum fun k _ ↦ hterm k).neg.congr_of_eventuallyEq hev
    refine ⟨-(∑ k : Fin 3, (∑ j : Fin 3,
        hyperScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k), hsum_d, ?_⟩
    have hquad : ∑ k : Fin 3, (∑ j : Fin 3,
        hyperScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k =
        dotProduct (triVert g₀ d)
          (hyperScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) *ᵥ triVert g₀ d) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hquad, neg_pos]
    exact hyperScalingJacobian_quadForm_neg (face_ltilde_pos h₂.1.isEdgePositive f₀_att)
      hadm_t hd_g₀
  have hψ₀'_strict : ψ₀' 0 < ψ₀' δ := by
    have hcont_seg : Continuous fun s : ℝ ↦ triVert g₀ (u₂ + s • d) :=
      (triVertCLM g₀).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    let derivFn : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo (0 : ℝ) δ then (hψ₀'_deriv t ht).choose else 0
    have hψ₀'_cont : Continuous ψ₀' := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hterm_c : ∀ k : Fin 3, ContinuousAt
          (fun s : ℝ ↦ hyperScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
            triVert g₀ d k) t := fun k ↦
        (((continuous_hyperScalingAngleExt
          (face_ltilde_pos h₂.1.isEdgePositive f₀_att) k).comp
          hcont_seg).continuousAt).mul continuousAt_const
      have hsum_c : ContinuousAt (fun s : ℝ ↦
          ∑ k : Fin 3, hyperScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
            triVert g₀ d k) t := by
        simpa only [Fin.sum_univ_three] using ((hterm_c 0).fun_add (hterm_c 1)).fun_add (hterm_c 2)
      exact hsum_c.neg
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ₀' derivFn hδ_pos
      hψ₀'_cont.continuousOn
      (fun t ht ↦ by
        dsimp only [derivFn]; split_ifs; exact (hψ₀'_deriv t ht).choose_spec.1)
    have hpos_d : 0 < derivFn c := by
      dsimp only [derivFn]; split_ifs; exact (hψ₀'_deriv c hc).choose_spec.2
    rw [sub_zero, eq_div_iff hδ_pos.ne'] at hslope
    nlinarith
  have hφ'_split : ∀ t : ℝ, φ' t = ψ₀' t + R_rest' t := by
    intro t
    simp only [φ', ψ₀', R_rest', hyperCurvatureExt_def, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have her : ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
          triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k =
        (∑ k : Fin 3, hyperScalingAngleExt (triEdge g₀ ltilde)
          (triVert g₀ (u₂ + t • d)) k * triVert g₀ d k) +
        ∑ f ∈ T.faces.attach.erase f₀_att, ∑ k : Fin 3,
          hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
            triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k :=
      (Finset.add_sum_erase T.faces.attach _ (Finset.mem_attach T.faces f₀_att)).symm
    have hvert_swap : ∑ i : V, ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        (if faceVerts f.1 (T.face_card f.1 f.2) k = i then
          hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k
        else 0) * d i =
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          hyperScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
            triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k := by
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [triVert_def]
    rw [hvert_swap, her]
    ring
  have hφ'_0_lt_1 : φ' 0 < φ' 1 := by
    have h0_lt_δ : φ' 0 < φ' δ := by
      rw [hφ'_split 0, hφ'_split δ]
      linarith [hR'_mono hδ_pos.le]
    exact lt_of_lt_of_le h0_lt_δ (hφ'_mono hδ_lt_one.le)
  have hu₂_pt : u₂ + (0 : ℝ) • d = u₂ := by simp
  have hu₁_pt : u₂ + (1 : ℝ) • d = u₁ := by simp [d]
  have hφ0 : φ' 0 = ∑ i : V, phCurvature T l₂ i * d i := by
    simp only [φ', hu₂_pt, hyperCurvatureExt_eq_phCurvature h₂]
  have hφ1 : φ' 1 = ∑ i : V, phCurvature T l₁ i * d i := by
    simp only [φ', hu₁_pt, hyperCurvatureExt_eq_phCurvature h₁]
  rw [hφ0, hφ1, ← sub_pos, ← Finset.sum_sub_distrib] at hφ'_0_lt_1
  simpa only [sub_mul, d, Pi.sub_apply] using hφ'_0_lt_1

/-- **Global Rigidity of Hyperbolic Vertex Scaling** (`arXiv:2204.08172v1`, Theorem 1.2,
hyperbolic case): on any closed connected triangulated surface `T`, if two hyperbolic vertex
scalings `l₁, l₂` of the same initial discrete metric `ltilde` (with conformal factors
`u₁, u₂ : V → ℝ`) have identical combinatorial curvatures `phCurvature T l₁ = phCurvature T l₂`,
then `u₁ = u₂`. -/
theorem hyperbolic_vertex_scaling_global_rigidity (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsHyperVertexScaling T ltilde l₁ u₁)
    (h₂ : IsHyperVertexScaling T ltilde l₂ u₂)
    (hK : phCurvature T l₁ = phCurvature T l₂) :
    u₁ = u₂ := by
  by_contra hne
  have hpos := hyperbolic_vertex_scaling_curvature_strictMono T h₁ h₂ hne
  simp only [hK, sub_self, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hpos

/-- Uniqueness of the scaled piecewise hyperbolic metric on `T.edges` under prescribed
combinatorial curvature. -/
theorem hyperbolic_vertex_scaling_metric_unique (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsHyperVertexScaling T ltilde l₁ u₁)
    (h₂ : IsHyperVertexScaling T ltilde l₂ u₂)
    (hK : phCurvature T l₁ = phCurvature T l₂) :
    ∀ e ∈ T.edges, l₁ e = l₂ e := by
  have hu : u₁ = u₂ := hyperbolic_vertex_scaling_global_rigidity T h₁ h₂ hK
  subst hu
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hs1 := h₁.2.2 i j he
    have hs2 := h₂.2.2 i j he
    have hsinh : Real.sinh (l₁ s(i, j) / 2) = Real.sinh (l₂ s(i, j) / 2) := hs1.trans hs2.symm
    linarith [Real.sinh_injective hsinh]

/-- Non-degenerate intended-domain witness on `tetrahedronSurface` confirming that all hypotheses
of `hyperbolic_vertex_scaling_global_rigidity` are jointly satisfiable on a non-constant
hyperbolic vertex scaling. -/
theorem hyperbolic_vertex_scaling_global_rigidity_witness :
    let ltilde : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let u := tetrahedronScaleFactor
    let l := hyperScaleEdge ltilde u
    IsHyperVertexScaling tetrahedronSurface ltilde l u ∧
      phCurvature tetrahedronSurface l = phCurvature tetrahedronSurface l ∧
      u 0 ≠ u 1 := by
  refine ⟨isHyperVertexScaling_tetrahedron_witness, rfl, ?_⟩
  exact ne_of_eq_of_ne tetrahedronScaleFactor_zero
    (by rw [tetrahedronScaleFactor_ne_zero (by decide)]; norm_num)

end SurfaceHyperbolicRigidity

end Papers.arxiv_2204_08172
