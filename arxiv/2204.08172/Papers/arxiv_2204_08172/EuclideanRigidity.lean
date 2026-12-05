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
public import Papers.arxiv_2204_08172.EuclideanAdmissible
public import Papers.arxiv_2204_08172.EuclideanJacobian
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
# Global Rigidity of Euclidean Vertex Scaling on Polyhedral Surfaces

This module formalizes Section 5 (lines 692–705) and Theorem 1.2 (Euclidean case) of Xu and
Zheng, *A new proof for global rigidity of vertex scaling on polyhedral surfaces*
(`arXiv:2204.08172v1`), establishing the global rigidity of piecewise linear (PL) vertex scaling
without 3-dimensional ideal hyperbolic tetrahedron volumes:
1. Closedness of the inner-angle differential `1`-form $\alpha_i\,du_i + \alpha_j\,du_j +
   \alpha_k\,du_k$ on $\Omega^E_{ijk}(\widetilde{l})$ and local concavity of its line-integral
   potential $F^E_{ijk}$.
2. Global $C^1$-smooth concave extension $\widetilde{F}^E_{ijk} : \mathbb{R}^3 \to \mathbb{R}$ via
   Luo's extension theorem across the real-analytic boundary submanifolds $\partial V_\alpha$, with
   gradient $(\widetilde{\alpha}_i, \widetilde{\alpha}_j, \widetilde{\alpha}_k)$ and uniform-shift
   equivariance $\widetilde{F}^E_{ijk}(u_i + t, u_j + t, u_k + t) =
   \widetilde{F}^E_{ijk}(u_i, u_j, u_k) + t\pi$.
3. Global $C^1$-smooth convex surface energy
   $\widetilde{F}^E(u) = -\sum_{\triangle v_i v_j v_k \in F} \widetilde{F}^E_{ijk}(u_i, u_j, u_k) +
   2\pi \sum_{v \in V} u_v$ on $\mathbb{R}^V$ with gradient $\nabla \widetilde{F}^E =
   \widetilde{K}^E$, shift equivariance
   $\widetilde{F}^E(u + t\mathbf{1}) = \widetilde{F}^E(u) + 2\pi \chi(M) t$, and strict convexity
   modulo global constant shifts $\mathbb{R}\mathbf{1}$ on the globally admissible locus.
4. Global rigidity: on any closed connected triangulated surface $(M, \mathcal{T})$, a Euclidean
   discrete conformal factor is uniquely determined by its combinatorial curvature $K^E$ up to a
   global constant vector $t(1, 1, \dots, 1)$ ($t \in \mathbb{R}$), and the resulting PL metric is
   determined up to global homothety.

## Main declarations

* `Papers.arxiv_2204_08172.euclidScalingAngle`,
  `Papers.arxiv_2204_08172.isClosedContinuous1Form_euclidScalingAngle`,
  `Papers.arxiv_2204_08172.euclidTriExtPotential`,
  `Papers.arxiv_2204_08172.concaveOn_euclidTriExtPotential`,
  `Papers.arxiv_2204_08172.contDiffOn_euclidTriExtPotential`,
  `Papers.arxiv_2204_08172.hasFDerivAt_euclidTriExtPotential`,
  `Papers.arxiv_2204_08172.euclidTriExtPotential_add_const`: closedness of the Euclidean angle
  `1`-form, $C^1$-smooth global concave extension $\widetilde{F}^E_{ijk}$ on $\mathbb{R}^3$, and
  uniform-shift equivariance $+ t\pi$.
* `Papers.arxiv_2204_08172.euclidSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.euclidCurvatureExt`,
  `Papers.arxiv_2204_08172.convexOn_euclidSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.contDiffOn_euclidSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.hasFDerivAt_euclidSurfaceExtEnergy`,
  `Papers.arxiv_2204_08172.euclidCurvatureExt_eq_plCurvature`,
  `Papers.arxiv_2204_08172.euclidSurfaceExtEnergy_add_const`: global $C^1$-smooth convex surface
  energy $\widetilde{F}^E$, extended combinatorial curvature $\widetilde{K}^E$, agreement with
  `plCurvature`, and Euler-characteristic shift law.
* `Papers.arxiv_2204_08172.euclidean_vertex_scaling_curvature_strictMono`,
  `Papers.arxiv_2204_08172.euclidean_vertex_scaling_global_rigidity`,
  `Papers.arxiv_2204_08172.euclidean_vertex_scaling_metric_unique_up_to_homothety`: strict
  monotonicity modulo constants and global rigidity of Euclidean vertex scaling.
* `Papers.arxiv_2204_08172.euclidean_vertex_scaling_global_rigidity_witness`: non-degenerate
  intended-domain witness on `tetrahedronSurface` confirming joint satisfiability of all
  hypotheses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.08172v1`), Section 1
(Theorem , lines 91–93) and Section 5 (, lines 692–705):
* Single-triangle local potential $F_{ijk}$, shift identity
  $F_{ijk}(u_i + t, u_j + t, u_k + t) = F_{ijk}(u_i, u_j, u_k) + t\pi$, and extended potential
  $\widetilde{F}_{ijk}$ (`main.tex:692-702`): `isClosedContinuous1Form_euclidScalingAngle`,
  `euclidTriExtPotential`, `concaveOn_euclidTriExtPotential`, `contDiffOn_euclidTriExtPotential`,
  `hasFDerivAt_euclidTriExtPotential`, `euclidTriExtPotential_add_const`.
* Global surface energy $\widetilde{F}^E$ and global rigidity of Euclidean vertex scaling
  (`main.tex:91-93`, `703-704`): `euclidSurfaceExtEnergy`, `euclidCurvatureExt`,
  `convexOn_euclidSurfaceExtEnergy`, `contDiffOn_euclidSurfaceExtEnergy`,
  `hasFDerivAt_euclidSurfaceExtEnergy`, `euclidCurvatureExt_eq_plCurvature`,
  `euclidSurfaceExtEnergy_add_const`, `euclidean_vertex_scaling_curvature_strictMono`,
  `euclidean_vertex_scaling_global_rigidity`,
  `euclidean_vertex_scaling_metric_unique_up_to_homothety`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Convex Set Filter
open scoped Topology Matrix

/-! ### 1. Single-Triangle Euclidean Angle `1`-Form and Global `C¹` Concave Extension -/

section SingleTriangleEuclideanPotential

/-- Euclidean interior angle vector $(\alpha_0, \alpha_1, \alpha_2)$ as a function of vertex
conformal factors `u : Fin 3 → ℝ` for initial edge lengths `ltilde : Fin 3 → ℝ`. -/
noncomputable def euclidScalingAngle (ltilde u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i

lemma euclidScalingAngle_def (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    euclidScalingAngle ltilde u i = euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u i := rfl

private lemma euclidAdmissibleSpace_eq_triAdm {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    euclidAdmissibleSpace ltilde =
      {u | IsEuclidTriAdmissible (fun _ ↦ 0) (euclidScalingEtaVec ltilde) u} := by
  ext u; exact mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl

/-- On `euclidAdmissibleSpace ltilde`, `euclidScalingAngle ltilde` is `C¹`-smooth. -/
theorem contDiffOn_euclidScalingAngle {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContDiffOn ℝ 1 (euclidScalingAngle ltilde) (euclidAdmissibleSpace ltilde) := by
  rw [euclidAdmissibleSpace_eq_triAdm hl]
  exact contDiffOn_euclidAngle (fun _ ↦ 0) (euclidScalingEtaVec ltilde)

/-- The Euclidean angle `1`-form $\alpha_0\,du_0 + \alpha_1\,du_1 + \alpha_2\,du_2$ is closed and
continuous on `euclidAdmissibleSpace ltilde`. -/
theorem isClosedContinuous1Form_euclidScalingAngle {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    IsClosedContinuous1Form (euclidAdmissibleSpace ltilde) (euclidScalingAngle ltilde) := by
  refine isClosedContinuous1Form_of_contDiffOn_of_symm (isOpen_euclidAdmissibleSpace ltilde)
    (contDiffOn_euclidScalingAngle hl) fun z hz i j ↦ ?_
  have hz_adm : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) z :=
    (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl).mp hz
  have hpi : ∀ a b : Fin 3,
      fderiv ℝ (euclidScalingAngle ltilde) z (Pi.single b 1) a =
        euclidScalingJacobian ltilde z a b := fun a b ↦ by
    have hda : DifferentiableAt ℝ (euclidScalingAngle ltilde) z :=
      ((contDiffOn_euclidScalingAngle hl).differentiableOn one_ne_zero z hz).differentiableAt
        ((isOpen_euclidAdmissibleSpace ltilde).mem_nhds hz)
    have hproj : HasFDerivAt (fun v ↦ euclidScalingAngle ltilde v a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
          (fderiv ℝ (euclidScalingAngle ltilde) z)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt.comp z
        hda.hasFDerivAt
    rw [euclidScalingJacobian_apply_eq_fderiv_euclidAngle hl z a b]
    simp only [euclidScalingAngle_def, euclidScalingEtaVec_def] at hproj
    rw [hproj.fderiv]
    rfl
  rw [hpi i j, hpi j i]
  exact congrFun (congrFun (euclidScalingJacobian_isSymm hl hz_adm) j) i

private lemma antitoneOn_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, ∃ f', HasDerivAt f f' t ∧ f' ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · let d : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo a b then (hf_deriv t ht).choose else 0
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f d hlt
      (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht ↦ by
        have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
        dsimp only [d]; split_ifs; exact (hf_deriv t ht').choose_spec.1)
    have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hnonpos : d c ≤ 0 := by
      dsimp only [d]; split_ifs; exact (hf_deriv c hc').choose_spec.2
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    nlinarith

private lemma concaveOn_Icc_of_antitoneOn_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_deriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf'_anti : AntitoneOn f' (Icc a b)) :
    ConcaveOn ℝ (Icc a b) f := by
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp only [smul_eq_mul]
    calc u * f x + v * f x = (u + v) * f x := by ring
      _ = 1 * f x := by rw [huv]
      _ = f x := one_mul _
      _ ≤ f x := le_rfl
      _ = f (1 * x) := by rw [one_mul]
      _ = f ((u + v) * x) := by rw [huv]
      _ = f (u * x + v * x) := by ring_nf
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_add] at huv; subst huv; simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [add_zero] at huv; subst huv; simp
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hux : u * x + v * y ∈ Icc a b := convex_Icc a b hx hy hu hv huv
    have hsub1 : (u * x + v * y) - x = v * (y - x) := by
      calc (u * x + v * y) - x = (u + v - 1) * x + v * (y - x) := by ring
        _ = v * (y - x) := by rw [huv]; ring
    have hsub2 : y - (u * x + v * y) = u * (y - x) := by
      calc y - (u * x + v * y) = (1 - (u + v)) * y + u * (y - x) := by ring
        _ = u * (y - x) := by rw [huv]; ring
    have hlt1 : x < u * x + v * y := by
      have : 0 < v * (y - x) := mul_pos hv_pos (sub_pos.mpr hlt)
      linarith
    have hlt2 : u * x + v * y < y := by
      have : 0 < u * (y - x) := mul_pos hu_pos (sub_pos.mpr hlt)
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
    have hfc : f' c₂ ≤ f' c₁ := hf'_anti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le
    have heq1 : f (u * x + v * y) - f x = f' c₁ * (v * (y - x)) := by
      calc f (u * x + v * y) - f x = f' c₁ * (u * x + v * y - x) :=
            (div_eq_iff (sub_ne_zero.mpr hlt1.ne')).mp hs₁.symm
        _ = f' c₁ * (v * (y - x)) := by rw [hsub1]
    have heq2 : f y - f (u * x + v * y) = f' c₂ * (u * (y - x)) := by
      calc f y - f (u * x + v * y) = f' c₂ * (y - (u * x + v * y)) :=
            (div_eq_iff (sub_ne_zero.mpr hlt2.ne')).mp hs₂.symm
        _ = f' c₂ * (u * (y - x)) := by rw [hsub2]
    have hnonneg : 0 ≤ u * v * (y - x) * (f' c₁ - f' c₂) := by
      have : 0 ≤ y - x := (sub_pos.mpr hlt).le
      have : 0 ≤ f' c₁ - f' c₂ := sub_nonneg.mpr hfc
      positivity
    simp only [smul_eq_mul]
    nlinarith [show f (u * x + v * y) - (u * f x + v * f y) =
      u * (f (u * x + v * y) - f x) - v * (f y - f (u * x + v * y)) by
        calc f (u * x + v * y) - (u * f x + v * f y)
            = (u + v) * f (u * x + v * y) - (u * f x + v * f y) := by rw [huv, one_mul]
          _ = u * (f (u * x + v * y) - f x) - v * (f y - f (u * x + v * y)) := by ring]
  · have huy : u * x + v * y ∈ Icc a b := convex_Icc a b hx hy hu hv huv
    have hsub1 : (u * x + v * y) - y = u * (x - y) := by
      calc (u * x + v * y) - y = (u + v - 1) * y + u * (x - y) := by ring
        _ = u * (x - y) := by rw [huv]; ring
    have hsub2 : x - (u * x + v * y) = v * (x - y) := by
      calc x - (u * x + v * y) = (1 - (u + v)) * x + v * (x - y) := by ring
        _ = v * (x - y) := by rw [huv]; ring
    have hlt1 : y < u * x + v * y := by
      have : 0 < u * (x - y) := mul_pos hu_pos (sub_pos.mpr hgt)
      linarith
    have hlt2 : u * x + v * y < x := by
      have : 0 < v * (x - y) := mul_pos hv_pos (sub_pos.mpr hgt)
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
    have hfc : f' c₂ ≤ f' c₁ := hf'_anti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le
    have heq1 : f (u * x + v * y) - f y = f' c₁ * (u * (x - y)) := by
      calc f (u * x + v * y) - f y = f' c₁ * (u * x + v * y - y) :=
            (div_eq_iff (sub_ne_zero.mpr hlt1.ne')).mp hs₁.symm
        _ = f' c₁ * (u * (x - y)) := by rw [hsub1]
    have heq2 : f x - f (u * x + v * y) = f' c₂ * (v * (x - y)) := by
      calc f x - f (u * x + v * y) = f' c₂ * (x - (u * x + v * y)) :=
            (div_eq_iff (sub_ne_zero.mpr hlt2.ne')).mp hs₂.symm
        _ = f' c₂ * (v * (x - y)) := by rw [hsub2]
    have hnonneg : 0 ≤ u * v * (x - y) * (f' c₁ - f' c₂) := by
      have : 0 ≤ x - y := (sub_pos.mpr hgt).le
      have : 0 ≤ f' c₁ - f' c₂ := sub_nonneg.mpr hfc
      positivity
    simp only [smul_eq_mul]
    nlinarith [show f (u * x + v * y) - (u * f x + v * f y) =
      v * (f (u * x + v * y) - f y) - u * (f x - f (u * x + v * y)) by
        calc f (u * x + v * y) - (u * f x + v * f y)
            = (u + v) * f (u * x + v * y) - (u * f x + v * f y) := by rw [huv, one_mul]
          _ = v * (f (u * x + v * y) - f y) - u * (f x - f (u * x + v * y)) := by ring]

private lemma concaveOn_euclidTriLocal_ball {ltilde p : Fin 3 → ℝ} {r : ℝ}
    (hl : ∀ k, 0 < ltilde k) (hr : 0 < r) (hball : Metric.ball p r ⊆ euclidAdmissibleSpace ltilde) :
    ConcaveOn ℝ (Metric.ball p r) (lineIntegral1Form (euclidScalingAngle ltilde) p) := by
  have hprim := exists_hasFDerivAt_ball_of_isClosedContinuous1Form
    (isClosedContinuous1Form_euclidScalingAngle hl) hr hball
  refine ⟨convex_ball p r, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let w : Fin 3 → ℝ := y - x
  let g : ℝ → ℝ := fun t ↦ lineIntegral1Form (euclidScalingAngle ltilde) p (x + t • w)
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, euclidScalingAngle ltilde (x + t • w) i * w i
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ Metric.ball p r := fun t ht ↦
    (show (1 - t) • x + t • y = x + t • w by simp only [w]; module) ▸
      (convex_ball p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
      (((hasDerivAt_id' t).smul_const w).const_add x).congr_deriv (one_smul _ _)
    exact ((hprim (x + t • w) (hseg_ball t ht)).comp_hasDerivAt t hline).congr_deriv
      (oneFormCLM_apply _ _ _)
  have hg'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ d, HasDerivAt g' d t ∧ d ≤ 0 := fun t ht ↦ by
    have hxt_adm : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) (x + t • w) :=
      (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible hl).mp
        (hball (hseg_ball t (Ioo_subset_Icc_self ht)))
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
      (((hasDerivAt_id' t).smul_const w).const_add x).congr_deriv (one_smul _ _)
    have hterm : ∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ euclidScalingAngle ltilde (x + s • w) i * w i)
        ((∑ j : Fin 3, euclidScalingJacobian ltilde (x + t • w) i j * w j) * w i) t := by
      intro i
      have hfd := hasFDerivAt_euclidLengthAngle_euclidScalingEdgeLenOf hl hxt_adm i
      have hfun : (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i) =
          (fun v ↦ euclidScalingAngle ltilde v i) :=
        funext fun v ↦ euclidLengthAngle_euclidScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i
      rw [hfun] at hfd
      refine ((hfd.comp_hasDerivAt t hline).mul_const (w i)).congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine ⟨∑ i : Fin 3, (∑ j : Fin 3, euclidScalingJacobian ltilde (x + t • w) i j * w j) * w i,
      HasDerivAt.fun_sum fun i _ ↦ hterm i, ?_⟩
    have hquad : ∑ i : Fin 3,
        (∑ j : Fin 3, euclidScalingJacobian ltilde (x + t • w) i j * w j) * w i =
        dotProduct w (euclidScalingJacobian ltilde (x + t • w) *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hquad]
    exact euclidScalingJacobian_quadForm_nonpos hl hxt_adm w
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp_continuousOn ((contDiffOn_euclidScalingAngle hl).continuousOn.comp
        (by fun_prop : Continuous fun s : ℝ ↦ x + s • w).continuousOn
        fun s hs ↦ hball (hseg_ball s hs)))).mul continuousOn_const
  have hg'_anti : AntitoneOn g' (Icc 0 1) := antitoneOn_of_hasDerivAt_nonpos hg'_cont hg'_deriv
  have hg_conc : ConcaveOn ℝ (Icc 0 1) g := concaveOn_Icc_of_antitoneOn_deriv hg_deriv hg'_anti
  have hconc_pt :=
    hg_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hpt : (a • (0 : ℝ) + b • (1 : ℝ)) = b := by simp
  have hx_pt : x + b • w = a • x + b • y := by
    simp only [w]
    calc x + b • (y - x) = (1 - b) • x + b • y := by module
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
  have hy_pt : x + (1 : ℝ) • w = y := by simp [w]
  have hx0_pt : x + (0 : ℝ) • w = x := by simp
  simpa only [g, hpt, hx_pt, hy_pt, hx0_pt] using hconc_pt

/-- Chosen admissible basepoint in `euclidAdmissibleSpace ltilde`. -/
noncomputable def euclidTriBasepoint {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    Fin 3 → ℝ :=
  (euclidAdmissibleSpace_nonempty hl).choose

/-- Globally extended single-triangle Euclidean potential
$\widetilde{F}^E_{ijk} : \mathbb{R}^3 \to \mathbb{R}$ defined as the radial line integral of the
continuously extended Euclidean interior angles $\widetilde{\alpha}_i$. -/
noncomputable def euclidTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) : ℝ :=
  lineIntegral1Form (euclidScalingAngleExt ltilde) (euclidTriBasepoint hl) u

lemma euclidTriExtPotential_def {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) :
    euclidTriExtPotential hl u =
      lineIntegral1Form (euclidScalingAngleExt ltilde) (euclidTriBasepoint hl) u := rfl

private lemma isAnalyticSubmanifold_frontier_euclidAdmissibleSpace {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hne : (frontier (euclidAdmissibleSpace ltilde) ∩ Set.univ).Nonempty) :
    TauCeti.IsAnalyticSubmanifold (3 - 1)
      (frontier (euclidAdmissibleSpace ltilde) ∩ Set.univ) := by
  refine TauCeti.isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold hne fun x hx ↦ ?_
  have hfr_eq : frontier (euclidAdmissibleSpace ltilde) =
      frontier (⋃ q : Fin 3, euclidDegenRegionV ltilde q) := by
    rw [← frontier_compl, compl_euclidAdmissibleSpace_eq_iUnion]
  have hx_fr : x ∈ frontier (⋃ q : Fin 3, euclidDegenRegionV ltilde q) := hfr_eq ▸ hx.1
  have hx_mem : x ∈ ⋃ q : Fin 3, euclidDegenRegionV ltilde q := by
    have hcl : IsClosed (⋃ q : Fin 3, euclidDegenRegionV ltilde q) :=
      isClosed_iUnion_of_finite fun q ↦ isClosed_euclidDegenRegionV ltilde q
    rw [hcl.frontier_eq] at hx_fr
    exact hx_fr.1
  rw [Set.mem_iUnion] at hx_mem
  obtain ⟨q, hxq⟩ := hx_mem
  let U : Set (Fin 3 → ℝ) :=
    (⋃ r ∈ ({r : Fin 3 | r ≠ q} : Finset (Fin 3)), euclidDegenRegionV ltilde r)ᶜ
  have hU_open : IsOpen U :=
    (isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_euclidDegenRegionV ltilde r).isOpen_compl
  have hxU : x ∈ U := by
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨r, hr_ne, hxr⟩ := hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_ne
    exact Set.disjoint_left.mp (euclidDegenRegionV_pairwise_disjoint hl hr_ne) hxr hxq
  have hinter_eq : (⋃ r : Fin 3, euclidDegenRegionV ltilde r) ∩ U =
      euclidDegenRegionV ltilde q ∩ U := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨r, hzr⟩, hzU⟩ ↦ ⟨?_, hzU⟩, fun ⟨hzq, hzU⟩ ↦ ⟨⟨q, hzq⟩, hzU⟩⟩
    by_cases hrq : r = q
    · exact hrq ▸ hzr
    · exfalso; exact hzU (Set.mem_iUnion₂.mpr ⟨r, by simp [hrq], hzr⟩)
  have hfr_inter : (frontier (euclidAdmissibleSpace ltilde) ∩ Set.univ) ∩ U =
      frontier (euclidDegenRegionV ltilde q) ∩ U := by
    rw [inter_univ, hfr_eq]
    have hcl_all : IsClosed (⋃ r : Fin 3, euclidDegenRegionV ltilde r) :=
      isClosed_iUnion_of_finite fun r ↦ isClosed_euclidDegenRegionV ltilde r
    have hcl_q : IsClosed (euclidDegenRegionV ltilde q) := isClosed_euclidDegenRegionV ltilde q
    rw [hcl_all.frontier_eq, hcl_q.frontier_eq]
    have hint_open : interior (⋃ r : Fin 3, euclidDegenRegionV ltilde r) ∩ U =
        interior (euclidDegenRegionV ltilde q) ∩ U := by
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
  exact (isAnalyticSubmanifold_frontier_euclidDegenRegionV hl q).inter hU_open
    (hfr_inter ▸ ⟨x, hx, hxU⟩)

private theorem euclidTriExtPotential_spec {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ConcaveOn ℝ Set.univ (euclidTriExtPotential hl) ∧
      ContDiffOn ℝ 1 (euclidTriExtPotential hl) Set.univ ∧
      ∀ u : Fin 3 → ℝ, HasFDerivAt (euclidTriExtPotential hl)
        (oneFormCLM (euclidScalingAngleExt ltilde) u) u := by
  have hres := luo_concave_extension_analytic isOpen_univ convex_univ
    (subset_univ (euclidAdmissibleSpace ltilde)) (isOpen_euclidAdmissibleSpace ltilde)
    (isAnalyticSubmanifold_frontier_euclidAdmissibleSpace hl)
    (isClosedContinuous1Form_euclidScalingAngle hl)
    (fun p hp ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_euclidAdmissibleSpace ltilde) p hp
      exact ⟨Metric.ball p r, hball, Metric.isOpen_ball, convex_ball p r, Metric.mem_ball_self hr,
        concaveOn_euclidTriLocal_ball hl hr hball⟩)
    ((isContinuous1Form_def _ _).mpr fun i ↦ (continuous_euclidScalingAngleExt hl i).continuousOn)
    (fun x hx ↦ funext fun i ↦ euclidScalingAngleExt_of_mem_admissible hx i)
    (fun x hx y hy ↦ by
      have hx_compl : x ∈ (euclidAdmissibleSpace ltilde)ᶜ := hx.2
      rw [compl_euclidAdmissibleSpace_eq_iUnion, Set.mem_iUnion] at hx_compl
      obtain ⟨q, hxq⟩ := hx_compl
      have hy_compl : y ∈ Set.univ \ euclidAdmissibleSpace ltilde :=
        connectedComponentIn_subset _ x hy
      have hy_union : y ∈ ⋃ r : Fin 3, euclidDegenRegionV ltilde r := by
        have hy_c : y ∈ (euclidAdmissibleSpace ltilde)ᶜ := hy_compl.2
        rwa [compl_euclidAdmissibleSpace_eq_iUnion] at hy_c
      rw [Set.mem_iUnion] at hy_union
      obtain ⟨r, hyr⟩ := hy_union
      have hqr : r = q := by
        by_contra hne
        have hcov : connectedComponentIn (Set.univ \ euclidAdmissibleSpace ltilde) x ⊆
            (⋃ s ∈ ({s : Fin 3 | s ≠ q} : Finset (Fin 3)), euclidDegenRegionV ltilde s)ᶜ ∪
              (euclidDegenRegionV ltilde q)ᶜ := by
          intro z hz
          by_cases hzq : z ∈ euclidDegenRegionV ltilde q
          · refine Or.inl fun hmem ↦ ?_
            rw [Set.mem_iUnion₂] at hmem
            obtain ⟨s, hs_ne, hzs⟩ := hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_ne
            exact Set.disjoint_left.mp (euclidDegenRegionV_pairwise_disjoint hl hs_ne) hzs hzq
          · exact Or.inr hzq
        obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn _ _
          (isClosed_iUnion_of_finite fun s ↦ isClosed_iUnion_of_finite fun _ ↦
            isClosed_euclidDegenRegionV ltilde s).isOpen_compl
          (isClosed_euclidDegenRegionV ltilde q).isOpen_compl
          hcov
          ⟨x, mem_connectedComponentIn hx, fun hmem ↦ by
            rw [Set.mem_iUnion₂] at hmem
            obtain ⟨s, hs_ne, hxs⟩ := hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_ne
            exact Set.disjoint_left.mp (euclidDegenRegionV_pairwise_disjoint hl hs_ne) hxs hxq⟩
          ⟨y, hy, fun hyq ↦ Set.disjoint_left.mp
            (euclidDegenRegionV_pairwise_disjoint hl hne) hyr hyq⟩
        have hz_compl : z ∈ (euclidAdmissibleSpace ltilde)ᶜ :=
          (connectedComponentIn_subset _ x hz).2
        rw [compl_euclidAdmissibleSpace_eq_iUnion, Set.mem_iUnion] at hz_compl
        obtain ⟨s, hzs⟩ := hz_compl
        by_cases hsq : s = q
        · exact hz2 (hsq ▸ hzs)
        · exact hz1 (Set.mem_iUnion₂.mpr ⟨s, by simp [hsq], hzs⟩)
      subst hqr
      ext i
      by_cases hiq : i = r
      · subst hiq
        rw [euclidScalingAngleExt_of_mem_degenRegionV hyr,
          euclidScalingAngleExt_of_mem_degenRegionV hxq]
      · rw [euclidScalingAngleExt_of_mem_degenRegionV_of_ne hl hyr hiq,
          euclidScalingAngleExt_of_mem_degenRegionV_of_ne hl hxq hiq])
    (mem_univ (euclidTriBasepoint hl))
  exact ⟨hres.1, hres.2.1, fun u ↦ hres.2.2.1 u (mem_univ u)⟩

/-- $\widetilde{F}^E_{ijk}$ is globally concave on $\mathbb{R}^3$. -/
theorem concaveOn_euclidTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ConcaveOn ℝ Set.univ (euclidTriExtPotential hl) :=
  (euclidTriExtPotential_spec hl).1

/-- $\widetilde{F}^E_{ijk}$ is $C^1$-smooth on $\mathbb{R}^3$. -/
theorem contDiffOn_euclidTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    ContDiffOn ℝ 1 (euclidTriExtPotential hl) Set.univ :=
  (euclidTriExtPotential_spec hl).2.1

/-- The gradient of $\widetilde{F}^E_{ijk}$ at every $u \in \mathbb{R}^3$ is the extended
Euclidean angle `1`-form $(\widetilde{\alpha}_0(u), \widetilde{\alpha}_1(u),
\widetilde{\alpha}_2(u))$. -/
theorem hasFDerivAt_euclidTriExtPotential {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) :
    HasFDerivAt (euclidTriExtPotential hl) (oneFormCLM (euclidScalingAngleExt ltilde) u) u :=
  (euclidTriExtPotential_spec hl).2.2 u

/-- **Uniform-shift equivariance** (`arXiv:2204.08172v1`, Section 5, line 695):
$\widetilde{F}^E_{ijk}(u_i + t, u_j + t, u_k + t) = \widetilde{F}^E_{ijk}(u_i, u_j, u_k) + t\pi$. -/
theorem euclidTriExtPotential_add_const {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) (t : ℝ) :
    euclidTriExtPotential hl (fun i ↦ u i + t) = euclidTriExtPotential hl u + t * Real.pi := by
  let ψ : ℝ → ℝ := fun s ↦ euclidTriExtPotential hl (fun i ↦ u i + s) - s * Real.pi
  have hderiv : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ (fun i : Fin 3 ↦ u i + r)) (fun _ ↦ 1) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ u + r • (fun _ : Fin 3 ↦ (1 : ℝ))) (fun _ ↦ 1) s :=
        (((hasDerivAt_id' s).smul_const (fun _ : Fin 3 ↦ (1 : ℝ))).const_add u).congr_deriv
          (one_smul _ _)
      convert h1 using 1
      ext r i; simp
    have h1 := (hasFDerivAt_euclidTriExtPotential hl (fun i ↦ u i + s)).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun r : ℝ ↦ r * Real.pi) Real.pi s :=
      (hasDerivAt_id' s).mul_const Real.pi |>.congr_deriv (one_mul _)
    refine (h1.sub h2).congr_deriv ?_
    simp only [oneFormCLM_apply, mul_one, euclidScalingAngleExt_sum_eq_pi hl, sub_self]
  have hconst : ψ t = ψ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [ψ, add_zero, zero_mul, sub_zero] at hconst
  linarith

end SingleTriangleEuclideanPotential

/-! ### 2. Global Euclidean Surface Energy and Global Rigidity -/

private noncomputable def euclidTriVertCLM {V : Type*} (g : Fin 3 ↪ V) :
    (V → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin 3 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (g k)

@[simp]
private lemma euclidTriVertCLM_apply {V : Type*} (g : Fin 3 ↪ V) (u : V → ℝ) :
    euclidTriVertCLM g u = triVert g u := rfl

private lemma euclidConvexOn_finsetSum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab

section SurfaceEuclideanRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma face_euclid_ltilde_pos {T : TriangulatedSurface V} {ltilde : Sym2 V → ℝ}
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

/-- Extended combinatorial Euclidean curvature
$\widetilde{K}^E_i(u) = 2\pi - \sum_{\triangle v_i v_j v_k \in F} \widetilde{\alpha}_i(u)$ at
vertex `i : V`. -/
noncomputable def euclidCurvatureExt (T : TriangulatedSurface V) (ltilde : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  2 * Real.pi -
    ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
      if faceVerts f.1 (T.face_card f.1 f.2) k = i then
        euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
      else 0

lemma euclidCurvatureExt_def (T : TriangulatedSurface V) (ltilde : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    euclidCurvatureExt T ltilde u i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 := rfl

/-- On any admissible Euclidean vertex scaling `IsEuclidVertexScaling T ltilde l u`, the extended
curvature `euclidCurvatureExt T ltilde u` equals `plCurvature T l`. -/
theorem euclidCurvatureExt_eq_plCurvature {T : TriangulatedSurface V}
    {ltilde l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T ltilde l u) :
    euclidCurvatureExt T ltilde u = plCurvature T l := by
  ext i
  rw [euclidCurvatureExt_def, h.plCurvature_eq i]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hki
  · have hadm := h.isEuclidTriAdmissible f.2 _ (image_faceVerts f.1 (T.face_card f.1 f.2))
    have hmem : triVert (faceVerts f.1 (T.face_card f.1 f.2)) u ∈
        euclidAdmissibleSpace (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde) :=
      (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible
        (face_euclid_ltilde_pos h.1.isEdgePositive f)).mpr hadm
    exact euclidScalingAngleExt_of_mem_admissible hmem k
  · rfl

/-- Extended global Euclidean surface energy
$\widetilde{F}^E(u) = -\sum_{\triangle v_i v_j v_k \in F} \widetilde{F}^E_{ijk}(u_i, u_j, u_k) +
2\pi \sum_{v \in V} u_v$ on `V → ℝ`. -/
noncomputable def euclidSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (u : V → ℝ) : ℝ :=
  -∑ f ∈ T.faces.attach,
    euclidTriExtPotential (face_euclid_ltilde_pos hl f)
      (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) +
    2 * Real.pi * ∑ v : V, u v

/-- $\widetilde{F}^E$ is globally convex on $\mathbb{R}^V$. -/
theorem convexOn_euclidSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) :
    ConvexOn ℝ Set.univ (euclidSurfaceExtEnergy T hl) := by
  have hfaces : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        -euclidTriExtPotential (face_euclid_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) := by
    refine euclidConvexOn_finsetSum fun f _ ↦ ?_
    let g := faceVerts f.1 (T.face_card f.1 f.2)
    have hcomp : ConcaveOn ℝ Set.univ
        (fun u : V → ℝ ↦ euclidTriExtPotential (face_euclid_ltilde_pos hl f) (triVert g u)) :=
      (concaveOn_euclidTriExtPotential (face_euclid_ltilde_pos hl f)).comp_linearMap
        (euclidTriVertCLM g).toLinearMap
    exact hcomp.neg
  have hlin : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) := by
    let L : (V → ℝ) →L[ℝ] ℝ :=
      (2 * Real.pi) • ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    have heq : (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) = L := by ext u; simp [L]
    rw [heq]; exact L.toLinearMap.convexOn convex_univ
  have heq_tot : euclidSurfaceExtEnergy T hl =
      (fun u : V → ℝ ↦ ∑ f ∈ T.faces.attach,
        -euclidTriExtPotential (face_euclid_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) +
      (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) := by
    ext u; simp [euclidSurfaceExtEnergy, Finset.sum_neg_distrib]
  rw [heq_tot]
  exact hfaces.add hlin

/-- $\widetilde{F}^E$ is $C^1$-smooth on $\mathbb{R}^V$. -/
theorem contDiffOn_euclidSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) :
    ContDiffOn ℝ 1 (euclidSurfaceExtEnergy T hl) Set.univ := by
  have hfaces : ContDiffOn ℝ 1 (fun u : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        euclidTriExtPotential (face_euclid_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) Set.univ :=
    ContDiffOn.sum fun f _ ↦
      (contDiffOn_euclidTriExtPotential (face_euclid_ltilde_pos hl f)).comp
        (euclidTriVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).contDiff.contDiffOn
        (fun _ _ ↦ mem_univ _)
  have hlin : ContDiffOn ℝ 1 (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) Set.univ := by
    let L : (V → ℝ) →L[ℝ] ℝ :=
      (2 * Real.pi) • ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    have heq : (fun u : V → ℝ ↦ 2 * Real.pi * ∑ v : V, u v) = L := by ext u; simp [L]
    rw [heq]; exact L.contDiff.contDiffOn
  exact hfaces.neg.add hlin

/-- The gradient of $\widetilde{F}^E$ at every $u \in \mathbb{R}^V$ is the extended Euclidean
curvature covector $w \mapsto \sum_{i \in V} \widetilde{K}^E_i(u) w_i$. -/
theorem hasFDerivAt_euclidSurfaceExtEnergy (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (u : V → ℝ) :
    HasFDerivAt (euclidSurfaceExtEnergy T hl)
      (∑ i : V, euclidCurvatureExt T ltilde u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) u := by
  let projV : V → (V → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hfaces : HasFDerivAt (fun x : V → ℝ ↦
      ∑ f ∈ T.faces.attach,
        euclidTriExtPotential (face_euclid_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) x))
      (∑ f ∈ T.faces.attach,
        (oneFormCLM (euclidScalingAngleExt
          (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde))
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)).comp
          (euclidTriVertCLM (faceVerts f.1 (T.face_card f.1 f.2)))) u :=
    HasFDerivAt.fun_sum fun f _ ↦
      (hasFDerivAt_euclidTriExtPotential (face_euclid_ltilde_pos hl f) _).comp u
        (euclidTriVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).hasFDerivAt
  let Llin : (V → ℝ) →L[ℝ] ℝ := (2 * Real.pi) • ∑ i : V, projV i
  have hlin : HasFDerivAt (fun x : V → ℝ ↦ 2 * Real.pi * ∑ i : V, x i) Llin u := by
    have heq : (fun x : V → ℝ ↦ 2 * Real.pi * ∑ i : V, x i) = Llin := by ext x; simp [Llin, projV]
    rw [heq]; exact Llin.hasFDerivAt
  refine (hfaces.neg.add hlin).congr_fderiv ?_
  ext w
  simp only [add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply,
    euclidTriVertCLM_apply,
    oneFormCLM_apply, Llin, smul_apply, projV, ContinuousLinearMap.proj_apply, smul_eq_mul,
    euclidCurvatureExt_def, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, neg_inj]
  have hswap : ∑ x : V, ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
      (if faceVerts f.1 (T.face_card f.1 f.2) k = x then
        euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k * w x
      else 0) =
      ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k *
          triVert (faceVerts f.1 (T.face_card f.1 f.2)) w k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    simp [triVert_def]
  exact hswap.symm

/-- Euler-characteristic shift law for the global Euclidean surface energy:
$\widetilde{F}^E(u + t\mathbf{1}) = \widetilde{F}^E(u) + 2\pi \chi(M) t$. -/
theorem euclidSurfaceExtEnergy_add_const (T : TriangulatedSurface V) {ltilde : Sym2 V → ℝ}
    (hl : IsEdgePositive T ltilde) (u : V → ℝ) (t : ℝ) :
    euclidSurfaceExtEnergy T hl (fun v ↦ u v + t) =
      euclidSurfaceExtEnergy T hl u + 2 * Real.pi * (T.eulerChar : ℝ) * t := by
  simp only [euclidSurfaceExtEnergy]
  have hfaces : ∑ f ∈ T.faces.attach,
      euclidTriExtPotential (face_euclid_ltilde_pos hl f)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (fun v ↦ u v + t)) =
      (∑ f ∈ T.faces.attach,
        euclidTriExtPotential (face_euclid_ltilde_pos hl f)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) +
      (T.faces.card : ℝ) * (t * Real.pi) := by
    refine Eq.trans (Finset.sum_congr rfl fun f _ ↦
      euclidTriExtPotential_add_const (face_euclid_ltilde_pos hl f)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) t) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [hfaces, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have heul : (2 : ℝ) * (T.eulerChar : ℝ) = 2 * (Fintype.card V : ℝ) - (T.faces.card : ℝ) := by
    have h2 := T.two_mul_eulerChar_eq
    exact_mod_cast h2
  calc -(∑ f ∈ T.faces.attach,
          euclidTriExtPotential (face_euclid_ltilde_pos hl f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) +
        (T.faces.card : ℝ) * (t * Real.pi)) +
      2 * Real.pi * (∑ x : V, u x + (Fintype.card V : ℝ) * t)
      = (-∑ f ∈ T.faces.attach,
          euclidTriExtPotential (face_euclid_ltilde_pos hl f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) +
          2 * Real.pi * ∑ x : V, u x) +
        (2 * (Fintype.card V : ℝ) - (T.faces.card : ℝ)) * Real.pi * t := by ring
    _ = (-∑ f ∈ T.faces.attach,
          euclidTriExtPotential (face_euclid_ltilde_pos hl f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) +
          2 * Real.pi * ∑ x : V, u x) +
        2 * Real.pi * (T.eulerChar : ℝ) * t := by rw [← heul]; ring

/-- **Strict monotonicity modulo constants of PL combinatorial curvature**: if `u₁ - u₂` is not a
globally constant vertex function on `T`, and `l₁, l₂` are Euclidean vertex scalings of `ltilde`
with conformal factors `u₁, u₂`, then
$\sum_{i \in V} (K^E_i(l_1) - K^E_i(l_2))(u_{1,i} - u_{2,i}) > 0$. -/
theorem euclidean_vertex_scaling_curvature_strictMono (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsEuclidVertexScaling T ltilde l₁ u₁)
    (h₂ : IsEuclidVertexScaling T ltilde l₂ u₂)
    (hnot_const : ¬ ∃ t : ℝ, ∀ v : V, u₁ v - u₂ v = t) :
    0 < ∑ i : V, (plCurvature T l₁ i - plCurvature T l₂ i) * (u₁ i - u₂ i) := by
  let d : V → ℝ := u₁ - u₂
  have hex_face : ∃ f₀ ∈ T.faces, ∃ x ∈ f₀, ∃ y ∈ f₀, d x ≠ d y := by
    by_contra! hall
    exact hnot_const (T.exists_const_real_of_eq_on_faces d hall)
  obtain ⟨f₀, hf₀, x₀, hx₀_f₀, y₀, hy₀_f₀, hd_xy⟩ := hex_face
  let f₀_att : T.faces := ⟨f₀, hf₀⟩
  let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
  have hd_g₀_not_const : ¬ ∃ t : ℝ, triVert g₀ d = fun _ ↦ t := by
    rintro ⟨t, ht⟩
    have hx_img : x₀ ∈ Finset.univ.image g₀ :=
      (image_faceVerts f₀ (T.face_card f₀ hf₀)).symm ▸ hx₀_f₀
    have hy_img : y₀ ∈ Finset.univ.image g₀ :=
      (image_faceVerts f₀ (T.face_card f₀ hf₀)).symm ▸ hy₀_f₀
    obtain ⟨kx, -, rfl⟩ := Finset.mem_image.mp hx_img
    obtain ⟨ky, -, rfl⟩ := Finset.mem_image.mp hy_img
    exact hd_xy ((congrFun ht kx).trans (congrFun ht ky).symm)
  have hu₂_adm : triVert g₀ u₂ ∈ euclidAdmissibleSpace (triEdge g₀ ltilde) :=
    (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible
      (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att)).mpr
      (h₂.isEuclidTriAdmissible hf₀ g₀ (image_faceVerts f₀ (T.face_card f₀ hf₀)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_euclidAdmissibleSpace (triEdge g₀ ltilde))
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
  let φ : ℝ → ℝ := fun t ↦ euclidSurfaceExtEnergy T h₂.1.isEdgePositive (u₂ + t • d)
  let φ' : ℝ → ℝ := fun t ↦ ∑ i : V, euclidCurvatureExt T ltilde (u₂ + t • d) i * d i
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • d) d t :=
      (((hasDerivAt_id' t).smul_const d).const_add u₂).congr_deriv (one_smul _ _)
    refine ((hasFDerivAt_euclidSurfaceExtEnergy T h₂.1.isEdgePositive (u₂ + t • d)).comp_hasDerivAt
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
      (convexOn_euclidSurfaceExtEnergy T h₂.1.isEdgePositive).2 (mem_univ _) (mem_univ _) ha hb hab
  have hφ'_mono : Monotone φ' := fun s t hst ↦ by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (hφ_conv.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hφ_deriv s)).trans
        (hφ_conv.slope_le_of_hasDerivAt (mem_univ s) (mem_univ t) hlt (hφ_deriv t))
  let ψ₀' : ℝ → ℝ := fun t ↦
    -∑ k : Fin 3, euclidScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k *
      triVert g₀ d k
  let R_rest : ℝ → ℝ := fun t ↦
    (-∑ f ∈ T.faces.attach.erase f₀_att,
      euclidTriExtPotential (face_euclid_ltilde_pos h₂.1.isEdgePositive f)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d))) +
      2 * Real.pi * ∑ i : V, (u₂ + t • d) i
  let R_rest' : ℝ → ℝ := fun t ↦
    (-∑ f ∈ T.faces.attach.erase f₀_att,
      ∑ k : Fin 3, euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
        (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
        triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k) +
      2 * Real.pi * ∑ i : V, d i
  have hR_conv : ConvexOn ℝ Set.univ R_rest := by
    have hsum_er : ConvexOn ℝ Set.univ (fun u : V → ℝ ↦
        ∑ f ∈ T.faces.attach.erase f₀_att,
          -euclidTriExtPotential (face_euclid_ltilde_pos h₂.1.isEdgePositive f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u)) :=
      euclidConvexOn_finsetSum fun f _ ↦
        ((concaveOn_euclidTriExtPotential
          (face_euclid_ltilde_pos h₂.1.isEdgePositive f)).comp_linearMap
          (euclidTriVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).toLinearMap).neg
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
          euclidTriExtPotential (face_euclid_ltilde_pos h₂.1.isEdgePositive f)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + s • d)))
        (∑ f ∈ T.faces.attach.erase f₀_att,
          ∑ k : Fin 3, euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
            triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k) t := by
      refine HasDerivAt.fun_sum fun f _ ↦ ?_
      exact ((hasFDerivAt_euclidTriExtPotential
        (face_euclid_ltilde_pos h₂.1.isEdgePositive f) _).comp_hasDerivAt
        t ((euclidTriVertCLM (faceVerts f.1 (T.face_card f.1 f.2))).hasFDerivAt.comp_hasDerivAt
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
    have hadm_t : IsEuclidTriAdmissible (fun _ ↦ 0)
        (fun k ↦ triEdge g₀ ltilde k ^ 2 / 2) (triVert g₀ (u₂ + t • d)) :=
      (mem_euclidAdmissibleSpace_iff_isEuclidTriAdmissible
        (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att)).mp hball_t
    have hcont_seg : Continuous fun s : ℝ ↦ triVert g₀ (u₂ + s • d) :=
      (euclidTriVertCLM g₀).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hev : ψ₀' =ᶠ[𝓝 t] fun s : ℝ ↦
        -∑ k : Fin 3, euclidScalingAngle (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
          triVert g₀ d k := by
      have hopen_t : ∀ᶠ s in 𝓝 t,
          triVert g₀ (u₂ + s • d) ∈ euclidAdmissibleSpace (triEdge g₀ ltilde) :=
        ((isOpen_euclidAdmissibleSpace (triEdge g₀ ltilde)).preimage hcont_seg).mem_nhds hball_t
      filter_upwards [hopen_t] with s hs
      simp only [ψ₀', euclidScalingAngleExt_of_mem_admissible hs, euclidScalingAngle_def]
    have hline : HasDerivAt (fun s : ℝ ↦ triVert g₀ (u₂ + s • d)) (triVert g₀ d) t :=
      ((euclidTriVertCLM g₀).hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id' t).smul_const d).const_add u₂).congr_deriv (one_smul _ _))).congr_deriv
        rfl
    have hterm : ∀ k : Fin 3, HasDerivAt
        (fun s : ℝ ↦ euclidScalingAngle (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
          triVert g₀ d k)
        ((∑ j : Fin 3, euclidScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k) t := by
      intro k
      have hfd := hasFDerivAt_euclidLengthAngle_euclidScalingEdgeLenOf
        (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att) hadm_t k
      have hfun : (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf (triEdge g₀ ltilde) v) k) =
          (fun v ↦ euclidScalingAngle (triEdge g₀ ltilde) v k) :=
        funext fun v ↦ euclidLengthAngle_euclidScalingEdgeLenOf_eq
          (fun m ↦ (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att m).le) v k
      rw [hfun] at hfd
      refine ((hfd.comp_hasDerivAt t hline).mul_const (triVert g₀ d k)).congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rfl
    have hsum_d := (HasDerivAt.fun_sum fun k _ ↦ hterm k).neg.congr_of_eventuallyEq hev
    refine ⟨-(∑ k : Fin 3, (∑ j : Fin 3,
        euclidScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k), hsum_d, ?_⟩
    have hquad : ∑ k : Fin 3, (∑ j : Fin 3,
        euclidScalingJacobian (triEdge g₀ ltilde) (triVert g₀ (u₂ + t • d)) k j *
          triVert g₀ d j) * triVert g₀ d k =
        dotProduct (triVert g₀ d)
          (euclidScalingJacobian (triEdge g₀ ltilde)
            (triVert g₀ (u₂ + t • d)) *ᵥ triVert g₀ d) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hquad, neg_pos]
    exact euclidScalingJacobian_quadForm_neg_of_not_const
      (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att) hadm_t hd_g₀_not_const
  have hψ₀'_strict : ψ₀' 0 < ψ₀' δ := by
    have hcont_seg : Continuous fun s : ℝ ↦ triVert g₀ (u₂ + s • d) :=
      (euclidTriVertCLM g₀).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    let derivFn : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo (0 : ℝ) δ then (hψ₀'_deriv t ht).choose else 0
    have hψ₀'_cont : Continuous ψ₀' := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hterm_c : ∀ k : Fin 3, ContinuousAt
          (fun s : ℝ ↦ euclidScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
            triVert g₀ d k) t := fun k ↦
        (((continuous_euclidScalingAngleExt
          (face_euclid_ltilde_pos h₂.1.isEdgePositive f₀_att) k).comp
          hcont_seg).continuousAt).mul continuousAt_const
      have hsum_c : ContinuousAt (fun s : ℝ ↦
          ∑ k : Fin 3, euclidScalingAngleExt (triEdge g₀ ltilde) (triVert g₀ (u₂ + s • d)) k *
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
    simp only [φ', ψ₀', R_rest', euclidCurvatureExt_def, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have her : ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
          (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
          triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k =
        (∑ k : Fin 3, euclidScalingAngleExt (triEdge g₀ ltilde)
          (triVert g₀ (u₂ + t • d)) k * triVert g₀ d k) +
        ∑ f ∈ T.faces.attach.erase f₀_att, ∑ k : Fin 3,
          euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k *
            triVert (faceVerts f.1 (T.face_card f.1 f.2)) d k :=
      (Finset.add_sum_erase T.faces.attach _ (Finset.mem_attach T.faces f₀_att)).symm
    have hvert_swap : ∑ i : V, ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
        (if faceVerts f.1 (T.face_card f.1 f.2) k = i then
          euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
            (triVert (faceVerts f.1 (T.face_card f.1 f.2)) (u₂ + t • d)) k
        else 0) * d i =
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          euclidScalingAngleExt (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) ltilde)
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
  have hφ0 : φ' 0 = ∑ i : V, plCurvature T l₂ i * d i := by
    simp only [φ', hu₂_pt, euclidCurvatureExt_eq_plCurvature h₂]
  have hφ1 : φ' 1 = ∑ i : V, plCurvature T l₁ i * d i := by
    simp only [φ', hu₁_pt, euclidCurvatureExt_eq_plCurvature h₁]
  rw [hφ0, hφ1, ← sub_pos, ← Finset.sum_sub_distrib] at hφ'_0_lt_1
  simpa only [sub_mul, d, Pi.sub_apply] using hφ'_0_lt_1

/-- **Global Rigidity of Euclidean Vertex Scaling** (`arXiv:2204.08172v1`, Theorem 1.2,
Euclidean case): on any closed connected triangulated surface `T`, if two Euclidean vertex
scalings `l₁, l₂` of the same initial discrete metric `ltilde` (with conformal factors
`u₁, u₂ : V → ℝ`) have identical combinatorial curvatures `plCurvature T l₁ = plCurvature T l₂`,
then `u₁ - u₂` is a global constant vector `t(1, ..., 1)` (`∃ t : ℝ, ∀ v : V, u₁ v - u₂ v = t`). -/
theorem euclidean_vertex_scaling_global_rigidity (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsEuclidVertexScaling T ltilde l₁ u₁)
    (h₂ : IsEuclidVertexScaling T ltilde l₂ u₂)
    (hK : plCurvature T l₁ = plCurvature T l₂) :
    ∃ t : ℝ, ∀ v : V, u₁ v - u₂ v = t := by
  by_contra hnot_const
  have hpos := euclidean_vertex_scaling_curvature_strictMono T h₁ h₂ hnot_const
  simp only [hK, sub_self, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hpos

/-- Uniqueness up to global homothety of the scaled piecewise linear metric on `T.edges` under
prescribed combinatorial curvature. -/
theorem euclidean_vertex_scaling_metric_unique_up_to_homothety (T : TriangulatedSurface V)
    {ltilde l₁ l₂ : Sym2 V → ℝ} {u₁ u₂ : V → ℝ}
    (h₁ : IsEuclidVertexScaling T ltilde l₁ u₁)
    (h₂ : IsEuclidVertexScaling T ltilde l₂ u₂)
    (hK : plCurvature T l₁ = plCurvature T l₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ e ∈ T.edges, l₁ e = c * l₂ e := by
  obtain ⟨t, ht⟩ := euclidean_vertex_scaling_global_rigidity T h₁ h₂ hK
  refine ⟨Real.exp t, Real.exp_pos t, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ i j =>
    rw [h₁.2.2 i j he, h₂.2.2 i j he]
    have hadd : (u₁ i + u₁ j) / 2 = t + (u₂ i + u₂ j) / 2 := by
      have hi := ht i; have hj := ht j; linarith
    rw [hadd, Real.exp_add]
    ring

/-- Non-degenerate intended-domain witness on `tetrahedronSurface` confirming that all hypotheses
of `euclidean_vertex_scaling_global_rigidity` are jointly satisfiable on two distinct
non-constant Euclidean vertex scalings differing by a nonzero constant shift `t = 3`. -/
theorem euclidean_vertex_scaling_global_rigidity_witness :
    let ltilde : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let u₂ := tetrahedronScaleFactor
    let u₁ : Fin 4 → ℝ := fun v ↦ tetrahedronScaleFactor v + 3
    let l₂ := euclidScaleEdge ltilde u₂
    let l₁ := euclidScaleEdge ltilde u₁
    IsEuclidVertexScaling tetrahedronSurface ltilde l₁ u₁ ∧
      IsEuclidVertexScaling tetrahedronSurface ltilde l₂ u₂ ∧
      plCurvature tetrahedronSurface l₁ = plCurvature tetrahedronSurface l₂ ∧
      (∀ v : Fin 4, u₁ v - u₂ v = 3) ∧
      u₂ 0 ≠ u₂ 1 := by
  intro ltilde u₂ u₁ l₂ l₁
  have h₂ : IsEuclidVertexScaling tetrahedronSurface ltilde l₂ u₂ :=
    isEuclidVertexScaling_tetrahedron_witness
  have h₁ : IsEuclidVertexScaling tetrahedronSurface ltilde l₁ u₁ := by
    have hshift := h₂.add_const 3
    have hl_eq : (fun e ↦ Real.exp 3 * l₂ e) = l₁ := by
      ext e
      induction e using Sym2.ind with
      | _ i j =>
        simp only [l₁, l₂, u₁, u₂, euclidScaleEdge_def, Sym2.lift_mk]
        rw [show (tetrahedronScaleFactor i + 3 + (tetrahedronScaleFactor j + 3)) / 2 =
          3 + (tetrahedronScaleFactor i + tetrahedronScaleFactor j) / 2 by ring, Real.exp_add]
        ring
    rwa [hl_eq] at hshift
  refine ⟨h₁, h₂, ?_, fun v ↦ by simp [u₁, u₂], ?_⟩
  · ext i
    exact plCurvature_euclidScaleEdge_add_const tetrahedronSurface ltilde u₂ 3 i
  · dsimp only [u₂]
    exact ne_of_eq_of_ne tetrahedronScaleFactor_zero
      (by rw [tetrahedronScaleFactor_ne_zero (by decide)]; norm_num)

end SurfaceEuclideanRigidity

end Papers.arxiv_2204_08172
