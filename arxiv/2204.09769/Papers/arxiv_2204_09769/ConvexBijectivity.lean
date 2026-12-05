module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2204_09769.BoundaryExtrema

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Directional Faces and Harmonic Bijectivity onto Convex Domains

Directional extremal faces `S_α` and `s_α` on convex Jordan domains, strict interior confinement,
connectedness of boundary local extremum loci of directional projections `f_α = dirProj α ∘ F`
(`Lemma \ref{falpha}`), nonvanishing and strict positivity of the interior Jacobian determinant
under orientation-preserving boundary homeomorphisms, and global bijectivity and smooth
diffeomorphism onto convex Jordan domains (`Theorem \ref{harbi2}`, verified under standard Lean
axioms).

## Main declarations

* `Papers.«arxiv-2204.09769».dirMaxFace`, `Papers.«arxiv-2204.09769».dirMinFace`,
  `Papers.«arxiv-2204.09769».isConnected_and_subset_frontier_dirMaxFace`,
  `Papers.«arxiv-2204.09769».isConnected_and_subset_frontier_dirMinFace`: directional extremal
  faces `S_α` and `s_α` on convex Jordan domains.
* `Papers.«arxiv-2204.09769».mapsTo_interior_of_harmonicOnNhd_of_convex`: strict interior
  confinement `F '' V ⊆ W`.
* `Papers.«arxiv-2204.09769».boundaryLocalMaxSet_dirProj_eq_preimage_dirMaxFace`,
  `Papers.«arxiv-2204.09769».boundaryLocalMinSet_dirProj_eq_preimage_dirMinFace`,
  `Papers.«arxiv-2204.09769».isConnected_boundaryLocalMaxMin_dirProj`: boundary extremum locus
  identities and `Lemma \ref{falpha}`.
* `Papers.«arxiv-2204.09769».det_fderiv_ne_zero_of_harmonicOnNhd_of_convex`,
  `Papers.«arxiv-2204.09769».det_fderiv_pos_of_isOrientationPreservingOnBoundary`,
  `Papers.«arxiv-2204.09769».bijOn_of_harmonicOnNhd_of_convex`: nonvanishing and strictly positive
  interior Jacobian determinant and `Theorem \ref{harbi2}`.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769`): `S_α`, `s_α` and Lemma
  `\ref{falpha}` (`lines 530-609`), and Theorem `\ref{harbi2}` (`lines 307-313`, `718-735`,
  `774-776`).
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology

section DirectionalFacesAndConvexBoundary

/-- The **directional maximum face** `S_α` of `W ⊆ ℂ`: the set of points in `closure W` maximizing
the directional projection `dirProj α` over `closure W`. -/
def dirMaxFace (α : ℝ) (W : Set ℂ) : Set ℂ := {w ∈ closure W | IsMaxOn (dirProj α) (closure W) w}

/-- Definitional unfolding of `dirMaxFace`. -/
theorem dirMaxFace_def (α : ℝ) (W : Set ℂ) :
    dirMaxFace α W = {w ∈ closure W | IsMaxOn (dirProj α) (closure W) w} := by rfl

/-- Membership criterion for `dirMaxFace`. -/
@[simp] theorem mem_dirMaxFace_iff {α : ℝ} {W : Set ℂ} {w : ℂ} :
    w ∈ dirMaxFace α W ↔ w ∈ closure W ∧ IsMaxOn (dirProj α) (closure W) w := by rfl

/-- The **directional minimum face** `s_α` of `W ⊆ ℂ`: the set of points in `closure W` minimizing
the directional projection `dirProj α` over `closure W`. -/
def dirMinFace (α : ℝ) (W : Set ℂ) : Set ℂ := {w ∈ closure W | IsMinOn (dirProj α) (closure W) w}

/-- Definitional unfolding of `dirMinFace`. -/
theorem dirMinFace_def (α : ℝ) (W : Set ℂ) :
    dirMinFace α W = {w ∈ closure W | IsMinOn (dirProj α) (closure W) w} := by rfl

/-- Membership criterion for `dirMinFace`. -/
@[simp] theorem mem_dirMinFace_iff {α : ℝ} {W : Set ℂ} {w : ℂ} :
    w ∈ dirMinFace α W ↔ w ∈ closure W ∧ IsMinOn (dirProj α) (closure W) w := by rfl

private lemma dirProj_add_pi (α : ℝ) (w : ℂ) : dirProj (α + Real.pi) w = -dirProj α w := by
  simp [dirProj_apply, Real.cos_add_pi, Real.sin_add_pi]; ring

private lemma dirMinFace_eq_dirMaxFace_add_pi (α : ℝ) (W : Set ℂ) :
    dirMinFace α W = dirMaxFace (α + Real.pi) W := by
  ext w; simp only [mem_dirMinFace_iff, mem_dirMaxFace_iff, IsMinOn, IsMaxOn, IsMinFilter,
    IsMaxFilter, eventually_principal, dirProj_add_pi]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ neg_le_neg_iff.symm

private lemma dirProj_add_mul_exp (α t : ℝ) (w : ℂ) :
    dirProj α (w + (t : ℂ) * (Circle.exp α : ℂ)) = dirProj α w + t := by
  have hre : (Circle.exp α : ℂ).re = Real.cos α := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp α : ℂ).im = Real.sin α := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [dirProj_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hre, him]
  linear_combination t * Real.cos_sq_add_sin_sq α

/-- For any convex Jordan domain `W ⊆ ℂ` and angle `α : ℝ`, the directional maximum face
`dirMaxFace α W` is connected and contained in `frontier W`. -/
theorem isConnected_and_subset_frontier_dirMaxFace {W : Set ℂ}
    (hW : IsJordanDomain W) (hWc : Convex ℝ W) (α : ℝ) :
    IsConnected (dirMaxFace α W) ∧ dirMaxFace α W ⊆ frontier W := by
  obtain ⟨w₀, hw₀⟩ := hW.isConnected.nonempty
  have hcont : ContinuousOn (dirProj α) (closure W) := by
    rw [show dirProj α = ⇑(dirProjCLM α) from funext fun w ↦ (dirProjCLM_apply α w).symm]
    exact (dirProjCLM α).continuous.continuousOn
  obtain ⟨m, hm_cl, hm_max⟩ := hW.isCompact_closure.exists_isMaxOn ⟨w₀, subset_closure hw₀⟩ hcont
  have hconv : Convex ℝ (dirMaxFace α W) := fun x hx y hy a b ha hb hab ↦ by
    obtain ⟨hx_cl, hx_max⟩ := mem_dirMaxFace_iff.mp hx
    obtain ⟨hy_cl, hy_max⟩ := mem_dirMaxFace_iff.mp hy
    refine mem_dirMaxFace_iff.mpr ⟨hWc.closure hx_cl hy_cl ha hb hab, fun z hz ↦ ?_⟩
    rw [← dirProjCLM_apply, map_add, map_smul, map_smul, dirProjCLM_apply, dirProjCLM_apply,
      smul_eq_mul, smul_eq_mul]
    calc dirProj α z = a * dirProj α z + b * dirProj α z := by rw [← add_mul, hab, one_mul]
      _ ≤ a * dirProj α x + b * dirProj α y :=
        add_le_add (mul_le_mul_of_nonneg_left (hx_max hz) ha)
          (mul_le_mul_of_nonneg_left (hy_max hz) hb)
  refine ⟨⟨⟨m, mem_dirMaxFace_iff.mpr ⟨hm_cl, hm_max⟩⟩, hconv.isPreconnected⟩, fun w hw ↦ ?_⟩
  obtain ⟨hw_cl, hw_max⟩ := mem_dirMaxFace_iff.mp hw
  rw [hW.isOpen.frontier_eq]; refine ⟨hw_cl, fun hwW ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW.isOpen w hwW
  let w' : ℂ := w + ((r / 2 : ℝ) : ℂ) * (Circle.exp α : ℂ)
  have hw'_ball : w' ∈ ball w r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]; exact half_lt_self hr
  have hle : dirProj α w' ≤ dirProj α w := hw_max (subset_closure (hball hw'_ball))
  rw [dirProj_add_mul_exp] at hle; linarith [half_pos hr]

/-- For any convex Jordan domain `W ⊆ ℂ` and angle `α : ℝ`, the directional minimum face
`dirMinFace α W` is connected and contained in `frontier W`. -/
theorem isConnected_and_subset_frontier_dirMinFace {W : Set ℂ}
    (hW : IsJordanDomain W) (hWc : Convex ℝ W) (α : ℝ) :
    IsConnected (dirMinFace α W) ∧ dirMinFace α W ⊆ frontier W :=
  dirMinFace_eq_dirMaxFace_add_pi α W ▸ isConnected_and_subset_frontier_dirMaxFace hW hWc _

/-- **Strict interior confinement**: if `V` and `W` are Jordan domains with `W` convex, `F` is
harmonic on `V`, continuous on `closure V`, and restricts to a bijection
`frontier V → frontier W`, then `F` maps the interior `V` strictly into the open target `W`. -/
theorem mapsTo_interior_of_harmonicOnNhd_of_convex {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) : MapsTo F V W := by
  obtain ⟨hmap_cl, hW_sub, _⟩ := surjOn_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  intro z₀ hz₀; by_contra hz₀W
  obtain ⟨L, hLW⟩ := geometric_hahn_banach_open_point hWc hW.isOpen hz₀W
  have hLW_cl : ∀ w ∈ closure W, L w ≤ L (F z₀) :=
    closure_minimal (fun w hw ↦ (hLW w hw).le) (isClosed_le L.continuous continuous_const)
  have hconst := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hV.isOpen hz₀
    hV.isConnected.isPreconnected (fun z hz ↦ (hF z hz).comp_CLM L)
    (fun z hz ↦ hLW_cl (F z) (hmap_cl (subset_closure hz)))
  obtain ⟨w₀, hw₀⟩ := hW.isConnected.nonempty
  obtain ⟨z₁, hz₁, hFz₁⟩ := hW_sub hw₀
  exact (hLW w₀ hw₀).ne (by simpa [Function.comp_apply, hFz₁] using hconst hz₁)

/-- **Boundary local maximum characterization for directional projections**: in the setting of
`Lemma \ref{falpha}`, the boundary local maximum set of `z ↦ dirProj α (F z)` on `V` equals the
boundary preimage `frontier V ∩ F ⁻¹' dirMaxFace α W`. -/
theorem boundaryLocalMaxSet_dirProj_eq_preimage_dirMaxFace {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) (α : ℝ) :
    boundaryLocalMaxSet (fun z ↦ dirProj α (F z)) V = frontier V ∩ F ⁻¹' dirMaxFace α W := by
  obtain ⟨hmap_cl, hW_sub, _⟩ := surjOn_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  have hmap_int := mapsTo_interior_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  let f_α : ℂ → ℝ := fun z ↦ dirProj α (F z)
  ext x₀; rw [mem_boundaryLocalMaxSet_iff, mem_inter_iff, mem_preimage, mem_dirMaxFace_iff]
  refine ⟨fun ⟨hx₀_fr, hx₀_loc⟩ ↦ ⟨hx₀_fr, hmap_cl (frontier_subset_closure hx₀_fr), ?_⟩,
    fun ⟨hx₀_fr, _, hx₀_max⟩ ↦ ⟨hx₀_fr, (show IsMaxOn f_α (closure V) x₀ from
      fun z hz ↦ hx₀_max (hmap_cl hz)).isLocalMaxOn⟩⟩
  intro w₁ hw₁; by_contra hlt_not
  have hopen_gt : IsOpen {w : ℂ | dirProj α (F x₀) < dirProj α w} := by
    rw [show dirProj α = ⇑(dirProjCLM α) from funext fun w ↦ (dirProjCLM_apply α w).symm]
    exact isOpen_lt continuous_const (dirProjCLM α).continuous
  obtain ⟨q, hq_gt, hqW⟩ := mem_closure_iff.mp hw₁ _ hopen_gt (not_le.mp hlt_not)
  change dirProj α (F x₀) < dirProj α q at hq_gt
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hx₀_loc
  obtain ⟨δ, hδ, hball_δ⟩ := hx₀_loc
  let K : Set ℂ := closure V \ ball x₀ δ
  have hFK_closed : IsClosed (F '' K) :=
    ((hV.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff isOpen_ball)
      sdiff_subset).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
  have hx₀_not_FK : F x₀ ∉ F '' K := by
    rintro ⟨z, ⟨hz_cl, hz_not_ball⟩, hFz⟩
    rcases (closure_eq_self_union_frontier V ▸ hz_cl : z ∈ V ∪ frontier V) with hzV | hzfr
    · exact (Set.eq_empty_iff_forall_notMem.mp hW.isOpen.inter_frontier_eq) _
        ⟨hFz ▸ hmap_int hzV, hFbij.mapsTo hx₀_fr⟩
    · exact hz_not_ball (hFbij.injOn hzfr hx₀_fr hFz ▸ mem_ball_self hδ)
  let γ_seg : ℝ → ℂ := fun t ↦ (1 - t) • F x₀ + t • q
  have hγ_cont : Continuous γ_seg := ((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ γ_seg t ∉ F '' K := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      nhdsWithin_le_nhds (hγ_cont.continuousAt.preimage_mem_nhds
        (hFK_closed.isOpen_compl.mem_nhds (by simpa [γ_seg] using hx₀_not_FK)))] with t ht hnot
    exact ⟨ht.1, ht.2, hnot⟩
  obtain ⟨t, ht0, ht1, hqt_not_FK⟩ := hev.exists
  have hqt_W : γ_seg t ∈ W := hW.isOpen.interior_eq ▸
    hWc.combo_closure_interior_mem_interior (hmap_cl (frontier_subset_closure hx₀_fr))
      (hW.isOpen.interior_eq.symm ▸ hqW) (by linarith) ht0 (by ring)
  obtain ⟨y, hyV, hFy⟩ := hW_sub hqt_W
  have hy_ball : y ∈ ball x₀ δ := by
    by_contra hy_not; exact hqt_not_FK ⟨y, ⟨subset_closure hyV, hy_not⟩, hFy⟩
  have hle : f_α y ≤ f_α x₀ := hball_δ hy_ball (subset_closure hyV)
  have hf_eq : f_α y = (1 - t) * dirProj α (F x₀) + t * dirProj α q := by
    change dirProj α (F y) = _; rw [hFy, ← dirProjCLM_apply, map_add, map_smul, map_smul,
      dirProjCLM_apply, dirProjCLM_apply, smul_eq_mul, smul_eq_mul]
  have hf_x₀ : f_α x₀ = dirProj α (F x₀) := rfl
  nlinarith [hle, hf_eq, hf_x₀, hq_gt, ht0]

/-- **Boundary local minimum characterization for directional projections**: in the setting of
`Lemma \ref{falpha}`, the boundary local minimum set of `z ↦ dirProj α (F z)` on `V` equals the
boundary preimage `frontier V ∩ F ⁻¹' dirMinFace α W`. -/
theorem boundaryLocalMinSet_dirProj_eq_preimage_dirMinFace {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) (α : ℝ) :
    boundaryLocalMinSet (fun z ↦ dirProj α (F z)) V = frontier V ∩ F ⁻¹' dirMinFace α W := by
  have hfun : -(fun z ↦ dirProj α (F z)) = fun z ↦ dirProj (α + Real.pi) (F z) :=
    funext fun z ↦ (dirProj_add_pi α (F z)).symm
  rw [boundaryLocalMinSet_eq_boundaryLocalMaxSet_neg, hfun,
    boundaryLocalMaxSet_dirProj_eq_preimage_dirMaxFace hV hW hWc hF hFc hFbij (α + Real.pi),
    dirMinFace_eq_dirMaxFace_add_pi]

/-- **Lemma (`falpha`)**: in the setting of `Theorem \ref{harbi2}` (`V, W` bounded Jordan domains,
`W` convex, `F` harmonic on `V`, continuous on `closure V`, and a bijection on
`frontier V → frontier W`), both `boundaryLocalMaxSet (fun z ↦ dirProj α (F z)) V` and
`boundaryLocalMinSet (fun z ↦ dirProj α (F z)) V` are connected for every angle `α : ℝ`. -/
theorem isConnected_boundaryLocalMaxMin_dirProj {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) (α : ℝ) :
    IsConnected (boundaryLocalMaxSet (fun z ↦ dirProj α (F z)) V) ∧
      IsConnected (boundaryLocalMinSet (fun z ↦ dirProj α (F z)) V) := by
  have hmax_conn (β : ℝ) : IsConnected (boundaryLocalMaxSet (fun z ↦ dirProj β (F z)) V) := by
    obtain ⟨hS_conn, hS_fr⟩ := isConnected_and_subset_frontier_dirMaxFace hW hWc β
    let bF : frontier V ≃ₜ frontier W := frontierHomeomorphOfBijOn hV hFc hFbij
    let S_sub : Set (frontier W) := (Subtype.val : frontier W → ℂ) ⁻¹' dirMaxFace β W
    have hS_img : (Subtype.val : frontier W → ℂ) '' S_sub = dirMaxFace β W := by
      rw [Subtype.image_preimage_val, inter_eq_self_of_subset_right hS_fr]
    obtain ⟨w₀, hw₀⟩ := hS_conn.nonempty
    have hS_sub_conn : IsConnected S_sub := ⟨⟨⟨w₀, hS_fr hw₀⟩, hw₀⟩,
      Topology.IsEmbedding.subtypeVal.isPreconnected_image.mp (hS_img ▸ hS_conn.isPreconnected)⟩
    have himg_conn : IsConnected ((Subtype.val : frontier V → ℂ) '' (bF.symm '' S_sub)) :=
      (hS_sub_conn.image bF.symm bF.symm.continuous.continuousOn).image Subtype.val
        continuous_subtype_val.continuousOn
    have himg_eq : (Subtype.val : frontier V → ℂ) '' (bF.symm '' S_sub) =
        frontier V ∩ F ⁻¹' dirMaxFace β W := by
      ext x; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨hx_fr, w, hw_fr, hw_S, hv⟩ ↦ ⟨hx_fr, ?_⟩, fun ⟨hx_fr, hFx⟩ ↦ ⟨hx_fr, ?_⟩⟩
      · have hval : F x = w := by
          simpa [bF] using congrArg Subtype.val (bF.eq_symm_apply.mp hv.symm)
        exact hval ▸ hw_S
      · refine ⟨F x, hFbij.mapsTo hx_fr, hFx, bF.injective ?_⟩
        rw [bF.apply_symm_apply]; ext; rfl
    rw [boundaryLocalMaxSet_dirProj_eq_preimage_dirMaxFace hV hW hWc hF hFc hFbij β, ← himg_eq]
    exact himg_conn
  refine ⟨hmax_conn α, ?_⟩
  have hfun : -(fun z ↦ dirProj α (F z)) = fun z ↦ dirProj (α + Real.pi) (F z) :=
    funext fun z ↦ (dirProj_add_pi α (F z)).symm
  rw [boundaryLocalMinSet_eq_boundaryLocalMaxSet_neg, hfun]; exact hmax_conn (α + Real.pi)

end DirectionalFacesAndConvexBoundary

section PositiveJacobianAndConvexBijectivity

/-- **Nonvanishing interior Jacobian on convex targets**: if `V` and `W` are Jordan domains with
`W` convex, `F` is harmonic on `V`, continuous on `closure V`, and restricts to a bijection
`frontier V → frontier W`, then `(fderiv ℝ F z).det ≠ 0` at every `z ∈ V`. -/
theorem det_fderiv_ne_zero_of_harmonicOnNhd_of_convex {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (hFbij : BijOn F (frontier V) (frontier W)) :
    ∀ z ∈ V, (fderiv ℝ F z).det ≠ 0 := by
  obtain ⟨_, hW_sub, _⟩ := surjOn_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  intro z hz hdet0
  have hdiff : DifferentiableAt ℝ F z :=
    (contDiffAt_top_complex_of_harmonicAt (hF z hz)).differentiableAt (by simp)
  obtain ⟨α, _, hf0⟩ := (det_fderiv_real_eq_zero_iff_exists_dirProj hdiff).mp hdet0
  let u : ℂ → ℝ := fun w ↦ dirProj α (F w)
  have huc : ContinuousOn u (closure V) := by
    rw [show u = dirProjCLM α ∘ F from funext fun w ↦ (dirProjCLM_apply α (F w)).symm]
    exact (dirProjCLM α).continuous.comp_continuousOn hFc
  have hnc : ¬ ∀ z₁ ∈ V, ∀ z₂ ∈ V, u z₁ = u z₂ := fun hall ↦ by
    obtain ⟨w₀, hw₀⟩ := hW.isConnected.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW.isOpen w₀ hw₀
    let w₁ : ℂ := w₀ + ((r / 2 : ℝ) : ℂ) * (Circle.exp α : ℂ)
    have hw₁ : w₁ ∈ W := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]
      exact half_lt_self hr)
    obtain ⟨z₀, hz₀, hFz₀⟩ := hW_sub hw₀
    obtain ⟨z₁, hz₁, hFz₁⟩ := hW_sub hw₁
    have heq : dirProj α w₀ = dirProj α w₁ := by simpa [u, hFz₀, hFz₁] using hall z₀ hz₀ z₁ hz₁
    rw [dirProj_add_mul_exp] at heq; linarith [half_pos hr]
  have hempty := criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet hV huc
    (harmonicOnNhd_dirProj_comp hF α) hnc
    (isConnected_boundaryLocalMaxMin_dirProj hV hW hWc hF hFc hFbij α).1
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) z (mem_criticalSet_iff.mpr ⟨hz, hf0⟩)

/-- **Strict positivity of the interior Jacobian under orientation-preserving boundary**: if `V`
and `W` are Jordan domains, `F` is harmonic on `V`, continuous on `closure V`,
orientation-preserving on the boundary (`IsOrientationPreservingOnBoundary V W F`), and has
nonvanishing Jacobian determinant on `V`, then `0 < (fderiv ℝ F z).det` at every `z ∈ V`. -/
theorem det_fderiv_pos_of_isOrientationPreservingOnBoundary {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (horient : IsOrientationPreservingOnBoundary V W F)
    (hdet : ∀ z ∈ V, (fderiv ℝ F z).det ≠ 0) :
    ∀ z ∈ V, 0 < (fderiv ℝ F z).det := by
  obtain ⟨hinj, hbijV⟩ := injOn_closure_of_harmonicOnNhd_of_det_ne_zero hV hW hF hFc horient hdet
  have hFbij : BijOn F (frontier V) (frontier W) := horient.bijOn_frontier
  obtain ⟨gV, _, hgV_diff, hgV_bij, eV, heV⟩ :=
    exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier hV.isOpen hV.isConnected
      hV.isBounded hV.isJordanCurve_frontier
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let p : ℂ := gV 0
  have hp : p ∈ V := hgV_bij.mapsTo h0b
  let q : ℂ := F p
  have hq : q ∈ W := hbijV.mapsTo hp
  let bV := boundaryHomeomorphOfCaratheodory hV hgV_bij eV heV
  let bF := frontierHomeomorphOfBijOn hV hFc hFbij
  have hdeg_bdry :
      (dirCircleMap (frontierLoop (bV.trans bF)) q
        (frontierLoop_ne_of_mem hW hq _)).circleDegree = 1 :=
    (isOrientationPreservingOnBoundary_iff_dirLoop hV hW hFc hFbij eV hgV_diff hgV_bij heV hq).mp
      horient
  have hp_pos : 0 < (fderiv ℝ F p).det := by
    by_contra hle0
    have hlt0 : (fderiv ℝ F p).det < 0 := lt_of_le_of_ne (not_lt.mp hle0) (hdet p hp)
    let a : ℂ := Complex.planarWirtingerDeriv F p
    let b : ℂ := Complex.planarWirtingerDerivBar F p
    have hjac : (fderiv ℝ F p).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
      rw [det_fderiv_real_eq_complexJacobian, Complex.complexJacobian_apply]
    have hab : ‖a‖ < ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b, hjac, hlt0]
    have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg a) hab).ne'
    let c₀ : ℂ := deriv gV 0
    have hc₀_ne : c₀ ≠ 0 := deriv_ne_zero_of_injOn hgV_diff isOpen_ball hgV_bij.injOn h0b
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
    let Dg : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ c₀).restrictScalars ℝ
    have hDg_apply (u : ℂ) : Dg u = c₀ * u := by simp [Dg, smul_eq_mul, mul_comm]
    have hF_diff : DifferentiableAt ℝ F p :=
      (contDiffAt_top_complex_of_harmonicAt (hF p hp)).differentiableAt (by simp)
    let L : ℂ →L[ℝ] ℂ := (fderiv ℝ F p).comp Dg
    have hFG_has : HasFDerivAt (F ∘ gV) L 0 := hF_diff.hasFDerivAt.comp 0
      ((hgV_diff.differentiableAt
        (isOpen_ball.mem_nhds h0b)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    let ε₀ : ℝ := (‖b‖ - ‖a‖) * ‖c₀‖ / 2
    have hlo : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(F ∘ gV) (0 + z) - (F ∘ gV) 0 - L z‖ ≤ ε₀ * ‖z‖ :=
      Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hFG_has)
        (div_pos (mul_pos (sub_pos.mpr hab) hc₀_pos) two_pos)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hlo
    let r₀ : ℝ := min (1 / 2) (δ / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hδ)
    have hr₀_lt_one : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hr₀_lt_δ : r₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let r : unitInterval → ℝ := fun s ↦ r₀ + (1 - r₀) * (s : ℝ)
    have hr_pos (s : unitInterval) : 0 < r s := by have := s.2.1; dsimp [r]; nlinarith
    have hr_le_one (s : unitInterval) : r s ≤ 1 := by have := s.2.2; dsimp [r]; nlinarith
    let pts : unitInterval × unitInterval → closedBall (0 : ℂ) 1 := fun x ↦
      ⟨(r x.1 : ℂ) * (Circle.expLoop x.2 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos x.1).le, Circle.norm_coe, mul_one]
        exact hr_le_one x.1⟩
    have hpts_cont : Continuous pts := Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)))).mul
        (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd))) _
    have hFe_ne (x : unitInterval × unitInterval) : F (eV (pts x)) - q ≠ 0 := fun h0 ↦ by
      have hFeq : F (eV (pts x)) = F (eV ⟨0, ball_subset_closedBall h0b⟩) := by
        rw [heV ⟨0, ball_subset_closedBall h0b⟩]; exact sub_eq_zero.mp h0
      have hpts0 : (pts x : ℂ) = 0 := congrArg Subtype.val (eV.injective (Subtype.ext
        (hinj (eV (pts x)).2 (eV ⟨0, ball_subset_closedBall h0b⟩).2 hFeq)))
      have hn : ‖(pts x : ℂ)‖ = r x.1 := by
        dsimp [pts]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos x.1).le,
          Circle.norm_coe, mul_one]
      rw [hpts0, norm_zero] at hn; linarith [hr_pos x.1]
    let H₁ : C(unitInterval × unitInterval, Circle) :=
      { toFun := fun x ↦ ⟨(F (eV (pts x)) - q) / ‖F (eV (pts x)) - q‖,
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr (hFe_ne x))])⟩
        continuous_toFun := by
          have hdiff_c : Continuous (fun x : unitInterval × unitInterval ↦ F (eV (pts x)) - q) :=
            (hFc.comp_continuous (continuous_subtype_val.comp (eV.continuous.comp hpts_cont))
              fun x ↦ (eV (pts x)).2).sub continuous_const
          exact Continuous.subtype_mk (hdiff_c.div (Complex.continuous_ofReal.comp hdiff_c.norm)
            fun x ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hFe_ne x))) _ }
    have hH_end (s : unitInterval) : H₁ (s, 1) = H₁ (s, 0) := by
      have hs : pts (s, 1) = pts (s, 0) := by ext; simp [pts]
      ext; change (F (eV (pts (s, 1))) - q) / _ = (F (eV (pts (s, 0))) - q) / _; rw [hs]
    let γs (s : unitInterval) : Path (H₁ (s, 0)) (H₁ (s, 0)) :=
      ⟨⟨fun t ↦ H₁ (s, t), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl,
        hH_end s⟩
    have hdeg_hom : Circle.degree (γs 0) = Circle.degree (γs 1) :=
      Circle.degree_eq_of_homotopy (γs 0) (γs 1) H₁ (fun _ ↦ rfl) (fun _ ↦ rfl)
        fun s ↦ (hH_end s).symm
    have hbc_ne : b * starRingEnd ℂ c₀ ≠ 0 := mul_ne_zero hb_ne
      (norm_ne_zero_iff.mp (by rw [Complex.norm_conj]; exact hc₀_pos.ne'))
    let d_unit : Circle := ⟨(b * starRingEnd ℂ c₀) / ‖b * starRingEnd ℂ c₀‖,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hbc_ne)])⟩
    let γinv := (Path.refl d_unit).mul Circle.expLoop.inv
    have hγinv_deg : Circle.degree γinv = -1 := by
      rw [Circle.degree_mul, Circle.degree_refl, Circle.degree_inv, Circle.degree_expLoop,
        zero_add]
    have hγ₀_deg : Circle.degree (γs 0) = -1 := by
      let z_fn : unitInterval → ℂ := fun t ↦ F (gV ((r₀ : ℂ) * (Circle.expLoop t : ℂ))) - q
      let w_fn : unitInterval → ℂ := fun t ↦
        (b * starRingEnd ℂ c₀) * ((r₀ : ℂ) * starRingEnd ℂ (Circle.expLoop t : ℂ))
      have h_eq : Circle.degree (γs 0) = Circle.degree γinv := by
        refine Circle.degree_eq_of_norm_sub_lt (γs 0) γinv (z := z_fn) (w := w_fn) ?_ ?_ ?_
        · intro t
          have hpts0 : (pts (0, t) : ℂ) = (r₀ : ℂ) * (Circle.expLoop t : ℂ) := by simp [pts, r]
          change (F (eV (pts (0, t))) - q) / ‖F (eV (pts (0, t))) - q‖ = _
          rw [heV (pts (0, t)), hpts0]
        · intro t
          have hw_norm : ‖w_fn t‖ = ‖b * starRingEnd ℂ c₀‖ * r₀ := by
            dsimp [w_fn]; rw [norm_mul, norm_mul (r₀ : ℂ), Complex.norm_real,
              Real.norm_of_nonneg hr₀_pos.le, Complex.norm_conj, Circle.norm_coe, mul_one]
          have hinv_coe : (γinv t : ℂ) = (d_unit : ℂ) * starRingEnd ℂ (Circle.expLoop t : ℂ) := by
            change ((d_unit * (Circle.expLoop t)⁻¹ : Circle) : ℂ) = _
            rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
          rw [hinv_coe, hw_norm]
          change ((b * starRingEnd ℂ c₀) / (‖b * starRingEnd ℂ c₀‖ : ℂ)) *
              starRingEnd ℂ (Circle.expLoop t : ℂ) =
            ((b * starRingEnd ℂ c₀) * ((r₀ : ℂ) * starRingEnd ℂ (Circle.expLoop t : ℂ))) /
              ((‖b * starRingEnd ℂ c₀‖ * r₀ : ℝ) : ℂ)
          have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
          push_cast; field_simp
        · intro t
          let u : ℂ := (r₀ : ℂ) * (Circle.expLoop t : ℂ)
          have hu_norm : ‖u‖ = r₀ := by
            dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
              Circle.norm_coe, mul_one]
          have hbound := hδ_bound (by rw [dist_zero_right, hu_norm]; exact hr₀_lt_δ)
          have hLu : L u = a * (c₀ * u) + w_fn t := by
            change fderiv ℝ F p (Dg u) = _
            rw [hDg_apply,
              Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
            dsimp [a, b, w_fn, u]; rw [map_mul, map_mul, Complex.conj_ofReal]; ring
          have hzw : z_fn t - w_fn t = ((F ∘ gV) (0 + u) - (F ∘ gV) 0 - L u) + a * (c₀ * u) := by
            dsimp [z_fn, q, p, u]; rw [zero_add, hLu]; ring
          have hw_norm : ‖w_fn t‖ = ‖b‖ * ‖c₀‖ * r₀ := by
            dsimp [w_fn]; rw [norm_mul, norm_mul b, Complex.norm_conj, norm_mul (r₀ : ℂ),
              Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, Complex.norm_conj,
              Circle.norm_coe, mul_one]
          have ha_norm : ‖a * (c₀ * u)‖ = ‖a‖ * ‖c₀‖ * r₀ := by
            rw [norm_mul, norm_mul, hu_norm]; ring
          rw [hzw, hw_norm]
          calc ‖((F ∘ gV) (0 + u) - (F ∘ gV) 0 - L u) + a * (c₀ * u)‖
              ≤ ‖(F ∘ gV) (0 + u) - (F ∘ gV) 0 - L u‖ + ‖a * (c₀ * u)‖ := norm_add_le _ _
            _ ≤ ε₀ * ‖u‖ + ‖a‖ * ‖c₀‖ * r₀ := add_le_add hbound ha_norm.le
            _ = ((‖b‖ + ‖a‖) / 2) * (‖c₀‖ * r₀) := by rw [hu_norm]; dsimp [ε₀]; ring
            _ < ‖b‖ * (‖c₀‖ * r₀) :=
              mul_lt_mul_of_pos_right (by linarith) (mul_pos hc₀_pos hr₀_pos)
            _ = ‖b‖ * ‖c₀‖ * r₀ := by ring
      rw [h_eq, hγinv_deg]
    let loopQ := dirCircleMap (frontierLoop (bV.trans bF)) q (frontierLoop_ne_of_mem hW hq _)
    have hγ₁_deg : Circle.degree (γs 1) = loopQ.circleDegree := by
      have hpt1 (t : unitInterval) : (γs 1) t = (Circle.expLoop.map loopQ.continuous) t := by
        ext
        have hpts1 : (pts (1, t) : ℂ) = (Circle.expLoop t : ℂ) := by
          change (r 1 : ℂ) * (Circle.expLoop t : ℂ) = (Circle.expLoop t : ℂ)
          rw [show r 1 = 1 by simp [r], Complex.ofReal_one, one_mul]
        have hb_eq : (bV (Circle.expLoop t) : ℂ) = gV (Circle.expLoop t : ℂ) :=
          coe_boundaryHomeomorphOfCaratheodory_apply hV hgV_bij eV heV (Circle.expLoop t)
        change (F (eV (pts (1, t))) - q) / ‖F (eV (pts (1, t))) - q‖ =
          (F (bV (Circle.expLoop t) : ℂ) - q) / ‖F (bV (Circle.expLoop t) : ℂ) - q‖
        rw [heV (pts (1, t)), hpts1, hb_eq]
      rw [Circle.degree_congr (γs 1) (Circle.expLoop.map loopQ.continuous) hpt1,
        ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one]
    linarith [hdeg_hom, hγ₀_deg, hγ₁_deg, hdeg_bdry]
  let J : ℂ → ℝ := fun z ↦ (fderiv ℝ F z).det
  have hJ_cont : ContinuousOn J V := ContinuousLinearMap.continuous_det.comp_continuousOn
    ((contDiffOn_top_of_harmonicOnNhd hF).continuousOn_fderiv_of_isOpen hV.isOpen (by simp))
  have hJ_ord : OrdConnected (J '' V) :=
    (hV.isConnected.isPreconnected.image J hJ_cont).ordConnected
  intro z hz; by_contra hle0
  obtain ⟨w, hwV, hJw⟩ := hJ_ord.out ⟨z, hz, rfl⟩ ⟨p, hp, rfl⟩
    ⟨(lt_of_le_of_ne (not_lt.mp hle0) (hdet z hz)).le, hp_pos.le⟩
  exact hdet w hwV hJw

/-- **Theorem (`harbi2`)**: let `V` and `W` be bounded Jordan domains in `ℂ` with `W` convex, and
let `F : ℂ → ℂ` be harmonic on `V`, continuous on `closure V`, and an orientation-preserving
boundary homeomorphism (`IsOrientationPreservingOnBoundary V W F`). Then `F` restricts to
bijections `V → W` and `closure V → closure W`, has strictly positive Jacobian determinant
`0 < (fderiv ℝ F z).det` at every `z ∈ V`, and both `F` on `V` and its inverse
`Function.invFunOn F V` on `W` are smooth (`ContDiffOn ℝ ⊤`). -/
theorem bijOn_of_harmonicOnNhd_of_convex {V W : Set ℂ} {F : ℂ → ℂ}
    (hV : IsJordanDomain V) (hW : IsJordanDomain W) (hWc : Convex ℝ W)
    (hF : HarmonicOnNhd F V) (hFc : ContinuousOn F (closure V))
    (horient : IsOrientationPreservingOnBoundary V W F) :
    BijOn F V W ∧ BijOn F (closure V) (closure W) ∧
      (∀ z ∈ V, 0 < (fderiv ℝ F z).det) ∧
      ContDiffOn ℝ ⊤ F V ∧ ContDiffOn ℝ ⊤ (Function.invFunOn F V) W := by
  have hFbij : BijOn F (frontier V) (frontier W) := horient.bijOn_frontier
  have hdet_ne : ∀ z ∈ V, (fderiv ℝ F z).det ≠ 0 :=
    det_fderiv_ne_zero_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  have hdet_pos : ∀ z ∈ V, 0 < (fderiv ℝ F z).det :=
    det_fderiv_pos_of_isOrientationPreservingOnBoundary hV hW hF hFc horient hdet_ne
  obtain ⟨hinj_cl, hbij_V⟩ :=
    injOn_closure_of_harmonicOnNhd_of_det_ne_zero hV hW hF hFc horient hdet_ne
  obtain ⟨hmap_cl, _, himg_cl⟩ := surjOn_of_harmonicOnNhd_of_convex hV hW hWc hF hFc hFbij
  have hbij_cl : BijOn F (closure V) (closure W) := ⟨hmap_cl, hinj_cl, fun w hw ↦ himg_cl ▸ hw⟩
  have hcd_inv : ContDiffOn ℝ ⊤ (Function.invFunOn F V) W := hbij_V.image_eq ▸
    (contDiffOn_top_invFunOn_of_harmonicOnNhd hV.isOpen hF hdet_ne hbij_V.injOn).2
  exact ⟨hbij_V, hbij_cl, hdet_pos, contDiffOn_top_of_harmonicOnNhd hF, hcd_inv⟩

end PositiveJacobianAndConvexBijectivity

end Papers.arxiv_2204_09769
