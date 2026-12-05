module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multivariate Calculus and Spatial Inverse Machinery for Reciprocal Transformations

Supporting multivariate calculus lemmas (mixed partial derivatives, differentiation under moving
integral limits, 1D and 2D spatial inverse function regularity, and the shared exponential
boundary identity `\eqref{ache}`) used in `Papers.arxiv_2207_08907.ReciprocalTransformation`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

/-! ### Multivariate regularity, mixed partial derivatives, and moving-limit integrals -/

private lemma upperHalfPlane_eq : {p : ℝ × ℝ | 0 < p.2} = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext p; simp

private lemma hasDerivAt_slice_space (x t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
  (hasDerivAt_id x).prodMk (hasDerivAt_const x t)

private lemma hasDerivAt_slice_time (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

/-- Spatial slice regularity `ContDiffAt ℝ n (fun z ↦ g z t) x` from joint `C^n` regularity at
`(x, t)`. -/
lemma contDiffAt_space {n : ℕ} {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ n (Function.uncurry g) (x, t)) :
    ContDiffAt ℝ n (fun z ↦ g z t) x :=
  hg.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- Spatial partial derivative regularity `ContDiffAt ℝ n` of `(w, r) ↦ ∂_z f(w, r)` from joint
`C^{n+1}` regularity at `(x, t)`. -/
lemma contDiffAt_partial_space {n : ℕ} {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ (n + 1) (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f z r) w) (x, t) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_prod_iff.mp hu_nhds with ⟨u₁, hu₁, u₂, hu₂, hprod⟩
  rcases mem_nhds_iff.mp hu₁ with ⟨v₁, hv₁_sub, hv₁_open, hx_v₁⟩
  rcases mem_nhds_iff.mp hu₂ with ⟨v₂, hv₂_sub, hv₂_open, ht_v₂⟩
  have hsub : v₁ ×ˢ v₂ ⊆ u := (prod_mono hv₁_sub hv₂_sub).trans hprod
  have hderiv :=
    ((hu_cd.mono hsub).fderiv_left hv₁_open).clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have hderiv' :
      ContDiffOn ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f z r) w) (v₁ ×ˢ v₂) := by
    simpa only [fderiv_apply_one_eq_deriv, Function.uncurry_def] using hderiv
  exact (hderiv' (x, t) ⟨hx_v₁, ht_v₂⟩).contDiffAt
    ((hv₁_open.prod hv₂_open).mem_nhds ⟨hx_v₁, ht_v₂⟩)

private lemma contDiffAt_partial_time {n : ℕ} {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ (n + 1) (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f w z) r) (x, t) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_prod_iff.mp hu_nhds with ⟨u₁, hu₁, u₂, hu₂, hprod⟩
  rcases mem_nhds_iff.mp hu₁ with ⟨v₁, hv₁_sub, hv₁_open, hx_v₁⟩
  rcases mem_nhds_iff.mp hu₂ with ⟨v₂, hv₂_sub, hv₂_open, ht_v₂⟩
  have hsub : v₁ ×ˢ v₂ ⊆ u := (prod_mono hv₁_sub hv₂_sub).trans hprod
  have hderiv :=
    ((hu_cd.mono hsub).fderiv_right hv₂_open).clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have hderiv' :
      ContDiffOn ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f w z) r) (v₁ ×ˢ v₂) := by
    simpa only [fderiv_apply_one_eq_deriv, Function.uncurry_def] using hderiv
  exact (hderiv' (x, t) ⟨hx_v₁, ht_v₂⟩).contDiffAt
    ((hv₁_open.prod hv₂_open).mem_nhds ⟨hx_v₁, ht_v₂⟩)

/-- Spatial differentiability `DifferentiableAt ℝ (fun z ↦ g z t) x` from joint `C^1` regularity
at `(x, t)`. -/
lemma differentiableAt_space_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, t)) :
    DifferentiableAt ℝ (fun z ↦ g z t) x :=
  (contDiffAt_space hg).differentiableAt one_ne_zero

/-- Temporal differentiability `DifferentiableAt ℝ (fun τ ↦ g x τ) t` from joint `C^1` regularity
at `(x, t)`. -/
lemma differentiableAt_time_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, t)) :
    DifferentiableAt ℝ (fun τ ↦ g x τ) t :=
  (hg.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

/-- Spatial `HasDerivAt` for `z ↦ g z t` at `x` from joint `C^1` regularity at `(x, t)`. -/
lemma hasDerivAt_space_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, t)) :
    HasDerivAt (fun z ↦ g z t) (deriv (fun w ↦ g w t) x) x :=
  (differentiableAt_space_of_at hg).hasDerivAt

/-- Temporal `HasDerivAt` for `τ ↦ g x τ` at `t` from joint `C^1` regularity at `(x, t)`. -/
lemma hasDerivAt_time_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, t)) :
    HasDerivAt (fun τ ↦ g x τ) (deriv (fun r ↦ g x r) t) t :=
  (differentiableAt_time_of_at hg).hasDerivAt

/-- Spatial continuity `ContinuousAt (fun z ↦ g z t) x` from joint `C^0` regularity at
`(x, t)`. -/
lemma continuousAt_space_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 0 (Function.uncurry g) (x, t)) :
    ContinuousAt (fun z ↦ g z t) x :=
  (contDiffAt_space hg).continuousAt

/-- Spatial continuity of the temporal partial derivative `z ↦ ∂_r g(z, t)` at `x` from joint
`C^1` regularity at `(x, t)`. -/
lemma continuousAt_partial_time_of_at {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, t)) :
    ContinuousAt (fun z ↦ deriv (fun r ↦ g z r) t) x :=
  continuousAt_space_of_at (contDiffAt_partial_time (n := 0) hg)

/-- Chain rule for `τ ↦ f (u τ) τ` at `t` when `f` is `C^1` at `(u t, t)` and `u` has
derivative `u'` at `t`. -/
lemma hasDerivAt_uncurry_comp_of_at {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {u' t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (u t, t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ f (u τ) τ)
      (deriv (fun z ↦ f z t) (u t) * u' + deriv (fun r ↦ f (u t) r) t) t := by
  let G : ℝ × ℝ → ℝ := Function.uncurry f
  have hf_at : HasFDerivAt G (fderiv ℝ G (u t, t)) (u t, t) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hfx : fderiv ℝ G (u t, t) (1, 0) = deriv (fun z ↦ f z t) (u t) :=
    (hf_at.comp_hasDerivAt (u t) (hasDerivAt_slice_space (u t) t)).deriv.symm
  have hft : fderiv ℝ G (u t, t) (0, 1) = deriv (fun r ↦ f (u t) r) t :=
    (hf_at.comp_hasDerivAt t (hasDerivAt_slice_time (u t) t)).deriv.symm
  have hpair : HasDerivAt (fun τ ↦ (u τ, τ)) (u', (1 : ℝ)) t := by
    simpa using (hu.hasFDerivAt.prodMk (hasFDerivAt_id t)).hasDerivAt
  have hc : HasDerivAt (fun τ ↦ G (u τ, τ)) (fderiv ℝ G (u t, t) (u', (1 : ℝ))) t := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp (g := G) (f := fun τ ↦ (u τ, τ)) t hf_at hpair.hasFDerivAt).hasDerivAt
  refine hc.congr_deriv ?_
  have hv : (u', (1 : ℝ)) = u' • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, hfx, hft]; simp only [smul_eq_mul]; ring

/-- Spatial slice regularity `ContDiff ℝ n (fun z ↦ g z t)` for `t > 0` from joint `C^n`
regularity on the upper half-plane `{p : ℝ × ℝ | 0 < p.2}`. -/
lemma contDiff_space_of_contDiffOn {n : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ n (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ n (fun z ↦ g z t) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ht)

private lemma contDiffOn_partial_space {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2}) :
    ContDiffOn ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f z r) w)
      {p : ℝ × ℝ | 0 < p.2} := by
  rw [upperHalfPlane_eq] at hf ⊢
  simpa only [fderiv_apply_one_eq_deriv, Function.uncurry_def] using
    (hf.fderiv_left isOpen_univ).clm_apply (contDiffOn_const (c := (1 : ℝ)))

private lemma contDiffOn_partial_time {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2}) :
    ContDiffOn ℝ n (Function.uncurry fun w r ↦ deriv (fun z ↦ f w z) r)
      {p : ℝ × ℝ | 0 < p.2} := by
  rw [upperHalfPlane_eq] at hf ⊢
  simpa only [fderiv_apply_one_eq_deriv, Function.uncurry_def] using
    (hf.fderiv_right isOpen_Ioi).clm_apply (contDiffOn_const (c := (1 : ℝ)))

private lemma differentiableAt_space_of_contDiffOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    DifferentiableAt ℝ (fun z ↦ g z t) y :=
  (contDiff_space_of_contDiffOn hg ht).differentiable one_ne_zero y

private lemma differentiableAt_time_of_contDiffOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun τ ↦ g y τ) t :=
  ((hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hτ ↦ hτ)).differentiableOn
    one_ne_zero t ht).differentiableAt (Ioi_mem_nhds ht)

private lemma hasDerivAt_space_of_contDiffOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun z ↦ g z t) (deriv (fun w ↦ g w t) y) y :=
  (differentiableAt_space_of_contDiffOn hg ht y).hasDerivAt

private lemma hasDerivAt_time_of_contDiffOn {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ g y τ) (deriv (fun r ↦ g y r) t) t :=
  (differentiableAt_time_of_contDiffOn hg y ht).hasDerivAt

private lemma continuous_space_of_contDiffOn {n : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ n (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) {t : ℝ} (ht : 0 < t) :
    Continuous (fun z ↦ g z t) := (contDiff_space_of_contDiffOn hg ht).continuous

private lemma continuousOn_partial_time {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ g p.1 r) p.2) {p : ℝ × ℝ | 0 < p.2} :=
  (contDiffOn_partial_time (n := 0) hg).continuousOn

private lemma continuous_partial_time_space {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2}) {t : ℝ} (ht : 0 < t) :
    Continuous (fun σ ↦ deriv (fun r ↦ g σ r) t) :=
  continuous_space_of_contDiffOn (contDiffOn_partial_time (n := 0) hg) ht

private lemma hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2})
    {u : ℝ → ℝ} {u' t : ℝ} (ht : 0 < t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ f (u τ) τ)
      (deriv (fun z ↦ f z t) (u t) * u' + deriv (fun r ↦ f (u t) r) t) t :=
  hasDerivAt_uncurry_comp_of_at
    ((hf (u t, t) ht).contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)) hu

/-- Schwarz's theorem on equality of mixed partial derivatives `∂_t ∂_x g = ∂_x ∂_t g` for a
function `g : ℝ → ℝ → ℝ` that is `C^2` in a neighborhood of `(x, t)`. -/
lemma deriv_time_deriv_space_eq {g : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, t)) :
    deriv (fun τ ↦ deriv (fun z ↦ g z τ) x) t = deriv (fun z ↦ deriv (fun τ ↦ g z τ) t) x := by
  let G : ℝ × ℝ → ℝ := Function.uncurry g
  obtain ⟨u, hu_nhds, hu_cd⟩ := hg.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu_nhds with ⟨v, hv_sub, hv_open, hxt_v⟩
  have hG_diff : ∀ p ∈ v, DifferentiableAt ℝ G p := fun p hp ↦
    ((hu_cd.mono hv_sub) p hp).contDiffAt (hv_open.mem_nhds hp) |>.differentiableAt two_ne_zero
  have h_fx_eq : ∀ p ∈ v, fderiv ℝ G p (1, 0) = deriv (fun z ↦ g z p.2) p.1 := fun p hp ↦
    ((hG_diff p hp).hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_slice_space p.1 p.2)).deriv.symm
  have h_ft_eq : ∀ p ∈ v, fderiv ℝ G p (0, 1) = deriv (fun τ ↦ g p.1 τ) p.2 := fun p hp ↦
    ((hG_diff p hp).hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_slice_time p.1 p.2)).deriv.symm
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
    (hg.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hd_tfx : deriv (fun τ ↦ deriv (fun z ↦ g z τ) x) t =
      fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (1, 0) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_time x t))
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [(hasDerivAt_slice_time x t).continuousAt.preimage_mem_nhds
      (hv_open.mem_nhds hxt_v)] with τ hτ; exact (h_fx_eq (x, τ) hτ).symm
  have hd_xft : deriv (fun z ↦ deriv (fun τ ↦ g z τ) t) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (1, 0) (0, 1) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice_space x t))
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [(hasDerivAt_slice_space x t).continuousAt.preimage_mem_nhds
      (hv_open.mem_nhds hxt_v)] with z hz; exact (h_ft_eq (z, t) hz).symm
  rw [hd_tfx, hd_xft]; exact (hg.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private lemma hasDerivAt_integral_fixed_limits_on {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) ([[a, b]] ×ˢ Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun τ ↦ ∫ σ in a..b, g σ τ) (∫ σ in a..b, deriv (fun r ↦ g σ r) t) t := by
  have hswap : ContDiffOn ℝ 1 (Function.uncurry fun τ σ ↦ g σ τ) (Ioo t₁ t₂ ×ˢ [[a, b]]) :=
    hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn
      (fun p hp ↦ ⟨hp.2, hp.1⟩)
  have hderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) ((isOpen_Ioo).mem_nhds ht) hswap).hasDerivAt
  have hcont_fderiv : ContinuousOn (fun σ ↦ fderiv ℝ (fun r ↦ g σ r) t) [[a, b]] := by
    have hg_prod : ContDiffOn ℝ ((0 : ℕ) + 1) (Function.uncurry g) ([[a, b]] ×ˢ Ioo t₁ t₂) := hg
    exact (hg_prod.fderiv_right isOpen_Ioo).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hσ ↦ ⟨hσ, ht⟩)
  have heq : (∫ σ in a..b, fderiv ℝ (fun r ↦ g σ r) t) (1 : ℝ) =
      ∫ σ in a..b, deriv (fun r ↦ g σ r) t :=
    ContinuousLinearMap.intervalIntegral_apply (hcont_fderiv.intervalIntegrable) 1
  simpa [heq] using hderiv

private lemma uIcc_subset_Ioo {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b := fun z hz ↦ by
  rw [mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma exists_contDiffOn_box_of_uIcc {k : ℕ} {f : ℝ → ℝ → ℝ} {c d t₀ : ℝ}
    (hf : ∀ σ ∈ uIcc c d, ContDiffAt ℝ k (Function.uncurry f) (σ, t₀)) :
    ∃ a₁ b₁ t₁ t₂ : ℝ, a₁ < min c d ∧ max c d < b₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧
      ContDiffOn ℝ k (Function.uncurry f) (Ioo a₁ b₁ ×ˢ Ioo t₁ t₂) := by
  let K : Set ℝ := [[c, d]]
  have hK_comp : IsCompact K := isCompact_uIcc
  have hpt : ∀ σ ∈ K, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (σ, t₀) ∈ V ∧
      ContDiffOn ℝ k (Function.uncurry f) V := fun σ hσ ↦ by
    obtain ⟨u, hu_nhds, hu_cd⟩ := (hf σ hσ).contDiffOn le_rfl (by simp)
    rcases mem_nhds_prod_iff.mp hu_nhds with ⟨u₁, hu₁, u₂, hu₂, hprod⟩
    rcases mem_nhds_iff.mp hu₁ with ⟨v₁, hv₁_sub, hv₁_open, hσ_v₁⟩
    rcases mem_nhds_iff.mp hu₂ with ⟨v₂, hv₂_sub, hv₂_open, ht_v₂⟩
    exact ⟨v₁ ×ˢ v₂, hv₁_open.prod hv₂_open, ⟨hσ_v₁, ht_v₂⟩,
      hu_cd.mono ((prod_mono hv₁_sub hv₂_sub).trans hprod)⟩
  choose V hV_open hV_mem hV_cd using hpt
  obtain ⟨s, hs_sub⟩ := hK_comp.elim_finite_subcover
    (fun σ : K ↦ (fun x : ℝ ↦ (x, t₀)) ⁻¹' V σ.1 σ.2)
    (fun σ ↦ (hV_open σ.1 σ.2).preimage (continuous_id.prodMk continuous_const))
    (fun σ hσ ↦ mem_iUnion.mpr ⟨⟨σ, hσ⟩, hV_mem σ hσ⟩)
  let U : Set (ℝ × ℝ) := ⋃ i ∈ s, V i.1 i.2
  have hU_open : IsOpen U := isOpen_biUnion fun i _ ↦ hV_open i.1 i.2
  have hKU : K ×ˢ {t₀} ⊆ U := by
    rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩
    rw [mem_singleton_iff] at hτ; subst hτ
    rcases mem_iUnion₂.mp (hs_sub hσ) with ⟨i, hi, hmem⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hmem⟩
  have hfU : ContDiffOn ℝ k (Function.uncurry f) U := by
    intro p hp
    rcases mem_iUnion₂.mp hp with ⟨i, hi, hmem⟩
    exact ((hV_cd i.1 i.2 p hmem).contDiffAt
      ((hV_open i.1 i.2).mem_nhds hmem)).contDiffWithinAt
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hKW₁, htW₂, hWprod⟩ :=
    generalized_tube_lemma hK_comp isCompact_singleton hU_open hKU
  have hmin_mem : min c d ∈ K := by
    rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd]; exact left_mem_uIcc
    · rw [min_eq_right hdc]; exact right_mem_uIcc
  have hmax_mem : max c d ∈ K := by
    rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd]; exact right_mem_uIcc
    · rw [max_eq_left hdc]; exact left_mem_uIcc
  rcases Metric.isOpen_iff.mp hW₁_open (min c d) (hKW₁ hmin_mem) with
    ⟨δ₁_min, hδ₁_min, hball_min⟩
  rcases Metric.isOpen_iff.mp hW₁_open (max c d) (hKW₁ hmax_mem) with
    ⟨δ₁_max, hδ₁_max, hball_max⟩
  rcases Metric.isOpen_iff.mp hW₂_open t₀ (htW₂ (mem_singleton t₀)) with ⟨δ₂, hδ₂, hball₂⟩
  let δ₁ := min δ₁_min δ₁_max
  have hδ₁ : 0 < δ₁ := lt_min hδ₁_min hδ₁_max
  refine ⟨min c d - δ₁, max c d + δ₁, t₀ - δ₂, t₀ + δ₂,
    sub_lt_self _ hδ₁, lt_add_of_pos_right _ hδ₁, sub_lt_self _ hδ₂, lt_add_of_pos_right _ hδ₂,
    hfU.mono ?_⟩
  rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩
  apply hWprod; refine ⟨?_, hball₂ ?_⟩
  · rcases le_total (min c d) σ with h1 | h1
    · rcases le_total σ (max c d) with h2 | h2
      · apply hKW₁
        rcases le_total c d with hcd | hdc
        · rw [min_eq_left hcd] at h1; rw [max_eq_right hcd] at h2
          exact Icc_subset_uIcc ⟨h1, h2⟩
        · rw [min_eq_right hdc] at h1; rw [max_eq_left hdc] at h2
          exact Icc_subset_uIcc' ⟨h1, h2⟩
      · exact hball_max (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [hσ.2, min_le_right δ₁_min δ₁_max]⟩)
    · exact hball_min (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hσ.1, min_le_left δ₁_min δ₁_max], by linarith⟩)
  · change dist τ t₀ < δ₂
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Differentiation under the integral sign `τ ↦ ∫ σ in 0..S τ, g σ τ` at `t` under local
`C^1` regularity of `g` along `uIcc 0 (S t) × {t}`. -/
lemma hasDerivAt_integral_zero_to_moving_of_at {g : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {S' t : ℝ}
    (hg : ∀ σ ∈ uIcc (0 : ℝ) (S t), ContDiffAt ℝ 1 (Function.uncurry g) (σ, t))
    (hS : HasDerivAt S S' t) :
    HasDerivAt (fun τ ↦ ∫ σ in (0 : ℝ)..S τ, g σ τ)
      ((∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t) + S' * g (S t) t) t := by
  obtain ⟨a₁'', b₁'', t₁, t₂, ha₁'', hb₁'', ht₁, ht₂, hg_box⟩ := exists_contDiffOn_box_of_uIcc hg
  let a₁ := (min 0 (S t) + a₁'') / 2; let b₁ := (max 0 (S t) + b₁'') / 2
  let a₁' := (min 0 (S t) + 3 * a₁'') / 4; let b₁' := (max 0 (S t) + 3 * b₁'') / 4
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith [min_le_max (a := (0 : ℝ)) (b := S t)]
  have ha₁'b₁' : a₁' ≤ b₁' := by dsimp [a₁', b₁']; linarith [min_le_max (a := (0 : ℝ)) (b := S t)]
  have hg_rect : ContDiffOn ℝ 1 (Function.uncurry g) ([[a₁', b₁']] ×ˢ Ioo t₁ t₂) := by
    refine hg_box.mono (prod_mono (fun σ hσ ↦ ?_) subset_rfl)
    rw [uIcc_of_le ha₁'b₁'] at hσ
    exact ⟨by dsimp [a₁'] at hσ; linarith [hσ.1], by dsimp [b₁'] at hσ; linarith [hσ.2]⟩
  have h0St_sub : [[(0 : ℝ), S t]] ⊆ [[a₁', b₁']] := by
    rw [uIcc_of_le ha₁'b₁']; dsimp [a₁', b₁']
    exact uIcc_subset_Icc
      ⟨by linarith [min_le_left (0 : ℝ) (S t)], by linarith [le_max_left (0 : ℝ) (S t)]⟩
      ⟨by linarith [min_le_right (0 : ℝ) (S t)], by linarith [le_max_right (0 : ℝ) (S t)]⟩
  have ht_ioo : t ∈ Ioo t₁ t₂ := ⟨ht₁, ht₂⟩
  have hc_slice : ∀ τ ∈ Ioo t₁ t₂, ContinuousOn (fun σ ↦ g σ τ) [[a₁', b₁']] := fun τ hτ ↦
    (hg_rect.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hσ ↦ ⟨hσ, hτ⟩)).continuousOn
  let I₀ := ∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t
  let A : ℝ → ℝ := fun τ ↦
    (∫ σ in (0 : ℝ)..S t, g σ τ) - (∫ σ in (0 : ℝ)..S t, g σ t) - I₀ * (τ - t)
  let B : ℝ → ℝ := fun τ ↦ (∫ σ in S t..S τ, g σ t) - g (S t) t * (S τ - S t)
  let R : ℝ → ℝ := fun τ ↦ ∫ σ in S t..S τ, (g σ τ - g σ t)
  have hbase1 : HasDerivAt (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t)) I₀ t := by
    simpa using (((hasDerivAt_id t).sub_const t).const_mul I₀).const_add
      (∫ σ in (0 : ℝ)..S t, g σ t)
  have hbase2 : HasDerivAt (fun τ ↦ g (S t) t * (S τ - S t)) (g (S t) t * S') t := by
    simpa using (hS.sub_const (S t)).const_mul (g (S t) t)
  have hA : HasDerivAt A 0 t := by
    convert (hasDerivAt_integral_fixed_limits_on
      (hg_rect.mono (prod_mono h0St_sub subset_rfl)) ht_ioo).sub hbase1 using 1
    · ext τ; dsimp [A]; ring
    · ring
  have hB : HasDerivAt B 0 t := by
    have hIoo_mem : Ioo a₁' b₁' ∈ 𝓝 (S t) := by
      dsimp [a₁', b₁']
      exact Ioo_mem_nhds (by linarith [min_le_right (0 : ℝ) (S t)])
        (by linarith [le_max_right (0 : ℝ) (S t)])
    have hc_ioo : ContinuousOn (fun σ ↦ g σ t) (Ioo a₁' b₁') :=
      (hc_slice t ht_ioo).mono (by rw [uIcc_of_le ha₁'b₁']; exact Ioo_subset_Icc_self)
    have hcont_at : ContinuousAt (fun σ ↦ g σ t) (S t) := hc_ioo.continuousAt hIoo_mem
    have hftc := intervalIntegral.integral_hasDerivAt_right
      IntervalIntegrable.refl
      (hc_ioo.stronglyMeasurableAtFilter isOpen_Ioo (S t) (mem_of_mem_nhds hIoo_mem)) hcont_at
    exact ((hftc.comp t hS).sub hbase2).congr_deriv (sub_self _)
  have hR : HasDerivAt R 0 t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    let t₁' := (t + t₁) / 2; let t₂' := (t + t₂) / 2
    have hsub_t' : Icc t₁' t₂' ⊆ Ioo t₁ t₂ := by
      intro r hr; dsimp [t₁', t₂'] at hr ⊢; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ g p.1 r) p.2)
        ([[a₁', b₁']] ×ˢ Icc t₁' t₂') := by
      have hg_prod : ContDiffOn ℝ ((0 : ℕ) + 1) (Function.uncurry g) ([[a₁', b₁']] ×ˢ Ioo t₁ t₂) :=
        hg_rect
      exact ((hg_prod.fderiv_right isOpen_Ioo).clm_apply
        (contDiffOn_const (c := (1 : ℝ)))).continuousOn.mono (prod_mono subset_rfl hsub_t')
    obtain ⟨M, hM⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn hpt_cont
    let M' := max M 0
    have hshift : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
    have hIoo_S_nhds : Ioo a₁ b₁ ∈ 𝓝 (S t) := by
      dsimp [a₁, b₁]
      exact Ioo_mem_nhds (by linarith [min_le_right (0 : ℝ) (S t)])
        (by linarith [le_max_right (0 : ℝ) (S t)])
    have hev_mem : ∀ᶠ h in 𝓝 (0 : ℝ), t + h ∈ Icc t₁' t₂' ∧ S (t + h) ∈ [[a₁, b₁]] := by
      have ht_nhds : Ioo t₁' t₂' ∈ 𝓝 (t + 0) := by
        dsimp [t₁', t₂']
        exact Ioo_mem_nhds (by linarith) (by linarith)
      have hS_nhds : Ioo a₁ b₁ ∈ 𝓝 ((S ∘ fun h ↦ t + h) 0) := by
        simpa [Function.comp_def] using hIoo_S_nhds
      filter_upwards [hshift.preimage_mem_nhds ht_nhds,
        ((show ContinuousAt S (t + 0) by simpa using hS.continuousAt).comp hshift).preimage_mem_nhds
          hS_nhds] with h hh1 hh2
      rw [uIcc_of_le ha₁b₁]
      exact ⟨Ioo_subset_Icc_self hh1, Ioo_subset_Icc_self hh2⟩
    have hR_bound : ∀ᶠ h in 𝓝 (0 : ℝ), ‖R (t + h)‖ ≤ M' * ‖S (t + h) - S t‖ * ‖h‖ := by
      filter_upwards [hev_mem] with h ⟨ht_mem, hS_mem⟩
      have h0St_sub_ab : [[(0 : ℝ), S t]] ⊆ [[a₁, b₁]] := by
        rw [uIcc_of_le ha₁b₁]; dsimp [a₁, b₁]
        exact uIcc_subset_Icc
          ⟨by linarith [min_le_left (0 : ℝ) (S t)], by linarith [le_max_left (0 : ℝ) (S t)]⟩
          ⟨by linarith [min_le_right (0 : ℝ) (S t)], by linarith [le_max_right (0 : ℝ) (S t)]⟩
      have hab_sub' : [[a₁, b₁]] ⊆ [[a₁', b₁']] := by
        rw [uIcc_of_le ha₁b₁, uIcc_of_le ha₁'b₁']; dsimp [a₁, b₁, a₁', b₁']
        exact Icc_subset_Icc (by linarith) (by linarith)
      have huIcc_sub : [[S t, S (t + h)]] ⊆ [[a₁, b₁]] :=
        uIcc_subset_uIcc (h0St_sub_ab right_mem_uIcc) hS_mem
      have hlip : ∀ σ ∈ Ι (S t) (S (t + h)), ‖g σ (t + h) - g σ t‖ ≤ M' * ‖h‖ := fun σ hσ ↦ by
        have hσ_ab : σ ∈ [[a₁, b₁]] := huIcc_sub (uIoc_subset_uIcc hσ)
        have hσ_ab' : σ ∈ [[a₁', b₁']] := hab_sub' hσ_ab
        have hd_on : ∀ r ∈ Icc t₁' t₂',
            HasDerivWithinAt (fun τ ↦ g σ τ) (deriv (fun τ ↦ g σ τ) r) (Icc t₁' t₂') r :=
          fun r hr ↦ (((hg_rect (σ, r) ⟨hσ_ab', hsub_t' hr⟩).contDiffAt
            (by
              have hrect_nhds : [[a₁', b₁']] ×ˢ Ioo t₁ t₂ ∈ 𝓝 (σ, r) := by
                rw [mem_nhds_prod_iff]
                refine ⟨Ioo a₁' b₁', ?_, Ioo t₁ t₂, isOpen_Ioo.mem_nhds (hsub_t' hr),
                  prod_mono (by rw [uIcc_of_le ha₁'b₁']; exact Ioo_subset_Icc_self) subset_rfl⟩
                have hσ_icc := hσ_ab
                rw [uIcc_of_le ha₁b₁] at hσ_icc
                dsimp [a₁, b₁, a₁', b₁'] at hσ_icc ⊢
                exact Ioo_mem_nhds (by linarith [hσ_icc.1]) (by linarith [hσ_icc.2])
              exact hrect_nhds)).comp r
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
              one_ne_zero |>.hasDerivAt.hasDerivWithinAt
        have ht_in' : t ∈ Icc t₁' t₂' := by dsimp [t₁', t₂']; exact ⟨by linarith, by linarith⟩
        simpa [add_sub_cancel_left] using
          (convex_Icc t₁' t₂').norm_image_sub_le_of_norm_hasDerivWithin_le hd_on
            (fun r hr ↦ by
              simpa only [fderiv_apply_one_eq_deriv, Function.uncurry_def] using
                (hM (σ, r) ⟨hσ_ab', hr⟩).trans (le_max_left M 0))
            ht_in' ht_mem
      calc ‖R (t + h)‖ ≤ M' * ‖h‖ * |S (t + h) - S t| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hlip
        _ = M' * ‖S (t + h) - S t‖ * ‖h‖ := by simp only [Real.norm_eq_abs]; ring
    have hS_bigO : (fun h : ℝ ↦ S (t + h) - S t) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      simpa using ((show DifferentiableAt ℝ S (t + 0) by simpa using hS.differentiableAt).comp
        (0 : ℝ) ((differentiableAt_const t).add differentiableAt_id)).isBigO_sub
    have hprod : (fun h : ℝ ↦ M' * ‖S (t + h) - S t‖ * ‖h‖) =o[𝓝 0] (fun h : ℝ ↦ h) := by
      have h3 : (fun h : ℝ ↦ ‖h‖) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]
        simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto
      simpa [mul_assoc] using (hS_bigO.norm_left.mul_isLittleO h3).const_mul_left M'
    have hR0 : R t = 0 := by simp [R]
    simp only [hR0, sub_zero, smul_zero]
    exact Asymptotics.IsLittleO.of_bound fun c hc ↦ by
      filter_upwards [hR_bound, hprod.bound hc] with h h1 h2
      rw [Real.norm_of_nonneg (by positivity)] at h2; exact h1.trans h2
  have hev_eq : (fun τ ↦ ∫ σ in (0 : ℝ)..S τ, g σ τ) =ᶠ[𝓝 t]
      (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t) + g (S t) t * (S τ - S t) +
        (A τ + B τ + R τ)) := by
    have hIoo_S_nhds : Ioo a₁ b₁ ∈ 𝓝 (S t) := by
      dsimp [a₁, b₁]
      exact Ioo_mem_nhds (by linarith [min_le_right (0 : ℝ) (S t)])
        (by linarith [le_max_right (0 : ℝ) (S t)])
    filter_upwards [(show ContinuousAt S t from hS.continuousAt).preimage_mem_nhds hIoo_S_nhds,
      Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with τ hSτ_ioo hτ
    have hSτ' : S τ ∈ [[a₁', b₁']] := by
      rw [uIcc_of_le ha₁'b₁']; dsimp [a₁, b₁, a₁', b₁'] at hSτ_ioo ⊢
      exact ⟨by linarith [hSτ_ioo.1], by linarith [hSτ_ioo.2]⟩
    have hcτ := hc_slice τ hτ
    have hi1 := (hcτ.mono (uIcc_subset_uIcc (h0St_sub right_mem_uIcc) hSτ')).intervalIntegrable
      (μ := volume)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcτ.mono h0St_sub).intervalIntegrable (μ := volume)) hi1).symm
    have hsub := intervalIntegral.integral_sub hi1
      (((hc_slice t ht_ioo).mono (uIcc_subset_uIcc (h0St_sub right_mem_uIcc)
        hSτ')).intervalIntegrable (μ := volume))
    dsimp [A, B, R] at hsub ⊢; linarith
  exact ((hbase1.add hbase2).add ((hA.add hB).add hR) |>.congr_deriv
    (by ring)).congr_of_eventuallyEq hev_eq

private lemma hasDerivAt_integral_fixed_limits {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2})
    (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ σ in a..b, g σ τ) (∫ σ in a..b, deriv (fun r ↦ g σ r) t) t :=
  hasDerivAt_integral_fixed_limits_on
    (hg.mono fun _ hp ↦ lt_of_lt_of_le (half_pos ht) hp.2.1.le)
    ⟨half_lt_self ht, lt_add_one t⟩

private lemma hasDerivAt_integral_zero_to_moving {g : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {S' : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2})
    {t : ℝ} (ht : 0 < t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun τ ↦ ∫ σ in (0 : ℝ)..S τ, g σ τ)
      ((∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t) + S' * g (S t) t) t :=
  hasDerivAt_integral_zero_to_moving_of_at
    (fun σ _ ↦ (hg (σ, t) ht).contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds ht))
    hS

/-- Leibniz rule for differentiation under an integral sign with two moving limits `a τ` and
`b τ` under local `C^1` regularity near `[[a t, b t]] × {t}`. -/
lemma hasDerivAt_integral_moving_bounds_of_at {g : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {a' b' t : ℝ}
    (hg : ∀ σ ∈ uIcc (a t) (b t), ContDiffAt ℝ 1 (Function.uncurry g) (σ, t))
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun τ ↦ ∫ σ in a τ..b τ, g σ τ)
      (b' * g (b t) t - a' * g (a t) t + ∫ σ in a t..b t, deriv (fun r ↦ g σ r) t) t := by
  let c : ℝ := a t
  let gTilde : ℝ → ℝ → ℝ := fun u τ ↦ g (c + u) τ
  have hgTilde_at : ∀ {u : ℝ}, c + u ∈ uIcc (a t) (b t) →
      ContDiffAt ℝ 1 (Function.uncurry gTilde) (u, t) := fun {u} hu ↦
    (hg (c + u) hu).comp (u, t) ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hu_b : ∀ u ∈ uIcc (0 : ℝ) (b t - c), c + u ∈ uIcc (a t) (b t) := by
    intro u hu
    rcases le_total (a t) (b t) with hab | hba
    · rw [uIcc_of_le (sub_nonneg.mpr hab)] at hu
      exact Icc_subset_uIcc ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [uIcc_of_ge (sub_nonpos.mpr hba)] at hu
      exact Icc_subset_uIcc' ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_a : ∀ u ∈ uIcc (0 : ℝ) (a t - c), c + u ∈ uIcc (a t) (b t) := by
    intro u hu
    have hu0 : u = 0 := by
      rw [show a t - c = 0 from sub_self _, uIcc_self, mem_singleton_iff] at hu; exact hu
    subst hu0; simp [c]
  have hb_int := hasDerivAt_integral_zero_to_moving_of_at
    (fun u hu ↦ hgTilde_at (hu_b u hu)) (hb.sub_const c)
  have ha_int := hasDerivAt_integral_zero_to_moving_of_at
    (fun u hu ↦ hgTilde_at (hu_a u hu)) (ha.sub_const c)
  obtain ⟨a₁, b₁, t₁, t₂, ha₁, hb₁, ht₁, ht₂, hg_box⟩ := exists_contDiffOn_box_of_uIcc hg
  have ha_mem : a t ∈ Ioo a₁ b₁ := ⟨ha₁.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb₁⟩
  have hb_mem : b t ∈ Ioo a₁ b₁ :=
    ⟨ha₁.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb₁⟩
  have hev : (fun τ ↦ ∫ σ in a τ..b τ, g σ τ) =ᶠ[𝓝 t]
      (fun τ ↦
        (∫ u in (0 : ℝ)..(b τ - c), gTilde u τ) - (∫ u in (0 : ℝ)..(a τ - c), gTilde u τ)) := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha_mem),
      hb.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hb_mem),
      isOpen_Ioo.mem_nhds ⟨ht₁, ht₂⟩] with τ haτ hbτ hτ
    have hc_ioo : ContinuousOn (fun σ ↦ g σ τ) (Ioo a₁ b₁) :=
      (hg_box.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hσ ↦ ⟨hσ, hτ⟩)).continuousOn
    have hint_ca := (hc_ioo.mono (uIcc_subset_Ioo ha_mem haτ)).intervalIntegrable (μ := volume)
    have hint_ab := (hc_ioo.mono (uIcc_subset_Ioo haτ hbτ)).intervalIntegrable (μ := volume)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_ca hint_ab
    have hshift_b : ∫ u in (0 : ℝ)..(b τ - c), gTilde u τ = ∫ σ in c..b τ, g σ τ := by
      dsimp [gTilde]
      rw [intervalIntegral.integral_comp_add_left c (f := fun σ ↦ g σ τ), add_zero,
        add_sub_cancel]
    have hshift_a : ∫ u in (0 : ℝ)..(a τ - c), gTilde u τ = ∫ σ in c..a τ, g σ τ := by
      dsimp [gTilde]
      rw [intervalIntegral.integral_comp_add_left c (f := fun σ ↦ g σ τ), add_zero,
        add_sub_cancel]
    rw [hshift_b, hshift_a, ← hadj]; ring
  refine ((hb_int.sub ha_int).congr_of_eventuallyEq hev).congr_deriv ?_
  have hgb : gTilde (b t - c) t = g (b t) t := by simp [gTilde]
  have hga : gTilde (a t - c) t = g (a t) t := by simp [gTilde]
  have ha_zero : ∫ u in (0 : ℝ)..(a t - c), deriv (fun r ↦ gTilde u r) t = 0 := by simp [c]
  have hb_shift : ∫ u in (0 : ℝ)..(b t - c), deriv (fun r ↦ gTilde u r) t =
      ∫ σ in a t..b t, deriv (fun r ↦ g σ r) t := by
    dsimp [gTilde]
    rw [intervalIntegral.integral_comp_add_left c (f := fun σ ↦ deriv (fun r ↦ g σ r) t),
      add_zero, add_sub_cancel]
  rw [hgb, hga, ha_zero, hb_shift]; ring

private lemma hasDerivAt_integral_moving_bounds {g : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {a' b' : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) {p : ℝ × ℝ | 0 < p.2})
    {t : ℝ} (ht : 0 < t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun τ ↦ ∫ σ in a τ..b τ, g σ τ)
      (b' * g (b t) t - a' * g (a t) t + ∫ σ in a t..b t, deriv (fun r ↦ g σ r) t) t := by
  have hev : (fun τ ↦ ∫ σ in a τ..b τ, g σ τ) =ᶠ[𝓝 t]
      (fun τ ↦ (∫ σ in (0 : ℝ)..b τ, g σ τ) - (∫ σ in (0 : ℝ)..a τ, g σ τ)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hc := continuous_space_of_contDiffOn hg hτ
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (a τ)) (hc.intervalIntegrable (a τ) (b τ))]
  have hcont_dt := continuous_partial_time_space hg ht
  have hadj_dt : (∫ σ in (0 : ℝ)..b t, deriv (fun r ↦ g σ r) t) -
      (∫ σ in (0 : ℝ)..a t, deriv (fun r ↦ g σ r) t) =
      ∫ σ in a t..b t, deriv (fun r ↦ g σ r) t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_dt.intervalIntegrable 0 (a t)) (hcont_dt.intervalIntegrable (a t) (b t))]
  convert ((hasDerivAt_integral_zero_to_moving hg ht hb).sub
    (hasDerivAt_integral_zero_to_moving hg ht ha)).congr_of_eventuallyEq hev using 1; linarith

/-- Local `C^k` regularity of the moving-limit integral `(x, t) ↦ ∫ u in a t..x, f u t`. -/
lemma contDiffAt_intervalIntegral_from_boundary {k : ℕ} {f : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    {x₀ t₀ : ℝ} (hk : 1 ≤ k)
    (hf : ∀ u ∈ uIcc (a t₀) x₀, ContDiffAt ℝ k (Function.uncurry f) (u, t₀))
    (ha : ContDiffAt ℝ k a t₀) :
    ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ ∫ u in a p.2..p.1, f u p.2) (x₀, t₀) := by
  obtain ⟨a₁, b₁, t₁, t₂, ha₁, hb₁, ht₁, ht₂, hf_box⟩ := exists_contDiffOn_box_of_uIcc hf
  have ha_mem : a t₀ ∈ Ioo a₁ b₁ := ⟨ha₁.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb₁⟩
  have hx_mem : x₀ ∈ Ioo a₁ b₁ :=
    ⟨ha₁.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb₁⟩
  obtain ⟨u_a, hu_a_nhds, ha_cd⟩ := ha.contDiffOn le_rfl (by simp)
  have ht_mem : u_a ∩ a ⁻¹' Ioo a₁ b₁ ∩ Ioo t₁ t₂ ∈ 𝓝 t₀ :=
    inter_mem (inter_mem hu_a_nhds
      (ha.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha_mem)))
      (isOpen_Ioo.mem_nhds ⟨ht₁, ht₂⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht_mem
  let T : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
  have hT_sub : T ⊆ u_a ∩ a ⁻¹' Ioo a₁ b₁ ∩ Ioo t₁ t₂ := fun t ht ↦ by
    apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hT_open : IsOpen T := isOpen_Ioo
  have ht₀_T : t₀ ∈ T := ⟨by linarith, by linarith⟩
  have ha_T : ContDiffOn ℝ k a T :=
    ha_cd.mono (hT_sub.trans (inter_subset_left.trans inter_subset_left))
  let W : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ T
  have hW_open : IsOpen W := isOpen_Ioo.prod hT_open
  have hp₀_W : (x₀, t₀) ∈ W := ⟨hx_mem, ht₀_T⟩
  have hconv_mem : ∀ {x t s : ℝ}, x ∈ Ioo a₁ b₁ → t ∈ T → s ∈ [[(0 : ℝ), 1]] →
      a t + s * (x - a t) ∈ Ioo a₁ b₁ := by
    intro x t s hx ht hs
    have hat : a t ∈ Ioo a₁ b₁ := (hT_sub ht).1.2
    rw [uIcc_of_le zero_le_one] at hs
    have hcomb : a t + s * (x - a t) = (1 - s) • a t + s • x := by
      simp only [smul_eq_mul]; ring
    rw [hcomb]
    exact (convex_Ioo a₁ b₁) hat hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hap : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.2) (W ×ˢ [[(0 : ℝ), 1]]) :=
    ha_T.comp (contDiff_snd.comp contDiff_fst).contDiffOn (fun _ hq ↦ hq.1.2)
  have hmap : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ (a q.1.2 + q.2 * (q.1.1 - a q.1.2), q.1.2))
      (W ×ˢ [[(0 : ℝ), 1]]) :=
    (hap.add (contDiff_snd.contDiffOn.mul
      ((contDiff_fst.comp contDiff_fst).contDiffOn.sub hap))).prodMk
      (contDiff_snd.comp contDiff_fst).contDiffOn
  have hmap_sub : ∀ q ∈ W ×ˢ [[(0 : ℝ), 1]],
      (a q.1.2 + q.2 * (q.1.1 - a q.1.2), q.1.2) ∈ Ioo a₁ b₁ ×ˢ Ioo t₁ t₂ :=
    fun q hq ↦ ⟨hconv_mem hq.1.1 hq.1.2 hq.2, (hT_sub hq.1.2).2⟩
  have hint := (hf_box.comp hmap hmap_sub).parametric_intervalIntegral (μ := volume)
    (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ f (a p.2 + s * (p.1 - a p.2)) p.2) hW_open
  have hprod_cd : ContDiffOn ℝ k
      (fun p : ℝ × ℝ ↦ (p.1 - a p.2) * ∫ s in (0 : ℝ)..1, f (a p.2 + s * (p.1 - a p.2)) p.2) W :=
    ((contDiff_fst.contDiffOn (s := W)).sub
      (ha_T.comp (contDiff_snd.contDiffOn (s := W)) (fun _ hp ↦ hp.2))).mul hint
  refine (hprod_cd.congr fun p hp ↦ ?_).contDiffAt (hW_open.mem_nhds hp₀_W)
  have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hcf : ContinuousOn (fun u ↦ f u p.2) (Ioo a₁ b₁) :=
    ((hf_box.of_le hk1).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hu ↦ ⟨hu, (hT_sub hp.2).2⟩)).continuousOn
  have hat : a p.2 ∈ Ioo a₁ b₁ := (hT_sub hp.2).1.2
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ ∫ u in a p.2..(a p.2 + r * (p.1 - a p.2)), f u p.2)
        ((p.1 - a p.2) * f (a p.2 + s * (p.1 - a p.2)) p.2) s := fun s hs ↦ by
    have hus : a p.2 + s * (p.1 - a p.2) ∈ Ioo a₁ b₁ := hconv_mem hp.1 hp.2 hs
    have hlin : HasDerivAt (fun r ↦ a p.2 + r * (p.1 - a p.2)) (p.1 - a p.2) s := by
      simpa using ((hasDerivAt_id s).mul_const (p.1 - a p.2)).const_add (a p.2)
    have hftc0 := intervalIntegral.integral_hasDerivAt_right
      ((hcf.mono (uIcc_subset_Ioo hat hus)).intervalIntegrable)
      (hcf.stronglyMeasurableAtFilter isOpen_Ioo _ hus)
      (hcf.continuousAt (isOpen_Ioo.mem_nhds hus))
    simpa [Function.comp_def, mul_comm] using hftc0.comp s hlin
  have hcont_s : ContinuousOn (fun s ↦ (p.1 - a p.2) * f (a p.2 + s * (p.1 - a p.2)) p.2)
      [[(0 : ℝ), 1]] :=
    continuousOn_const.mul (hcf.comp
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      (fun s hs ↦ hconv_mem hp.1 hp.2 hs))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_s.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel, intervalIntegral.integral_same,
    sub_zero] at hftc
  exact hftc.symm

/-! ### Canonical spatial inverse and 1D/2D inverse function calculus -/

/-- Connected domain around `[a t, b t]` where `∂_y f(y, t) > 0`. -/
abbrev spatialPosDomain (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {y : ℝ | ∀ z ∈ uIcc (a t) y ∪ uIcc (b t) y, 0 < deriv (fun w ↦ f w t) z}

/-- Canonical spatial inverse of `y ↦ f y t` on the connected open interval around `[a t, b t]`
where `∂_y f(y, t) > 0`. -/
def spatialInvOn (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Function.invFunOn (fun y ↦ f y t) (spatialPosDomain f a b t) x

/-- Defining equation for `spatialInvOn`. -/
@[simp]
theorem spatialInvOn_def (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (x t : ℝ) :
    spatialInvOn f a b x t = Function.invFunOn (fun y ↦ f y t)
      {y : ℝ | ∀ z ∈ uIcc (a t) y ∪ uIcc (b t) y, 0 < deriv (fun w ↦ f w t) z} x := rfl

private lemma Icc_subset_spatialPosDomain {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t : ℝ}
    (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y) :
    Icc (a t) (b t) ⊆ spatialPosDomain f a b t := by
  intro y hy z hz; apply hpos z
  rcases hz with hz1 | hz2
  · rw [uIcc_of_le hy.1] at hz1; exact ⟨hz1.1, hz1.2.trans hy.2⟩
  · rw [uIcc_of_ge hy.2] at hz2; exact ⟨hy.1.trans hz2.1, hz2.2⟩

private lemma isOpen_spatialPosDomain {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t : ℝ}
    (hcont_on : ∀ y₀ ∈ spatialPosDomain f a b t,
      ContinuousAt (fun z ↦ deriv (fun w ↦ f w t) z) y₀) :
    IsOpen (spatialPosDomain f a b t) := by
  rw [Metric.isOpen_iff]; intro y₀ hy₀
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hcont_on y₀ hy₀)
    (deriv (fun w ↦ f w t) y₀) (hy₀ y₀ (Or.inl right_mem_uIcc))
  refine ⟨ε, hε, fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hz_case : z ∈ uIcc (a t) y₀ ∪ uIcc (b t) y₀ ∨ z ∈ uIcc y₀ y := by
    rcases hz with hz1 | hz2
    · rcases uIcc_subset_uIcc_union_uIcc (a := a t) (b := y₀) (c := y) hz1 with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases uIcc_subset_uIcc_union_uIcc (a := b t) (b := y₀) (c := y) hz2 with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  rcases hz_case with h1 | h2
  · exact hy₀ z h1
  · have hz_dist : dist z y₀ < ε := by
      rw [Real.dist_eq, abs_lt]; have hy_abs := abs_lt.mp hy
      have := lt_min (by linarith : y₀ - ε < y₀) (by linarith : y₀ - ε < y)
      have := max_lt (by linarith : y₀ < y₀ + ε) (by linarith : y < y₀ + ε)
      constructor <;> linarith [h2.1, h2.2]
    have hdiff := abs_lt.mp (by simpa [Real.dist_eq] using hball hz_dist); linarith

private lemma uIcc_subset_endpoints_of_mem_Icc {c y₁ y₂ y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    uIcc c y ⊆ uIcc c y₁ ∪ uIcc c y₂ := by
  intro w hw; rcases le_total c y with hcy | hcy
  · rw [uIcc_of_le hcy] at hw; exact Or.inr (Icc_subset_uIcc ⟨hw.1, hw.2.trans hy.2⟩)
  · rw [uIcc_of_ge hcy] at hw
    exact Or.inl (uIcc_comm c y₁ ▸ Icc_subset_uIcc ⟨hy.1.trans hw.1, hw.2⟩)

private lemma strictMonoOn_spatialPosDomain {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t : ℝ} :
    StrictMonoOn (fun y ↦ f y t) (spatialPosDomain f a b t) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hsub : Icc y₁ y₂ ⊆ spatialPosDomain f a b t := by
    intro y hy z hz; rcases hz with hz1 | hz2
    · rcases uIcc_subset_endpoints_of_mem_Icc hy hz1 with h | h
      · exact hy₁ z (Or.inl h)
      · exact hy₂ z (Or.inl h)
    · rcases uIcc_subset_endpoints_of_mem_Icc hy hz2 with h | h
      · exact hy₁ z (Or.inr h)
      · exact hy₂ z (Or.inr h)
  have hpos_icc : ∀ y ∈ Icc y₁ y₂, 0 < deriv (fun w ↦ f w t) y := fun y hy ↦
    hsub hy y (Or.inl right_mem_uIcc)
  exact strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂)
    (fun y hy ↦
      (differentiableAt_of_deriv_ne_zero (hpos_icc y hy).ne').continuousAt.continuousWithinAt)
    (fun y hy ↦ hpos_icc y (interior_subset hy))
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

/-- Membership in `[a t, b t]` and right-inverse property `f (spatialInvOn f a b x t) t = x` for
`x` between `f (a t) t` and `f (b t) t`. -/
lemma spatialInvOn_mem_and_apply {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t x : ℝ}
    (hab : a t ≤ b t) (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx : x ∈ Icc (f (a t) t) (f (b t) t)) :
    spatialInvOn f a b x t ∈ Icc (a t) (b t) ∧ f (spatialInvOn f a b x t) t = x := by
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc hab
    (fun y hy ↦ (differentiableAt_of_deriv_ne_zero (hpos y hy).ne').continuousAt.continuousWithinAt)
    hx
  have hsub := Icc_subset_spatialPosDomain hpos
  have himg : x ∈ (fun y ↦ f y t) '' spatialPosDomain f a b t := ⟨y₀, hsub hy₀_mem, hy₀_eq⟩
  have hdom := Function.invFunOn_mem himg; have heq := Function.invFunOn_eq himg
  refine ⟨⟨?_, ?_⟩, heq⟩
  · by_contra hlt; push Not at hlt
    linarith [hx.1, heq, strictMonoOn_spatialPosDomain hdom (hsub (left_mem_Icc.mpr hab)) hlt]
  · by_contra hlt; push Not at hlt
    linarith [hx.2, heq, strictMonoOn_spatialPosDomain (hsub (right_mem_Icc.mpr hab)) hdom hlt]

/-- Left-inverse property `spatialInvOn f a b (f y t) t = y` for `y ∈ [a t, b t]`. -/
lemma spatialInvOn_left_inv {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t y : ℝ}
    (hpos : ∀ w ∈ Icc (a t) (b t), 0 < deriv (fun z ↦ f z t) w)
    (hy : y ∈ Icc (a t) (b t)) : spatialInvOn f a b (f y t) t = y := by
  have hsub := Icc_subset_spatialPosDomain hpos
  have himg : f y t ∈ (fun w ↦ f w t) '' spatialPosDomain f a b t := ⟨y, hsub hy, rfl⟩
  exact strictMonoOn_spatialPosDomain.injOn
    (Function.invFunOn_mem himg) (hsub hy) (Function.invFunOn_eq himg)

/-- Open-interval membership `spatialInvOn f a b x t ∈ (a t, b t)` for `x` in
`(f (a t) t, f (b t) t)`. -/
lemma spatialInvOn_mem_Ioo {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t x : ℝ}
    (hab : a t ≤ b t) (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx : x ∈ Ioo (f (a t) t) (f (b t) t)) :
    spatialInvOn f a b x t ∈ Ioo (a t) (b t) := by
  obtain ⟨hmem, happly⟩ := spatialInvOn_mem_and_apply hab hpos (Ioo_subset_Icc_self hx)
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  · have : f (a t) t = x := by rw [heq, happly]
    linarith [hx.1]
  · have : f (b t) t = x := by rw [← heq, happly]
    linarith [hx.2]

private lemma contDiffAt_spatialInvOn_space_and_right_of_at {n : ℕ} {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {t x : ℝ} (hn : 1 ≤ n) (hab : a t ≤ b t)
    (hf_cd : ∀ y ∈ Icc (a t) (b t), ContDiffAt ℝ n (fun z ↦ f z t) y)
    (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx : x ∈ Icc (f (a t) t) (f (b t) t)) :
    ContDiffAt ℝ n (fun z ↦ spatialInvOn f a b z t) x ∧
      ∀ᶠ z in 𝓝 x, f (spatialInvOn f a b z t) t = z := by
  have hn_ne : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨hy_mem, happly⟩ := spatialInvOn_mem_and_apply hab hpos hx
  set y₀ := spatialInvOn f a b x t
  let e : ℝ ≃L[ℝ] ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 _ (hpos y₀ hy_mem).ne')).toContinuousLinearEquiv
  have hcd_at : ContDiffAt ℝ n (fun y ↦ f y t) y₀ := hf_cd y₀ hy_mem
  have hfderiv : HasFDerivAt (fun y ↦ f y t) (e : ℝ →L[ℝ] ℝ) y₀ :=
    (hcd_at.differentiableAt hn_ne).hasDerivAt.hasFDerivAt
  let g := hcd_at.localInverse hfderiv hn_ne
  have hg_cd : ContDiffAt ℝ n g x := happly ▸ hcd_at.to_localInverse hfderiv hn_ne
  have hg_val : g x = y₀ := happly ▸ hcd_at.localInverse_apply_image hfderiv hn_ne
  have hright : ∀ᶠ z in 𝓝 x, f (g z) t = z :=
    happly ▸ (hcd_at.hasStrictFDerivAt hfderiv hn_ne).eventually_right_inverse
  have hderiv_cont : ContinuousAt (fun z ↦ deriv (fun w ↦ f w t) z) y₀ := by
    have hcd1 := hcd_at.of_le (Nat.one_le_cast.mpr hn)
    have heq : (fun z ↦ fderiv ℝ (fun w ↦ f w t) z 1) = (fun z ↦ deriv (fun w ↦ f w t) z) :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv
    rw [← heq]
    exact ((hcd1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.clm_apply
      continuousAt_const)
  have hpos_nhds : ∀ᶠ y in 𝓝 y₀, 0 < deriv (fun w ↦ f w t) y :=
    hderiv_cont.eventually (Ioi_mem_nhds (hpos y₀ hy_mem))
  have hg_in_U : ∀ᶠ z in 𝓝 x, g z ∈ spatialPosDomain f a b t := by
    obtain ⟨u_pos, hu_nhds, hu_open, hy₀_u⟩ := eventually_nhds_iff.mp hpos_nhds
    rcases Metric.isOpen_iff.mp hu_open y₀ hy₀_u with ⟨ε, hε, hball⟩
    have hy₀_dom : y₀ ∈ spatialPosDomain f a b t := Icc_subset_spatialPosDomain hpos hy_mem
    filter_upwards [hg_cd.continuousAt.preimage_mem_nhds
      (hg_val ▸ Metric.ball_mem_nhds y₀ hε)] with z hz w hw
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
    have hw_case : w ∈ uIcc (a t) y₀ ∪ uIcc (b t) y₀ ∨ w ∈ uIcc y₀ (g z) := by
      rcases hw with hw1 | hw2
      · rcases uIcc_subset_uIcc_union_uIcc (a := a t) (b := y₀) (c := g z) hw1 with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
      · rcases uIcc_subset_uIcc_union_uIcc (a := b t) (b := y₀) (c := g z) hw2 with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    rcases hw_case with h1 | h2
    · exact hy₀_dom w h1
    · apply hu_nhds; apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have hz_abs := abs_lt.mp hz
      have := lt_min (by linarith : y₀ - ε < y₀) (by linarith : y₀ - ε < g z)
      have := max_lt (by linarith : y₀ < y₀ + ε) (by linarith : g z < y₀ + ε)
      constructor <;> linarith [h2.1, h2.2]
  have hev : (fun z ↦ spatialInvOn f a b z t) =ᶠ[𝓝 x] g := by
    filter_upwards [hright, hg_in_U] with z hz_eq hz_U
    have himg : z ∈ (fun y ↦ f y t) '' spatialPosDomain f a b t := ⟨g z, hz_U, hz_eq⟩
    exact strictMonoOn_spatialPosDomain.injOn (Function.invFunOn_mem himg) hz_U
      ((Function.invFunOn_eq himg).trans hz_eq.symm)
  refine ⟨hg_cd.congr_of_eventuallyEq hev, ?_⟩
  filter_upwards [hev, hright] with z hzeq hz_r; rw [hzeq, hz_r]

/-- Spatial derivative of `z ↦ spatialInvOn f a b z t` at `x ∈ [f (a t) t, f (b t) t]` under
local `C^1` regularity along `[a t, b t]`. -/
lemma hasDerivAt_spatialInvOn_space_of_at {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t x : ℝ}
    (hab : a t ≤ b t) (hf_cd : ∀ y ∈ Icc (a t) (b t), ContDiffAt ℝ 1 (fun z ↦ f z t) y)
    (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx : x ∈ Icc (f (a t) t) (f (b t) t)) :
    HasDerivAt (fun z ↦ spatialInvOn f a b z t)
      (1 / deriv (fun w ↦ f w t) (spatialInvOn f a b x t)) x := by
  obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply hab hpos hx
  obtain ⟨hcd, hright⟩ := contDiffAt_spatialInvOn_space_and_right_of_at le_rfl hab hf_cd hpos hx
  simpa [one_div] using
    (((hf_cd _ hy_mem).differentiableAt one_ne_zero).hasDerivAt.of_local_left_inverse
      hcd.continuousAt (hpos (spatialInvOn f a b x t) hy_mem).ne' hright)

private lemma hasDerivAt_spatialInvOn_space {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t x : ℝ}
    (hab : a t ≤ b t) (hf_cd : ContDiff ℝ 1 (fun y ↦ f y t))
    (hpos : ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx : x ∈ Icc (f (a t) t) (f (b t) t)) :
    HasDerivAt (fun z ↦ spatialInvOn f a b z t)
      (1 / deriv (fun w ↦ f w t) (spatialInvOn f a b x t)) x :=
  hasDerivAt_spatialInvOn_space_of_at hab (fun _ _ ↦ hf_cd.contDiffAt) hpos hx

/-- 2D `C^n` local regularity of `(x, t) ↦ spatialInvOn f a b x t` in the open moving domain
`f(a t, t) < x < f(b t, t)` when `f` is `C^n` near `(spatialInvOn f a b x₀ t₀, t₀)`. -/
lemma contDiffAt_spatialInvOn_2d_of_at {n : ℕ} {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x₀ t₀ : ℝ}
    (hn : 1 ≤ n)
    (hf_at0 : ContDiffAt ℝ n (Function.uncurry f) (spatialInvOn f a b x₀ t₀, t₀))
    (ha_cont : ContinuousAt a t₀) (hb_cont : ContinuousAt b t₀)
    (hab : ∀ᶠ t in 𝓝 t₀, a t ≤ b t)
    (hpos : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx₀ : x₀ ∈ Ioo (f (a t₀) t₀) (f (b t₀) t₀)) :
    ContDiffAt ℝ n (Function.uncurry (spatialInvOn f a b)) (x₀, t₀) := by
  obtain ⟨hy₀_mem, happly₀⟩ := spatialInvOn_mem_and_apply hab.self_of_nhds
    hpos.self_of_nhds (Ioo_subset_Icc_self hx₀)
  have hy₀_ioo := spatialInvOn_mem_Ioo hab.self_of_nhds hpos.self_of_nhds hx₀
  set y₀ := spatialInvOn f a b x₀ t₀
  have hfy_pos : 0 < deriv (fun w ↦ f w t₀) y₀ := hpos.self_of_nhds y₀ hy₀_mem
  let fy := deriv (fun w ↦ f w t₀) y₀; let ft := deriv (fun r ↦ f y₀ r) t₀
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (fy * v.1 + ft * v.2, v.2), invFun := fun w ↦ ((w.1 - ft * w.2) / fy, w.2),
      left_inv := fun v ↦ Prod.ext
        (by dsimp; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hfy_pos.ne']) rfl,
      right_inv := fun w ↦ Prod.ext
        (by dsimp; rw [mul_div_cancel₀ _ hfy_pos.ne', sub_add_cancel]) rfl,
      map_add' := fun _ _ ↦ Prod.ext (by dsimp; ring) rfl,
      map_smul' := fun _ _ ↦ Prod.ext (by dsimp; ring) rfl }
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (f p.1 p.2, p.2)
  have hF_cd : ContDiffAt ℝ n F (y₀, t₀) := hf_at0.prodMk contDiffAt_snd
  have hF_fderiv : HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (y₀, t₀) := by
    have hf_at := ((hf_at0.of_le (by exact_mod_cast hn)).differentiableAt one_ne_zero).hasFDerivAt
    have hfx : fderiv ℝ (Function.uncurry f) (y₀, t₀) (1, 0) = fy :=
      (hf_at.comp_hasDerivAt y₀ (hasDerivAt_slice_space y₀ t₀)).deriv.symm
    have hft : fderiv ℝ (Function.uncurry f) (y₀, t₀) (0, 1) = ft :=
      (hf_at.comp_hasDerivAt t₀ (hasDerivAt_slice_time y₀ t₀)).deriv.symm
    have hf1 : HasFDerivAt (Function.uncurry f)
        (fy • ContinuousLinearMap.fst ℝ ℝ ℝ + ft • ContinuousLinearMap.snd ℝ ℝ ℝ) (y₀, t₀) := by
      convert hf_at using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      nth_rw 2 [hv]; rw [map_add, map_smul, map_smul, hfx, hft]
      simp only [smul_eq_mul, add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring
    exact hf1.prodMk hasFDerivAt_snd
  have hn_ne : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let G := hF_cd.localInverse hF_fderiv hn_ne
  have hFy₀ : F (y₀, t₀) = (x₀, t₀) := Prod.ext happly₀ rfl
  have hG_cd : ContDiffAt ℝ n G (x₀, t₀) := hFy₀ ▸ hF_cd.to_localInverse hF_fderiv hn_ne
  let g : ℝ × ℝ → ℝ := fun p ↦ (G p).1
  have hg_cd : ContDiffAt ℝ n g (x₀, t₀) := contDiffAt_fst.comp (x₀, t₀) hG_cd
  have hG0 : G (x₀, t₀) = (y₀, t₀) := hFy₀ ▸ hF_cd.localInverse_apply_image hF_fderiv hn_ne
  have hright : ∀ᶠ p in 𝓝 (x₀, t₀), F (G p) = p :=
    hFy₀ ▸ (hF_cd.hasStrictFDerivAt hF_fderiv hn_ne).eventually_right_inverse
  have hev_ab : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), a p.2 < g p ∧ g p < b p.2 := by
    have hpos_a : 0 < g (x₀, t₀) - a t₀ := by
      change 0 < (G (x₀, t₀)).1 - a t₀; rw [hG0]; linarith [hy₀_ioo.1]
    have hpos_b : 0 < b t₀ - g (x₀, t₀) := by
      change 0 < b t₀ - (G (x₀, t₀)).1; rw [hG0]; linarith [hy₀_ioo.2]
    filter_upwards [(hg_cd.continuousAt.sub (ha_cont.comp continuousAt_snd)).eventually
        (Ioi_mem_nhds hpos_a),
      ((hb_cont.comp continuousAt_snd).sub hg_cd.continuousAt).eventually
        (Ioi_mem_nhds hpos_b)] with p hpa hpb
    exact ⟨by linarith [show 0 < g p - a p.2 from hpa], by linarith [show 0 < b p.2 - g p from hpb]⟩
  have hev_eq : Function.uncurry (spatialInvOn f a b) =ᶠ[𝓝 (x₀, t₀)] g := by
    filter_upwards [hright, hev_ab,
      continuousAt_snd.eventually
        (p := fun τ ↦ ∀ y ∈ Icc (a τ) (b τ), 0 < deriv (fun w ↦ f w τ) y) hpos]
      with p hp ⟨hga, hgb⟩ hppos
    have hG2 : (G p).2 = p.2 := show (F (G p)).2 = p.2 from congrArg Prod.snd hp
    have hG1 : f (g p) p.2 = p.1 := by
      have := congrArg Prod.fst hp; dsimp [F, g] at this ⊢; rwa [hG2] at this
    dsimp only [Function.uncurry]; rw [← hG1]
    exact spatialInvOn_left_inv hppos ⟨hga.le, hgb.le⟩
  exact hg_cd.congr_of_eventuallyEq hev_eq

private lemma contDiffAt_spatialInvOn_2d {n : ℕ} {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x₀ t₀ : ℝ}
    (hn : 1 ≤ n) (ht₀ : 0 < t₀)
    (hf_reg : ContDiffOn ℝ n (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2})
    (ha_cont : ContinuousAt a t₀) (hb_cont : ContinuousAt b t₀)
    (hab : ∀ᶠ t in 𝓝 t₀, a t ≤ b t)
    (hpos : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx₀ : x₀ ∈ Ioo (f (a t₀) t₀) (f (b t₀) t₀)) :
    ContDiffAt ℝ n (Function.uncurry (spatialInvOn f a b)) (x₀, t₀) :=
  contDiffAt_spatialInvOn_2d_of_at hn
    ((hf_reg (spatialInvOn f a b x₀ t₀, t₀) ht₀).contDiffAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds ht₀))
    ha_cont hb_cont hab hpos hx₀

/-- Local 2D `C^n` regularity of `spatialInvOn f a b` on `[f(a t₀, t₀), f(b t₀, t₀)]`. -/
lemma contDiffAt_spatialInvOn_2d_of_at_Icc {n : ℕ} {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {x₀ t₀ : ℝ} (hn : 1 ≤ n)
    (hf_cd : ∀ y ∈ Icc (a t₀) (b t₀), ContDiffAt ℝ n (Function.uncurry f) (y, t₀))
    (ha_cont : ContinuousAt a t₀) (hb_cont : ContinuousAt b t₀)
    (hab : ∀ᶠ t in 𝓝 t₀, a t ≤ b t)
    (hpos : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) y)
    (hx₀ : x₀ ∈ Icc (f (a t₀) t₀) (f (b t₀) t₀)) :
    ContDiffAt ℝ n (Function.uncurry (spatialInvOn f a b)) (x₀, t₀) := by
  obtain ⟨hy₀_mem, happly₀⟩ := spatialInvOn_mem_and_apply hab.self_of_nhds hpos.self_of_nhds hx₀
  set y₀ := spatialInvOn f a b x₀ t₀
  have hderiv_cont : ContinuousAt (Function.uncurry fun w r ↦ deriv (fun z ↦ f z r) w)
      (y₀, t₀) :=
    (contDiffAt_partial_space (n := 0)
      ((hf_cd y₀ hy₀_mem).of_le (by exact_mod_cast hn))).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hderiv_cont
    (deriv (fun w ↦ f w t₀) y₀) (hpos.self_of_nhds y₀ hy₀_mem)
  let ε := r / 2; have hε : 0 < ε := half_pos hr_pos
  let aTilde : ℝ → ℝ := fun t ↦ min (a t) (y₀ - ε)
  let bTilde : ℝ → ℝ := fun t ↦ max (b t) (y₀ + ε)
  have ht_good : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ a t < y₀ + ε ∧ y₀ - ε < b t ∧
      ∀ z ∈ Icc (a t) (b t), 0 < deriv (fun w ↦ f w t) z := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hε) (lt_add_of_pos_right t₀ hε),
      ha_cont.eventually (Iio_mem_nhds (hy₀_mem.1.trans_lt (lt_add_of_pos_right y₀ hε))),
      hb_cont.eventually (Ioi_mem_nhds ((sub_lt_self y₀ hε).trans_le hy₀_mem.2)), hpos] with
      t ht ha hb hp
    exact ⟨ht, ha, hb, hp⟩
  have hpos_eps : ∀ {t z}, t ∈ Ioo (t₀ - ε) (t₀ + ε) → z ∈ Icc (y₀ - ε) (y₀ + ε) →
      0 < deriv (fun w ↦ f w t) z := fun {t z} ht hz ↦ by
    have hdist : dist (z, t) (y₀, t₀) < r := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      dsimp [ε] at hz ht ⊢
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hdiff := abs_lt.mp (by simpa [Real.dist_eq, Function.uncurry] using hr_ball hdist)
    linarith
  have hposTilde : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Icc (aTilde t) (bTilde t), 0 < deriv (fun w ↦ f w t) y := by
    filter_upwards [ht_good] with t ⟨ht, _, _, hpos_t⟩ y hy
    rcases lt_or_ge y (y₀ - ε) with h1 | h1
    · exact hpos_t y ⟨(min_le_iff.mp hy.1).resolve_right (not_le_of_gt h1), by linarith⟩
    · rcases le_or_gt y (y₀ + ε) with h2 | h2
      · exact hpos_eps ht ⟨h1, h2⟩
      · exact hpos_t y ⟨by linarith, (le_max_iff.mp hy.2).resolve_right (not_le_of_gt h2)⟩
  have habTilde : ∀ᶠ t in 𝓝 t₀, aTilde t ≤ bTilde t := Filter.Eventually.of_forall fun t ↦
    (min_le_right (a t) (y₀ - ε)).trans (by linarith [le_max_right (b t) (y₀ + ε)])
  have hy₀_mem_abTilde : y₀ ∈ Icc (aTilde t₀) (bTilde t₀) :=
    ⟨(min_le_right (a t₀) (y₀ - ε)).trans (by linarith),
      (by linarith : y₀ ≤ y₀ + ε).trans (le_max_right (b t₀) (y₀ + ε))⟩
  have hy₀_eqTilde : spatialInvOn f aTilde bTilde x₀ t₀ = y₀ := by
    rw [← happly₀]; exact spatialInvOn_left_inv hposTilde.self_of_nhds hy₀_mem_abTilde
  have hx₀_iooTilde : x₀ ∈ Ioo (f (aTilde t₀) t₀) (f (bTilde t₀) t₀) := by
    have hsubTilde := Icc_subset_spatialPosDomain hposTilde.self_of_nhds
    rw [← happly₀]
    exact ⟨strictMonoOn_spatialPosDomain (hsubTilde (left_mem_Icc.mpr habTilde.self_of_nhds))
        (hsubTilde hy₀_mem_abTilde) ((min_le_right (a t₀) (y₀ - ε)).trans_lt (by linarith)),
      strictMonoOn_spatialPosDomain (hsubTilde hy₀_mem_abTilde)
        (hsubTilde (right_mem_Icc.mpr habTilde.self_of_nhds))
        ((by linarith : y₀ < y₀ + ε).trans_le (le_max_right (b t₀) (y₀ + ε)))⟩
  have hcdTilde : ContDiffAt ℝ n (Function.uncurry (spatialInvOn f aTilde bTilde)) (x₀, t₀) :=
    contDiffAt_spatialInvOn_2d_of_at hn (hy₀_eqTilde.symm ▸ hf_cd y₀ hy₀_mem)
      (ha_cont.min continuousAt_const) (hb_cont.max continuousAt_const)
      habTilde hposTilde hx₀_iooTilde
  have hdom_eq : ∀ᶠ t in 𝓝 t₀, spatialPosDomain f a b t = spatialPosDomain f aTilde bTilde t := by
    filter_upwards [ht_good] with t ⟨ht, ha_lt, hb_gt, _⟩
    ext y; constructor <;> intro hy z hz <;> rcases hz with hz | hz <;> rw [mem_uIcc] at hz
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_or_ge z (y₀ - ε) with hz_lt | hz_ge
        · exact hy z (Or.inl (Icc_subset_uIcc
            ⟨(min_le_iff.mp h1).resolve_right (not_le_of_gt hz_lt), h2⟩))
        · rcases le_or_gt z (y₀ + ε) with hz_le | hz_gt
          · exact hpos_eps ht ⟨hz_ge, hz_le⟩
          · exact hy z (Or.inl (Icc_subset_uIcc ⟨by linarith, h2⟩))
      · exact hy z (Or.inl (Icc_subset_uIcc' ⟨h1, h2.trans (min_le_left _ _)⟩))
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hy z (Or.inr (Icc_subset_uIcc ⟨(le_max_left _ _).trans h1, h2⟩))
      · rcases le_or_gt z (y₀ + ε) with hz_le | hz_gt
        · rcases le_or_gt (y₀ - ε) z with hz_ge | hz_lt
          · exact hpos_eps ht ⟨hz_ge, hz_le⟩
          · exact hy z (Or.inr (Icc_subset_uIcc' ⟨h1, by linarith⟩))
        · exact hy z (Or.inr (Icc_subset_uIcc'
            ⟨h1, (le_max_iff.mp h2).resolve_right (not_le_of_gt hz_gt)⟩))
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hy z (Or.inl (Icc_subset_uIcc ⟨(min_le_left _ _).trans h1, h2⟩))
      · rcases le_or_gt z (y₀ - ε) with hz_le | hz_gt
        · exact hy z (Or.inl (Icc_subset_uIcc' ⟨h1, le_min h2 hz_le⟩))
        · exact hpos_eps ht ⟨hz_gt.le, h2.trans ha_lt.le⟩
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases le_or_gt (y₀ + ε) z with hz_ge | hz_lt
        · exact hy z (Or.inr (Icc_subset_uIcc ⟨max_le h1 hz_ge, h2⟩))
        · exact hpos_eps ht ⟨hb_gt.le.trans h1, hz_lt.le⟩
      · exact hy z (Or.inr (Icc_subset_uIcc' ⟨h1, h2.trans (le_max_left _ _)⟩))
  refine hcdTilde.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually
    (p := fun t ↦ spatialPosDomain f a b t = spatialPosDomain f aTilde bTilde t) hdom_eq] with p hp
  simp only [Function.uncurry, spatialInvOn, hp]

/-! ### Shared exponential integral identity -/

/-- Time derivative of `-δ ∫_0^{S(τ)} x*(σ, τ) dσ` evaluated as
`evolutionSourceAux δ L Tm C Ψ X0 X1 t` under local `C^2` regularity along `[0, S(t)] × {t}`. -/
lemma hasDerivAt_neg_delta_integral_xStar_of_at {δ : ℝ} {L Tm C : ℝ → ℝ}
    {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hδ : δ ≠ 0) (hC : C t ≠ 0) (hL : L t ≠ 0) (hΨ1 : Ψ (X1 t) t ≠ 0)
    (hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (y, t))
    (hS_pos : 0 < S t) (hS_diff : DifferentiableAt ℝ S t)
    (hburgers : ∀ y, InMovingDomain S y t →
      deriv (fun τ ↦ xStar y τ) t =
        deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
          2 * δ * xStar y t * deriv (fun z ↦ xStar z t) y)
    (hbc_S_flux : deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2 =
      -L t * deriv S t / (δ * C t))
    (hbc_S_val : xStar (S t) t = Tm t / (δ * C t))
    (hX0 : X0 t = xStar 0 t) (hX1 : X1 t = xStar (S t) t)
    (hxy0 : deriv (fun z ↦ xStar z t) 0 = 1 / Ψ (X0 t) t)
    (hxy1 : deriv (fun z ↦ xStar z t) (S t) = 1 / Ψ (X1 t) t) :
    HasDerivAt (fun τ ↦ -δ * ∫ σ in (0 : ℝ)..S τ, xStar σ τ)
      (evolutionSourceAux δ L Tm C Ψ X0 X1 t) t := by
  have h0S : uIcc (0 : ℝ) (S t) = Icc 0 (S t) := uIcc_of_le hS_pos.le
  have hint := hasDerivAt_integral_zero_to_moving_of_at
    (fun σ hσ ↦ (hx_at σ (h0S ▸ hσ)).of_le one_le_two) hS_diff.hasDerivAt
  have hae : (fun σ ↦ deriv (fun r ↦ xStar σ r) t) =ᶠ[ae (volume.restrict (Ι (0 : ℝ) (S t)))]
      (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
        2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) := by
    change ∀ᵐ σ ∂(volume.restrict (Ι (0 : ℝ) (S t))), _
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hS_pos.le]
    filter_upwards [ae_iff.mpr (by simp : volume {σ : ℝ | ¬ σ ≠ S t} = 0)] with σ hσ hmem
    exact hburgers σ ⟨ht, hmem.1, lt_of_le_of_ne hmem.2 hσ⟩
  have hftc_deriv : ∀ σ ∈ uIcc (0 : ℝ) (S t),
      HasDerivAt (fun w ↦ deriv (fun z ↦ xStar z t) w - δ * xStar w t ^ 2)
        (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
          2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) σ := fun σ hσ ↦ by
    have hσ_icc : σ ∈ Icc 0 (S t) := h0S ▸ hσ
    convert (hasDerivAt_space_of_at (contDiffAt_partial_space (n := 1) (hx_at σ hσ_icc))).sub
      (((hasDerivAt_space_of_at ((hx_at σ hσ_icc).of_le one_le_two)).pow 2).const_mul δ) using 1
    simp only [Nat.add_one_sub_one, pow_one]; ring
  have hftc_cont : ContinuousOn
      (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
        2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) (uIcc (0 : ℝ) (S t)) := by
    intro σ hσ
    have hσ_icc : σ ∈ Icc 0 (S t) := h0S ▸ hσ
    have h2 : ContDiffAt ℝ 2 (Function.uncurry xStar) (σ, t) := hx_at σ hσ_icc
    have h1 : ContDiffAt ℝ 1 (Function.uncurry xStar) (σ, t) := h2.of_le one_le_two
    have hxy1 : ContDiffAt ℝ 1 (Function.uncurry fun w r ↦ deriv (fun z ↦ xStar z r) w) (σ, t) :=
      contDiffAt_partial_space (n := 1) h2
    exact ((continuousAt_space_of_at (contDiffAt_partial_space (n := 0) hxy1)).sub
      ((continuousAt_const.mul (continuousAt_space_of_at (h1.of_le zero_le_one))).mul
        (continuousAt_space_of_at (hxy1.of_le zero_le_one)))).continuousWithinAt
  have hftc : ∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ xStar σ r) t =
      (deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2) -
        (deriv (fun z ↦ xStar z t) 0 - δ * xStar 0 t ^ 2) := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hftc_cont.intervalIntegrable
  have hS_deriv : deriv S t = -(δ * C t / L t) * (1 / Ψ (X1 t) t - δ * X1 t ^ 2) := by
    rw [← hxy1, hX1, hbc_S_flux]; field_simp [hδ, hC, hL]
  have hX1_sq : X1 t ^ 2 = (Tm t / (δ * C t)) ^ 2 := by rw [hX1, hbc_S_val]
  convert hint.const_mul (-δ) using 1
  rw [hftc, hS_deriv, hbc_S_val, ← hX0, hxy0, hxy1, hX1_sq]
  simp only [evolutionSourceAux_def]; field_simp [hδ, hC, hL, hΨ1]; ring

end Papers.arxiv_2207_08907
