module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v1), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_01585.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2205_01585.GreenIdentities

/-!
# Euler Surface Approximation, Approximate Volume Conservation, and Graph Criteria

Second-order Taylor approximation of the free-surface ODE flow map by the Euler surface map
$\mathcal{G}_E^\epsilon$, exact quadratic fluid-volume expansion, Proposition 2.5 approximate
volume conservation and graph/wall-avoidance criteria, sharpness, and a joint non-vacuity witness
for Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v1`),
§2.4, §2.8, and Appendix.

## Main declarations

- `Papers.arxiv_2205_01585.surfaceFlow_sub_eulerSurface_isBigO`,
  `Papers.arxiv_2205_01585.gradient_comp_surfaceFlow_sub_isBigO`,
  `Papers.arxiv_2205_01585.eulerSurface_endpoints_mem_wedgeBoundary`.
- `Papers.arxiv_2205_01585.eulerVolumeQuadCoeff`,
  `Papers.arxiv_2205_01585.eulerVolumeQuadCoeff_eq_ibp`,
  `Papers.arxiv_2205_01585.fluidVolume_eulerSurface_eq`.
- `Papers.arxiv_2205_01585.strictMonoOn_eulerSurface_x`,
  `Papers.arxiv_2205_01585.eulerSurface_mem_wedgeBoundary_iff_of_slope_lt`,
  `Papers.arxiv_2205_01585.proposition_2_5_approximate_volume_conservation`,
  `Papers.arxiv_2205_01585.isWedgePotential_xy`,
  `Papers.arxiv_2205_01585.eulerVolumeQuadCoeff_xy_ne_zero`,
  `Papers.arxiv_2205_01585.exists_nontrivial_proposition_2_5_witness`.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.4 (,
  , lines 553--600), §2.8 (,
  Remarks 2.6--2.7, lines 1247--1395), and Appendix (, lines 2300--2328).

## Formalization Notes

In Appendix  (lines 2306--2307, 2324--2325 of `arXiv:2205.01585v1`),
integrating $\frac{1}{2} \int_{-h}^h (\cdots)\,ds$ by parts omits $\frac{1}{2}$ on
boundary brackets; `eulerVolumeQuadCoeff_eq_ibp` records the exact factor $\frac{1}{2}$.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_01585
open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped NNReal Real InnerProductSpace Topology
/-! ### 1. Taylor and Euler Surface Approximation -/
/-- Second-order Taylor remainder estimate for the free-surface flow map relative to Euler's rule:
$\gamma(\epsilon) - \mathcal{G}_E^\epsilon(s) = O(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem surfaceFlow_sub_eulerSurface_isBigO {B s : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hs : s ∈ Icc (-B) B) {γ : ℝ → Plane} (hγ0 : γ 0 = point2 s B)
    (hγ : ∀ᶠ τ in 𝓝 0, HasDerivAt γ (gradient V (γ τ)) τ) :
    (fun ε ↦ γ ε - eulerSurface ε B V s) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have hp0 : point2 s B ∈ wedgeDomain := by
    rw [mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply, abs_le]; exact hs
  have hgrad_cd : ContDiffAt ℝ 1 (gradient V) (point2 s B) :=
    contDiffAt_gradient_of_contDiffAt (hV.contDiffAt hp0)
  obtain ⟨K, U, hU, hLip⟩ := hgrad_cd.exists_lipschitzOnWith
  have hγ_cont : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hγ.and (hγ_cont.eventually (hγ0.symm ▸ hU)))
  let M₀ : ℝ := ‖gradient V (point2 s B)‖
  have hnorm_cont : ContinuousAt (fun τ ↦ ‖gradient V (γ τ)‖) 0 :=
    ((ContDiffAt.continuousAt (hγ0.symm ▸ hgrad_cd)).comp hγ_cont).norm
  have hnorm_lt : ‖gradient V (γ 0)‖ < M₀ + 1 := by rw [hγ0]; linarith
  obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.eventually_nhds_iff_ball.mp
    (hnorm_cont.eventually (Iio_mem_nhds hnorm_lt))
  let ρ : ℝ := min δ δ₁; have hρpos : 0 < ρ := lt_min hδpos hδ₁
  have huIcc_ball : ∀ ε ∈ ball (0 : ℝ) ρ, ∀ τ ∈ uIcc 0 ε, τ ∈ ball (0 : ℝ) ρ := fun ε hε τ hτ ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero] at hε ⊢
    rcases le_total 0 ε with h0 | h0
    · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1]; rw [abs_of_nonneg h0] at hε
      linarith [hτ.2]
    · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2]; rw [abs_of_nonpos h0] at hε
      linarith [hτ.1]
  have hstep1 : ∀ τ ∈ ball (0 : ℝ) ρ, ‖γ τ - point2 s B‖ ≤ (M₀ + 1) * |τ| := fun τ hτ ↦ by
    have hmvt := (convex_ball (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun t ↦ gradient V (γ t)) (C := M₀ + 1)
      (fun t ht ↦ (hball t (ball_subset_ball (min_le_left _ _) ht)).1.hasDerivWithinAt)
      (fun t ht ↦ (hball1 t (ball_subset_ball (min_le_right _ _) ht)).le) (mem_ball_self hρpos) hτ
    simpa [hγ0, Real.norm_eq_abs] using hmvt
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ) * (M₀ + 1), Filter.Eventually.mono (ball_mem_nhds 0 hρpos) fun ε hε ↦ ?_⟩
  let g : ℝ → Plane := fun τ ↦ γ τ - (point2 s B + τ • gradient V (point2 s B))
  have hg_eq : g ε = γ ε - eulerSurface ε B V s := by
    dsimp [g]; congr 1; rw [eulerSurface_def, gradient_eq_point2, ← point2_smul, ← point2_add]
  rw [← hg_eq, Real.norm_eq_abs, abs_pow, sq_abs]
  have hgd : ∀ τ ∈ ball (0 : ℝ) ρ,
      HasDerivAt g (gradient V (γ τ) - gradient V (point2 s B)) τ := fun τ hτ ↦
    (hball τ (ball_subset_ball (min_le_left _ _) hτ)).1.sub (by
      simpa using ((hasDerivAt_id' τ).smul_const (gradient V (point2 s B))).const_add (point2 s B))
  have hgd_bd : ∀ τ ∈ uIcc 0 ε,
      ‖gradient V (γ τ) - gradient V (point2 s B)‖ ≤ ((K : ℝ) * (M₀ + 1)) * |ε| := fun τ hτ ↦ by
    have hτb : τ ∈ ball (0 : ℝ) ρ := huIcc_ball ε hε τ hτ
    have hτ_le : |τ| ≤ |ε| := by
      rcases le_total 0 ε with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
    calc ‖gradient V (γ τ) - gradient V (point2 s B)‖
        ≤ (K : ℝ) * ‖γ τ - point2 s B‖ :=
          hLip.norm_sub_le (hball τ (ball_subset_ball (min_le_left _ _) hτb)).2 (mem_of_mem_nhds hU)
      _ ≤ (K : ℝ) * ((M₀ + 1) * |τ|) := by gcongr; exact hstep1 τ hτb
      _ = ((K : ℝ) * (M₀ + 1)) * |τ| := by ring
      _ ≤ ((K : ℝ) * (M₀ + 1)) * |ε| := by
          have : 0 ≤ (K : ℝ) * (M₀ + 1) := by positivity
          exact mul_le_mul_of_nonneg_left hτ_le this
  have hmvt := (convex_uIcc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun τ ↦ gradient V (γ τ) - gradient V (point2 s B))
    (C := ((K : ℝ) * (M₀ + 1)) * |ε|)
    (fun τ hτ ↦ (hgd τ (huIcc_ball ε hε τ hτ)).hasDerivWithinAt)
    hgd_bd left_mem_uIcc right_mem_uIcc
  rw [show g 0 = 0 by simp [g, hγ0], sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  calc ‖g ε‖ ≤ ((K : ℝ) * (M₀ + 1)) * |ε| * |ε| := hmvt
    _ = ((K : ℝ) * (M₀ + 1)) * ε ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
/-- Lowest-order velocity expansion at the free surface:
$\nabla \phi(\gamma(\epsilon)) - \nabla \phi([s, B]) = O(\epsilon)$ as $\epsilon \to 0$. -/
theorem gradient_comp_surfaceFlow_sub_isBigO {B s : ℝ} {φ : Plane → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (point2 s B)) {γ : ℝ → Plane}
    (hγO : (fun ε ↦ γ ε - point2 s B) =O[𝓝 0] id) :
    (fun ε ↦ gradient φ (γ ε) - gradient φ (point2 s B)) =O[𝓝 0] id := by
  obtain ⟨K, U, hU, hLip⟩ := (contDiffAt_gradient_of_contDiffAt hφ).exists_lipschitzOnWith
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hγO
  have hγ_tend : Tendsto γ (𝓝 0) (𝓝 (point2 s B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hC.mono fun ε hε ↦ hε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
      ?_
    have hg0 : Tendsto (fun ε : ℝ ↦ max C 0 * ‖id ε‖) (𝓝 0) (𝓝 (max C 0 * ‖id (0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto (0 : ℝ)
    simpa using hg0
  rw [Asymptotics.isBigO_iff]; refine ⟨(K : ℝ) * max C 0, ?_⟩
  filter_upwards [hγ_tend.eventually hU, hC] with ε hεU hεC
  calc ‖gradient φ (γ ε) - gradient φ (point2 s B)‖
      ≤ (K : ℝ) * ‖γ ε - point2 s B‖ := hLip.norm_sub_le hεU (mem_of_mem_nhds hU)
    _ ≤ (K : ℝ) * (C * ‖id ε‖) := by gcongr
    _ ≤ (K : ℝ) * (max C 0 * ‖id ε‖) := by gcongr; exact le_max_left _ _
    _ = (K : ℝ) * max C 0 * ‖id ε‖ := by ring
/-- Endpoint wall tangency of the Euler surface map $\mathcal{G}_E^\epsilon$: under the Neumann
wall condition, both endpoints $\mathcal{G}_E^\epsilon(\pm B)$ remain on $\partial\mathcal{W}$
whenever their vertical coordinates stay nonnegative. -/
theorem eulerSurface_endpoints_mem_wedgeBoundary {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V)
    (hR : 0 ≤ B + ε * partialY V (point2 B B))
    (hL : 0 ≤ B + ε * partialY V (point2 (-B) B)) :
    eulerSurface ε B V B ∈ wedgeBoundary ∧ eulerSurface ε B V (-B) ∈ wedgeBoundary := by
  constructor
  · rw [mem_wedgeBoundary_iff, eulerSurface_zero_apply, eulerSurface_one_apply,
      hV.wallNeumann.partialX_eq_partialY hB, abs_of_nonneg hR]
  · rw [mem_wedgeBoundary_iff, eulerSurface_zero_apply, eulerSurface_one_apply,
      hV.wallNeumann.partialX_neg_eq_neg_partialY hB,
      show -B + ε * -partialY V (point2 (-B) B) =
        -(B + ε * partialY V (point2 (-B) B)) by ring,
      abs_neg, abs_of_nonneg hL]

/-! ### 2. Approximate Volume Conservation, Sharpness, and Graph Criteria -/

/-- Quadratic coefficient $I_2$ in the exact volume expansion
$\mathrm{fluidVolume}(B, \mathcal{G}_E^\epsilon) = B^2 + \epsilon^2 I_2$. -/
def eulerVolumeQuadCoeff (B : ℝ) (V : Plane → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (-B)..B,
    (partialY V (point2 s B) * deriv (fun σ ↦ partialX V (point2 σ B)) s -
      partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s)

theorem eulerVolumeQuadCoeff_def (B : ℝ) (V : Plane → ℝ) :
    eulerVolumeQuadCoeff B V =
      (1 / 2 : ℝ) * ∫ s in (-B)..B,
        (partialY V (point2 s B) * deriv (fun σ ↦ partialX V (point2 σ B)) s -
          partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s) := by rfl

private lemma mem_wedgeDomain_rest {B s : ℝ} (hs : s ∈ Icc (-B) B) :
    point2 s B ∈ wedgeDomain := by
  rw [mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply, abs_le]; exact hs
private lemma hasDerivAt_partialX_slice {B s : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hs : s ∈ Icc (-B) B) :
    HasDerivAt (fun σ ↦ partialX V (point2 σ B)) (partialXX V (point2 s B)) s := by
  rw [partialXX_def]; exact hasDerivAt_slice_x
    ((contDiffAt_partialX (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs))).differentiableAt
      one_ne_zero)
private lemma hasDerivAt_partialY_slice {B s : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hs : s ∈ Icc (-B) B) :
    HasDerivAt (fun σ ↦ partialY V (point2 σ B)) (partialXY V (point2 s B)) s := by
  rw [partialXY_def]; exact hasDerivAt_slice_x
    ((contDiffAt_partialY (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs))).differentiableAt
      one_ne_zero)
private lemma continuousOn_slice_partial (B : ℝ) (u : Plane → ℝ)
    (hu : ∀ s ∈ Icc (-B) B, ContinuousAt u (point2 s B)) :
    ContinuousOn (fun s ↦ u (point2 s B)) (Icc (-B) B) := fun s hs ↦
  (ContinuousAt.comp (g := u) (f := fun z : ℝ ↦ point2 z B) (hu s hs)
    (continuous_point2 continuous_id continuous_const).continuousAt).continuousWithinAt
private lemma continuousOn_slice_partialX {B : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ partialX V (point2 s B)) (Icc (-B) B) :=
  continuousOn_slice_partial B (partialX V) fun _ hs ↦
    (contDiffAt_partialX (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs))).continuousAt
private lemma continuousOn_slice_partialY {B : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ partialY V (point2 s B)) (Icc (-B) B) :=
  continuousOn_slice_partial B (partialY V) fun _ hs ↦
    (contDiffAt_partialY (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs))).continuousAt
private lemma continuousOn_slice_partialXX {B : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ partialXX V (point2 s B)) (Icc (-B) B) :=
  continuousOn_slice_partial B (partialXX V) fun _ hs ↦ by
    rw [funext (partialXX_def V)]; exact (contDiffAt_partialX (k := 0) (contDiffAt_partialX
      (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs)))).continuousAt
private lemma continuousOn_slice_partialXY {B : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ partialXY V (point2 s B)) (Icc (-B) B) :=
  continuousOn_slice_partial B (partialXY V) fun _ hs ↦ by
    rw [funext (partialXY_def V)]; exact (contDiffAt_partialX (k := 0) (contDiffAt_partialY
      (k := 1) (hV.contDiffAt (mem_wedgeDomain_rest hs)))).continuousAt
private lemma continuousOn_eulerSurface_zero {B ε : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ eulerSurface ε B V s 0) (Icc (-B) B) := by
  rw [show (fun s ↦ eulerSurface ε B V s 0) = fun s ↦ s + ε * partialX V (point2 s B) from
    funext fun s ↦ eulerSurface_zero_apply ε B V s]
  exact continuousOn_id.add (continuousOn_const.mul (continuousOn_slice_partialX hV))
private lemma continuousOn_eulerSurface_one {B ε : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V) :
    ContinuousOn (fun s ↦ eulerSurface ε B V s 1) (Icc (-B) B) := by
  rw [show (fun s ↦ eulerSurface ε B V s 1) = fun s ↦ B + ε * partialY V (point2 s B) from
    funext fun s ↦ eulerSurface_one_apply ε B V s]
  exact continuousOn_const.add (continuousOn_const.mul (continuousOn_slice_partialY hV))
private lemma hasDerivAt_eulerSurface_zero {B ε s : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hs : s ∈ Icc (-B) B) :
    HasDerivAt (fun σ ↦ eulerSurface ε B V σ 0) (1 + ε * partialXX V (point2 s B)) s := by
  rw [show (fun σ ↦ eulerSurface ε B V σ 0) = fun σ ↦ σ + ε * partialX V (point2 σ B) from
    funext fun σ ↦ eulerSurface_zero_apply ε B V σ]
  exact (hasDerivAt_id' s).add ((hasDerivAt_partialX_slice hV hs).const_mul ε)
private lemma hasDerivAt_eulerSurface_one {B ε s : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hs : s ∈ Icc (-B) B) :
    HasDerivAt (fun σ ↦ eulerSurface ε B V σ 1) (ε * partialXY V (point2 s B)) s := by
  rw [show (fun σ ↦ eulerSurface ε B V σ 1) = fun σ ↦ B + ε * partialY V (point2 σ B) from
    funext fun σ ↦ eulerSurface_one_apply ε B V σ]
  exact ((hasDerivAt_partialY_slice hV hs).const_mul ε).const_add B

/-- Integration-by-parts formula for the quadratic volume coefficient $I_2$, retaining the exact
boundary factor $\frac{1}{2}$. -/
theorem eulerVolumeQuadCoeff_eq_ibp {B : ℝ} (hB : 0 ≤ B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) :
    eulerVolumeQuadCoeff B V =
      -(∫ s in (-B)..B, partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s) +
        (partialX V (point2 B B) * partialY V (point2 B B) -
          partialX V (point2 (-B) B) * partialY V (point2 (-B) B)) / 2 := by
  have hle : -B ≤ B := by linarith
  have hVx_c := continuousOn_slice_partialX (B := B) hV
  have hVy_c := continuousOn_slice_partialY (B := B) hV
  have hVxx_c := continuousOn_slice_partialXX (B := B) hV
  have hVxy_c := continuousOn_slice_partialXY (B := B) hV
  have hdx : ∀ s ∈ uIcc (-B) B,
      deriv (fun σ ↦ partialX V (point2 σ B)) s = partialXX V (point2 s B) :=
    fun s hs ↦ (hasDerivAt_partialX_slice hV (uIcc_of_le hle ▸ hs)).deriv
  have hdy : ∀ s ∈ uIcc (-B) B,
      deriv (fun σ ↦ partialY V (point2 σ B)) s = partialXY V (point2 s B) :=
    fun s hs ↦ (hasDerivAt_partialY_slice hV (uIcc_of_le hle ▸ hs)).deriv
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -B) (b := B)
    (u := fun s ↦ partialX V (point2 s B)) (u' := fun s ↦ partialXX V (point2 s B))
    (v := fun s ↦ partialY V (point2 s B)) (v' := fun s ↦ partialXY V (point2 s B))
    (fun s hs ↦ hasDerivAt_partialX_slice hV (uIcc_of_le hle ▸ hs))
    (fun s hs ↦ hasDerivAt_partialY_slice hV (uIcc_of_le hle ▸ hs))
    (hVxx_c.intervalIntegrable_of_Icc (μ := volume) hle)
    (hVxy_c.intervalIntegrable_of_Icc (μ := volume) hle)
  have hsub := intervalIntegral.integral_sub
    (f := fun s ↦ partialXX V (point2 s B) * partialY V (point2 s B))
    (g := fun s ↦ partialX V (point2 s B) * partialXY V (point2 s B))
    ((hVxx_c.mul hVy_c).intervalIntegrable_of_Icc (μ := volume) hle)
    ((hVx_c.mul hVxy_c).intervalIntegrable_of_Icc (μ := volume) hle)
  have hcongr1 : (∫ s in (-B)..B,
      (partialY V (point2 s B) * deriv (fun σ ↦ partialX V (point2 σ B)) s -
        partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s)) =
      (∫ s in (-B)..B, partialXX V (point2 s B) * partialY V (point2 s B)) -
        ∫ s in (-B)..B, partialX V (point2 s B) * partialXY V (point2 s B) := by
    rw [← hsub]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hdx s hs, hdy s hs, mul_comm (partialY V _)]
  have hcongr2 : (∫ s in (-B)..B,
      partialX V (point2 s B) * deriv (fun σ ↦ partialY V (point2 σ B)) s) =
      ∫ s in (-B)..B, partialX V (point2 s B) * partialXY V (point2 s B) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hdy s hs]
  rw [eulerVolumeQuadCoeff_def, hcongr1, hcongr2]; linarith

/-- Exact quadratic polynomial expansion of the fluid volume enclosed by the Euler surface
$\mathcal{G}_E^\epsilon$:
$\mathrm{fluidVolume}(B, \mathcal{G}_{E,1}^\epsilon, \mathcal{G}_{E,2}^\epsilon) =
  B^2 + \epsilon^2\,\mathrm{eulerVolumeQuadCoeff}(B, V)$. -/
theorem fluidVolume_eulerSurface_eq {B : ℝ} (hB : 0 ≤ B) (ε : ℝ) {V : Plane → ℝ}
    (hV : IsWedgePotential V) :
    fluidVolume B (fun s ↦ eulerSurface ε B V s 0) (fun s ↦ eulerSurface ε B V s 1) =
      B ^ 2 + ε ^ 2 * eulerVolumeQuadCoeff B V := by
  have hle : -B ≤ B := by linarith
  have hVx_c := continuousOn_slice_partialX (B := B) hV
  have hVy_c := continuousOn_slice_partialY (B := B) hV
  have hVxx_c := continuousOn_slice_partialXX (B := B) hV
  have hVxy_c := continuousOn_slice_partialXY (B := B) hV
  let f0 : ℝ → ℝ := fun _ ↦ B
  let f1 : ℝ → ℝ := fun s ↦
    partialY V (point2 s B) + B * partialXX V (point2 s B) - s * partialXY V (point2 s B)
  let f2 : ℝ → ℝ := fun s ↦
    partialY V (point2 s B) * partialXX V (point2 s B) -
      partialX V (point2 s B) * partialXY V (point2 s B)
  have hf1_i : IntervalIntegrable f1 volume (-B) B :=
    ((hVy_c.add (continuousOn_const.mul hVxx_c)).sub
      (continuousOn_id.mul hVxy_c)).intervalIntegrable_of_Icc hle
  have hf2_i : IntervalIntegrable f2 volume (-B) B :=
    ((hVy_c.mul hVxx_c).sub (hVx_c.mul hVxy_c)).intervalIntegrable_of_Icc hle
  have hcongr_main : (∫ s in (-B)..B,
      (eulerSurface ε B V s 1 * deriv (fun σ ↦ eulerSurface ε B V σ 0) s -
        eulerSurface ε B V s 0 * deriv (fun σ ↦ eulerSurface ε B V σ 1) s)) =
      ∫ s in (-B)..B, (f0 s + ε * f1 s + ε ^ 2 * f2 s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc (-B) B := uIcc_of_le hle ▸ hs
    rw [(hasDerivAt_eulerSurface_zero hV hs').deriv, (hasDerivAt_eulerSurface_one hV hs').deriv]
    simp only [eulerSurface_zero_apply, eulerSurface_one_apply, f0, f1, f2]; ring
  have hI0 : (∫ s in (-B)..B, f0 s) = 2 * B ^ 2 := by
    simp only [f0, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hI1 : (∫ s in (-B)..B, f1 s) = 0 := by
    have hibp_s := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -B) (b := B)
      (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := fun s ↦ partialY V (point2 s B))
      (v' := fun s ↦ partialXY V (point2 s B)) (fun s _ ↦ hasDerivAt_id' s)
      (fun s hs ↦ hasDerivAt_partialY_slice hV (uIcc_of_le hle ▸ hs))
      intervalIntegrable_const (hVxy_c.intervalIntegrable_of_Icc (μ := volume) hle)
    have hftc_x := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_partialX_slice hV (uIcc_of_le hle ▸ hs))
      (hVxx_c.intervalIntegrable_of_Icc (μ := volume) hle)
    have hVy_i : IntervalIntegrable (fun s ↦ partialY V (point2 s B)) volume (-B) B :=
      hVy_c.intervalIntegrable_of_Icc hle
    have hVxx_i : IntervalIntegrable (fun s ↦ partialXX V (point2 s B)) volume (-B) B :=
      hVxx_c.intervalIntegrable_of_Icc hle
    have hsub1 := intervalIntegral.integral_sub
      (f := fun s ↦ partialY V (point2 s B) + B * partialXX V (point2 s B))
      (g := fun s ↦ s * partialXY V (point2 s B))
      (hVy_i.add (hVxx_i.const_mul B))
      ((continuousOn_id.mul hVxy_c).intervalIntegrable_of_Icc (μ := volume) hle)
    have hadd1 := intervalIntegral.integral_add hVy_i (hVxx_i.const_mul B)
    simp only [id_eq, one_mul] at hibp_s; dsimp [f1]
    rw [hsub1, hadd1, intervalIntegral.integral_const_mul, hftc_x, hibp_s,
      integral_partialY_restSurface_eq_zero hB hV,
      hV.partialX_eq_partialY_nonneg hB, hV.partialX_neg_eq_neg_partialY_nonneg hB]; ring
  have hI2 : (1 / 2 : ℝ) * (∫ s in (-B)..B, f2 s) = eulerVolumeQuadCoeff B V := by
    rw [eulerVolumeQuadCoeff_def]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hs' : s ∈ Icc (-B) B := uIcc_of_le hle ▸ hs
      rw [(hasDerivAt_partialX_slice hV hs').deriv, (hasDerivAt_partialY_slice hV hs').deriv]
  rw [fluidVolume_def, hcongr_main,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hf1_i.const_mul ε))
      (hf2_i.const_mul (ε ^ 2)),
    intervalIntegral.integral_add intervalIntegrable_const (hf1_i.const_mul ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI0, hI1, ← hI2]; ring

/-- Graph invertibility criterion for $\mathcal{G}_E^\epsilon$: if
$|\partial_{xx} V(s, B)| \le M$ on $[-B, B]$ and $|\epsilon| M < 1$, then
$s \mapsto \mathcal{G}_{E,1}^\epsilon(s)$ is strictly increasing on $[-B, B]$. -/
theorem strictMonoOn_eulerSurface_x {B ε M : ℝ} {V : Plane → ℝ} (hV : IsWedgePotential V)
    (hM : ∀ s ∈ Icc (-B) B, |partialXX V (point2 s B)| ≤ M) (hεM : |ε| * M < 1) :
    StrictMonoOn (fun s ↦ eulerSurface ε B V s 0) (Icc (-B) B) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-B) B) (continuousOn_eulerSurface_zero hV)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs; have hs' : s ∈ Icc (-B) B := Ioo_subset_Icc_self hs
  rw [(hasDerivAt_eulerSurface_zero hV hs').deriv]
  have habs : |ε * partialXX V (point2 s B)| ≤ |ε| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM s hs') (abs_nonneg ε)
  linarith [(abs_le.mp habs).1]

/-- Slope criterion for wall avoidance of $\mathcal{G}_E^\epsilon$: if the endpoints stay on the
positive walls and $|Y'(s)| < X'(s)$ on $(-B, B)$, then
$\mathcal{G}_E^\epsilon(s) \in \mathcal{W}^\circ$ for all $s \in (-B, B)$, and
$\mathcal{G}_E^\epsilon(s) \in \partial\mathcal{W} \iff s = -B \lor s = B$. -/
theorem eulerSurface_mem_wedgeBoundary_iff_of_slope_lt {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) (hR : 0 < B + ε * partialY V (point2 B B))
    (hL : 0 < B + ε * partialY V (point2 (-B) B))
    (hslope : ∀ s ∈ Ioo (-B) B,
      |deriv (fun σ ↦ eulerSurface ε B V σ 1) s| < deriv (fun σ ↦ eulerSurface ε B V σ 0) s) :
    (∀ s ∈ Ioo (-B) B, eulerSurface ε B V s ∈ wedgeInterior) ∧
      ∀ s ∈ Icc (-B) B, eulerSurface ε B V s ∈ wedgeBoundary ↔ s = -B ∨ s = B := by
  let X : ℝ → ℝ := fun s ↦ eulerSurface ε B V s 0
  let Y : ℝ → ℝ := fun s ↦ eulerSurface ε B V s 1
  have hXc : ContinuousOn X (Icc (-B) B) := continuousOn_eulerSurface_zero hV
  have hYc : ContinuousOn Y (Icc (-B) B) := continuousOn_eulerSurface_one hV
  have hdiffX : ∀ s ∈ Icc (-B) B, DifferentiableAt ℝ X s :=
    fun _ hs ↦ (hasDerivAt_eulerSurface_zero hV hs).differentiableAt
  have hdiffY : ∀ s ∈ Icc (-B) B, DifferentiableAt ℝ Y s :=
    fun _ hs ↦ (hasDerivAt_eulerSurface_one hV hs).differentiableAt
  have hmono_plus : StrictMonoOn (fun s ↦ Y s + X s) (Icc (-B) B) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-B) B) (hYc.add hXc) fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun σ ↦ Y σ + X σ) (deriv Y s + deriv X s) s :=
        (hdiffY s (Ioo_subset_Icc_self hs)).hasDerivAt.add
          (hdiffX s (Ioo_subset_Icc_self hs)).hasDerivAt
      rw [hd.deriv]; linarith [(abs_lt.mp (hslope s hs)).1]
  have hanti_sub : StrictAntiOn (fun s ↦ Y s - X s) (Icc (-B) B) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-B) B) (hYc.sub hXc) fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun σ ↦ Y σ - X σ) (deriv Y s - deriv X s) s :=
        (hdiffY s (Ioo_subset_Icc_self hs)).hasDerivAt.sub
          (hdiffX s (Ioo_subset_Icc_self hs)).hasDerivAt
      rw [hd.deriv]; linarith [(abs_lt.mp (hslope s hs)).2]
  have hL0 : Y (-B) + X (-B) = 0 := by
    simp only [X, Y, eulerSurface_zero_apply, eulerSurface_one_apply,
      hV.wallNeumann.partialX_neg_eq_neg_partialY hB]; ring
  have hR0 : Y B - X B = 0 := by
    simp only [X, Y, eulerSurface_zero_apply, eulerSurface_one_apply,
      hV.wallNeumann.partialX_eq_partialY hB]; ring
  have hint : ∀ s ∈ Ioo (-B) B, eulerSurface ε B V s ∈ wedgeInterior := fun s hs ↦ by
    have h1 := hmono_plus ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hs) hs.1
    have h2 := hanti_sub (Ioo_subset_Icc_self hs) ⟨by linarith, le_rfl⟩ hs.2
    rw [mem_wedgeInterior_iff, abs_lt]; constructor <;> linarith [hL0, hR0]
  have hend := eulerSurface_endpoints_mem_wedgeBoundary hB hV hR.le hL.le
  refine ⟨hint, fun s hs ↦
    ⟨fun hbd ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hend.2) (fun e ↦ e ▸ hend.1)⟩⟩
  by_contra hne; push Not at hne
  exact Set.disjoint_left.mp disjoint_wedgeInterior_wedgeBoundary
    (hint s ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩) hbd

/-- Small-$|\epsilon|$ graph and wall-avoidance properties, area-integral identity, and
$O(\epsilon^2)$ volume conservation for the Euler free-surface approximation. -/
theorem proposition_2_5_approximate_volume_conservation {B : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) :
    (∀ᶠ ε in 𝓝 (0 : ℝ),
      StrictMonoOn (fun s ↦ eulerSurface ε B V s 0) (Icc (-B) B) ∧
        (∀ s ∈ Ioo (-B) B, eulerSurface ε B V s ∈ wedgeInterior) ∧
        ∀ s ∈ Icc (-B) B, eulerSurface ε B V s ∈ wedgeBoundary ↔ s = -B ∨ s = B) ∧
    (∀ ε : ℝ,
      StrictMonoOn (fun s ↦ eulerSurface ε B V s 0) (Icc (-B) B) →
      (∀ s ∈ Icc (-B) B, eulerSurface ε B V s ∈ wedgeBoundary ↔ s = -B ∨ s = B) →
      ∀ η : ℝ → ℝ, ContinuousOn η (Icc (eulerSurface ε B V (-B) 0) (eulerSurface ε B V B 0)) →
        (∀ s ∈ Icc (-B) B, η (eulerSurface ε B V s 0) = eulerSurface ε B V s 1) →
        (∫ x in eulerSurface ε B V (-B) 0..eulerSurface ε B V B 0, (η x - |x|)) =
          fluidVolume B (fun s ↦ eulerSurface ε B V s 0) (fun s ↦ eulerSurface ε B V s 1)) ∧
    ((fun ε ↦ fluidVolume B (fun s ↦ eulerSurface ε B V s 0) (fun s ↦ eulerSurface ε B V s 1) -
      B ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2)) := by
  have hle : -B ≤ B := by linarith
  have hVxx_c := continuousOn_slice_partialXX (B := B) hV
  have hVxy_c := continuousOn_slice_partialXY (B := B) hV
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hVxx_c
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hVxy_c
  let M : ℝ := max (max M₁ M₂) (max (|partialY V (point2 B B)| / B)
    (|partialY V (point2 (-B) B)| / B))
  have hM_nn : 0 ≤ M := le_trans (div_nonneg (abs_nonneg _) hB.le)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  let δ : ℝ := 1 / (2 * M + 2); have hδ : 0 < δ := by positivity
  refine ⟨Filter.Eventually.mono (ball_mem_nhds 0 hδ) fun ε hε ↦ ?_, ?_, ?_⟩
  · have hε_abs : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hεM_half : |ε| * M < 1 / 2 := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * M + 2)).mp hε_abs, abs_nonneg ε]
    have hxx_bd : ∀ s ∈ Icc (-B) B, |partialXX V (point2 s B)| ≤ M := fun s hs ↦
      (Real.norm_eq_abs _ ▸ hM₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hxy_bd : ∀ s ∈ Icc (-B) B, |partialXY V (point2 s B)| ≤ M := fun s hs ↦
      (Real.norm_eq_abs _ ▸ hM₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hR : 0 < B + ε * partialY V (point2 B B) := by
      have hleR : |partialY V (point2 B B)| ≤ M * B := (div_le_iff₀ hB).mp
        ((le_max_left _ (|partialY V (point2 (-B) B)| / B)).trans (le_max_right (max M₁ M₂) _))
      have habs : |ε * partialY V (point2 B B)| ≤ |ε| * (M * B) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hleR (abs_nonneg ε)
      nlinarith [(abs_le.mp habs).1]
    have hL : 0 < B + ε * partialY V (point2 (-B) B) := by
      have hleL : |partialY V (point2 (-B) B)| ≤ M * B := (div_le_iff₀ hB).mp
        ((le_max_right (|partialY V (point2 B B)| / B) _).trans (le_max_right (max M₁ M₂) _))
      have habs : |ε * partialY V (point2 (-B) B)| ≤ |ε| * (M * B) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hleL (abs_nonneg ε)
      nlinarith [(abs_le.mp habs).1]
    refine ⟨strictMonoOn_eulerSurface_x hV hxx_bd (by linarith),
      eulerSurface_mem_wedgeBoundary_iff_of_slope_lt hB hV hR hL fun s hs ↦ ?_⟩
    have hs' : s ∈ Icc (-B) B := Ioo_subset_Icc_self hs
    rw [(hasDerivAt_eulerSurface_zero hV hs').deriv, (hasDerivAt_eulerSurface_one hV hs').deriv]
    have h1 : |ε * partialXY V (point2 s B)| ≤ |ε| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxy_bd s hs') (abs_nonneg ε)
    have h2 : |ε * partialXX V (point2 s B)| ≤ |ε| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxx_bd s hs') (abs_nonneg ε)
    linarith [(abs_le.mp h2).1]
  · intro ε hmono hinter η hη_c hη_eq
    let X : ℝ → ℝ := fun s ↦ eulerSurface ε B V s 0
    let Y : ℝ → ℝ := fun s ↦ eulerSurface ε B V s 1
    let X' : ℝ → ℝ := fun s ↦ 1 + ε * partialXX V (point2 s B)
    let Y' : ℝ → ℝ := fun s ↦ ε * partialXY V (point2 s B)
    have hXd : ∀ s ∈ uIcc (-B) B, HasDerivAt X (X' s) s :=
      fun _ hs ↦ hasDerivAt_eulerSurface_zero hV (uIcc_of_le hle ▸ hs)
    have hYd : ∀ s ∈ uIcc (-B) B, HasDerivAt Y (Y' s) s :=
      fun _ hs ↦ hasDerivAt_eulerSurface_one hV (uIcc_of_le hle ▸ hs)
    have hX'_c : ContinuousOn X' (uIcc (-B) B) :=
      uIcc_of_le hle ▸ continuousOn_const.add (continuousOn_const.mul hVxx_c)
    have hY'_c : ContinuousOn Y' (uIcc (-B) B) := uIcc_of_le hle ▸ continuousOn_const.mul hVxy_c
    have hX_le : X (-B) ≤ X B := (hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ (by linarith)).le
    have himg : X '' uIcc (-B) B ⊆ Icc (X (-B)) (X B) := by
      rintro _ ⟨s, hs, rfl⟩; rw [uIcc_of_le hle] at hs
      exact ⟨hmono.monotoneOn ⟨le_rfl, hle⟩ hs hs.1, hmono.monotoneOn hs ⟨hle, le_rfl⟩ hs.2⟩
    have hbdR : Y B = |X B| := mem_wedgeBoundary_iff _ |>.mp
      ((hinter B ⟨hle, le_rfl⟩).mpr (Or.inr rfl))
    have hbdL : Y (-B) = |X (-B)| := mem_wedgeBoundary_iff _ |>.mp
      ((hinter (-B) ⟨le_rfl, hle⟩).mpr (Or.inl rfl))
    have hYR : Y B = X B := by
      simp [X, Y, hV.wallNeumann.partialX_eq_partialY hB]
    have hYL : Y (-B) = -X (-B) := by
      simp only [X, Y, eulerSurface_zero_apply, eulerSurface_one_apply,
        hV.wallNeumann.partialX_neg_eq_neg_partialY hB]; ring
    have hXL_neg : X (-B) ≤ 0 ∧ 0 ≤ X B :=
      ⟨by linarith [abs_nonneg (X (-B)), hbdL, hYL], by rw [← hYR, hbdR]; exact abs_nonneg _⟩
    have habs_int : (∫ x in X (-B)..X B, |x|) = (X B ^ 2 + X (-B) ^ 2) / 2 := by
      have h1 : (∫ x in X (-B)..0, |x|) = X (-B) ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr fun x hx ↦ abs_of_nonpos (uIcc_of_le hXL_neg.1 ▸ hx).2,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -(x ^ 2 / 2))
            (f' := fun x : ℝ ↦ -x)
            (fun x _ ↦ by convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring)
            (continuous_id.neg.intervalIntegrable _ _)]; ring
      have h2 : (∫ x in (0 : ℝ)..X B, |x|) = X B ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr fun x hx ↦ abs_of_nonneg (uIcc_of_le hXL_neg.2 ▸ hx).1,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
            (f' := fun x : ℝ ↦ x)
            (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
            (continuous_id.intervalIntegrable _ _)]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),
        h1, h2]; ring
    have hibp_XY := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -B) (b := B)
      (u := X) (u' := X') (v := Y) (v' := Y') hXd hYd
      hX'_c.intervalIntegrable hY'_c.intervalIntegrable
    have hsub_split := intervalIntegral.integral_sub
      (hη_c.intervalIntegrable_of_Icc (μ := volume) hX_le)
      (continuous_abs.intervalIntegrable _ _)
    have hηX : (∫ x in X (-B)..X B, η x) = ∫ s in (-B)..B, Y s * X' s := by
      rw [(intervalIntegral.integral_comp_mul_deriv' hXd hX'_c (hη_c.mono himg)).symm]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        dsimp only [Function.comp_def, Y]; rw [hη_eq s (uIcc_of_le hle ▸ hs)]
    have hfvol : fluidVolume B X Y =
        (1 / 2 : ℝ) * ((∫ s in (-B)..B, Y s * X' s) - ∫ s in (-B)..B, X s * Y' s) := by
      have hsub_f := intervalIntegral.integral_sub
        (f := fun s ↦ Y s * X' s) (g := fun s ↦ X s * Y' s)
        (((continuousOn_eulerSurface_one hV).mul
          (uIcc_of_le hle ▸ hX'_c)).intervalIntegrable_of_Icc (μ := volume) hle)
        (((continuousOn_eulerSurface_zero hV).mul
          (uIcc_of_le hle ▸ hY'_c)).intervalIntegrable_of_Icc (μ := volume) hle)
      rw [fluidVolume_def]; congr 1; rw [← hsub_f]
      exact intervalIntegral.integral_congr fun s hs ↦ by rw [(hXd s hs).deriv, (hYd s hs).deriv]
    have hmul_comm : (∫ s in (-B)..B, X' s * Y s) = ∫ s in (-B)..B, Y s * X' s :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hsub_split, hηX, habs_int, hfvol]
    rw [hmul_comm, hYR, hYL] at hibp_XY; linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨|eulerVolumeQuadCoeff B V|, Filter.Eventually.of_forall fun ε ↦ ?_⟩
    rw [fluidVolume_eulerSurface_eq hB.le ε hV, add_sub_cancel_left, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, mul_comm]

private lemma partialX_xy (r : Plane) : partialX (fun p : Plane ↦ p 0 * p 1) r = r 1 := by
  have h1 := hasDerivAt_slice_x (u := fun p : Plane ↦ p 0 * p 1) (x := r 0) (y := r 1)
    (((contDiff_coord0 (n := 2)).mul (contDiff_coord1 (n := 2))).differentiable (by norm_num) _)
  simpa [point2_eta] using h1.unique (by simpa using (hasDerivAt_id' (r 0)).mul_const (r 1))

private lemma partialY_xy (r : Plane) : partialY (fun p : Plane ↦ p 0 * p 1) r = r 0 := by
  have h1 := hasDerivAt_slice_y (u := fun p : Plane ↦ p 0 * p 1) (x := r 0) (y := r 1)
    (((contDiff_coord0 (n := 2)).mul (contDiff_coord1 (n := 2))).differentiable (by norm_num) _)
  simpa [point2_eta] using h1.unique (by simpa using (hasDerivAt_id' (r 1)).const_mul (r 0))

private lemma partialXX_xy (r : Plane) : partialXX (fun p : Plane ↦ p 0 * p 1) r = 0 := by
  rw [partialXX_def,
    show partialX (fun p : Plane ↦ p 0 * p 1) = fun p ↦ p 1 from funext partialX_xy]
  have h1 := hasDerivAt_slice_x (u := fun p : Plane ↦ p 1) (x := r 0) (y := r 1)
    ((contDiff_coord1 (n := 1)).differentiable one_ne_zero _)
  simpa [point2_eta] using h1.unique (by simpa using hasDerivAt_const (r 0) (r 1))

/-- The harmonic quadratic function $V(x, y) = x y$ is an admissible wedge potential. -/
theorem isWedgePotential_xy : IsWedgePotential (fun r : Plane ↦ r 0 * r 1) := by
  have hV_cd : ContDiff ℝ 2 (fun r : Plane ↦ r 0 * r 1) :=
    (contDiff_coord0 (n := 2)).mul (contDiff_coord1 (n := 2))
  have hVyy : ∀ r : Plane, partialYY (fun p : Plane ↦ p 0 * p 1) r = 0 := fun r ↦ by
    rw [partialYY_def,
      show partialY (fun p : Plane ↦ p 0 * p 1) = fun p ↦ p 0 from funext partialY_xy]
    have h1 := hasDerivAt_slice_y (u := fun p : Plane ↦ p 0) (x := r 0) (y := r 1)
      ((contDiff_coord0 (n := 1)).differentiable one_ne_zero _)
    simpa [point2_eta] using h1.unique (by simpa using hasDerivAt_const (r 1) (r 0))
  rw [isWedgePotential_def, satisfiesWallNeumann_iff]
  refine ⟨(harmonicOnNhd_univ_of_partialXX_add_partialYY_eq_zero hV_cd fun r ↦ by
    rw [partialXX_xy r, hVyy r, add_zero]).mono (subset_univ _),
    fun y _ ↦ by rw [partialX_xy, partialY_xy]; simp,
    fun y _ ↦ by rw [partialX_xy, partialY_xy]; simp⟩

/-- Sharpness of the $O(\epsilon^2)$ volume expansion: for $V(x, y) = x y$, the quadratic volume
coefficient equals $-B^2$, which is nonzero for every $B > 0$. -/
theorem eulerVolumeQuadCoeff_xy_ne_zero {B : ℝ} (hB : 0 < B) :
    eulerVolumeQuadCoeff B (fun r : Plane ↦ r 0 * r 1) = -B ^ 2 ∧
      eulerVolumeQuadCoeff B (fun r : Plane ↦ r 0 * r 1) ≠ 0 := by
  have hval : eulerVolumeQuadCoeff B (fun r : Plane ↦ r 0 * r 1) = -B ^ 2 := by
    rw [eulerVolumeQuadCoeff_def, show (∫ s in (-B)..B,
        (partialY (fun r : Plane ↦ r 0 * r 1) (point2 s B) *
          deriv (fun σ ↦ partialX (fun r : Plane ↦ r 0 * r 1) (point2 σ B)) s -
          partialX (fun r : Plane ↦ r 0 * r 1) (point2 s B) *
          deriv (fun σ ↦ partialY (fun r : Plane ↦ r 0 * r 1) (point2 σ B)) s)) =
        ∫ _ in (-B)..B, (-B) from intervalIntegral.integral_congr fun s _ ↦ by
          rw [show (fun σ ↦ partialX (fun r : Plane ↦ r 0 * r 1) (point2 σ B)) = fun _ ↦ B from
              funext fun _ ↦ by rw [partialX_xy, point2_one_apply],
            show (fun σ ↦ partialY (fun r : Plane ↦ r 0 * r 1) (point2 σ B)) = id from
              funext fun _ ↦ by rw [partialY_xy, point2_zero_apply]; rfl,
            partialX_xy, partialY_xy, point2_zero_apply, point2_one_apply, deriv_const, deriv_id]
          ring, intervalIntegral.integral_const, smul_eq_mul]; ring
  exact ⟨hval, by rw [hval]; nlinarith⟩

/-- Joint non-vacuity witness: for $V(x, y) = x y$, $B > 0$, and $|\epsilon| < 1$, the graph
monotonicity and wall-avoidance criteria hold simultaneously, while
$\mathcal{G}_E^\epsilon \ne \mathcal{G}_E^0$ whenever $\epsilon \ne 0$. -/
theorem exists_nontrivial_proposition_2_5_witness {B : ℝ} (hB : 0 < B) :
    let V : Plane → ℝ := fun r ↦ r 0 * r 1
    IsWedgePotential V ∧
      (∀ ε : ℝ, |ε| < 1 → StrictMonoOn (fun s ↦ eulerSurface ε B V s 0) (Icc (-B) B)) ∧
      (∀ ε : ℝ, |ε| < 1 →
        ∀ s ∈ Icc (-B) B, eulerSurface ε B V s ∈ wedgeBoundary ↔ s = -B ∨ s = B) ∧
      (∀ ε : ℝ, ε ≠ 0 → eulerSurface ε B V ≠ eulerSurface 0 B V) := by
  intro V
  refine ⟨isWedgePotential_xy, fun ε _ ↦ strictMonoOn_eulerSurface_x (M := 0) isWedgePotential_xy
    (fun s _ ↦ by simp only [V, partialXX_xy, abs_zero, le_rfl]) (by norm_num),
    fun ε hε ↦ ?_, fun ε hε hEq ↦ ?_⟩
  · refine (eulerSurface_mem_wedgeBoundary_iff_of_slope_lt hB isWedgePotential_xy
      (by rw [partialY_xy, point2_zero_apply]; nlinarith [(abs_lt.mp hε).1])
      (by rw [partialY_xy, point2_zero_apply]; nlinarith [(abs_lt.mp hε).2]) fun s _ ↦ ?_).2
    have hd1 : deriv (fun σ ↦ B + ε * σ) s = ε := by
      simpa only [mul_one] using (((hasDerivAt_id' s).const_mul ε).const_add B).deriv
    rw [show (fun σ ↦ eulerSurface ε B V σ 0) = fun σ ↦ σ + ε * B from
        funext fun σ ↦ by rw [eulerSurface_zero_apply, partialX_xy, point2_one_apply],
      show (fun σ ↦ eulerSurface ε B V σ 1) = fun σ ↦ B + ε * σ from
        funext fun σ ↦ by rw [eulerSurface_one_apply, partialY_xy, point2_zero_apply],
      ((hasDerivAt_id' s).add_const (ε * B)).deriv, hd1]
    exact hε
  · have h0 := congrArg (fun f : ℝ → Plane ↦ f 0 0) hEq
    rw [eulerSurface_zero_apply, eulerSurface_zero_apply, partialX_xy, point2_one_apply,
      zero_add, zero_add, zero_mul] at h0
    exact hε (mul_eq_zero.mp h0 |>.resolve_right hB.ne')

end Papers.arxiv_2205_01585
