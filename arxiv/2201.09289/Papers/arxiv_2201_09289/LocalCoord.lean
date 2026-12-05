module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2201_09289.MarkedMaps

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2201_09289.CommonFibres
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Normalized Local Coordinates and the Local Ratio of Equivalent Marked Maps

Formalization of Sections 3.2 and 3.3 (local core) of `arXiv:2201.09289`:

1. **Normalized charts (`NormalizedChart`, `exists_normalizedChart`)**: at any point `y` of a
   Riemann surface `Y` where a holomorphic `1`-form `η` has vanishing order `n : ℕ`, there exists
   a centered holomorphic chart `w` on an open disc `Metric.ball 0 r` in which
   `η = d(w^{n+1}) = (n + 1) w^n dw`. Two such charts differ near `y` by multiplication by a unique
   `(n + 1)`-th root of unity (`NormalizedChart.exists_unique_root_ratio`).
2. **Local ratio (`exists_unique_localRatio`, `localRatio`)**: for equivalent doubly marked maps
   `(f, ω, y) ≈ (f', ω', y')` with normalized charts `c`, `c'` of order `n`, at each point `x` in
   the common fibre `f⁻¹(y) = f'⁻¹(y')` there is a unique `(n + 1)`-th root of unity `ζ` with
   `c' ∘ f' = ζ · (c ∘ f)` near `x`. Changing charts scales `localRatio` independently of `x`,
   composition multiplies ratios, and isomorphic maps admit charts with `localRatio = 1`.
3. **Isomorphism criterion (`markedIso₂_of_localRatio_eq_one`, `markedIso₂_of_localRatio_const`)**:
   if `localRatio = 1` (or is constant) across the common fibre, the local biholomorphism
   `g = c'⁻¹ ∘ c` matches `f` and `f'` on a neighborhood of the fibre, producing infinitely many
   common fibres and hence a global isomorphism `MarkedIso₂ m m'` via Section 2.

## Main declarations

* `Papers.«arxiv-2201.09289».NormalizedChart`, `exists_normalizedChart`,
  `NormalizedChart.transport_diffeomorph`, `NormalizedChart.mul_root`,
  `NormalizedChart.exists_unique_root_ratio`.
* `Papers.«arxiv-2201.09289».MarkedEquiv₂.map_eq_point_iff`, `exists_unique_localRatio`,
  `localRatio`, `localRatio_spec`, `localRatio_eq_of_eventuallyEq`, `localRatio_change_charts`,
  `exists_localRatio_change_charts`, `localRatio_mul`, `localRatio_of_iso`,
  `exists_localRatio_const_of_iso`.
* `Papers.«arxiv-2201.09289».markedIso₂_of_localRatio_eq_one`, `markedIso₂_of_localRatio_const`.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Sections 3.2–3.3.
-/

@[expose] public section

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace Papers.arxiv_2201_09289

open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

universe u

/-! ### 1. Analytic Helpers on Discs -/

section AnalyticHelpers

/-- A punctured disc `Metric.ball 0 r \ {0}` (`0 < r`) in `ℂ` is connected. -/
private theorem isConnected_ball_zero_sdiff_singleton {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (0 : ℂ) r \ {0}) := by
  let H : Set ℂ := {w : ℂ | w.re < Real.log r}
  have hH_conv : Convex ℝ H := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change w₁.re < Real.log r at hw₁
    change w₂.re < Real.log r at hw₂
    change (a • w₁ + b • w₂).re < Real.log r
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hw₂
    · have h1 : a * w₁.re < a * Real.log r := mul_lt_mul_of_pos_left hw₁ ha'
      have h2 : b * w₂.re ≤ b * Real.log r := mul_le_mul_of_nonneg_left hw₂.le hb
      have h3 : a * Real.log r + b * Real.log r = Real.log r := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hH_ne : H.Nonempty := ⟨((Real.log r - 1 : ℝ) : ℂ), by simp [H]⟩
  have himg : Complex.exp '' H = Metric.ball (0 : ℂ) r \ {0} := by
    ext z
    simp only [mem_image, H, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero w⟩
      rw [Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr)
    · rintro ⟨hzr, hzne⟩
      refine ⟨Complex.log z, ?_, Complex.exp_log hzne⟩
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr hzne) hzr
  rw [← himg]
  exact IsConnected.image ⟨hH_ne, hH_conv.isPreconnected⟩ Complex.exp
    Complex.continuous_exp.continuousOn

/-- If two functions analytic at `0` vanish at `0` and have equal `(n + 1)`-st power derivatives
near `0`, then their `(n + 1)`-st powers agree near `0`. -/
private theorem pow_eventuallyEq_of_deriv_pow_eventuallyEq {n : ℕ} {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticAt ℂ ψ₁ 0) (hψ₂ : AnalyticAt ℂ ψ₂ 0)
    (h0₁ : ψ₁ 0 = 0) (h0₂ : ψ₂ 0 = 0)
    (hderiv : ∀ᶠ s in 𝓝 (0 : ℂ),
      ((n + 1 : ℕ) : ℂ) * ψ₂ s ^ n * deriv ψ₂ s =
        ((n + 1 : ℕ) : ℂ) * ψ₁ s ^ n * deriv ψ₁ s) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s ^ (n + 1) = ψ₁ s ^ (n + 1) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ),
      AnalyticAt ℂ ψ₁ s ∧ AnalyticAt ℂ ψ₂ s ∧
        ((n + 1 : ℕ) : ℂ) * ψ₂ s ^ n * deriv ψ₂ s =
          ((n + 1 : ℕ) : ℂ) * ψ₁ s ^ n * deriv ψ₁ s :=
    hψ₁.eventually_analyticAt.and (hψ₂.eventually_analyticAt.and hderiv)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
  let D : ℂ → ℂ := fun u ↦ ψ₂ u ^ (n + 1) - ψ₁ u ^ (n + 1)
  have hD : ∀ u ∈ Metric.ball (0 : ℂ) r, HasDerivWithinAt D 0 (Metric.ball 0 r) u := by
    intro u hu
    obtain ⟨h1u, h2u, hdu⟩ := hball u hu
    have hd1 : HasDerivAt (fun x ↦ ψ₁ x ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * ψ₁ u ^ n * deriv ψ₁ u) u := by
      simpa [Nat.add_sub_cancel, mul_assoc] using h1u.differentiableAt.hasDerivAt.fun_pow (n + 1)
    have hd2 : HasDerivAt (fun x ↦ ψ₂ x ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * ψ₂ u ^ n * deriv ψ₂ u) u := by
      simpa [Nat.add_sub_cancel, mul_assoc] using h2u.differentiableAt.hasDerivAt.fun_pow (n + 1)
    have hsub := hd2.sub hd1
    rw [hdu, sub_self] at hsub
    exact hsub.hasDerivWithinAt
  have hle := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun _ _ ↦ norm_zero.le) (Metric.mem_ball_self hr) hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hD0 : D 0 = 0 := by simp [D, h0₁, h0₂]
  rw [hD0] at hle
  exact sub_eq_zero.mp hle

/-- If `ψ₁, ψ₂` are analytic at `0`, `ψ₁` is not identically zero near `0`, and
`ψ₂ ^ (n + 1) = ψ₁ ^ (n + 1)` near `0`, then `ψ₂ = ζ * ψ₁` near `0` for a unique `(n + 1)`-th
root of unity `ζ`. -/
private theorem exists_unique_root_ratio_of_pow_eventuallyEq {n : ℕ} {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticAt ℂ ψ₁ 0) (hψ₂ : AnalyticAt ℂ ψ₂ 0)
    (hnc : ¬ (ψ₁ =ᶠ[𝓝 (0 : ℂ)] 0))
    (hpow : ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s ^ (n + 1) = ψ₁ s ^ (n + 1)) :
    ∃! ζ : rootsOfUnity (n + 1) ℂ, ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s = ((ζ : ℂˣ) : ℂ) * ψ₁ s := by
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ₁ s ≠ 0 := by
    rcases hψ₁.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact absurd h0 hnc
    · exact hne
  have hball_ev : ∀ᶠ s in 𝓝 (0 : ℂ),
      AnalyticAt ℂ ψ₁ s ∧ AnalyticAt ℂ ψ₂ s ∧ ψ₂ s ^ (n + 1) = ψ₁ s ^ (n + 1) ∧
        (s ≠ 0 → ψ₁ s ≠ 0) := by
    have hne' : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → ψ₁ s ≠ 0 := eventually_nhdsWithin_iff.mp hne
    exact hψ₁.eventually_analyticAt.and (hψ₂.eventually_analyticAt.and (hpow.and hne'))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball_ev
  let U : Set ℂ := Metric.ball (0 : ℂ) r \ {0}
  have hU_conn : IsConnected U := isConnected_ball_zero_sdiff_singleton hr
  let q : ℂ → ℂ := fun s ↦ ψ₂ s / ψ₁ s
  have hq_cont : ContinuousOn q U := fun s hs ↦
    (hball s hs.1).2.1.continuousAt.continuousWithinAt.div
      (hball s hs.1).1.continuousAt.continuousWithinAt ((hball s hs.1).2.2.2 hs.2)
  have hq_pow : ∀ s ∈ U, q s ^ (n + 1) = 1 := by
    intro s hs
    have h1ne : ψ₁ s ≠ 0 := (hball s hs.1).2.2.2 hs.2
    simp only [q, div_pow, (hball s hs.1).2.2.1, div_self (pow_ne_zero (n + 1) h1ne)]
  obtain ⟨s₀, hs₀⟩ := hU_conn.nonempty
  set ζ₀ : ℂ := q s₀
  have hζ₀_pow : ζ₀ ^ (n + 1) = 1 := hq_pow s₀ hs₀
  have hroots_fin : {z : ℂ | z ^ (n + 1) = 1}.Finite := by
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    have hsub : {z : ℂ | z ^ (n + 1) = 1} ⊆
        Set.range (fun ζ : rootsOfUnity (n + 1) ℂ ↦ ((ζ : ℂˣ) : ℂ)) := by
      intro z hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
      refine ⟨⟨Units.mk0 z hz_ne, (mem_rootsOfUnity (n + 1) _).2 (Units.ext hz)⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hq_const : ∀ s ∈ U, q s = ζ₀ := by
    let A : Set ℂ := {ζ₀}
    let B : Set ℂ := {z : ℂ | z ^ (n + 1) = 1} \ {ζ₀}
    have hA_cl : IsClosed A := isClosed_singleton
    have hB_cl : IsClosed B := hroots_fin.sdiff.isClosed
    have hsub : q '' U ⊆ A ∪ B := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases h : q s = ζ₀
      · exact Or.inl h
      · exact Or.inr ⟨hq_pow s hs, h⟩
    have hdisj : q '' U ∩ (A ∩ B) = ∅ := by
      ext z
      simp [A, B]
    have himg_conn : IsPreconnected (q '' U) := hU_conn.isPreconnected.image q hq_cont
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp himg_conn A B hA_cl hB_cl hsub
      hdisj with hA | hB
    · intro s hs
      exact hA (mem_image_of_mem q hs)
    · exfalso
      exact (hB (mem_image_of_mem q hs₀)).2 rfl
  have hζ₀_ne : ζ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hζ₀_pow
  let ζ : rootsOfUnity (n + 1) ℂ :=
    ⟨Units.mk0 ζ₀ hζ₀_ne, (mem_rootsOfUnity (n + 1) _).2 (Units.ext hζ₀_pow)⟩
  have h_punc : ∀ s ∈ U, ψ₂ s = ((ζ : ℂˣ) : ℂ) * ψ₁ s := by
    intro s hs
    have h1ne : ψ₁ s ≠ 0 := (hball s hs.1).2.2.2 hs.2
    have hqs : ψ₂ s / ψ₁ s = ζ₀ := hq_const s hs
    exact (div_eq_iff h1ne).mp hqs
  have h_zero : ψ₂ 0 = ((ζ : ℂˣ) : ℂ) * ψ₁ 0 := by
    have hcontL : Tendsto ψ₂ (𝓝[≠] (0 : ℂ)) (𝓝 (ψ₂ 0)) :=
      hψ₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcontR : Tendsto (fun s ↦ ((ζ : ℂˣ) : ℂ) * ψ₁ s) (𝓝[≠] (0 : ℂ))
        (𝓝 (((ζ : ℂˣ) : ℂ) * ψ₁ 0)) :=
      (continuousAt_const.mul hψ₁.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq hcontL hcontR ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with s hs hsn
    exact h_punc s ⟨hs, hsn⟩
  have h_ev_eq : ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s = ((ζ : ℂˣ) : ℂ) * ψ₁ s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    by_cases hs0 : s = 0
    · subst hs0; exact h_zero
    · exact h_punc s ⟨hs, hs0⟩
  refine ⟨ζ, h_ev_eq, fun ζ' hζ' ↦ ?_⟩
  have h_ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ψ₂ s = ((ζ' : ℂˣ) : ℂ) * ψ₁ s ∧ ψ₂ s = ((ζ : ℂˣ) : ℂ) * ψ₁ s ∧ ψ₁ s ≠ 0 :=
    Filter.Eventually.and (nhdsWithin_le_nhds hζ')
      (Filter.Eventually.and (nhdsWithin_le_nhds h_ev_eq) hne)
  obtain ⟨s, h1, h2, hs_ne⟩ := h_ev.exists
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hs_ne (h1.symm.trans h2)))

end AnalyticHelpers

/-! ### 2. Normalized Charts for Holomorphic `1`-Forms -/

section NormalizedCharts

/-- A normalized local holomorphic chart `w` around a point `y` of a Riemann surface `Y` for a
`1`-form `η` of vanishing order `n`, sending `y` to `0`, mapping onto an open disc
`Metric.ball 0 radius`, and putting `η` in the normal form `η = d(w^{n+1}) = (n + 1) w^n dw`. -/
structure NormalizedChart {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] (η : OneForm Y) (y : Y) (n : ℕ) where
  /-- The centered holomorphic chart `w` on an open neighborhood of `y`. -/
  chart : OpenPartialHomeomorph Y ℂ
  /-- Radius of the coordinate disc `Metric.ball 0 radius`. -/
  radius : ℝ
  /-- Positivity of the coordinate disc radius. -/
  radius_pos : 0 < radius
  /-- Membership of the chart in the maximal holomorphic atlas. -/
  mem_atlas : chart ∈ maximalAtlas 𝓘(ℂ) 1 Y
  /-- Membership of the base point `y` in the chart source. -/
  mem_source : y ∈ chart.source
  /-- Normalization sending the base point `y` to `0`. -/
  chart_point : chart y = 0
  /-- Target of the chart is the open disc `Metric.ball 0 radius`. -/
  target_eq : chart.target = Metric.ball 0 radius
  /-- Normal form `η = (n + 1) w^n dw` on `Metric.ball 0 radius`. -/
  coeff_eq : ∀ w ∈ Metric.ball (0 : ℂ) radius,
    η.coeff chart w = ((n + 1 : ℕ) : ℂ) * w ^ n

/-- Existence of a normalized chart `η = d(w^{n+1})` at any point where a holomorphic `1`-form
`η` has finite order `n : ℕ`. -/
theorem exists_normalizedChart {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] {η : OneForm Y} {y : Y} {n : ℕ}
    (hhol : η.HolomorphicAt y) (hord : η.order y = ((n : ℤ) : WithTop ℤ)) :
    Nonempty (NormalizedChart η y n) := by
  let c := chartAt ℂ y
  let z₀ := c y
  let f : ℂ → ℂ := η.coeff c
  have hf : AnalyticAt ℂ f z₀ := (OneForm.holomorphicAt_def η y).mp hhol
  have hord_ana : analyticOrderAt f z₀ = (n : ENat) := by
    have h1 := hf.meromorphicOrderAt_eq
    rw [← OneForm.order_def, hord] at h1
    rcases eq_or_ne (analyticOrderAt f z₀) ⊤ with htop | hnt
    · rw [htop, ENat.map_top] at h1
      exact (WithTop.coe_ne_top h1).elim
    · lift analyticOrderAt f z₀ to ℕ using hnt with m hm
      have h2 : ((n : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) := by simpa using h1
      have hnm : n = m := by exact_mod_cast WithTop.coe_eq_coe.mp h2
      rw [hnm]
  have hmem_ball : ∀ᶠ z in 𝓝 z₀, z ∈ c.target ∧ AnalyticAt ℂ f z :=
    Filter.Eventually.and (c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ y)))
      hf.eventually_analyticAt
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp hmem_ball
  have hf_diff : DifferentiableOn ℂ f (Metric.ball z₀ r₀) := fun z hz ↦
    (hball₀ z hz).2.differentiableAt.differentiableWithinAt
  obtain ⟨k, hk0, hk_deriv⟩ := hf_diff.isExactOn_ball.with_val_at z₀ 0
  have hk_diff : DifferentiableOn ℂ k (Metric.ball z₀ r₀) := fun z hz ↦
    (hk_deriv z hz).differentiableAt.differentiableWithinAt
  have hk_ana : AnalyticAt ℂ k z₀ :=
    hk_diff.analyticAt (Metric.ball_mem_nhds z₀ hr₀)
  have hdk_eq : deriv k =ᶠ[𝓝 z₀] f := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr₀] with z hz
    exact (hk_deriv z hz).deriv
  have hk_ord : analyticOrderAt (fun z ↦ k z - k z₀) z₀ = ((n + 1 : ℕ) : ENat) := by
    rw [← hk_ana.analyticOrderAt_deriv_add_one, analyticOrderAt_congr hdk_eq, hord_ana]
    norm_cast
  obtain ⟨Θ, hz₀Θ, hΘ0, hΘ_sub, hΘ_ana, hΘ_inv, hΘ_pow⟩ :=
    hk_ana.exists_openPartialHomeomorph_sub_eq_pow (Nat.succ_pos n) hk_ord
      (Metric.ball_mem_nhds z₀ hr₀)
  have h0Θ : (0 : ℂ) ∈ Θ.target := by
    rw [← hΘ0]
    exact Θ.map_source hz₀Θ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Θ.open_target 0 h0Θ
  let Θr : OpenPartialHomeomorph ℂ ℂ :=
    (Θ.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hΘr_target : Θr.target = Metric.ball 0 r := by
    simpa [Θr] using inter_eq_right.mpr hr_sub
  let e : OpenPartialHomeomorph Y ℂ := c.trans Θr
  have he_target : e.target = Metric.ball 0 r := by
    ext w
    simp only [e, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage, hΘr_target,
      and_iff_left_iff_imp]
    intro hw
    exact (hball₀ (Θ.symm w) (hΘ_sub (Θ.map_target (hr_sub hw)))).1
  have hy_e : y ∈ e.source := by
    refine ⟨mem_chart_source ℂ y, hz₀Θ, ?_⟩
    change Θ z₀ ∈ Metric.ball 0 r
    rw [hΘ0]
    exact Metric.mem_ball_self hr_pos
  have hey : e y = 0 := by
    change Θ z₀ = 0
    exact hΘ0
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 Y := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · have hΘr_cont : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 Θr Θr.source := by
        have hana : AnalyticOnNhd ℂ Θr Θr.source := fun z hz ↦ hΘ_ana z hz.1
        exact (hana.contDiffOn_of_completeSpace.contMDiffOn).of_le le_top
      exact hΘr_cont.comp
        ((contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas y)).mono inter_subset_left)
        inter_subset_right
    · have hΘr_inv : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 Θr.symm Θr.target := by
        have hana : AnalyticOnNhd ℂ Θr.symm Θr.target := fun w hw ↦
          hΘ_inv w (hr_sub (hΘr_target ▸ hw))
        exact (hana.contDiffOn_of_completeSpace.contMDiffOn).of_le le_top
      exact (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas y)).comp
        (hΘr_inv.mono inter_subset_left) inter_subset_right
  refine ⟨⟨e, r, hr_pos, he_max, hy_e, hey, he_target, fun w hw ↦ ?_⟩⟩
  have hw_t : w ∈ e.target := he_target.symm ▸ hw
  have hwΘ : w ∈ Θ.target := hr_sub hw
  have hp_e : e.symm w ∈ e.source := e.map_target hw_t
  have hz_Θ : Θ.symm w ∈ Θ.source := Θ.map_target hwΘ
  have htr := η.coeff_eq_coeff_mul_deriv (chart_mem_maximalAtlas y) he_max hp_e.1 hp_e
  rw [e.right_inv hw_t] at htr
  have hce : c (e.symm w) = Θ.symm w := by
    change c (c.symm (Θ.symm w)) = Θ.symm w
    exact c.right_inv (hball₀ (Θ.symm w) (hΘ_sub hz_Θ)).1
  have hcomp_eq : (c ∘ e.symm) =ᶠ[𝓝 w] Θ.symm := by
    filter_upwards [Θ.open_target.mem_nhds hwΘ] with u hu
    change c (c.symm (Θ.symm u)) = Θ.symm u
    exact c.right_inv (hball₀ (Θ.symm u) (hΘ_sub (Θ.map_target hu))).1
  have hpow_eq : (k ∘ Θ.symm) =ᶠ[𝓝 w] fun u : ℂ ↦ u ^ (n + 1) := by
    filter_upwards [Θ.open_target.mem_nhds hwΘ] with u hu
    have h1 := hΘ_pow (Θ.symm u) (Θ.map_target hu)
    rw [hk0, sub_zero, Θ.right_inv hu] at h1
    exact h1
  have hd_lhs : HasDerivAt (k ∘ Θ.symm) (f (Θ.symm w) * deriv Θ.symm w) w :=
    (hk_deriv (Θ.symm w) (hΘ_sub hz_Θ)).comp w (hΘ_inv w hwΘ).differentiableAt.hasDerivAt
  have hd_rhs : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) w
  have heq_deriv : f (Θ.symm w) * deriv Θ.symm w = ((n + 1 : ℕ) : ℂ) * w ^ n :=
    hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hpow_eq)
  rw [htr, hce, hcomp_eq.deriv_eq]
  exact heq_deriv

/-- Pulling back a normalized chart along a biholomorphism `g : Y ≃ₘ Y'` yields a normalized chart
for `η'.pullback g` at `y`. -/
noncomputable def NormalizedChart.transport_diffeomorph {Y Y' : Type u}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [IsManifold 𝓘(ℂ) 1 Y']
    {η : OneForm Y} {η' : OneForm Y'} {y : Y} {y' : Y'} {n : ℕ}
    (c' : NormalizedChart η' y' n) (g : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) Y Y' (⊤ : ℕ∞))
    (hgy : g y = y') (hgη : η'.pullback g = η) : NormalizedChart η y n :=
  let e : OpenPartialHomeomorph Y ℂ :=
    { toFun := fun p ↦ c'.chart (g p)
      invFun := fun w ↦ g.symm (c'.chart.symm w)
      source := g ⁻¹' c'.chart.source
      target := Metric.ball 0 c'.radius
      map_source' := fun p hp ↦ c'.target_eq ▸ c'.chart.map_source hp
      map_target' := fun w hw ↦ by
        rw [mem_preimage, g.apply_symm_apply]
        exact c'.chart.map_target (c'.target_eq.symm ▸ hw)
      left_inv' := fun p hp ↦ by rw [c'.chart.left_inv hp, g.symm_apply_apply]
      right_inv' := fun w hw ↦ by
        rw [g.apply_symm_apply, c'.chart.right_inv (c'.target_eq.symm ▸ hw)]
      open_source := c'.chart.open_source.preimage g.continuous
      open_target := Metric.isOpen_ball
      continuousOn_toFun := c'.chart.continuousOn.comp g.continuous.continuousOn (fun _ hp ↦ hp)
      continuousOn_invFun := g.symm.continuous.continuousOn.comp
        (c'.chart.continuousOn_symm.mono (fun _ hw ↦ c'.target_eq.symm ▸ hw))
        (fun _ _ ↦ mem_univ _) }
  have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 Y := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas c'.mem_atlas).comp
        ((g.contMDiff.of_le h1le).contMDiffOn (s := g ⁻¹' c'.chart.source)) (fun _ hp ↦ hp)
    · exact ((g.symm.contMDiff.of_le h1le).contMDiffOn (s := univ)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas c'.mem_atlas).mono
          (fun _ hw ↦ c'.target_eq.symm ▸ hw))
        (fun _ _ ↦ mem_univ _)
  { chart := e
    radius := c'.radius
    radius_pos := c'.radius_pos
    mem_atlas := he_max
    mem_source := by rw [mem_preimage, hgy]; exact c'.mem_source
    chart_point := by change c'.chart (g y) = 0; rw [hgy, c'.chart_point]
    target_eq := rfl
    coeff_eq := fun w hw ↦ by
      have hw_c' : w ∈ c'.chart.target := c'.target_eq.symm ▸ hw
      have hp_e : e.symm w ∈ e.source := e.map_target hw
      have hpb := OneForm.coeff_pullback η' he_max c'.mem_atlas hp_e hp_e
        (g.mdifferentiable (by simp) (e.symm w))
      rw [hgη, e.right_inv hw] at hpb
      have hcomp_id : ((c'.chart ∘ (g : Y → Y')) ∘ e.symm) =ᶠ[𝓝 w] id := by
        filter_upwards [c'.chart.open_target.mem_nhds hw_c'] with u hu
        change c'.chart (g (g.symm (c'.chart.symm u))) = u
        rw [g.apply_symm_apply, c'.chart.right_inv hu]
      have hgw : c'.chart (g (e.symm w)) = w := by
        change c'.chart (g (g.symm (c'.chart.symm w))) = w
        rw [g.apply_symm_apply, c'.chart.right_inv hw_c']
      rw [hpb, hgw, hcomp_id.deriv_eq, deriv_id, mul_one]
      exact c'.coeff_eq w hw }

/-- Evaluation of the transported normalized chart is `c'.chart (g p)`. -/
@[simp]
theorem NormalizedChart.transport_diffeomorph_chart_apply {Y Y' : Type u}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [IsManifold 𝓘(ℂ) 1 Y']
    {η : OneForm Y} {η' : OneForm Y'} {y : Y} {y' : Y'} {n : ℕ}
    (c' : NormalizedChart η' y' n) (g : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) Y Y' (⊤ : ℕ∞))
    (hgy : g y = y') (hgη : η'.pullback g = η) (p : Y) :
    (c'.transport_diffeomorph g hgy hgη).chart p = c'.chart (g p) :=
  rfl

/-- Rotating a normalized chart by an `(n + 1)`-th root of unity preserves the normalized chart
condition `η = (n + 1) w^n dw`. -/
noncomputable def NormalizedChart.mul_root {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] {η : OneForm Y} {y : Y} {n : ℕ}
    (c : NormalizedChart η y n) (ζ : rootsOfUnity (n + 1) ℂ) : NormalizedChart η y n :=
  let z : ℂ := ((ζ : ℂˣ) : ℂ)
  have hz_ne : z ≠ 0 := (ζ : ℂˣ).ne_zero
  have hz_pow : z ^ (n + 1) = 1 := by
    have h1 := (mem_rootsOfUnity (n + 1) (ζ : ℂˣ)).1 ζ.2
    simpa [z] using congrArg Units.val h1
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ (n + 1) = 1 := by rw [← norm_pow, hz_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero n)).1 h1
  have hball_inv : ∀ w ∈ Metric.ball (0 : ℂ) c.radius, z⁻¹ * w ∈ c.chart.target := fun w hw ↦ by
    rw [c.target_eq, Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hz_norm, inv_one,
      one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  let e : OpenPartialHomeomorph Y ℂ :=
    { toFun := fun p ↦ z * c.chart p
      invFun := fun w ↦ c.chart.symm (z⁻¹ * w)
      source := c.chart.source
      target := Metric.ball 0 c.radius
      map_source' := fun p hp ↦ by
        have hcp : c.chart p ∈ Metric.ball (0 : ℂ) c.radius :=
          c.target_eq ▸ c.chart.map_source hp
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hz_norm, one_mul]
        simpa [Metric.mem_ball, dist_zero_right] using hcp
      map_target' := fun w hw ↦ c.chart.map_target (hball_inv w hw)
      left_inv' := fun p hp ↦ by simp [inv_mul_cancel_left₀ hz_ne, c.chart.left_inv hp]
      right_inv' := fun w hw ↦ by
        rw [c.chart.right_inv (hball_inv w hw), mul_inv_cancel_left₀ hz_ne]
      open_source := c.chart.open_source
      open_target := Metric.isOpen_ball
      continuousOn_toFun := continuousOn_const.mul c.chart.continuousOn
      continuousOn_invFun := c.chart.continuousOn_symm.comp
        (continuousOn_const.mul continuousOn_id) hball_inv }
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 Y := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · have hμ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun u : ℂ ↦ z * u) :=
        (contDiff_const.mul contDiff_id).contMDiff
      exact (hμ.contMDiffOn (s := univ)).comp (contMDiffOn_of_mem_maximalAtlas c.mem_atlas)
        (fun _ _ ↦ mem_univ _)
    · have hμi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun u : ℂ ↦ z⁻¹ * u) :=
        (contDiff_const.mul contDiff_id).contMDiff
      exact (contMDiffOn_symm_of_mem_maximalAtlas c.mem_atlas).comp
        (hμi.contMDiffOn (s := Metric.ball 0 c.radius)) hball_inv
  { chart := e
    radius := c.radius
    radius_pos := c.radius_pos
    mem_atlas := he_max
    mem_source := c.mem_source
    chart_point := by change z * c.chart y = 0; rw [c.chart_point, mul_zero]
    target_eq := rfl
    coeff_eq := fun w hw ↦ by
      have hp_e : e.symm w ∈ e.source := e.map_target hw
      have htr := η.coeff_eq_coeff_mul_deriv c.mem_atlas he_max hp_e hp_e
      rw [e.right_inv hw] at htr
      have hce : c.chart (e.symm w) = z⁻¹ * w := c.chart.right_inv (hball_inv w hw)
      have hcomp_eq : (c.chart ∘ e.symm) =ᶠ[𝓝 w] fun u : ℂ ↦ z⁻¹ * u := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        exact c.chart.right_inv (hball_inv u hu)
      have hderiv : deriv (c.chart ∘ e.symm) w = z⁻¹ := by
        rw [hcomp_eq.deriv_eq]
        have hd := (hasDerivAt_id w).const_mul z⁻¹
        rw [mul_one] at hd
        exact hd.deriv
      have hinv_pow : (z⁻¹) ^ (n + 1) = 1 := by rw [inv_pow, hz_pow, inv_one]
      rw [htr, hce, hderiv, c.coeff_eq _ (c.target_eq ▸ hball_inv w hw)]
      calc
        ((n + 1 : ℕ) : ℂ) * (z⁻¹ * w) ^ n * z⁻¹
          = ((n + 1 : ℕ) : ℂ) * (z⁻¹) ^ (n + 1) * w ^ n := by rw [mul_pow, pow_succ]; ring
        _ = ((n + 1 : ℕ) : ℂ) * w ^ n := by rw [hinv_pow, mul_one] }

/-- Evaluation of the rotated normalized chart is `ζ * c.chart p`. -/
@[simp]
theorem NormalizedChart.mul_root_chart_apply {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] {η : OneForm Y} {y : Y} {n : ℕ}
    (c : NormalizedChart η y n) (ζ : rootsOfUnity (n + 1) ℂ) (p : Y) :
    (c.mul_root ζ).chart p = ((ζ : ℂˣ) : ℂ) * c.chart p :=
  rfl

/-- Any two normalized charts for `η` at `y` of order `n` differ near `y` by a unique `(n + 1)`-th
root of unity. -/
theorem NormalizedChart.exists_unique_root_ratio {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {η : OneForm Y} {y : Y} {n : ℕ}
    (c₁ c₂ : NormalizedChart η y n) :
    ∃! ζ : rootsOfUnity (n + 1) ℂ,
      ∀ᶠ p in 𝓝 y, c₂.chart p = ((ζ : ℂˣ) : ℂ) * c₁.chart p := by
  let ψ₂ : ℂ → ℂ := c₂.chart ∘ c₁.chart.symm
  have hψ₂_ana : AnalyticAt ℂ ψ₂ 0 := by
    simpa [ψ₂, c₁.chart_point] using
      TauCeti.analyticAt_symm_trans c₁.mem_atlas c₂.mem_atlas c₁.mem_source c₂.mem_source
  have hψ₂_zero : ψ₂ 0 = 0 := by
    simp only [ψ₂, comp_apply, ← c₁.chart_point, c₁.chart.left_inv c₁.mem_source, c₂.chart_point]
  have hsymm_tend : Tendsto c₁.chart.symm (𝓝 (0 : ℂ)) (𝓝 y) := by
    have ht := c₁.chart.continuousAt_symm (c₁.chart_point ▸ c₁.chart.map_source c₁.mem_source)
    simpa [ContinuousAt, ← c₁.chart_point, c₁.chart.left_inv c₁.mem_source] using ht
  have hderiv : ∀ᶠ s in 𝓝 (0 : ℂ),
      ((n + 1 : ℕ) : ℂ) * ψ₂ s ^ n * deriv ψ₂ s =
        ((n + 1 : ℕ) : ℂ) * (id s) ^ n * deriv id s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) c₁.radius_pos,
      hsymm_tend.eventually (c₂.chart.open_source.mem_nhds c₂.mem_source)] with s hs hp₂
    have hs_t : s ∈ c₁.chart.target := c₁.target_eq.symm ▸ hs
    have hp₁ : c₁.chart.symm s ∈ c₁.chart.source := c₁.chart.map_target hs_t
    have htr := η.coeff_eq_coeff_mul_deriv c₂.mem_atlas c₁.mem_atlas hp₂ hp₁
    rw [c₁.chart.right_inv hs_t] at htr
    have hψs_ball : ψ₂ s ∈ Metric.ball (0 : ℂ) c₂.radius := by
      rw [← c₂.target_eq]
      exact c₂.chart.map_source hp₂
    change η.coeff c₁.chart s = η.coeff c₂.chart (ψ₂ s) * deriv ψ₂ s at htr
    rw [c₁.coeff_eq s hs, c₂.coeff_eq (ψ₂ s) hψs_ball] at htr
    simpa [deriv_id] using htr.symm
  have hpow : ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s ^ (n + 1) = (id s) ^ (n + 1) :=
    pow_eventuallyEq_of_deriv_pow_eventuallyEq analyticAt_id hψ₂_ana rfl hψ₂_zero hderiv
  have hid_nc : ¬ ((id : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h0
    have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have := hball _ hmem
    simp [hr.ne'] at this
  obtain ⟨ζ, hζ, huniq⟩ := exists_unique_root_ratio_of_pow_eventuallyEq analyticAt_id hψ₂_ana
    hid_nc hpow
  have hc₁_tend : Tendsto c₁.chart (𝓝 y) (𝓝 (0 : ℂ)) := by
    have ht := (c₁.chart.continuousAt c₁.mem_source).tendsto
    rwa [c₁.chart_point] at ht
  refine ⟨ζ, ?_, fun ζ' hζ' ↦ huniq ζ' ?_⟩
  · filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source, hc₁_tend.eventually hζ] with p hp h
    simpa [ψ₂, c₁.chart.left_inv hp] using h
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) c₁.radius_pos,
      hsymm_tend.eventually hζ'] with s hs h
    have hs_t : s ∈ c₁.chart.target := c₁.target_eq.symm ▸ hs
    simpa [ψ₂, c₁.chart.right_inv hs_t] using h

end NormalizedCharts

/-! ### 3. Local Ratios of Equivalent Marked Maps -/

section LocalRatio

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- Equivalent doubly marked maps have the same marked fibre `f⁻¹(y) = f'⁻¹(y')`. -/
theorem MarkedEquiv₂.map_eq_point_iff {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') {x : X} :
    m.map x = m.point ↔ m'.map x = m'.point := by
  have hcoeff := congrArg (fun D : WeilDivisor X ↦ WeilDivisor.coeff D x) h.2
  rw [coeff_divisorPullback, coeff_divisorPullback] at hcoeff
  have hpos := localMultiplicity_pos m.map x
  have hpos' := localMultiplicity_pos m'.map x
  constructor
  · intro hx
    by_contra hne
    rw [hx, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne, mul_one, mul_zero]
      at hcoeff
    omega
  · intro hx'
    by_contra hne
    rw [hx', WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne, mul_one, mul_zero]
      at hcoeff
    omega

/-- At each point `x` in the common fibre of equivalent marked maps `m ≈ m'`, given normalized
charts `c` at `m.point` and `c'` at `m'.point` of order `n`, there exists a unique `(n + 1)`-th
root of unity `ζ` such that `c' ∘ m'.map = ζ · (c ∘ m.map)` near `x`. -/
theorem exists_unique_localRatio {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (x : X) (hx : m.map x = m.point) :
    ∃! ζ : rootsOfUnity (n + 1) ℂ,
      ∀ᶠ p in 𝓝 x, c'.chart (m'.map p) = ((ζ : ℂˣ) : ℂ) * c.chart (m.map p) := by
  have hx' : m'.map x = m'.point := h.map_eq_point_iff.mp hx
  let eX := chartAt ℂ x
  let z₀ := eX x
  have hx_eX : x ∈ eX.source := mem_chart_source ℂ x
  let φ₁ : ℂ → ℂ := (c.chart ∘ m.map) ∘ eX.symm
  let φ₂ : ℂ → ℂ := (c'.chart ∘ m'.map) ∘ eX.symm
  let ψ₁ : ℂ → ℂ := fun s ↦ φ₁ (z₀ + s)
  let ψ₂ : ℂ → ℂ := fun s ↦ φ₂ (z₀ + s)
  have hφ₁_ana : AnalyticAt ℂ φ₁ z₀ :=
    TauCeti.analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas x) c.mem_atlas hx_eX
      (hx.symm ▸ c.mem_source) (Eventually.of_forall m.map.holomorphic)
  have hφ₂_ana : AnalyticAt ℂ φ₂ z₀ :=
    TauCeti.analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas x) c'.mem_atlas hx_eX
      (hx'.symm ▸ c'.mem_source) (Eventually.of_forall m'.map.holomorphic)
  have hψ₁_ana : AnalyticAt ℂ ψ₁ 0 :=
    hφ₁_ana.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hψ₂_ana : AnalyticAt ℂ ψ₂ 0 :=
    hφ₂_ana.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hψ₁_0 : ψ₁ 0 = 0 := by
    simp only [ψ₁, φ₁, add_zero, comp_apply, z₀, eX.left_inv hx_eX, hx, c.chart_point]
  have hψ₂_0 : ψ₂ 0 = 0 := by
    simp only [ψ₂, φ₂, add_zero, comp_apply, z₀, eX.left_inv hx_eX, hx', c'.chart_point]
  have hadd : Tendsto (fun s : ℂ ↦ z₀ + s) (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    have hc : Continuous fun s : ℂ ↦ z₀ + s := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℂ))).tendsto
  have htend_symm : Tendsto (fun s : ℂ ↦ eX.symm (z₀ + s)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have hs := (eX.continuousAt_symm (eX.map_source hx_eX)).tendsto
    rw [eX.left_inv hx_eX] at hs
    exact hs.comp hadd
  have htend_sub : Tendsto (fun p : X ↦ eX p - z₀) (𝓝 x) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt (fun p : X ↦ eX p - z₀) x :=
      (eX.continuousAt hx_eX).sub continuousAt_const
    simpa only [z₀, sub_self] using hc.tendsto
  have hψ₁_nc : ¬ (ψ₁ =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    apply m.map.not_eventuallyConst x
    rw [eventuallyConst_iff_exists_eventuallyEq]
    refine ⟨m.point, ?_⟩
    filter_upwards [eX.open_source.mem_nhds hx_eX,
      m.map.holomorphic.continuous.continuousAt.preimage_mem_nhds
        (c.chart.open_source.mem_nhds (hx.symm ▸ c.mem_source)),
      htend_sub.eventually h0] with p hp hmp hval
    have hcp : c.chart (m.map p) = 0 := by
      simpa [ψ₁, φ₁, add_sub_cancel, eX.left_inv hp] using hval
    exact c.chart.injOn hmp c.mem_source (hcp.trans c.chart_point.symm)
  have hderiv : ∀ᶠ s in 𝓝 (0 : ℂ),
      ((n + 1 : ℕ) : ℂ) * ψ₂ s ^ n * deriv ψ₂ s =
        ((n + 1 : ℕ) : ℂ) * ψ₁ s ^ n * deriv ψ₁ s := by
    filter_upwards [hadd.eventually (eX.open_target.mem_nhds (eX.map_source hx_eX)),
      htend_symm.eventually (m.map.holomorphic.continuous.continuousAt.preimage_mem_nhds
        (c.chart.open_source.mem_nhds (hx.symm ▸ c.mem_source))),
      htend_symm.eventually (m'.map.holomorphic.continuous.continuousAt.preimage_mem_nhds
        (c'.chart.open_source.mem_nhds (hx'.symm ▸ c'.mem_source)))] with s hzt hmp hm'p
    let p := eX.symm (z₀ + s)
    have hp_eX : p ∈ eX.source := eX.map_target hzt
    have hpb₁ := OneForm.coeff_pullback m.form (chart_mem_maximalAtlas x) c.mem_atlas hp_eX hmp
      (m.map.holomorphic p)
    have hpb₂ := OneForm.coeff_pullback m'.form (chart_mem_maximalAtlas x) c'.mem_atlas hp_eX hm'p
      (m'.map.holomorphic p)
    rw [eX.right_inv hzt] at hpb₁ hpb₂
    have heq_pb : (m.form.pullback m.map).coeff eX (z₀ + s) =
        (m'.form.pullback m'.map).coeff eX (z₀ + s) := by
      rw [h.1]
    have hc₁_eq : m.form.coeff c.chart (c.chart (m.map p)) = ((n + 1 : ℕ) : ℂ) * ψ₁ s ^ n :=
      c.coeff_eq _ (c.target_eq ▸ c.chart.map_source hmp)
    have hc₂_eq : m'.form.coeff c'.chart (c'.chart (m'.map p)) = ((n + 1 : ℕ) : ℂ) * ψ₂ s ^ n :=
      c'.coeff_eq _ (c'.target_eq ▸ c'.chart.map_source hm'p)
    have hd₁ : deriv ψ₁ s = deriv φ₁ (z₀ + s) := deriv_comp_const_add φ₁ z₀ s
    have hd₂ : deriv ψ₂ s = deriv φ₂ (z₀ + s) := deriv_comp_const_add φ₂ z₀ s
    rw [hd₁, hd₂, ← hc₁_eq, ← hc₂_eq, ← hpb₁, ← hpb₂, heq_pb]
  have hpow : ∀ᶠ s in 𝓝 (0 : ℂ), ψ₂ s ^ (n + 1) = ψ₁ s ^ (n + 1) :=
    pow_eventuallyEq_of_deriv_pow_eventuallyEq hψ₁_ana hψ₂_ana hψ₁_0 hψ₂_0 hderiv
  obtain ⟨ζ, hζ, huniq⟩ := exists_unique_root_ratio_of_pow_eventuallyEq hψ₁_ana hψ₂_ana
    hψ₁_nc hpow
  refine ⟨ζ, ?_, fun ζ' hζ' ↦ huniq ζ' ?_⟩
  · filter_upwards [eX.open_source.mem_nhds hx_eX, htend_sub.eventually hζ] with p hp hval
    simpa [ψ₁, ψ₂, φ₁, φ₂, add_sub_cancel, eX.left_inv hp] using hval
  · filter_upwards [htend_symm.eventually hζ'] with s hs
    exact hs

/-- The local ratio `c_x ∈ rootsOfUnity (n + 1) ℂ` at a point `x` in the common fibre of
equivalent doubly marked maps `m ≈ m'`, relative to normalized charts `c` and `c'`. -/
noncomputable def localRatio {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (x : X) (hx : m.map x = m.point) : rootsOfUnity (n + 1) ℂ :=
  (exists_unique_localRatio h c c' x hx).choose

/-- Defining local equation of `localRatio`: near `x`, `c' ∘ f' = (localRatio) · (c ∘ f)`. -/
theorem localRatio_spec {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (x : X) (hx : m.map x = m.point) :
    ∀ᶠ p in 𝓝 x,
      c'.chart (m'.map p) = ((localRatio h c c' x hx : ℂˣ) : ℂ) * c.chart (m.map p) :=
  (exists_unique_localRatio h c c' x hx).choose_spec.1

/-- Uniqueness characterization of `localRatio`. -/
theorem localRatio_eq_of_eventuallyEq {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (x : X) (hx : m.map x = m.point) {ζ : rootsOfUnity (n + 1) ℂ}
    (hζ : ∀ᶠ p in 𝓝 x, c'.chart (m'.map p) = ((ζ : ℂˣ) : ℂ) * c.chart (m.map p)) :
    localRatio h c c' x hx = ζ :=
  ((exists_unique_localRatio h c c' x hx).choose_spec.2 ζ hζ).symm

/-- The local ratio of a marked map with itself (using the same normalized chart) is `1`. -/
theorem localRatio_refl {n : ℕ} (m : MarkedMap₂ X) (c : NormalizedChart m.form m.point n)
    (x : X) (hx : m.map x = m.point) :
    localRatio (MarkedEquiv₂.refl m) c c x hx = 1 :=
  localRatio_eq_of_eventuallyEq _ c c x hx (Eventually.of_forall fun _ ↦ by simp)

/-- Changing the normalized charts `c ↦ c₂` (ratio `ζ`) and `c' ↦ c₂'` (ratio `ζ'`) multiplies
`localRatio` by `ζ' * ζ⁻¹`, independently of `x`. -/
theorem localRatio_change_charts {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c₁ c₂ : NormalizedChart m.form m.point n)
    (c₁' c₂' : NormalizedChart m'.form m'.point n)
    {ζ ζ' : rootsOfUnity (n + 1) ℂ}
    (hζ : ∀ᶠ p in 𝓝 m.point, c₂.chart p = ((ζ : ℂˣ) : ℂ) * c₁.chart p)
    (hζ' : ∀ᶠ p in 𝓝 m'.point, c₂'.chart p = ((ζ' : ℂˣ) : ℂ) * c₁'.chart p)
    (x : X) (hx : m.map x = m.point) :
    localRatio h c₂ c₂' x hx = ζ' * ζ⁻¹ * localRatio h c₁ c₁' x hx := by
  have hx' : m'.map x = m'.point := h.map_eq_point_iff.mp hx
  have hm_ev : ∀ᶠ p in 𝓝 x, c₂.chart (m.map p) = ((ζ : ℂˣ) : ℂ) * c₁.chart (m.map p) := by
    have ht := m.map.holomorphic.continuous.continuousAt (x := x).tendsto
    rw [hx] at ht
    exact ht.eventually hζ
  have hm'_ev : ∀ᶠ p in 𝓝 x, c₂'.chart (m'.map p) = ((ζ' : ℂˣ) : ℂ) * c₁'.chart (m'.map p) := by
    have ht := m'.map.holomorphic.continuous.continuousAt (x := x).tendsto
    rw [hx'] at ht
    exact ht.eventually hζ'
  refine localRatio_eq_of_eventuallyEq h c₂ c₂' x hx ?_
  filter_upwards [hm_ev, hm'_ev, localRatio_spec h c₁ c₁' x hx] with p hp₂ hp₂' hr₁
  rw [hp₂', hr₁, hp₂]
  have hcast : (((ζ' * ζ⁻¹ * localRatio h c₁ c₁' x hx : rootsOfUnity (n + 1) ℂ) : ℂˣ) : ℂ) =
      ((ζ' : ℂˣ) : ℂ) * ((ζ : ℂˣ) : ℂ)⁻¹ * ((localRatio h c₁ c₁' x hx : ℂˣ) : ℂ) := by
    simp [Units.val_inv_eq_inv_val]
  rw [hcast]
  have hζ_ne : ((ζ : ℂˣ) : ℂ) ≠ 0 := (ζ : ℂˣ).ne_zero
  field_simp [hζ_ne]

/-- Changing the normalized charts scales `localRatio` by a single root of unity independent of
`x`. -/
theorem exists_localRatio_change_charts {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c₁ c₂ : NormalizedChart m.form m.point n)
    (c₁' c₂' : NormalizedChart m'.form m'.point n) :
    ∃ μ : rootsOfUnity (n + 1) ℂ,
      ∀ x (hx : m.map x = m.point),
        localRatio h c₂ c₂' x hx = μ * localRatio h c₁ c₁' x hx := by
  obtain ⟨ζ, hζ, _⟩ := c₁.exists_unique_root_ratio c₂
  obtain ⟨ζ', hζ', _⟩ := c₁'.exists_unique_root_ratio c₂'
  exact ⟨ζ' * ζ⁻¹, fun x hx ↦ localRatio_change_charts h c₁ c₂ c₁' c₂' hζ hζ' x hx⟩

/-- Multiplicativity of `localRatio` for three equivalent doubly marked maps `m₁ ≈ m₂ ≈ m₃`. -/
theorem localRatio_mul {n : ℕ} {m₁ m₂ m₃ : MarkedMap₂ X}
    (h₁₂ : MarkedEquiv₂ m₁ m₂) (h₂₃ : MarkedEquiv₂ m₂ m₃)
    (c₁ : NormalizedChart m₁.form m₁.point n)
    (c₂ : NormalizedChart m₂.form m₂.point n)
    (c₃ : NormalizedChart m₃.form m₃.point n)
    (x : X) (hx : m₁.map x = m₁.point) :
    localRatio (h₁₂.trans h₂₃) c₁ c₃ x hx =
      localRatio h₁₂ c₁ c₂ x hx * localRatio h₂₃ c₂ c₃ x (h₁₂.map_eq_point_iff.mp hx) := by
  have hx₂ : m₂.map x = m₂.point := h₁₂.map_eq_point_iff.mp hx
  refine localRatio_eq_of_eventuallyEq (h₁₂.trans h₂₃) c₁ c₃ x hx ?_
  filter_upwards [localRatio_spec h₁₂ c₁ c₂ x hx, localRatio_spec h₂₃ c₂ c₃ x hx₂] with p h12 h23
  rw [h23, h12]
  simp only [Subgroup.coe_mul, Units.val_mul]
  ring

/-- Symmetry / inversion of `localRatio`: reversing `m ≈ m'` inverts the local ratio. -/
theorem localRatio_symm {n : ℕ} {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (x : X) (hx : m.map x = m.point) :
    localRatio h.symm c' c x (h.map_eq_point_iff.mp hx) = (localRatio h c c' x hx)⁻¹ := by
  have hmul := localRatio_mul h h.symm c c' c x hx
  have h1 : localRatio (h.trans h.symm) c c x hx = 1 := localRatio_refl m c x hx
  rw [h1] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

/-- For an isomorphism `g` realizing `MarkedIso₂ m m'`, pairing any normalized chart `c'` on `m'`
with its pullback `c'.transport_diffeomorph g` on `m` makes `localRatio = 1` at every point of the
common fibre. -/
theorem localRatio_of_iso {n : ℕ} {m m' : MarkedMap₂ X}
    (g : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) m.Y m'.Y (⊤ : ℕ∞))
    (hgf : ∀ x : X, g (m.map x) = m'.map x)
    (hgω : m'.form.pullback g = m.form)
    (hgy : g m.point = m'.point)
    (c' : NormalizedChart m'.form m'.point n)
    (h : MarkedEquiv₂ m m') (x : X) (hx : m.map x = m.point) :
    localRatio h (c'.transport_diffeomorph g hgy hgω) c' x hx = 1 :=
  localRatio_eq_of_eventuallyEq h _ c' x hx (Eventually.of_forall fun p ↦ by
    simp [NormalizedChart.transport_diffeomorph_chart_apply, hgf p])

/-- For isomorphic doubly marked maps `MarkedIso₂ m m'` and arbitrary normalized charts `c`, `c'`,
the local ratio is independent of `x` across the common fibre. -/
theorem exists_localRatio_const_of_iso {n : ℕ} {m m' : MarkedMap₂ X}
    (hiso : MarkedIso₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n) :
    ∃ μ : rootsOfUnity (n + 1) ℂ,
      ∀ x (hx : m.map x = m.point), localRatio hiso.markedEquiv₂ c c' x hx = μ := by
  have heq : MarkedEquiv₂ m m' := hiso.markedEquiv₂
  obtain ⟨g, hgf, hgω, hgy⟩ := hiso
  let c₀ := c'.transport_diffeomorph g hgy hgω
  obtain ⟨μ, hμ⟩ := exists_localRatio_change_charts heq c₀ c c' c'
  refine ⟨μ, fun x hx ↦ ?_⟩
  rw [hμ x hx, localRatio_of_iso g hgf hgω hgy c' heq x hx, mul_one]

end LocalRatio

/-! ### 4. Global Isomorphism from Trivial Local Ratio -/

section IsomorphismCriterion

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- If equivalent doubly marked maps `m ≈ m'` admit normalized charts `c`, `c'` for which
`localRatio h c c' x hx = 1` at every point `x` of the common fibre, then `MarkedIso₂ m m'`. -/
theorem markedIso₂_of_localRatio_eq_one {n : ℕ} {m m' : MarkedMap₂ X}
    (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (hone : ∀ x (hx : m.map x = m.point), localRatio h c c' x hx = 1) :
    MarkedIso₂ m m' := by
  let ρ : ℝ := min c.radius c'.radius
  have hρ : 0 < ρ := lt_min c.radius_pos c'.radius_pos
  let V : Set m.Y := c.chart.source ∩ c.chart ⁻¹' Metric.ball 0 ρ
  let V' : Set m'.Y := c'.chart.source ∩ c'.chart ⁻¹' Metric.ball 0 ρ
  have hV_open : IsOpen V := c.chart.isOpen_inter_preimage Metric.isOpen_ball
  have hV'_open : IsOpen V' := c'.chart.isOpen_inter_preimage Metric.isOpen_ball
  have hy_V : m.point ∈ V := ⟨c.mem_source, by simp [c.chart_point, hρ]⟩
  have hy'_V' : m'.point ∈ V' := ⟨c'.mem_source, by simp [c'.chart_point, hρ]⟩
  let g : m.Y → m'.Y := fun y ↦ c'.chart.symm (c.chart y)
  have hg_mem_t : ∀ y ∈ V, c.chart y ∈ c'.chart.target := fun y hy ↦
    c'.target_eq.symm ▸ Metric.ball_subset_ball (min_le_right _ _) hy.2
  have hg_inj : InjOn g V := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := c'.chart.right_inv (hg_mem_t y₁ hy₁)
    have h2 := c'.chart.right_inv (hg_mem_t y₂ hy₂)
    exact c.chart.injOn hy₁.1 hy₂.1 (by rw [← h1, ← h2]; exact congrArg c'.chart hEq)
  have hg_mdiff : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y := fun y hy ↦
    (mdifferentiableAt_symm_of_mem_maximalAtlas c'.mem_atlas (hg_mem_t y hy)).comp y
      (mdifferentiableAt_of_mem_maximalAtlas c.mem_atlas hy.1)
  have hg_mult : ∀ y ∈ V, localMultiplicity g y = 1 := fun y hy ↦
    (localMultiplicity_eq_one_iff (Filter.Eventually.mono (hV_open.mem_nhds hy) hg_mdiff)).2
      ⟨V, hV_open.mem_nhds hy, hg_inj⟩
  -- Open neighborhood `A` of the common fibre on which `g ∘ f = f'`.
  let A : Set X := interior {p : X | m.map p ∈ V ∧ m'.map p ∈ V' ∧ g (m.map p) = m'.map p}
  have hA_open : IsOpen A := isOpen_interior
  have hA_sub : ∀ p ∈ A, m.map p ∈ V ∧ m'.map p ∈ V' ∧ g (m.map p) = m'.map p :=
    fun _ hp ↦ interior_subset hp
  have hfibre_sub_A : ∀ x : X, m.map x = m.point → x ∈ A := by
    intro x hx
    have hx' : m'.map x = m'.point := h.map_eq_point_iff.mp hx
    rw [mem_interior_iff_mem_nhds]
    have h1 : ∀ᶠ p in 𝓝 x, m.map p ∈ V :=
      m.map.holomorphic.continuous.continuousAt (hx.symm ▸ hV_open.mem_nhds hy_V)
    have h2 : ∀ᶠ p in 𝓝 x, m'.map p ∈ V' :=
      m'.map.holomorphic.continuous.continuousAt (hx'.symm ▸ hV'_open.mem_nhds hy'_V')
    have h3 : ∀ᶠ p in 𝓝 x, c'.chart (m'.map p) = c.chart (m.map p) := by
      have hs := localRatio_spec h c c' x hx
      rw [hone x hx] at hs
      simpa using hs
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    refine ⟨hp1, hp2, ?_⟩
    simp only [g, ← hp3, c'.chart.left_inv hp2.1]
  -- By compactness of `Aᶜ`, shrink the disc radius to `ρ₁` so preimages of `V₁, V₁'` lie in `A`.
  let K : Set X := Aᶜ
  have hK_comp : IsCompact K := hA_open.isClosed_compl.isCompact
  have hy_notK : m.point ∉ m.map '' K := by
    rintro ⟨x, hxK, hfx⟩
    exact hxK (hfibre_sub_A x hfx)
  have hy'_notK : m'.point ∉ m'.map '' K := by
    rintro ⟨x, hxK, hfx'⟩
    exact hxK (hfibre_sub_A x (h.map_eq_point_iff.mpr hfx'))
  have hU_open : IsOpen (m.map '' K)ᶜ :=
    (hK_comp.image m.map.holomorphic.continuous).isClosed.isOpen_compl
  have hU'_open : IsOpen (m'.map '' K)ᶜ :=
    (hK_comp.image m'.map.holomorphic.continuous).isClosed.isOpen_compl
  have hsymm_nhds : c.chart.symm ⁻¹' (m.map '' K)ᶜ ∈ 𝓝 (0 : ℂ) := by
    have ht := c.chart.continuousAt_symm (c.chart_point ▸ c.chart.map_source c.mem_source)
    refine ht.preimage_mem_nhds ?_
    rw [← c.chart_point, c.chart.left_inv c.mem_source]
    exact hU_open.mem_nhds hy_notK
  have hsymm'_nhds : c'.chart.symm ⁻¹' (m'.map '' K)ᶜ ∈ 𝓝 (0 : ℂ) := by
    have ht := c'.chart.continuousAt_symm (c'.chart_point ▸ c'.chart.map_source c'.mem_source)
    refine ht.preimage_mem_nhds ?_
    rw [← c'.chart_point, c'.chart.left_inv c'.mem_source]
    exact hU'_open.mem_nhds hy'_notK
  have hnhds_all : Metric.ball (0 : ℂ) ρ ∩
      (c.chart.symm ⁻¹' (m.map '' K)ᶜ ∩ c'.chart.symm ⁻¹' (m'.map '' K)ᶜ) ∈ 𝓝 (0 : ℂ) :=
    inter_mem (Metric.ball_mem_nhds (0 : ℂ) hρ) (inter_mem hsymm_nhds hsymm'_nhds)
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hnhds_all
  let V₁ : Set m.Y := c.chart.source ∩ c.chart ⁻¹' Metric.ball 0 ρ₁
  let V₁' : Set m'.Y := c'.chart.source ∩ c'.chart ⁻¹' Metric.ball 0 ρ₁
  have hV₁_sub : V₁ ⊆ V := fun v hv ↦ ⟨hv.1, (hball₁ (c.chart v) hv.2).1⟩
  have hV₁_pre : ∀ x : X, m.map x ∈ V₁ → x ∈ A := by
    intro x hx
    by_contra hxA
    have hnot := (hball₁ (c.chart (m.map x)) hx.2).2.1
    rw [mem_preimage, c.chart.left_inv hx.1] at hnot
    exact hnot ⟨x, hxA, rfl⟩
  have hV₁'_pre : ∀ x : X, m'.map x ∈ V₁' → x ∈ A := by
    intro x hx
    by_contra hxA
    have hnot := (hball₁ (c'.chart (m'.map x)) hx.2).2.2
    rw [mem_preimage, c'.chart.left_inv hx.1] at hnot
    exact hnot ⟨x, hxA, rfl⟩
  have hg_V₁ : ∀ v ∈ V₁, g v ∈ V₁' := fun v hv ↦ by
    have ht : c.chart v ∈ c'.chart.target := hg_mem_t v (hV₁_sub hv)
    refine ⟨c'.chart.map_target ht, ?_⟩
    simp only [mem_preimage, g, c'.chart.right_inv ht]
    exact hv.2
  -- Every `v ∈ V₁` yields a common fibre `(v, g v)`.
  have hcommon : ∀ v ∈ V₁,
      divisorPullback m.map (WeilDivisor.ofPoint v) =
        divisorPullback m'.map (WeilDivisor.ofPoint (g v)) := by
    intro v hv
    apply WeilDivisor.ext
    intro x
    rw [coeff_divisorPullback, coeff_divisorPullback]
    have hiff : m.map x = v ↔ m'.map x = g v := by
      constructor
      · intro hxv
        have hxA : x ∈ A := hV₁_pre x (hxv.symm ▸ hv)
        rw [← (hA_sub x hxA).2.2, hxv]
      · intro hxv'
        have hxA : x ∈ A := hV₁'_pre x (hxv'.symm ▸ hg_V₁ v hv)
        have hgx : g (m.map x) = g v := (hA_sub x hxA).2.2.trans hxv'
        exact hg_inj (hA_sub x hxA).1 (hV₁_sub hv) hgx
    by_cases hxv : m.map x = v
    · have hxv' : m'.map x = g v := hiff.mp hxv
      have hxA : x ∈ A := hV₁_pre x (hxv.symm ▸ hv)
      rw [hxv, hxv', WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self,
        mul_one, mul_one]
      have hev : m'.map =ᶠ[𝓝 x] g ∘ m.map := by
        filter_upwards [hA_open.mem_nhds hxA] with p hp
        exact (hA_sub p hp).2.2.symm
      have hloc : localMultiplicity m'.map x = localMultiplicity m.map x := by
        rw [localMultiplicity_congr hev,
          localMultiplicity_comp_of_eventually_mdifferentiableAt
            (Filter.Eventually.mono (hV_open.mem_nhds (hA_sub x hxA).1) hg_mdiff)
            (Eventually.of_forall m.map.holomorphic),
          hg_mult (m.map x) (hA_sub x hxA).1, one_mul]
      exact congrArg Nat.cast hloc.symm
    · have hxv' : m'.map x ≠ g v := fun h' ↦ hxv (hiff.mpr h')
      rw [WeilDivisor.coeff_ofPoint_of_ne hxv, WeilDivisor.coeff_ofPoint_of_ne hxv',
        mul_zero, mul_zero]
  -- `V₁` is infinite, so `m.map` and `m'.map` have infinitely many common fibres.
  have hinf : {p : m.Y × m'.Y | divisorPullback m.map (WeilDivisor.ofPoint p.1) =
      divisorPullback m'.map (WeilDivisor.ofPoint p.2)}.Infinite := by
    let φ : ℝ → m.Y × m'.Y := fun t ↦ (c.chart.symm (t : ℂ), g (c.chart.symm (t : ℂ)))
    have hball_t : ∀ t ∈ Ioo (0 : ℝ) ρ₁, (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ₁ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hsub_t : ∀ t ∈ Ioo (0 : ℝ) ρ₁, (t : ℂ) ∈ c.chart.target := fun t ht ↦
      c.target_eq.symm ▸ Metric.ball_subset_ball (min_le_left _ _)
        (hball₁ (t : ℂ) (hball_t t ht)).1
    have hinj : InjOn φ (Ioo 0 ρ₁) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
      have h1 := congrArg Prod.fst hEq
      exact Complex.ofReal_injective (c.chart.symm.injOn (hsub_t t₁ ht₁) (hsub_t t₂ ht₂) h1)
    have himg : φ '' Ioo 0 ρ₁ ⊆ {p : m.Y × m'.Y |
        divisorPullback m.map (WeilDivisor.ofPoint p.1) =
          divisorPullback m'.map (WeilDivisor.ofPoint p.2)} := by
      rintro _ ⟨t, ht, rfl⟩
      have hv : c.chart.symm (t : ℂ) ∈ V₁ := by
        refine ⟨c.chart.map_target (hsub_t t ht), ?_⟩
        rw [mem_preimage, c.chart.right_inv (hsub_t t ht)]
        exact hball_t t ht
      exact hcommon _ hv
    exact ((Ioo_infinite hρ₁).image hinj).mono himg
  -- Apply Section 2 rigidity to obtain the global biholomorphism `G : m.Y ≃ₘ m'.Y`.
  obtain ⟨G, hGf⟩ := exists_biholomorph_of_infinite_common_fibres m.map m'.map h.degree_eq hinf
  have hGy : G m.point = m'.point := by
    obtain ⟨x₀, hx₀⟩ := m.toSurjectiveRiemannMap.surjective m.point
    rw [← hx₀, hGf x₀, h.map_eq_point_iff.mp hx₀]
  have hGω : m'.form.pullback G = m.form := by
    have hGhol : m'.form.pullback G ∈ holomorphicOneForms m.Y := by
      rw [mem_holomorphicOneForms]
      intro y
      exact (mem_holomorphicOneForms.1 m'.holomorphic (G y)).pullback
        (Eventually.of_forall (G.mdifferentiable (by simp)))
    have hinj := pullback_holomorphicOneForms_injective m.toSurjectiveRiemannMap
      (a₁ := ⟨m'.form.pullback G, hGhol⟩) (a₂ := ⟨m.form, m.holomorphic⟩)
    have hcomp_eq : (G : m.Y → m'.Y) ∘ m.map = m'.map := funext hGf
    have hpb_eq : (m'.form.pullback G).pullback m.map = m.form.pullback m.map := by
      rw [← OneForm.pullback_comp m'.form m.map.holomorphic (G.mdifferentiable (by simp)),
        hcomp_eq, h.1]
    exact congrArg Subtype.val (hinj (Subtype.ext hpb_eq))
  exact ⟨G, hGf, hGω, hGy⟩

/-- Corollary: if `localRatio h c c' x hx` takes a single constant value across the common fibre,
then `MarkedIso₂ m m'`. -/
theorem markedIso₂_of_localRatio_const {n : ℕ} {m m' : MarkedMap₂ X}
    (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point n) (c' : NormalizedChart m'.form m'.point n)
    (hconst : ∃ μ : rootsOfUnity (n + 1) ℂ,
      ∀ x (hx : m.map x = m.point), localRatio h c c' x hx = μ) :
    MarkedIso₂ m m' := by
  obtain ⟨μ, hμ⟩ := hconst
  refine markedIso₂_of_localRatio_eq_one h (c.mul_root μ) c' fun x hx ↦ ?_
  have hchg := localRatio_change_charts h c (c.mul_root μ) c' c' (ζ := μ) (ζ' := 1)
    (Eventually.of_forall fun p ↦ c.mul_root_chart_apply μ p)
    (Eventually.of_forall fun p ↦ by simp) x hx
  rw [hchg, hμ x hx, one_mul, inv_mul_cancel]

end IsomorphismCriterion

end Papers.arxiv_2201_09289

end
