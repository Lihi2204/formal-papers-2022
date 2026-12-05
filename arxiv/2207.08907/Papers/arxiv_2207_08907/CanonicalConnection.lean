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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2207_08907.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Hopf-Cole Connection Between Stefan and Burgers Moving-Boundary Problems

This module formalizes Section 2 of Briozzo, Rogers, and Tarzia (`arXiv:2207.08907`), proving under
standard Lean axioms that the one-phase Stefan problem with time-dependent latent heat and
phase-change temperature is equivalent to a moving-boundary problem for the Burgers equation via
the Calogero-De Lillo integral Hopf-Cole transformation.

## Main declarations

* `Papers.arxiv_2207_08907.hasDerivAt_stefanCumulativeC`,
  `Papers.arxiv_2207_08907.deriv_stefanCumulativeC`,
  `Papers.arxiv_2207_08907.stefanCumulativeC_pos`,
  `Papers.arxiv_2207_08907.hasDerivAt_stefanCumulativeC_on_Ioi`, and
  `Papers.arxiv_2207_08907.stefanCumulativeC_contDiffOn` — differentiation, positivity, and
  `C^{n+1}` regularity of `C(t) = ∫_0^t (L(τ) - Tm(τ)) S'(τ) dτ`.
* `Papers.arxiv_2207_08907.hasDerivAt_hopfColePotential_space`,
  `Papers.arxiv_2207_08907.stefanToBurgers_eq_neg_inv_delta_deriv_log`,
  `Papers.arxiv_2207_08907.hasDerivAt_hopfColePotential_time_on_Icc`,
  `Papers.arxiv_2207_08907.hasDerivAt_hopfColePotential_time`,
  `Papers.arxiv_2207_08907.hopfCole_compatibility_of_stefan`,
  `Papers.arxiv_2207_08907.hasDerivAt_hopfColePotential_zero_eq_q`, and
  `Papers.arxiv_2207_08907.hopfColePotential_heat_eq` — spatial and temporal derivatives of
  the heat-potential denominator `Φ(y, t)` and verification that `Φ` solves the heat equation.
* `Papers.arxiv_2207_08907.burgersToStefan_stefanToBurgers`,
  `Papers.arxiv_2207_08907.hopfColePotential_burgersToStefan`, and
  `Papers.arxiv_2207_08907.stefanToBurgers_burgersToStefan` — mutual inversion of the forward
  and inverse integral Hopf-Cole maps.
* `Papers.arxiv_2207_08907.stefan_to_burgers_on`, `Papers.arxiv_2207_08907.stefan_to_burgers`,
  `Papers.arxiv_2207_08907.burgers_to_stefan_on`, and
  `Papers.arxiv_2207_08907.burgers_to_stefan` — equivalence between `IsStefanSolution` and
  `IsBurgersMovingBoundarySolution`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Regularity and geometric helpers on open rectangles -/

private lemma uIcc_subset_Ioo_of_mem {a b a' b' : ℝ} (ha' : a' ∈ Ioo a b) (hb' : b' ∈ Ioo a b) :
    uIcc a' b' ⊆ Ioo a b := by
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ha'.1.trans_le h1, h2.trans_lt hb'.2⟩
  · exact ⟨hb'.1.trans_le h1, h2.trans_lt ha'.2⟩

private lemma uIcc_subset_Ioi_of_mem {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') :
    uIcc a' b' ⊆ Ioi (0 : ℝ) := by
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha'.trans_le h1
  · exact hb'.trans_le h1

private lemma exists_rect_subset_of_Icc_mem {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : ∀ τ, 0 < τ → ∀ z ∈ Icc 0 (S τ), (z, τ) ∈ U)
    {t : ℝ} (ht : 0 < t) (hS_nonneg : 0 ≤ S t) :
    ∃ a b t₁ t₂, a < 0 ∧ S t < b ∧ t₁ < t ∧ t < t₂ ∧ Ioo a b ×ˢ Ioo t₁ t₂ ⊆ U := by
  have hprod : Icc 0 (S t) ×ˢ ({t} : Set ℝ) ⊆ U := by
    rintro ⟨z, τ⟩ ⟨hz, hτ⟩
    rw [mem_singleton_iff] at hτ
    dsimp only at hz hτ
    subst τ
    exact hU_sub t ht z hz
  obtain ⟨u, v, hu_open, hv_open, hsu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU_open hprod
  obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hu_open hsu
  have hu_sub : Ioo (-δ) (S t + δ) ⊆ u := by
    intro x hx
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hx0 : x < 0
    · refine ⟨0, left_mem_Icc.mpr hS_nonneg, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hx0]
      linarith [hx.1]
    · push Not at hx0
      by_cases hxS : S t < x
      · refine ⟨S t, right_mem_Icc.mpr hS_nonneg, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxS)]
        linarith [hx.2]
      · push Not at hxS
        refine ⟨x, ⟨hx0, hxS⟩, ?_⟩
        simpa using hδ_pos
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hv_open t (htv (mem_singleton t))
  have hv_sub : Ioo (t - ε) (t + ε) ⊆ v := by
    rwa [← Real.ball_eq_Ioo]
  refine ⟨-δ, S t + δ, t - ε, t + ε, by linarith, by linarith, by linarith, by linarith, ?_⟩
  exact (Set.prod_mono hu_sub hv_sub).trans huv

private lemma contDiffOn_partial_space_rect {f : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioo a b ×ˢ Ioo t₁ t₂)) :
    ContDiffOn ℝ 1 (Function.uncurry fun w r ↦ deriv (fun z ↦ f z r) w)
      (Ioo a b ×ˢ Ioo t₁ t₂) := by
  have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) (Function.uncurry f) (Ioo a b ×ˢ Ioo t₁ t₂) := hf
  have h1 := hf'.fderiv_left isOpen_Ioo
  have h2 := h1.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have h3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ f z p.2) p.1)
      (Ioo a b ×ˢ Ioo t₁ t₂) := by
    simpa [fderiv_apply_one_eq_deriv] using h2
  exact h3

private lemma continuousOn_partial_time_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ g p.1 r) p.2) (Ioo a b ×ˢ Ioo t₁ t₂) := by
  have hg' : ContDiffOn ℝ ((0 : ℕ) + 1) (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂) := hg
  have h1 := (hg'.fderiv_right isOpen_Ioo).continuousOn
  have h2 := h1.clm_apply (continuousOn_const (c := (1 : ℝ)))
  simpa [fderiv_apply_one_eq_deriv] using h2

private lemma differentiableAt_space_of_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    DifferentiableAt ℝ (fun z ↦ g z t) y := by
  have h1 : ContDiffOn ℝ 1 (fun z ↦ g z t) (Ioo a b) :=
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz ↦ ⟨hz, ht⟩)
  exact (h1.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)

private lemma differentiableAt_time_of_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    DifferentiableAt ℝ (fun τ ↦ g y τ) t := by
  have h1 : ContDiffOn ℝ 1 (fun τ ↦ g y τ) (Ioo t₁ t₂) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hτ ↦ ⟨hy, hτ⟩)
  exact (h1.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)

private lemma continuousOn_space_of_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    ContinuousOn (fun z ↦ g z t) (Ioo a b) := fun _ hz ↦
  (differentiableAt_space_of_rect hg hz ht).continuousAt.continuousWithinAt

private lemma continuousOn_partial_time_space_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    ContinuousOn (fun σ ↦ deriv (fun r ↦ g σ r) t) (Ioo a b) :=
  (continuousOn_partial_time_rect hg).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht⟩)

private lemma hasDerivAt_space_of_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun z ↦ g z t) (deriv (fun w ↦ g w t) y) y :=
  (differentiableAt_space_of_rect hg hy ht).hasDerivAt

private lemma hasDerivAt_space2_of_rect {f : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioo a b ×ˢ Ioo t₁ t₂))
    {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ f w t) z)
      (deriv (fun z ↦ deriv (fun w ↦ f w t) z) y) y :=
  (differentiableAt_space_of_rect (contDiffOn_partial_space_rect hf) hy ht).hasDerivAt

private lemma hasDerivAt_time_of_rect {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun τ ↦ g y τ) (deriv (fun r ↦ g y r) t) t :=
  (differentiableAt_time_of_rect hg hy ht).hasDerivAt

private lemma stronglyMeasurableAtFilter_of_eventually_continuousAt {f : ℝ → ℝ} {u : ℝ}
    (h : ∀ᶠ w in 𝓝 u, ContinuousAt f w) :
    StronglyMeasurableAtFilter f (𝓝 u) := by
  rcases eventually_nhds_iff.mp h with ⟨s, hs_cont, hs_open, hu_mem⟩
  have hs_on : ContinuousOn f s := fun w hw ↦ (hs_cont w hw).continuousWithinAt
  exact hs_on.stronglyMeasurableAtFilter hs_open u hu_mem

/-! ### Parametric interval integral with moving lower limit -/

private lemma hasDerivAt_integral_fixed_limits {g : ℝ → ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {a' b' : ℝ} (ha' : a' ∈ Ioo a b) (hb' : b' ∈ Ioo a b)
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun τ ↦ ∫ σ in a'..b', g σ τ) (∫ σ in a'..b', deriv (fun r ↦ g σ r) t) t := by
  have huIcc : [[a', b']] ⊆ Ioo a b := uIcc_subset_Ioo_of_mem ha' hb'
  have hswap : ContDiffOn ℝ 1 (Function.uncurry fun τ σ ↦ g σ τ)
      (Ioo t₁ t₂ ×ˢ [[a', b']]) := by
    have hcomp : Function.uncurry (fun τ σ ↦ g σ τ) =
        Function.uncurry g ∘ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) := rfl
    rw [hcomp]
    exact hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn
      (fun _ hp ↦ ⟨huIcc hp.2, hp.1⟩)
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (isOpen_Ioo.mem_nhds ht) hswap
  have hderiv := hfderiv.hasDerivAt
  have hcont_fderiv : ContinuousOn (fun σ ↦ fderiv ℝ (fun r ↦ g σ r) t) (Ioo a b) := by
    have hg_prod : ContDiffOn ℝ ((0 : ℕ) + 1) (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂) := hg
    have h1 := (hg_prod.fderiv_right isOpen_Ioo).continuousOn
    exact h1.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht⟩)
  have hint_fderiv : IntervalIntegrable (fun σ ↦ fderiv ℝ (fun r ↦ g σ r) t) volume a' b' :=
    (hcont_fderiv.mono huIcc).intervalIntegrable
  have heq : (∫ σ in a'..b', fderiv ℝ (fun r ↦ g σ r) t) (1 : ℝ) =
      ∫ σ in a'..b', deriv (fun r ↦ g σ r) t :=
    ContinuousLinearMap.intervalIntegral_apply hint_fderiv 1
  simpa [heq] using hderiv

private lemma hasDerivAt_integral_zero_to_moving {g : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {S' : ℝ}
    {a b t₁ t₂ : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hSt : S t ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂)
    (hS : HasDerivAt S S' t) :
    HasDerivAt (fun τ ↦ ∫ σ in (0 : ℝ)..S τ, g σ τ)
      ((∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t) + S' * g (S t) t) t := by
  let I₀ := ∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t
  let A : ℝ → ℝ := fun τ ↦
    (∫ σ in (0 : ℝ)..S t, g σ τ) - (∫ σ in (0 : ℝ)..S t, g σ t) - I₀ * (τ - t)
  let B : ℝ → ℝ := fun τ ↦
    (∫ σ in S t..S τ, g σ t) - g (S t) t * (S τ - S t)
  let R : ℝ → ℝ := fun τ ↦ ∫ σ in S t..S τ, (g σ τ - g σ t)
  have hA : HasDerivAt A 0 t := by
    have h1 := hasDerivAt_integral_fixed_limits hg h0 hSt ht
    have h2 : HasDerivAt (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t)) I₀ t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul I₀).const_add
        (∫ σ in (0 : ℝ)..S t, g σ t)
    convert h1.sub h2 using 1
    · ext τ; dsimp [A]; ring
    · ring
  have hB : HasDerivAt B 0 t := by
    have hc := continuousOn_space_of_rect hg ht
    have hftc : HasDerivAt (fun z ↦ ∫ σ in S t..z, g σ t) (g (S t) t) (S t) :=
      intervalIntegral.integral_hasDerivAt_right
        (hc.mono (uIcc_subset_Ioo_of_mem hSt hSt)).intervalIntegrable
        (hc.stronglyMeasurableAtFilter isOpen_Ioo (S t) hSt)
        (hc.continuousAt (isOpen_Ioo.mem_nhds hSt))
    have h1 : HasDerivAt (fun τ ↦ ∫ σ in S t..S τ, g σ t) (g (S t) t * S') t :=
      hftc.comp t hS
    have h2 : HasDerivAt (fun τ ↦ g (S t) t * (S τ - S t)) (g (S t) t * S') t := by
      simpa using (hS.sub_const (S t)).const_mul (g (S t) t)
    convert h1.sub h2 using 1
    ring
  have hR : HasDerivAt R 0 t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hcont_dt := continuousOn_partial_time_rect hg
    let δx := min (S t - a) (b - S t) / 2
    let δt := min (t - t₁) (t₂ - t) / 2
    have hmin_x : 0 < min (S t - a) (b - S t) := lt_min (by linarith [hSt.1]) (by linarith [hSt.2])
    have hmin_t : 0 < min (t - t₁) (t₂ - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have hδx_pos : 0 < δx := half_pos hmin_x
    have hδt_pos : 0 < δt := half_pos hmin_t
    let K : Set (ℝ × ℝ) := Icc (S t - δx) (S t + δx) ×ˢ Icc (t - δt) (t + δt)
    have hKx_sub : Icc (S t - δx) (S t + δx) ⊆ Ioo a b := by
      intro x hx
      rw [mem_Icc] at hx
      have h1 : δx < S t - a := by
        dsimp only [δx]
        linarith [min_le_left (S t - a) (b - S t), hmin_x]
      have h2 : δx < b - S t := by
        dsimp only [δx]
        linarith [min_le_right (S t - a) (b - S t), hmin_x]
      exact ⟨by linarith [hx.1, h1], by linarith [hx.2, h2]⟩
    have hKt_sub : Icc (t - δt) (t + δt) ⊆ Ioo t₁ t₂ := by
      intro r hr
      rw [mem_Icc] at hr
      have h1 : δt < t - t₁ := by
        dsimp only [δt]
        linarith [min_le_left (t - t₁) (t₂ - t), hmin_t]
      have h2 : δt < t₂ - t := by
        dsimp only [δt]
        linarith [min_le_right (t - t₁) (t₂ - t), hmin_t]
      exact ⟨by linarith [hr.1, h1], by linarith [hr.2, h2]⟩
    have hK_sub : K ⊆ Ioo a b ×ˢ Ioo t₁ t₂ := Set.prod_mono hKx_sub hKt_sub
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_dt.mono hK_sub)
    let M' := max M 0
    have hM'_nonneg : 0 ≤ M' := le_max_right M 0
    have hS_cont : ContinuousAt S t := hS.continuousAt
    have hshift : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
      continuousAt_const.add continuousAt_id
    have hev_mem : ∀ᶠ h in 𝓝 (0 : ℝ),
        t + h ∈ Icc (t - δt) (t + δt) ∧ S (t + h) ∈ Icc (S t - δx) (S t + δx) := by
      have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), t + h ∈ Ioo (t - δt) (t + δt) := by
        apply hshift.preimage_mem_nhds
        apply Ioo_mem_nhds
        · change t - δt < t + 0; linarith
        · change t + 0 < t + δt; linarith
      have h2 : ∀ᶠ h in 𝓝 (0 : ℝ), S (t + h) ∈ Ioo (S t - δx) (S t + δx) := by
        have hS0 : ContinuousAt S (t + 0) := by simpa using hS_cont
        have hcomp : ContinuousAt (fun h : ℝ ↦ S (t + h)) 0 := hS0.comp hshift
        apply hcomp.preimage_mem_nhds
        apply Ioo_mem_nhds
        · change S t - δx < S (t + 0); rw [add_zero]; linarith
        · change S (t + 0) < S t + δx; rw [add_zero]; linarith
      filter_upwards [h1, h2] with h hh1 hh2
      exact ⟨Ioo_subset_Icc_self hh1, Ioo_subset_Icc_self hh2⟩
    have hR_bound : ∀ᶠ h in 𝓝 (0 : ℝ), ‖R (t + h)‖ ≤ M' * ‖S (t + h) - S t‖ * ‖h‖ := by
      filter_upwards [hev_mem] with h ⟨ht_mem, hS_mem⟩
      have ht0_mem : t ∈ Icc (t - δt) (t + δt) := ⟨by linarith, by linarith⟩
      have huIcc_sub : [[S t, S (t + h)]] ⊆ Icc (S t - δx) (S t + δx) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ hS_mem
      have hlip : ∀ σ ∈ Ι (S t) (S (t + h)), ‖g σ (t + h) - g σ t‖ ≤ M' * ‖h‖ := by
        intro σ hσ
        have hσ_mem := huIcc_sub (uIoc_subset_uIcc hσ)
        have hdiff_on : ∀ r ∈ Icc (t - δt) (t + δt),
            HasDerivWithinAt (fun r' ↦ g σ r') (deriv (fun r' ↦ g σ r') r)
              (Icc (t - δt) (t + δt)) r := fun r hr ↦
          (differentiableAt_time_of_rect hg (hKx_sub hσ_mem)
            (hKt_sub hr)).hasDerivAt.hasDerivWithinAt
        have hbound_on : ∀ r ∈ Icc (t - δt) (t + δt), ‖deriv (fun r' ↦ g σ r') r‖ ≤ M' :=
          fun r hr ↦ (hM (σ, r) ⟨hσ_mem, hr⟩).trans (le_max_left M 0)
        have hmvt := (convex_Icc (t - δt) (t + δt)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hdiff_on hbound_on ht0_mem ht_mem
        simpa [add_sub_cancel_left] using hmvt
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hlip
      calc ‖R (t + h)‖
          ≤ M' * ‖h‖ * |S (t + h) - S t| := hint
        _ = M' * ‖S (t + h) - S t‖ * ‖h‖ := by simp only [Real.norm_eq_abs]; ring
    have hS_bigO : (fun h : ℝ ↦ S (t + h) - S t) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      have hd0 : DifferentiableAt ℝ S (t + 0) := by simpa using hS.differentiableAt
      have hd : DifferentiableAt ℝ (fun h : ℝ ↦ S (t + h)) 0 :=
        hd0.comp (0 : ℝ) ((differentiableAt_const t).add differentiableAt_id)
      simpa using hd.isBigO_sub
    have hprod : (fun h : ℝ ↦ M' * ‖S (t + h) - S t‖ * ‖h‖) =o[𝓝 0] (fun h : ℝ ↦ h) := by
      have h1 : (fun h : ℝ ↦ ‖S (t + h) - S t‖ * ‖h‖) =o[𝓝 0] (fun h : ℝ ↦ h) := by
        have h2 : (fun h : ℝ ↦ ‖S (t + h) - S t‖) =O[𝓝 0] (fun h : ℝ ↦ h) := hS_bigO.norm_left
        have h3 : (fun h : ℝ ↦ ‖h‖) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
          rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]
          have htend : Tendsto (fun h : ℝ ↦ ‖h‖) (𝓝 0) (𝓝 ‖(0 : ℝ)‖) :=
            (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto
          simpa using htend
        simpa using h2.mul_isLittleO h3
      simpa [mul_assoc] using h1.const_mul_left M'
    have hR0 : R t = 0 := by simp [R]
    simp only [hR0, sub_zero, smul_zero]
    exact Asymptotics.IsLittleO.of_bound fun c hc ↦ by
      filter_upwards [hR_bound, hprod.bound hc] with h h1 h2
      have hnonneg : 0 ≤ M' * ‖S (t + h) - S t‖ * ‖h‖ := by positivity
      rw [Real.norm_of_nonneg hnonneg] at h2
      exact h1.trans h2
  have hsum : HasDerivAt (fun τ ↦ A τ + B τ + R τ) (0 + 0 + 0) t :=
    (hA.add hB).add hR
  have hev_eq : (fun τ ↦ ∫ σ in (0 : ℝ)..S τ, g σ τ) =ᶠ[𝓝 t]
      (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t) + g (S t) t * (S τ - S t) +
        (A τ + B τ + R τ)) := by
    have hS_ev : ∀ᶠ τ in 𝓝 t, S τ ∈ Ioo a b :=
      hS.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hSt)
    filter_upwards [isOpen_Ioo.mem_nhds ht, hS_ev] with τ hτ hSτ
    have hcτ := continuousOn_space_of_rect hg hτ
    have hct := continuousOn_space_of_rect hg ht
    have hi0 : IntervalIntegrable (fun z ↦ g z τ) volume 0 (S t) :=
      (hcτ.mono (uIcc_subset_Ioo_of_mem h0 hSt)).intervalIntegrable
    have hi1 : IntervalIntegrable (fun z ↦ g z τ) volume (S t) (S τ) :=
      (hcτ.mono (uIcc_subset_Ioo_of_mem hSt hSτ)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun z ↦ g z t) volume (S t) (S τ) :=
      (hct.mono (uIcc_subset_Ioo_of_mem hSt hSτ)).intervalIntegrable
    have hsplit1 : ∫ σ in (0 : ℝ)..S τ, g σ τ =
        (∫ σ in (0 : ℝ)..S t, g σ τ) + (∫ σ in S t..S τ, g σ τ) :=
      (intervalIntegral.integral_add_adjacent_intervals hi0 hi1).symm
    have hsplit2 : ∫ σ in S t..S τ, g σ τ =
        (∫ σ in S t..S τ, g σ t) + R τ := by
      have hsub := intervalIntegral.integral_sub hi1 hi2
      dsimp [R]
      linarith
    have hlin_alg :
        (∫ σ in (0 : ℝ)..S t, g σ τ) + ((∫ σ in S t..S τ, g σ t) + R τ) =
          (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t) + g (S t) t * (S τ - S t) +
            (A τ + B τ + R τ) := by
      dsimp [A, B]
      ring
    rw [hsplit1, hsplit2, hlin_alg]
  have hlin : HasDerivAt
      (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t) + g (S t) t * (S τ - S t) +
        (A τ + B τ + R τ))
      (I₀ + S' * g (S t) t) t := by
    have hbase1 : HasDerivAt
        (fun τ ↦ (∫ σ in (0 : ℝ)..S t, g σ t) + I₀ * (τ - t)) I₀ t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul I₀).const_add
        (∫ σ in (0 : ℝ)..S t, g σ t)
    have hbase2 : HasDerivAt (fun τ ↦ g (S t) t * (S τ - S t)) (g (S t) t * S') t := by
      simpa using (hS.sub_const (S t)).const_mul (g (S t) t)
    convert (hbase1.add hbase2).add hsum using 1
    ring
  exact hlin.congr_of_eventuallyEq hev_eq

private lemma hasDerivAt_integral_moving_lower {g : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {S' : ℝ}
    {a b t₁ t₂ y : ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hSt : S t ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (ht : t ∈ Ioo t₁ t₂) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun τ ↦ ∫ σ in S τ..y, g σ τ)
      ((∫ σ in S t..y, deriv (fun r ↦ g σ r) t) - S' * g (S t) t) t := by
  have h1 := hasDerivAt_integral_fixed_limits hg h0 hy ht
  have h2 := hasDerivAt_integral_zero_to_moving hg h0 hSt ht hS
  have hev : (fun τ ↦ ∫ σ in S τ..y, g σ τ) =ᶠ[𝓝 t]
      (fun τ ↦ (∫ σ in (0 : ℝ)..y, g σ τ) - (∫ σ in (0 : ℝ)..S τ, g σ τ)) := by
    have hS_ev : ∀ᶠ τ in 𝓝 t, S τ ∈ Ioo a b :=
      hS.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hSt)
    filter_upwards [isOpen_Ioo.mem_nhds ht, hS_ev] with τ hτ hSτ
    have hc := continuousOn_space_of_rect hg hτ
    have hi_tau1 : IntervalIntegrable (fun z ↦ g z τ) volume 0 (S τ) :=
      (hc.mono (uIcc_subset_Ioo_of_mem h0 hSτ)).intervalIntegrable
    have hi_tau2 : IntervalIntegrable (fun z ↦ g z τ) volume (S τ) y :=
      (hc.mono (uIcc_subset_Ioo_of_mem hSτ hy)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi_tau1 hi_tau2
    linarith
  have hcont_dt := continuousOn_partial_time_space_rect hg ht
  have hi_dt1 : IntervalIntegrable (fun σ ↦ deriv (fun r ↦ g σ r) t) volume 0 (S t) :=
    (hcont_dt.mono (uIcc_subset_Ioo_of_mem h0 hSt)).intervalIntegrable
  have hi_dt2 : IntervalIntegrable (fun σ ↦ deriv (fun r ↦ g σ r) t) volume (S t) y :=
    (hcont_dt.mono (uIcc_subset_Ioo_of_mem hSt hy)).intervalIntegrable
  have hadj_dt : (∫ σ in (0 : ℝ)..y, deriv (fun r ↦ g σ r) t) -
      (∫ σ in (0 : ℝ)..S t, deriv (fun r ↦ g σ r) t) =
      ∫ σ in S t..y, deriv (fun r ↦ g σ r) t := by
    have h := intervalIntegral.integral_add_adjacent_intervals hi_dt1 hi_dt2
    linarith
  have hdiff := (h1.sub h2).congr_of_eventuallyEq hev
  convert hdiff using 1
  linarith

/-! ### Cumulative interface function `C(t)` -/

/-- Derivative of the cumulative function `C(t) = ∫_0^t (L(τ) - Tm(τ)) S'(τ) dτ` when the
integrand is continuous. -/
theorem hasDerivAt_stefanCumulativeC {L Tm S : ℝ → ℝ} (t : ℝ)
    (hcont : Continuous (fun τ ↦ (L τ - Tm τ) * deriv S τ)) :
    HasDerivAt (stefanCumulativeC L Tm S) ((L t - Tm t) * deriv S t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

/-- Pointwise `deriv` form of `hasDerivAt_stefanCumulativeC`. -/
theorem deriv_stefanCumulativeC {L Tm S : ℝ → ℝ} (t : ℝ)
    (hcont : Continuous (fun τ ↦ (L τ - Tm τ) * deriv S τ)) :
    deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t :=
  (hasDerivAt_stefanCumulativeC t hcont).deriv

/-- Strict positivity of `C(t)` for `t > 0` when `(L(τ) - Tm(τ)) S'(τ) > 0` on `[0, t]`. -/
theorem stefanCumulativeC_pos {L Tm S : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn (fun τ ↦ (L τ - Tm τ) * deriv S τ) (Icc 0 t))
    (hpos : ∀ τ ∈ Icc 0 t, 0 < (L τ - Tm τ) * deriv S τ) :
    0 < stefanCumulativeC L Tm S t :=
  intervalIntegral.integral_pos ht hcont (fun τ hτ ↦ (hpos τ (Ioc_subset_Icc_self hτ)).le)
    ⟨0, left_mem_Icc.mpr ht.le, hpos 0 (left_mem_Icc.mpr ht.le)⟩

/-- Derivative of `C(t) = ∫_0^t (L(τ) - Tm(τ)) S'(τ) dτ` for `t > 0` when the integrand is
continuous on `(0, ∞)` and integrable on `[0, 1]`. -/
theorem hasDerivAt_stefanCumulativeC_on_Ioi {L Tm S : ℝ → ℝ}
    (hcont : ContinuousOn (fun τ ↦ (L τ - Tm τ) * deriv S τ) (Ioi (0 : ℝ)))
    (h0 : IntervalIntegrable (fun τ ↦ (L τ - Tm τ) * deriv S τ) volume 0 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stefanCumulativeC L Tm S) ((L t - Tm t) * deriv S t) t := by
  let f : ℝ → ℝ := fun τ ↦ (L τ - Tm τ) * deriv S τ
  have h1t : IntervalIntegrable f volume 1 t :=
    (hcont.mono (uIcc_subset_Ioi_of_mem zero_lt_one ht)).intervalIntegrable
  have hftc : HasDerivAt (fun τ ↦ ∫ s in (1 : ℝ)..τ, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right h1t
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hcont.continuousAt (Ioi_mem_nhds ht))
  have hev : (fun τ ↦ (∫ s in (0 : ℝ)..1, f s) + ∫ s in (1 : ℝ)..τ, f s) =ᶠ[𝓝 t]
      stefanCumulativeC L Tm S := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have h1τ : IntervalIntegrable f volume 1 τ :=
      (hcont.mono (uIcc_subset_Ioi_of_mem zero_lt_one hτ)).intervalIntegrable
    simpa [stefanCumulativeC_def] using
      intervalIntegral.integral_add_adjacent_intervals h0 h1τ
  exact (hftc.const_add (∫ s in (0 : ℝ)..1, f s)).congr_of_eventuallyEq hev.symm

/-- Higher regularity `C^{n+1}` on `(0, ∞)` of the cumulative function
`C(t) = ∫_0^t (L(τ) - Tm(τ)) S'(τ) dτ` when `L, Tm` are `C^n` and `S` is `C^{n+1}` on `(0, ∞)`. -/
theorem stefanCumulativeC_contDiffOn {n : ℕ} {L Tm S : ℝ → ℝ}
    (hL : ContDiffOn ℝ n L (Ioi (0 : ℝ)))
    (hTm : ContDiffOn ℝ n Tm (Ioi (0 : ℝ)))
    (hS : ContDiffOn ℝ (n + 1) S (Ioi (0 : ℝ)))
    (h0 : IntervalIntegrable (fun τ ↦ (L τ - Tm τ) * deriv S τ) volume 0 1) :
    ContDiffOn ℝ (n + 1) (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)) := by
  let f : ℝ → ℝ := fun τ ↦ (L τ - Tm τ) * deriv S τ
  have hf_reg : ContDiffOn ℝ n f (Ioi (0 : ℝ)) :=
    (hL.sub hTm).mul (hS.deriv_of_isOpen isOpen_Ioi le_rfl)
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := hf_reg.continuousOn
  have hdiff : DifferentiableOn ℝ (stefanCumulativeC L Tm S) (Ioi (0 : ℝ)) := fun t ht ↦
    (hasDerivAt_stefanCumulativeC_on_Ioi hf_cont h0 ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv (stefanCumulativeC L Tm S)) f (Ioi (0 : ℝ)) := fun t ht ↦
    (hasDerivAt_stefanCumulativeC_on_Ioi hf_cont h0 ht).deriv
  have hderiv_reg : ContDiffOn ℝ n (deriv (stefanCumulativeC L Tm S)) (Ioi (0 : ℝ)) :=
    hf_reg.congr hderiv_eq
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff, fun h ↦ absurd h WithTop.coe_ne_top, hderiv_reg⟩

/-! ### Spatial and temporal derivatives of `hopfColePotential` -/

/-- Spatial derivative `Φ_y(y, t) = -T(y, t)` of the heat-potential denominator. -/
theorem hasDerivAt_hopfColePotential_space {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {y t : ℝ}
    (hcont : ContinuousOn (fun u ↦ T u t) (uIcc (S t) y))
    (hmeas : StronglyMeasurableAtFilter (fun u ↦ T u t) (𝓝 y))
    (hcat : ContinuousAt (fun u ↦ T u t) y) :
    HasDerivAt (fun z ↦ hopfColePotential C T S z t) (-T y t) y := by
  have hint : HasDerivAt (fun z ↦ ∫ u in S t..z, T u t) (T y t) y :=
    intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable hmeas hcat
  convert (hasDerivAt_const y (C t)).sub hint using 1
  · ext z; simp only [hopfColePotential_def]; rfl
  · ring

/-- Pointwise `deriv` form of `hasDerivAt_hopfColePotential_space`. -/
theorem deriv_hopfColePotential_space {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {y t : ℝ}
    (hcont : ContinuousOn (fun u ↦ T u t) (uIcc (S t) y))
    (hmeas : StronglyMeasurableAtFilter (fun u ↦ T u t) (𝓝 y))
    (hcat : ContinuousAt (fun u ↦ T u t) y) :
    deriv (fun z ↦ hopfColePotential C T S z t) y = -T y t :=
  (hasDerivAt_hopfColePotential_space hcont hmeas hcat).deriv

/-- Logarithmic Hopf-Cole representation `x*(y, t) = -(1 / δ) (log |Φ(y, t)|)_y` (`\eqref{b2}`). -/
theorem stefanToBurgers_eq_neg_inv_delta_deriv_log {δ : ℝ} {C : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {y t : ℝ} (hδ : δ ≠ 0)
    (hcont : ContinuousOn (fun u ↦ T u t) (uIcc (S t) y))
    (hmeas : StronglyMeasurableAtFilter (fun u ↦ T u t) (𝓝 y))
    (hcat : ContinuousAt (fun u ↦ T u t) y)
    (hΦ_pos : 0 < hopfColePotential C T S y t) :
    -(1 / δ) * deriv (fun z ↦ Real.log |hopfColePotential C T S z t|) y =
      stefanToBurgers δ C T S y t := by
  have hdΦ := hasDerivAt_hopfColePotential_space (C := C) hcont hmeas hcat
  have hev_pos : ∀ᶠ z in 𝓝 y, 0 < hopfColePotential C T S z t :=
    hdΦ.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hΦ_pos)
  have hev_eq : (fun z ↦ Real.log (hopfColePotential C T S z t)) =ᶠ[𝓝 y]
      (fun z ↦ Real.log |hopfColePotential C T S z t|) := by
    filter_upwards [hev_pos] with z hz
    rw [abs_of_pos hz]
  have hdlog : HasDerivAt (fun z ↦ Real.log |hopfColePotential C T S z t|)
      (-T y t / hopfColePotential C T S y t) y :=
    (hdΦ.log hΦ_pos.ne').congr_of_eventuallyEq hev_eq.symm
  rw [hdlog.deriv]
  simp only [stefanToBurgers_def]
  field_simp [hδ, hΦ_pos.ne']

/-- Temporal derivative of `Φ(y, t)` on the closed interval `y ∈ [0, S(t)]` when `T` is `C²` on
an open neighborhood `U` of `{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}` and satisfies `T_t = T_{yy}` on
`0 < y < S(t)`. -/
theorem hasDerivAt_hopfColePotential_time_on_Icc {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : ∀ τ, 0 < τ → ∀ z ∈ Icc 0 (S τ), (z, τ) ∈ U)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) U)
    {t : ℝ} (ht : 0 < t) (hS_pos : 0 < S t)
    (hS : HasDerivAt S (deriv S t) t) (hC : HasDerivAt C (deriv C t) t)
    (hpde : ∀ u, InMovingDomain S u t →
      deriv (fun τ ↦ T u τ) t = deriv (fun z ↦ deriv (fun w ↦ T w t) z) u)
    {y : ℝ} (hy : y ∈ Icc 0 (S t)) :
    HasDerivAt (fun τ ↦ hopfColePotential C T S y τ)
      (deriv C t + deriv (fun z ↦ T z t) (S t) + deriv S t * T (S t) t -
        deriv (fun z ↦ T z t) y) t := by
  obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
    exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
  have hT_rect : ContDiffOn ℝ 2 (Function.uncurry T) (Ioo a b ×ˢ Ioo t₁ t₂) :=
    hT_reg.mono hrect
  have h0_mem : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hS_pos.trans hSb⟩
  have hSt_mem : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
  have hy_mem : y ∈ Ioo a b := ⟨ha0.trans_le hy.1, hy.2.trans_lt hSb⟩
  have ht_mem : t ∈ Ioo t₁ t₂ := ⟨ht1, ht2⟩
  have hint := hasDerivAt_integral_moving_lower (hT_rect.of_le one_le_two)
    h0_mem hSt_mem hy_mem ht_mem hS
  have hTy_cont := contDiffOn_partial_space_rect hT_rect
  have hae : (fun u ↦ deriv (fun r ↦ T u r) t) =ᶠ[ae (volume.restrict (Ι (S t) y))]
      (fun u ↦ deriv (fun z ↦ deriv (fun w ↦ T w t) z) u) := by
    have hIoo_ae : ∀ᵐ u ∂(volume.restrict (Ι (S t) y)), u ∈ Ioo y (S t) := by
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_ge hy.2]
      have hne : ∀ᵐ u ∂volume, u ≠ S t := ae_iff.mpr (by simp)
      filter_upwards [hne] with u hu hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
    filter_upwards [hIoo_ae] with u hu
    exact hpde u ⟨ht, hy.1.trans_lt hu.1, hu.2⟩
  have hftc : ∫ u in S t..y, deriv (fun r ↦ T u r) t =
      deriv (fun w ↦ T w t) y - deriv (fun w ↦ T w t) (S t) := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
    have hTy_t : ContDiffOn ℝ 1 (fun w ↦ deriv (fun z ↦ T z t) w) (Ioo a b) :=
      hTy_cont.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz ↦ ⟨hz, ht_mem⟩)
    have hTyy_cont : ContinuousOn (fun u ↦ deriv (fun z ↦ deriv (fun w ↦ T w t) z) u) (Ioo a b) :=
      (hTy_t.deriv_of_isOpen isOpen_Ioo (m := 0) le_rfl).continuousOn
    have huIcc : uIcc (S t) y ⊆ Ioo a b := uIcc_subset_Ioo_of_mem hSt_mem hy_mem
    have hTyy_int :
        IntervalIntegrable (deriv fun z ↦ deriv (fun w ↦ T w t) z) volume (S t) y :=
      (hTyy_cont.mono huIcc).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_space2_of_rect hT_rect (huIcc hu) ht_mem) hTyy_int
  convert hC.sub hint using 1
  · ext τ; simp only [hopfColePotential_def]; rfl
  · rw [hftc]; ring

/-- Temporal derivative of `Φ(y, t)` when `T` is `C²` for `t > 0` and satisfies `T_t = T_{yy}` on
`0 < y < S(t)`. -/
theorem hasDerivAt_hopfColePotential_time {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {y t : ℝ}
    (hdom : InMovingDomain S y t)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hS : HasDerivAt S (deriv S t) t)
    (hC : HasDerivAt C (deriv C t) t)
    (hpde : ∀ u, InMovingDomain S u t →
      deriv (fun τ ↦ T u τ) t = deriv (fun z ↦ deriv (fun w ↦ T w t) z) u) :
    HasDerivAt (fun τ ↦ hopfColePotential C T S y τ)
      (deriv C t + deriv (fun z ↦ T z t) (S t) + deriv S t * T (S t) t -
        deriv (fun z ↦ T z t) y) t :=
  hasDerivAt_hopfColePotential_time_on_Icc (isOpen_lt continuous_const continuous_snd)
    (fun _ hτ _ _ ↦ hτ) hT_reg hdom.1 (hdom.2.1.trans hdom.2.2) hS hC hpde
    (Ioo_subset_Icc_self hdom.2)

/-- Pointwise `deriv` form of `hasDerivAt_hopfColePotential_time`. -/
theorem deriv_hopfColePotential_time {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {y t : ℝ}
    (hdom : InMovingDomain S y t)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hS : HasDerivAt S (deriv S t) t)
    (hC : HasDerivAt C (deriv C t) t)
    (hpde : ∀ u, InMovingDomain S u t →
      deriv (fun τ ↦ T u τ) t = deriv (fun z ↦ deriv (fun w ↦ T w t) z) u) :
    deriv (fun τ ↦ hopfColePotential C T S y τ) t =
      deriv C t + deriv (fun z ↦ T z t) (S t) + deriv S t * T (S t) t -
        deriv (fun z ↦ T z t) y :=
  (hasDerivAt_hopfColePotential_time hdom hT_reg hS hC hpde).deriv

/-- Compatibility condition `C'(t) + T_y(S(t), t) + S'(t) T(S(t), t) = 0` (`\eqref{b5}`)
implied by the Stefan interface conditions and `C'(t) = (L(t) - Tm(t)) S'(t)`. -/
theorem hopfCole_compatibility_of_stefan {q : ℝ} {L Tm C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hStefan : IsStefanSolution q L Tm T S) {t : ℝ} (ht : 0 < t)
    (hC_ode : deriv C t = (L t - Tm t) * deriv S t) :
    deriv C t + deriv (fun z ↦ T z t) (S t) + deriv S t * T (S t) t = 0 := by
  have hflux := hStefan.hStefan_flux t ht
  have htemp := hStefan.hStefan_temp t ht
  rw [htemp]
  linarith

/-- Evolution identity `∂_t Φ(0, t) = q` at the fixed boundary `y = 0` (`\eqref{front}`). -/
theorem hasDerivAt_hopfColePotential_zero_eq_q {q : ℝ} {L Tm C : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hStefan : IsStefanSolution q L Tm T S)
    (hU_open : IsOpen U) (hU_sub : ∀ τ, 0 < τ → ∀ z ∈ Icc 0 (S τ), (z, τ) ∈ U)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) U)
    (hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t)
    (hC_ode : ∀ t, 0 < t → deriv C t = (L t - Tm t) * deriv S t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ hopfColePotential C T S 0 τ) q t := by
  have hS_pos := hStefan.hS_pos t ht
  have hd := hasDerivAt_hopfColePotential_time_on_Icc hU_open hU_sub hT_reg ht hS_pos
    (hStefan.hS_diff t ht).hasDerivAt (hC_diff t ht).hasDerivAt
    (fun u hu ↦ hStefan.hpde u t hu) (left_mem_Icc.mpr hS_pos.le)
  have hcompat := hopfCole_compatibility_of_stefan hStefan ht (hC_ode t ht)
  have hfixed := hStefan.hFixed_flux t ht
  convert hd using 1
  linarith

/-- The heat-potential denominator `Φ(y, t)` satisfies the linear heat equation `Φ_t = Φ_{yy}` on
`0 < y < S(t)`, `t > 0`. -/
theorem hopfColePotential_heat_eq {q : ℝ} {L Tm C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hStefan : IsStefanSolution q L Tm T S)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t)
    (hC_ode : ∀ t, 0 < t → deriv C t = (L t - Tm t) * deriv S t)
    {y t : ℝ} (hdom : InMovingDomain S y t) :
    deriv (fun τ ↦ hopfColePotential C T S y τ) t =
      deriv (fun z ↦ deriv (fun w ↦ hopfColePotential C T S w t) z) y := by
  have ht := hdom.1
  have hT_space : ContDiff ℝ 1 (fun z ↦ T z t) :=
    contDiffOn_univ.mp <|
      (hT_reg.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ ↦ ht)
  have hcT : Continuous (fun z ↦ T z t) := hT_space.continuous
  have ht_deriv := deriv_hopfColePotential_time hdom hT_reg
    (hStefan.hS_diff t ht).hasDerivAt (hC_diff t ht).hasDerivAt
    (fun u hu ↦ hStefan.hpde u t hu)
  have hcompat := hopfCole_compatibility_of_stefan hStefan ht (hC_ode t ht)
  have hsp_eq : (fun z ↦ deriv (fun w ↦ hopfColePotential C T S w t) z) =
      -(fun z ↦ T z t) := by
    ext z
    exact deriv_hopfColePotential_space hcT.continuousOn
      (hcT.stronglyMeasurableAtFilter volume (𝓝 z)) hcT.continuousAt
  rw [ht_deriv, hsp_eq, deriv.neg]
  linarith

/-! ### Mutual inversion of `stefanToBurgers` and `burgersToStefan` -/

/-- Left-inverse property `burgersToStefan δ C (stefanToBurgers δ C T S) S y t = T y t`
recovering `T` from `x*` (`\eqref{b3}` after `\eqref{b2}`). -/
theorem burgersToStefan_stefanToBurgers {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {y t : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun u ↦ T u t) (uIcc (S t) y))
    (hmeas : ∀ u ∈ uIcc (S t) y, StronglyMeasurableAtFilter (fun w ↦ T w t) (𝓝 u))
    (hcat : ∀ u ∈ uIcc (S t) y, ContinuousAt (fun w ↦ T w t) u)
    (hΦ_pos : ∀ u ∈ uIcc (S t) y, 0 < hopfColePotential C T S u t) :
    burgersToStefan δ C (stefanToBurgers δ C T S) S y t = T y t := by
  have hC_pos : 0 < C t := by
    simpa [hopfColePotential_self] using hΦ_pos (S t) left_mem_uIcc
  have hΦy_pos : 0 < hopfColePotential C T S y t := hΦ_pos y right_mem_uIcc
  have hΦ_cont : ContinuousOn (fun u ↦ hopfColePotential C T S u t) (uIcc (S t) y) := by
    intro u hu
    have hsub : uIcc (S t) u ⊆ uIcc (S t) y := uIcc_subset_uIcc_left hu
    have hdΦ := hasDerivAt_hopfColePotential_space (C := C)
      (hcont.mono hsub) (hmeas u hu) (hcat u hu)
    exact hdΦ.continuousAt.continuousWithinAt
  have hlog_deriv : ∀ u ∈ uIcc (S t) y,
      HasDerivAt (fun z ↦ Real.log (hopfColePotential C T S z t))
        (-δ * stefanToBurgers δ C T S u t) u := by
    intro u hu
    have hsub : uIcc (S t) u ⊆ uIcc (S t) y := uIcc_subset_uIcc_left hu
    have hdΦ := hasDerivAt_hopfColePotential_space (C := C)
      (hcont.mono hsub) (hmeas u hu) (hcat u hu)
    have hne := (hΦ_pos u hu).ne'
    convert hdΦ.log hne using 1
    simp only [stefanToBurgers_def]
    field_simp [hδ.ne', hne]
  have hx_cont : ContinuousOn (fun u ↦ -δ * stefanToBurgers δ C T S u t) (uIcc (S t) y) := by
    refine continuousOn_const.mul (hcont.div (continuousOn_const.mul hΦ_cont) ?_)
    intro u hu
    exact mul_ne_zero hδ.ne' (hΦ_pos u hu).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hx_cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, hopfColePotential_self] at hftc
  have hexp : Real.exp (-δ * ∫ u in S t..y, stefanToBurgers δ C T S u t) =
      hopfColePotential C T S y t / C t := by
    rw [hftc, Real.exp_sub, Real.exp_log hΦy_pos, Real.exp_log hC_pos]
  simp only [stefanToBurgers_def] at hexp
  simp only [burgersToStefan_def, stefanToBurgers_def]
  rw [hexp]
  field_simp [hδ.ne', hC_pos.ne', hΦy_pos.ne']

/-- Evaluation of the heat-potential denominator on `T = burgersToStefan δ C xStar S`. -/
theorem hopfColePotential_burgersToStefan {δ : ℝ} {C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {y t : ℝ}
    (hcont : ContinuousOn (fun u ↦ xStar u t) (uIcc (S t) y))
    (hmeas : ∀ u ∈ uIcc (S t) y, StronglyMeasurableAtFilter (fun w ↦ xStar w t) (𝓝 u))
    (hcat : ∀ u ∈ uIcc (S t) y, ContinuousAt (fun w ↦ xStar w t) u) :
    hopfColePotential C (burgersToStefan δ C xStar S) S y t =
      C t * Real.exp (-δ * ∫ σ in S t..y, xStar σ t) := by
  let F : ℝ → ℝ := fun u ↦ C t * Real.exp (-δ * ∫ σ in S t..u, xStar σ t)
  have hF_deriv : ∀ u ∈ uIcc (S t) y,
      HasDerivAt F (-burgersToStefan δ C xStar S u t) u := by
    intro u hu
    have hsub : uIcc (S t) u ⊆ uIcc (S t) y := uIcc_subset_uIcc_left hu
    have hint : HasDerivAt (fun z ↦ ∫ σ in S t..z, xStar σ t) (xStar u t) u :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.mono hsub).intervalIntegrable (hmeas u hu) (hcat u hu)
    convert ((hint.const_mul (-δ)).exp).const_mul (C t) using 1
    simp only [burgersToStefan_def]
    ring
  have hint_cont : ContinuousOn (fun u ↦ ∫ σ in S t..u, xStar σ t) (uIcc (S t) y) := by
    intro u hu
    have hsub : uIcc (S t) u ⊆ uIcc (S t) y := uIcc_subset_uIcc_left hu
    have hint : HasDerivAt (fun z ↦ ∫ σ in S t..z, xStar σ t) (xStar u t) u :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.mono hsub).intervalIntegrable (hmeas u hu) (hcat u hu)
    exact hint.continuousAt.continuousWithinAt
  have hT_cont :
      ContinuousOn (fun u ↦ -burgersToStefan δ C xStar S u t) (uIcc (S t) y) := by
    refine (((continuousOn_const.mul continuousOn_const).mul hcont).mul ?_).neg
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hint_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hT_cont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  have hFS : F (S t) = C t := by simp [F]
  simp only [hopfColePotential_def]
  linarith

/-- Strict positivity of `hopfColePotential C (burgersToStefan δ C xStar S) S y t` when
`C t > 0`. -/
theorem hopfColePotential_burgersToStefan_pos {δ : ℝ} {C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {y t : ℝ} (hC_pos : 0 < C t)
    (hcont : ContinuousOn (fun u ↦ xStar u t) (uIcc (S t) y))
    (hmeas : ∀ u ∈ uIcc (S t) y, StronglyMeasurableAtFilter (fun w ↦ xStar w t) (𝓝 u))
    (hcat : ∀ u ∈ uIcc (S t) y, ContinuousAt (fun w ↦ xStar w t) u) :
    0 < hopfColePotential C (burgersToStefan δ C xStar S) S y t := by
  rw [hopfColePotential_burgersToStefan hcont hmeas hcat]
  exact mul_pos hC_pos (Real.exp_pos _)

/-- Right-inverse property `stefanToBurgers δ C (burgersToStefan δ C xStar S) S y t = xStar y t`
recovering `x*` from `T` (`\eqref{b2}` after `\eqref{b3}`). -/
theorem stefanToBurgers_burgersToStefan {δ : ℝ} {C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {y t : ℝ} (hδ : 0 < δ) (hC_pos : 0 < C t)
    (hcont : ContinuousOn (fun u ↦ xStar u t) (uIcc (S t) y))
    (hmeas : ∀ u ∈ uIcc (S t) y, StronglyMeasurableAtFilter (fun w ↦ xStar w t) (𝓝 u))
    (hcat : ∀ u ∈ uIcc (S t) y, ContinuousAt (fun w ↦ xStar w t) u) :
    stefanToBurgers δ C (burgersToStefan δ C xStar S) S y t = xStar y t := by
  have hΦ := hopfColePotential_burgersToStefan (δ := δ) (C := C) hcont hmeas hcat
  have hexp_ne : Real.exp (-δ * ∫ σ in S t..y, xStar σ t) ≠ 0 := Real.exp_ne_zero _
  simp only [stefanToBurgers_def]
  rw [hΦ]
  simp only [burgersToStefan_def]
  field_simp [hδ.ne', hC_pos.ne', hexp_ne]

/-! ### Main Equivalence Theorems of Section 2 -/

private lemma hasDerivAt_stefanToBurgers_space {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (hSt : S t ∈ Ioo a b) {y : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂)
    (hΦ_ne : δ * hopfColePotential C T S y t ≠ 0) :
    HasDerivAt (fun z ↦ stefanToBurgers δ C T S z t)
      ((deriv (fun w ↦ T w t) y * (δ * hopfColePotential C T S y t) + δ * T y t ^ 2) /
        (δ * hopfColePotential C T S y t) ^ 2) y := by
  have hcT := continuousOn_space_of_rect (hT_reg.of_le one_le_two) ht
  have hdT := hasDerivAt_space_of_rect (hT_reg.of_le one_le_two) hy ht
  have hdΦ := (hasDerivAt_hopfColePotential_space (C := C) (S := S)
    (hcT.mono (uIcc_subset_Ioo_of_mem hSt hy))
    (hcT.stronglyMeasurableAtFilter isOpen_Ioo y hy)
    (hcT.continuousAt (isOpen_Ioo.mem_nhds hy))).const_mul δ
  convert hdT.div hdΦ hΦ_ne using 1
  · ext z; simp only [stefanToBurgers_def]; rfl
  · ring

private lemma hasDerivAt_stefanToBurgers_space2 {δ : ℝ} {C : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {a b t₁ t₂ : ℝ} (hδ : 0 < δ)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hSt : S t ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂)
    (hΦ_pos : ∀ z ∈ Icc 0 (S t), 0 < hopfColePotential C T S z t)
    {y : ℝ} (hy : y ∈ Ioo 0 (S t)) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ stefanToBurgers δ C T S w t) z)
      (((deriv (fun z ↦ deriv (fun w ↦ T w t) z) y * (δ * hopfColePotential C T S y t) +
          deriv (fun w ↦ T w t) y * (δ * (-T y t)) +
          2 * δ * T y t * deriv (fun w ↦ T w t) y) *
          (δ * hopfColePotential C T S y t) ^ 2 -
        (deriv (fun w ↦ T w t) y * (δ * hopfColePotential C T S y t) + δ * T y t ^ 2) *
          (2 * (δ * hopfColePotential C T S y t) * (δ * (-T y t)))) /
        ((δ * hopfColePotential C T S y t) ^ 2) ^ 2) y := by
  have hcT := continuousOn_space_of_rect (hT_reg.of_le one_le_two) ht
  have hy_mem : y ∈ Icc 0 (S t) := Ioo_subset_Icc_self hy
  have hy_in : y ∈ Ioo a b := ⟨h0.1.trans hy.1, hy.2.trans hSt.2⟩
  have hΦ_ne : δ * hopfColePotential C T S y t ≠ 0 :=
    mul_ne_zero hδ.ne' (hΦ_pos y hy_mem).ne'
  have hev : (fun z ↦ deriv (fun w ↦ stefanToBurgers δ C T S w t) z) =ᶠ[𝓝 y]
      (fun z ↦ (deriv (fun w ↦ T w t) z * (δ * hopfColePotential C T S z t) + δ * T z t ^ 2) /
        (δ * hopfColePotential C T S z t) ^ 2) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    have hz_in : z ∈ Ioo a b := ⟨h0.1.trans hz.1, hz.2.trans hSt.2⟩
    have hz_ne : δ * hopfColePotential C T S z t ≠ 0 :=
      mul_ne_zero hδ.ne' (hΦ_pos z (Ioo_subset_Icc_self hz)).ne'
    exact (hasDerivAt_stefanToBurgers_space hT_reg hSt hz_in ht hz_ne).deriv
  have hdTy := hasDerivAt_space2_of_rect hT_reg hy_in ht
  have hdT := hasDerivAt_space_of_rect (hT_reg.of_le one_le_two) hy_in ht
  have hdΦ := (hasDerivAt_hopfColePotential_space (C := C) (S := S)
    (hcT.mono (uIcc_subset_Ioo_of_mem hSt hy_in))
    (hcT.stronglyMeasurableAtFilter isOpen_Ioo y hy_in)
    (hcT.continuousAt (isOpen_Ioo.mem_nhds hy_in))).const_mul δ
  have hnum : HasDerivAt
      (fun z ↦ deriv (fun w ↦ T w t) z * (δ * hopfColePotential C T S z t) + δ * T z t ^ 2)
      (deriv (fun z ↦ deriv (fun w ↦ T w t) z) y * (δ * hopfColePotential C T S y t) +
        deriv (fun w ↦ T w t) y * (δ * (-T y t)) +
        2 * δ * T y t * deriv (fun w ↦ T w t) y) y := by
    convert (hdTy.mul hdΦ).add ((hdT.pow 2).const_mul δ) using 1
    ring
  have hden : HasDerivAt (fun z ↦ (δ * hopfColePotential C T S z t) ^ 2)
      (2 * (δ * hopfColePotential C T S y t) * (δ * (-T y t))) y := by
    convert hdΦ.pow 2 using 1
    ring
  exact (hnum.div hden (pow_ne_zero 2 hΦ_ne)).congr_of_eventuallyEq hev

/-- Forward Section 2 theorem on an arbitrary open neighborhood `U` of
`{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}`: if `(T, S)` solves the classical one-phase Stefan problem and
`C'(t) = (L(t) - Tm(t)) S'(t)`, then `x* = stefanToBurgers δ C T S` solves the Burgers
moving-boundary problem. -/
theorem stefan_to_burgers_on {δ q : ℝ} {L Tm C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hStefan : IsStefanSolution q L Tm T S)
    (hδ : 0 < δ)
    (hC0 : C 0 = 0)
    (hC_pos : ∀ t, 0 < t → 0 < C t)
    (hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t)
    (hC_ode : ∀ t, 0 < t → deriv C t = (L t - Tm t) * deriv S t)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) U)
    (hΦ_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential C T S y t) :
    IsBurgersMovingBoundarySolution δ q L Tm C (stefanToBurgers δ C T S) S where
  hδ := hδ
  hq := hStefan.hq
  hC_pos := hC_pos
  hC0 := hC0
  hC_diff := hC_diff
  hS_pos := hStefan.hS_pos
  hS0 := hStefan.hS0
  hS_diff := hStefan.hS_diff
  hx_y_diff := by
    intro t ht y hy
    have hS_pos := hStefan.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hne : δ * hopfColePotential C T S y t ≠ 0 :=
      mul_ne_zero hδ.ne' (hΦ_pos t ht y hy).ne'
    exact (hasDerivAt_stefanToBurgers_space (hT_reg.mono hrect)
      ⟨ha0.trans hS_pos, hSb⟩ ⟨ha0.trans_le hy.1, hy.2.trans_lt hSb⟩ ⟨ht1,
        ht2⟩ hne).differentiableAt
  hx_yy_diff := by
    intro t ht y hy
    have hS_pos := hStefan.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    exact (hasDerivAt_stefanToBurgers_space2 hδ (hT_reg.mono hrect)
      ⟨ha0, hS_pos.trans hSb⟩ ⟨ha0.trans hS_pos, hSb⟩ ⟨ht1, ht2⟩ (hΦ_pos t ht) hy).differentiableAt
  hx_t_diff := by
    intro y t hdom
    have ht := hdom.1
    have hS_pos := hStefan.hS_pos t ht
    have hy_mem : y ∈ Icc 0 (S t) := Ioo_subset_Icc_self hdom.2
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hne : δ * hopfColePotential C T S y t ≠ 0 :=
      mul_ne_zero hδ.ne' (hΦ_pos t ht y hy_mem).ne'
    have hdT := hasDerivAt_time_of_rect ((hT_reg.mono hrect).of_le one_le_two)
      ⟨ha0.trans_le hy_mem.1, hy_mem.2.trans_lt hSb⟩ ⟨ht1, ht2⟩
    have hdΦ := (hasDerivAt_hopfColePotential_time_on_Icc hU_open hU_sub hT_reg ht hS_pos
      (hStefan.hS_diff t ht).hasDerivAt (hC_diff t ht).hasDerivAt
      (fun u hu ↦ hStefan.hpde u t hu) hy_mem).const_mul δ
    exact (hdT.div hdΦ hne).differentiableAt
  hburgers := by
    intro y t hdom
    have ht := hdom.1
    have hS_pos := hStefan.hS_pos t ht
    have hy_mem : y ∈ Icc 0 (S t) := Ioo_subset_Icc_self hdom.2
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hT_rect := hT_reg.mono hrect
    have h0_in : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hS_pos.trans hSb⟩
    have hSt_in : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
    have hy_in : y ∈ Ioo a b := ⟨ha0.trans_le hy_mem.1, hy_mem.2.trans_lt hSb⟩
    have ht_in : t ∈ Ioo t₁ t₂ := ⟨ht1, ht2⟩
    have hΦ_ne : hopfColePotential C T S y t ≠ 0 := (hΦ_pos t ht y hy_mem).ne'
    have hd_ne : δ * hopfColePotential C T S y t ≠ 0 := mul_ne_zero hδ.ne' hΦ_ne
    have hdT := hasDerivAt_time_of_rect (hT_rect.of_le one_le_two) hy_in ht_in
    have hdΦ_raw := hasDerivAt_hopfColePotential_time_on_Icc hU_open hU_sub hT_reg ht hS_pos
      (hStefan.hS_diff t ht).hasDerivAt (hC_diff t ht).hasDerivAt
      (fun u hu ↦ hStefan.hpde u t hu) hy_mem
    have hcompat := hopfCole_compatibility_of_stefan hStefan ht (hC_ode t ht)
    have hdΦ_simp : HasDerivAt (fun τ ↦ δ * hopfColePotential C T S y τ)
        (δ * (-deriv (fun z ↦ T z t) y)) t := by
      convert hdΦ_raw.const_mul δ using 1
      have hzero :
          deriv C t + deriv (fun z ↦ T z t) (S t) + deriv S t * T (S t) t -
            deriv (fun z ↦ T z t) y = -deriv (fun z ↦ T z t) y := by
        linarith
      rw [hzero]
    have hxt : deriv (fun τ ↦ stefanToBurgers δ C T S y τ) t =
        (deriv (fun r ↦ T y r) t * (δ * hopfColePotential C T S y t) -
          T y t * (δ * (-deriv (fun z ↦ T z t) y))) /
        (δ * hopfColePotential C T S y t) ^ 2 :=
      (hdT.div hdΦ_simp hd_ne).deriv
    have hxy := (hasDerivAt_stefanToBurgers_space hT_rect hSt_in hy_in ht_in hd_ne).deriv
    have hxyy := (hasDerivAt_stefanToBurgers_space2 hδ hT_rect h0_in hSt_in ht_in
      (hΦ_pos t ht) hdom.2).deriv
    rw [hxt, hxyy, hxy, hStefan.hpde y t hdom]
    simp only [stefanToBurgers_def]
    field_simp [hδ.ne', hΦ_ne]
    ring
  hC_ode := hC_ode
  hbc_S_flux := by
    intro t ht
    have hS_pos := hStefan.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hSt_in : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
    have hS_mem : S t ∈ Icc 0 (S t) := right_mem_Icc.mpr hS_pos.le
    have hne : δ * hopfColePotential C T S (S t) t ≠ 0 :=
      mul_ne_zero hδ.ne' (hΦ_pos t ht (S t) hS_mem).ne'
    have hxy := (hasDerivAt_stefanToBurgers_space (hT_reg.mono hrect)
      hSt_in hSt_in ⟨ht1, ht2⟩ hne).deriv
    have hflux : deriv (fun z ↦ T z t) (S t) = -L t * deriv S t := by
      linarith [hStefan.hStefan_flux t ht]
    rw [hxy]
    simp only [stefanToBurgers_def]
    rw [hopfColePotential_self, hflux]
    have hCne : C t ≠ 0 := (hC_pos t ht).ne'
    field_simp [hδ.ne', hCne]
    ring
  hbc_S_val := by
    intro t ht
    rw [stefanToBurgers_self, hStefan.hStefan_temp t ht]
  hbc_zero := by
    intro t ht
    have hS_pos := hStefan.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hT_rect := hT_reg.mono hrect
    have h0_in : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hS_pos.trans hSb⟩
    have hSt_in : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
    have ht_in : t ∈ Ioo t₁ t₂ := ⟨ht1, ht2⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 (S t) := left_mem_Icc.mpr hS_pos.le
    have hΦ0_pos : 0 < hopfColePotential C T S 0 t := hΦ_pos t ht 0 h0_mem
    have hne : δ * hopfColePotential C T S 0 t ≠ 0 := mul_ne_zero hδ.ne' hΦ0_pos.ne'
    have hxy := (hasDerivAt_stefanToBurgers_space hT_rect hSt_in h0_in ht_in hne).deriv
    have hcT := continuousOn_space_of_rect (hT_rect.of_le one_le_two) ht_in
    have huIcc : uIcc (S t) 0 = Icc 0 (S t) := uIcc_of_ge hS_pos.le
    have hIcc_sub : Icc 0 (S t) ⊆ Ioo a b := fun w hw ↦ ⟨ha0.trans_le hw.1, hw.2.trans_lt hSb⟩
    have hx_cat : ∀ u ∈ uIcc (S t) 0,
        ContinuousAt (fun w ↦ stefanToBurgers δ C T S w t) u := by
      intro u hu
      rw [huIcc] at hu
      have hune : δ * hopfColePotential C T S u t ≠ 0 :=
        mul_ne_zero hδ.ne' (hΦ_pos t ht u hu).ne'
      exact (hasDerivAt_stefanToBurgers_space hT_rect hSt_in (hIcc_sub hu) ht_in hune).continuousAt
    have hx_cont : ContinuousOn (fun u ↦ stefanToBurgers δ C T S u t) (uIcc (S t) 0) :=
      fun u hu ↦ (hx_cat u hu).continuousWithinAt
    have hx_meas : ∀ u ∈ uIcc (S t) 0,
        StronglyMeasurableAtFilter (fun w ↦ stefanToBurgers δ C T S w t) (𝓝 u) := by
      intro u hu
      rw [huIcc] at hu
      have hune : δ * hopfColePotential C T S u t ≠ 0 :=
        mul_ne_zero hδ.ne' (hΦ_pos t ht u hu).ne'
      have hden_cont : ContinuousOn (fun w ↦ δ * hopfColePotential C T S w t) (Ioo a b) :=
        continuousOn_const.mul fun w hw ↦
          (hasDerivAt_hopfColePotential_space (C := C)
            (hcT.mono (uIcc_subset_Ioo_of_mem hSt_in hw))
            (hcT.stronglyMeasurableAtFilter isOpen_Ioo w hw)
            (hcT.continuousAt (isOpen_Ioo.mem_nhds hw))).continuousAt.continuousWithinAt
      have hev_ne : ∀ᶠ w in 𝓝 u, δ * hopfColePotential C T S w t ≠ 0 :=
        (hden_cont.continuousAt (isOpen_Ioo.mem_nhds (hIcc_sub hu))).eventually_ne hune
      refine stronglyMeasurableAtFilter_of_eventually_continuousAt ?_
      filter_upwards [isOpen_Ioo.mem_nhds (hIcc_sub hu), hev_ne] with w hw hne_w
      exact (hasDerivAt_stefanToBurgers_space hT_rect hSt_in hw ht_in hne_w).continuousAt
    have hΦ_inv := hopfColePotential_burgersToStefan (δ := δ) (C := C)
      (xStar := stefanToBurgers δ C T S) (S := S) (y := 0) (t := t) hx_cont hx_meas hx_cat
    have hT_eq : ∀ u ∈ uIcc (S t) 0,
        burgersToStefan δ C (stefanToBurgers δ C T S) S u t = T u t := by
      intro u hu
      have hsub : uIcc (S t) u ⊆ Icc 0 (S t) := huIcc ▸ uIcc_subset_uIcc_left hu
      exact burgersToStefan_stefanToBurgers hδ
        (hcT.mono (hsub.trans hIcc_sub))
        (fun w hw ↦ hcT.stronglyMeasurableAtFilter isOpen_Ioo w (hIcc_sub (hsub hw)))
        (fun w hw ↦ hcT.continuousAt (isOpen_Ioo.mem_nhds (hIcc_sub (hsub hw))))
        (fun w hw ↦ hΦ_pos t ht w (hsub hw))
    have hΦ0_eq : hopfColePotential C T S 0 t =
        C t * Real.exp (-δ * ∫ σ in S t..0, stefanToBurgers δ C T S σ t) := by
      have hcongr : ∫ u in S t..0, burgersToStefan δ C (stefanToBurgers δ C T S) S u t =
          ∫ u in S t..0, T u t :=
        intervalIntegral.integral_congr hT_eq
      simp only [hopfColePotential_def] at hΦ_inv ⊢
      rw [← hcongr]
      exact hΦ_inv
    have hfixed := hStefan.hFixed_flux t ht
    have hCne : C t ≠ 0 := (hC_pos t ht).ne'
    have hexp_ne : Real.exp (-δ * ∫ σ in S t..0, stefanToBurgers δ C T S σ t) ≠ 0 :=
      Real.exp_ne_zero _
    have hneg_mul :
        -δ * ∫ σ in S t..0, T σ t / (δ * hopfColePotential C T S σ t) =
          -(δ * ∫ σ in S t..0, T σ t / (δ * hopfColePotential C T S σ t)) := by
      ring
    rw [hxy]
    simp only [stefanToBurgers_def] at hΦ0_eq ⊢
    rw [hΦ0_eq, hfixed, hneg_mul, Real.exp_neg]
    field_simp [hδ.ne', hCne, hexp_ne]
    ring

/-- Forward Section 2 theorem (`\eqref{b1}` + `\eqref{b2}` + `\eqref{b6}` ⟹ `\eqref{b4}`,
`\eqref{b6}`–`\eqref{b9}`): if `(T, S)` solves the classical one-phase Stefan problem and
`C'(t) = (L(t) - Tm(t)) S'(t)`, then `x* = stefanToBurgers δ C T S` solves the Burgers
moving-boundary problem. -/
theorem stefan_to_burgers {δ q : ℝ} {L Tm C : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hStefan : IsStefanSolution q L Tm T S)
    (hδ : 0 < δ)
    (hC0 : C 0 = 0)
    (hC_pos : ∀ t, 0 < t → 0 < C t)
    (hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t)
    (hC_ode : ∀ t, 0 < t → deriv C t = (L t - Tm t) * deriv S t)
    (hT_reg : ContDiffOn ℝ 2 (Function.uncurry T) {p : ℝ × ℝ | 0 < p.2})
    (hΦ_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential C T S y t) :
    IsBurgersMovingBoundarySolution δ q L Tm C (stefanToBurgers δ C T S) S :=
  stefan_to_burgers_on hStefan hδ hC0 hC_pos hC_diff hC_ode
    (isOpen_lt continuous_const continuous_snd) (fun _ ht _ _ ↦ ht) hT_reg hΦ_pos

private lemma hasDerivAt_burgersToStefan_space (δ : ℝ) (C : ℝ → ℝ) {xStar : ℝ → ℝ → ℝ}
    (S : ℝ → ℝ) {a b t₁ t₂ : ℝ}
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (hSt : S t ∈ Ioo a b) {y : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun z ↦ burgersToStefan δ C xStar S z t)
      (δ * C t * Real.exp (-δ * ∫ σ in S t..y, xStar σ t) *
        (deriv (fun w ↦ xStar w t) y - δ * xStar y t ^ 2)) y := by
  have hcx := continuousOn_space_of_rect (hx_reg.of_le one_le_two) ht
  have hdx := hasDerivAt_space_of_rect (hx_reg.of_le one_le_two) hy ht
  have hint : HasDerivAt (fun z ↦ ∫ σ in S t..z, xStar σ t) (xStar y t) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hcx.mono (uIcc_subset_Ioo_of_mem hSt hy)).intervalIntegrable
      (hcx.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hcx.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hexp : HasDerivAt (fun z ↦ Real.exp (-δ * ∫ σ in S t..z, xStar σ t))
      (Real.exp (-δ * ∫ σ in S t..y, xStar σ t) * (-δ * xStar y t)) y :=
    (hint.const_mul (-δ)).exp
  convert ((hdx.const_mul (δ * C t)).mul hexp) using 1
  · ext z; simp only [burgersToStefan_def]; rfl
  · ring

private lemma hasDerivAt_burgersToStefan_space2 (δ : ℝ) (C : ℝ → ℝ) {xStar : ℝ → ℝ → ℝ}
    (S : ℝ → ℝ) {a b t₁ t₂ : ℝ}
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) (Ioo a b ×ˢ Ioo t₁ t₂))
    {t : ℝ} (hSt : S t ∈ Ioo a b) {y : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ burgersToStefan δ C xStar S w t) z)
      (δ * C t * Real.exp (-δ * ∫ σ in S t..y, xStar σ t) *
        (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
          3 * δ * xStar y t * deriv (fun w ↦ xStar w t) y + δ ^ 2 * xStar y t ^ 3)) y := by
  have hcx := continuousOn_space_of_rect (hx_reg.of_le one_le_two) ht
  have heq : (fun z ↦ deriv (fun w ↦ burgersToStefan δ C xStar S w t) z) =ᶠ[𝓝 y]
      (fun z ↦ δ * C t * Real.exp (-δ * ∫ σ in S t..z, xStar σ t) *
        (deriv (fun w ↦ xStar w t) z - δ * xStar z t ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hasDerivAt_burgersToStefan_space δ C S hx_reg hSt hz ht).deriv
  have hint : HasDerivAt (fun z ↦ ∫ σ in S t..z, xStar σ t) (xStar y t) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hcx.mono (uIcc_subset_Ioo_of_mem hSt hy)).intervalIntegrable
      (hcx.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hcx.continuousAt (isOpen_Ioo.mem_nhds hy))
  have hexp : HasDerivAt (fun z ↦ δ * C t * Real.exp (-δ * ∫ σ in S t..z, xStar σ t))
      (δ * C t * (Real.exp (-δ * ∫ σ in S t..y, xStar σ t) * (-δ * xStar y t))) y :=
    ((hint.const_mul (-δ)).exp).const_mul (δ * C t)
  have hdxy := hasDerivAt_space2_of_rect hx_reg hy ht
  have hdx := hasDerivAt_space_of_rect (hx_reg.of_le one_le_two) hy ht
  have hfac : HasDerivAt (fun z ↦ deriv (fun w ↦ xStar w t) z - δ * xStar z t ^ 2)
      (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
        δ * (2 * xStar y t ^ (2 - 1) * deriv (fun w ↦ xStar w t) y)) y :=
    hdxy.sub ((hdx.pow 2).const_mul δ)
  refine (hexp.mul hfac).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-- Backward Section 2 theorem on an arbitrary open neighborhood `U` of
`{(y, t) | 0 < t ∧ 0 ≤ y ≤ S(t)}`: if `(x*, S)` solves the Burgers moving-boundary problem, then
`T = burgersToStefan δ C xStar S` solves the classical one-phase Stefan problem. -/
theorem burgers_to_stefan_on {δ q : ℝ} {L Tm C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) U) :
    IsStefanSolution q L Tm (burgersToStefan δ C xStar S) S where
  hq := hBurgers.hq
  hS_pos := hBurgers.hS_pos
  hS0 := hBurgers.hS0
  hS_diff := hBurgers.hS_diff
  hTy_diff := by
    intro t ht y hy
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    exact (hasDerivAt_burgersToStefan_space δ C S (hx_reg.mono hrect)
      ⟨ha0.trans hS_pos, hSb⟩ ⟨ha0.trans_le hy.1, hy.2.trans_lt hSb⟩ ⟨ht1, ht2⟩).differentiableAt
  hTyy_diff := by
    intro t ht y hy
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    exact (hasDerivAt_burgersToStefan_space2 δ C S (hx_reg.mono hrect)
      ⟨ha0.trans hS_pos, hSb⟩ ⟨ha0.trans hy.1, hy.2.trans hSb⟩ ⟨ht1, ht2⟩).differentiableAt
  hTt_diff := by
    intro y t hdom
    have ht := hdom.1
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hx_rect := hx_reg.mono hrect
    have hy_in : y ∈ Ioo a b := ⟨ha0.trans hdom.2.1, hdom.2.2.trans hSb⟩
    have ht_in : t ∈ Ioo t₁ t₂ := ⟨ht1, ht2⟩
    have hint := hasDerivAt_integral_moving_lower (hx_rect.of_le one_le_two)
      ⟨ha0, hS_pos.trans hSb⟩ ⟨ha0.trans hS_pos, hSb⟩ hy_in ht_in
      (hBurgers.hS_diff t ht).hasDerivAt
    have hdC := (hBurgers.hC_diff t ht).hasDerivAt.const_mul δ
    have hdx := hasDerivAt_time_of_rect (hx_rect.of_le one_le_two) hy_in ht_in
    have hexp := (hint.const_mul (-δ)).exp
    exact ((hdC.mul hdx).mul hexp).differentiableAt
  hpde := by
    intro y t hdom
    obtain ⟨ht, hy_pos, hy_lt⟩ := hdom
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hx_rect := hx_reg.mono hrect
    have h0_in : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hS_pos.trans hSb⟩
    have hSt_in : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
    have hy_in : y ∈ Ioo a b := ⟨ha0.trans hy_pos, hy_lt.trans hSb⟩
    have ht_in : t ∈ Ioo t₁ t₂ := ⟨ht1, ht2⟩
    have hδ_ne : δ ≠ 0 := hBurgers.hδ.ne'
    have hC_ne : C t ≠ 0 := (hBurgers.hC_pos t ht).ne'
    have hint := hasDerivAt_integral_moving_lower (hx_rect.of_le one_le_two)
      h0_in hSt_in hy_in ht_in (hBurgers.hS_diff t ht).hasDerivAt
    have hxy_cont := contDiffOn_partial_space_rect hx_rect
    have hae : (fun σ ↦ deriv (fun r ↦ xStar σ r) t) =ᶠ[ae (volume.restrict (Ι (S t) y))]
        (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
          2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) := by
      have hIoo_ae : ∀ᵐ σ ∂(volume.restrict (Ι (S t) y)), σ ∈ Ioo y (S t) := by
        rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_ge hy_lt.le]
        have hne : ∀ᵐ σ ∂volume, σ ≠ S t := ae_iff.mpr (by simp)
        filter_upwards [hne] with σ hσ hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hσ⟩
      filter_upwards [hIoo_ae] with σ hσ
      exact hBurgers.hburgers σ t ⟨ht, hy_pos.trans hσ.1, hσ.2⟩
    have huIcc : uIcc (S t) y ⊆ Ioo a b := uIcc_subset_Ioo_of_mem hSt_in hy_in
    have hftc_deriv : ∀ σ ∈ uIcc (S t) y,
        HasDerivAt (fun w ↦ deriv (fun z ↦ xStar z t) w - δ * xStar w t ^ 2)
          (deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
            2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) σ := by
      intro σ hσ
      have hd2 := hasDerivAt_space2_of_rect hx_rect (huIcc hσ) ht_in
      have hd1 := hasDerivAt_space_of_rect (hx_rect.of_le one_le_two) (huIcc hσ) ht_in
      convert hd2.sub ((hd1.pow 2).const_mul δ) using 1
      simp only [Nat.add_one_sub_one, pow_one]
      ring
    have hftc_cont : ContinuousOn
        (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ -
          2 * δ * xStar σ t * deriv (fun z ↦ xStar z t) σ) (uIcc (S t) y) := by
      have hxy_t : ContDiffOn ℝ 1 (fun w ↦ deriv (fun z ↦ xStar z t) w) (Ioo a b) :=
        hxy_cont.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz ↦ ⟨hz, ht_in⟩)
      have hc2 : ContinuousOn (fun σ ↦ deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) σ) (Ioo a b) :=
        (hxy_t.deriv_of_isOpen isOpen_Ioo (m := 0) le_rfl).continuousOn
      have hc0 := continuousOn_space_of_rect (hx_rect.of_le one_le_two) ht_in
      have hc1 := continuousOn_space_of_rect hxy_cont ht_in
      exact (hc2.sub ((continuousOn_const.mul hc0).mul hc1)).mono huIcc
    have hftc : ∫ σ in S t..y, deriv (fun r ↦ xStar σ r) t =
        (deriv (fun z ↦ xStar z t) y - δ * xStar y t ^ 2) -
          (deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2) := by
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hftc_cont.intervalIntegrable
    have hbc_flux := hBurgers.hbc_S_flux t ht
    have hbc_val := hBurgers.hbc_S_val t ht
    have hCode := hBurgers.hC_ode t ht
    have hint_val : (∫ σ in S t..y, deriv (fun r ↦ xStar σ r) t) - deriv S t * xStar (S t) t =
        (deriv (fun z ↦ xStar z t) y - δ * xStar y t ^ 2) + deriv C t / (δ * C t) := by
      rw [hftc, hbc_flux, hbc_val, hCode]
      field_simp [hδ_ne, hC_ne]
      ring
    have hint_simp : HasDerivAt (fun τ ↦ ∫ σ in S τ..y, xStar σ τ)
        ((deriv (fun z ↦ xStar z t) y - δ * xStar y t ^ 2) + deriv C t / (δ * C t)) t := by
      rwa [hint_val] at hint
    have hdC := (hBurgers.hC_diff t ht).hasDerivAt.const_mul δ
    have hdx := hasDerivAt_time_of_rect (hx_rect.of_le one_le_two) hy_in ht_in
    have hexp := (hint_simp.const_mul (-δ)).exp
    have hprod : HasDerivAt (fun τ ↦ burgersToStefan δ C xStar S y τ)
        ((δ * deriv C t * xStar y t + δ * C t * deriv (fun r ↦ xStar y r) t) *
          Real.exp (-δ * ∫ σ in S t..y, xStar σ t) +
        δ * C t * xStar y t *
          (Real.exp (-δ * ∫ σ in S t..y, xStar σ t) *
            (-δ * ((deriv (fun z ↦ xStar z t) y - δ * xStar y t ^ 2) +
              deriv C t / (δ * C t))))) t := by
      convert (hdC.mul hdx).mul hexp using 1
      ext τ; simp only [burgersToStefan_def]; rfl
    have hTyy := (hasDerivAt_burgersToStefan_space2 δ C S hx_rect hSt_in hy_in ht_in).deriv
    rw [hprod.deriv, hTyy, hBurgers.hburgers y t ⟨ht, hy_pos, hy_lt⟩]
    field_simp [hδ_ne, hC_ne]
    ring
  hStefan_flux := by
    intro t ht
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hSt_in : S t ∈ Ioo a b := ⟨ha0.trans hS_pos, hSb⟩
    have hTy := (hasDerivAt_burgersToStefan_space δ C S (hx_reg.mono hrect)
      hSt_in hSt_in ⟨ht1, ht2⟩).deriv
    have hbc := hBurgers.hbc_S_flux t ht
    rw [hTy]
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    rw [hbc]
    have hδ_ne : δ ≠ 0 := hBurgers.hδ.ne'
    have hC_ne : C t ≠ 0 := (hBurgers.hC_pos t ht).ne'
    field_simp [hδ_ne, hC_ne]
  hStefan_temp := by
    intro t ht
    rw [burgersToStefan_self, hBurgers.hbc_S_val t ht]
    have hδ_ne : δ ≠ 0 := hBurgers.hδ.ne'
    have hC_ne : C t ≠ 0 := (hBurgers.hC_pos t ht).ne'
    field_simp [hδ_ne, hC_ne]
  hFixed_flux := by
    intro t ht
    have hS_pos := hBurgers.hS_pos t ht
    obtain ⟨a, b, t₁, t₂, ha0, hSb, ht1, ht2, hrect⟩ :=
      exists_rect_subset_of_Icc_mem hU_open hU_sub ht hS_pos.le
    have hTy := (hasDerivAt_burgersToStefan_space δ C S (hx_reg.mono hrect)
      ⟨ha0.trans hS_pos, hSb⟩ ⟨ha0, hS_pos.trans hSb⟩ ⟨ht1, ht2⟩).deriv
    have hbc := hBurgers.hbc_zero t ht
    rw [hTy, hbc]
    have hδ_ne : δ ≠ 0 := hBurgers.hδ.ne'
    have hC_ne : C t ≠ 0 := (hBurgers.hC_pos t ht).ne'
    have hexp_prod : Real.exp (-δ * ∫ σ in S t..0, xStar σ t) *
        Real.exp (δ * ∫ σ in S t..0, xStar σ t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc δ * C t * Real.exp (-δ * ∫ σ in S t..0, xStar σ t) *
          (-q * Real.exp (δ * ∫ σ in S t..0, xStar σ t) / (δ * C t))
        = (-q) * (Real.exp (-δ * ∫ σ in S t..0, xStar σ t) *
            Real.exp (δ * ∫ σ in S t..0, xStar σ t)) * ((δ * C t) / (δ * C t)) := by ring
      _ = -q := by rw [hexp_prod, div_self (mul_ne_zero hδ_ne hC_ne)]; ring

/-- Backward Section 2 theorem (`\eqref{b4}`, `\eqref{b6}`–`\eqref{b9}` + `\eqref{b3}` ⟹
`\eqref{b1}`): if `(x*, S)` solves the Burgers moving-boundary problem, then
`T = burgersToStefan δ C xStar S` solves the classical one-phase Stefan problem. -/
theorem burgers_to_stefan {δ q : ℝ} {L Tm C : ℝ → ℝ} {xStar : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C xStar S)
    (hx_reg : ContDiffOn ℝ 2 (Function.uncurry xStar) {p : ℝ × ℝ | 0 < p.2}) :
    IsStefanSolution q L Tm (burgersToStefan δ C xStar S) S :=
  burgers_to_stefan_on hBurgers (isOpen_lt continuous_const continuous_snd)
    (fun _ ht _ _ ↦ ht) hx_reg

end Papers.arxiv_2207_08907
