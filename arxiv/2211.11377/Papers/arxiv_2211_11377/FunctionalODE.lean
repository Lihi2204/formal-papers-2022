module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiZhouBlowup
public import Papers.arxiv_2211_11377.EulerSystem
public import Papers.arxiv_2211_11377.OrliczProfile
public import Papers.arxiv_2211_11377.TestFunction
public import Papers.arxiv_2211_11377.WaveReformulation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Density Functional ODE, Multiplier Positivity, and Li–Zhou Bridge (`arXiv:2211.11377v1`)

Weighted Yordanov–Zhang density perturbation functional $F(t) = \int (\rho - 1)\psi\,dx$,
small-data initial positivity, exact second-order damped ODE with nonnegative Hessian-trace term,
integrating-multiplier positivity and integral lower bound, time-halving bridge to
`ODE.liZhou_blowup_lifespan_le`, and smooth compactly supported initial-data witness under
standard Lean axioms (Sections 5–6 of `20221121_LaiSchiavone.tex`).

## Main declarations

* `Papers.arxiv_2211_11377.yzFunctional`, `Papers.arxiv_2211_11377.yzFunctionalDeriv`,
  `Papers.arxiv_2211_11377.yzFunctional_zero`,
  `Papers.arxiv_2211_11377.yzFunctional_init_deriv_add_eq`,
  `Papers.arxiv_2211_11377.exists_eps_yzFunctional_init_pos`: weighted density functional $F(t)$
  and small-data initial positivity.
* `Papers.arxiv_2211_11377.yzNonlinRHS`,
  `Papers.arxiv_2211_11377.yzFunctional_secondOrder_ode`,
  `Papers.arxiv_2211_11377.integral_eulerPressureRem_le_yzNonlinRHS`: exact second-order damped
  ODE for $F(t)$ and lower bound on the pressure-remainder integral.
* `Papers.arxiv_2211_11377.multiplier_integral_lower_bound_and_pos`,
  `Papers.arxiv_2211_11377.liZhou_lifespan_le_of_damped_two`,
  `Papers.arxiv_2211_11377.exists_datapositivity_bump`: integrating-multiplier positivity,
  time-halving reduction to `ODE.liZhou_blowup_lifespan_le`, and smooth bump witness.

## Source correspondence

* `\label{eq:F-1}` (`2083–2115`): `yzFunctional`, `yzFunctionalDeriv`, `yzNonlinRHS`,
  `yzFunctional_secondOrder_ode`, `integral_eulerPressureRem_le_yzNonlinRHS`.
* `\label{est:datapos}` (`2134–2150`): `yzFunctional_zero`, `yzFunctional_init_deriv_add_eq`,
  `exists_eps_yzFunctional_init_pos`, `exists_datapositivity_bump`.
* `\label{eq:F-4}` and `\label{eq:F-5}` (`2154–2236`):
  `multiplier_integral_lower_bound_and_pos`, `liZhou_lifespan_le_of_damped_two`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2211_11377

/-! ### Private Calculus and Parametric-Integral Helpers -/

section PrivateHelpers

private lemma contDiffOn_Ico_slice_space {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (f t) :=
  contDiffOn_univ.mp <| hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma contDiffOn_Ico_eucl_coord {n : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ)) (i : Fin n) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ u s y i) (Ico 0 T ×ˢ univ) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.comp_contDiffOn huc

private lemma contDiffOn_Ico_continuousOn_fderiv_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) (v : E) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2 v) (Ico 0 T ×ˢ univ) := by
  refine ((hf.continuousOn_fderivWithin ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), v)))).congr fun ⟨t, x⟩ hp ↦ ?_
  have hd : HasFDerivAt (Function.uncurry f ∘ Prod.mk t)
      ((fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    ((hf.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
      fun y _ ↦ mk_mem_prod hp.1 (mem_univ y)).hasFDerivAt univ_mem
  rw [show f t = Function.uncurry f ∘ Prod.mk t from rfl, hd.fderiv]; rfl

private lemma outside_closedBall_lt {n : ℕ} {R_sp : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) : R_sp < ‖x‖ := by
  simpa [mem_closedBall, dist_zero_right] using hx

private lemma integrable_of_vanish_outside_closedBall {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport <| HasCompactSupport.intro
    (isCompact_closedBall 0 R_sp) fun x hx ↦ hsupp x (outside_closedBall_lt hx)

private lemma fderiv_eq_zero_of_vanish_outside {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R_sp < ‖x‖) : fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) hsupp
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma integrable_slice_of_vanish {n : ℕ} {a b R_sp : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hvan : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0) {s : ℝ} (hs : s ∈ Icc a b) :
    Integrable (F s) volume :=
  integrable_of_vanish_outside_closedBall R_sp (continuousOn_univ.mp <| (hF_cont.comp
    (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨hs, mem_univ x⟩).congr
    fun _ _ ↦ rfl) (hvan s hs)

private lemma continuousOn_spatial_integral_of_vanish {n : ℕ} {a b R_sp : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hvan : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0) :
    ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), F s x) (Icc a b) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn (hF_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  exact continuousOn_of_dominated
    (fun s hs ↦ (integrable_slice_of_vanish hF_cont hvan hs).aestronglyMeasurable)
    (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B 0))
    (fun s hs ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : E) R_sp
      · rw [indicator_of_mem hx]; exact (hB (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, hvan s hs x (outside_closedBall_lt hx), norm_zero])
    ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (Eventually.of_forall fun x ↦ hF_cont.comp (continuous_id.prodMk
      continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩)

private lemma integral_eq_sub_of_spatial_hasDerivAt {n : ℕ} {a b R_sp : ℝ} (hab : a ≤ b)
    {F F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ univ))
    (hvan_F : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0)
    (hvan_F' : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F' s x = 0)
    (hderiv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun τ ↦ F τ x) (F' s x) s) :
    ∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin n), F' s x =
      (∫ x : EuclideanSpace ℝ (Fin n), F b x) - (∫ x : EuclideanSpace ℝ (Fin n), F a x) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn (hF'_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_spatial_integral_of_vanish hF_cont hvan_F) (fun s₀ hs₀ ↦ ?_)
    ((continuousOn_spatial_integral_of_vanish hF'_cont hvan_F').intervalIntegrable_of_Icc
      (μ := volume) hab)
  let r : ℝ := min (s₀ - a) (b - s₀) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2))
  have hsub : ball s₀ r ⊆ Ioo a b := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [r] at ht
    exact ⟨by linarith [min_le_left (s₀ - a) (b - s₀)],
      by linarith [min_le_right (s₀ - a) (b - s₀)]⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := s₀) (s := ball s₀ r) (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B 0))
    (ball_mem_nhds s₀ hr)
    (eventually_of_mem (ball_mem_nhds s₀ hr) fun t ht ↦ (integrable_slice_of_vanish hF_cont hvan_F
      (Ioo_subset_Icc_self (hsub ht))).aestronglyMeasurable)
    (integrable_slice_of_vanish hF_cont hvan_F (Ioo_subset_Icc_self hs₀))
    (integrable_slice_of_vanish hF'_cont hvan_F' (Ioo_subset_Icc_self hs₀)).aestronglyMeasurable
    (Eventually.of_forall fun x t ht ↦ by
      by_cases hx : x ∈ closedBall (0 : E) R_sp
      · rw [indicator_of_mem hx]
        exact (hB (t, x) ⟨Ioo_subset_Icc_self (hsub ht), hx⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, hvan_F' t (Ioo_subset_Icc_self (hsub ht)) x
          (outside_closedBall_lt hx), norm_zero])
    ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (Eventually.of_forall fun x t ht ↦ hderiv t (hsub ht) x)).2

private lemma derivWithin_rho_sub_one_api {n : ℕ} {γ A rhoBar μ lam ε T : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u) :
    (∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s ↦ ρ s x - 1)
      (fderivWithin ℝ (Function.uncurry ρ) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) (Ici 0) t) ∧
    ContinuousOn (Function.uncurry fun s x ↦ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s)
      (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t =
      -∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1)) := by
  obtain ⟨hT, hρc, huc, _, _, hmass, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  have hder : ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s ↦ ρ s x - 1)
      (fderivWithin ℝ (Function.uncurry ρ) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) (Ici 0) t :=
    fun t ht x ↦ by
      have hd := (hρc.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
      have hcf : HasFDerivWithinAt (Function.uncurry ρ ∘ fun s ↦ (s, x))
          ((fderivWithin ℝ (Function.uncurry ρ) (Ico 0 T ×ˢ univ) (t, x)).comp
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (Ico 0 T) t :=
        hd.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
          fun s hs ↦ mk_mem_prod hs (mem_univ x)
      exact ((hcf.hasDerivWithinAt.congr_deriv rfl).mono_of_mem_nhdsWithin
        (show Ico 0 T ∈ 𝓝[Ici 0] t from inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))).sub_const
        1
  have hval : ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t =
      fderivWithin ℝ (Function.uncurry ρ) (Ico 0 T ×ˢ univ) (t, x) (1, 0) :=
    fun t ht x ↦ (hder t ht x).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hcont : ContinuousOn (Function.uncurry fun s x ↦ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s)
      (Ico 0 T ×ˢ univ) :=
    ((hρc.continuousOn_fderivWithin ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
      le_rfl).clm_apply continuousOn_const).congr fun p hp ↦ hval p.1 hp.1 p.2
  have hdiv_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      -∑ i : Fin n, fderiv ℝ (fun y ↦ ρ p.1 y * u p.1 y i) p.2 (EuclideanSpace.single i 1))
      (Ico 0 T ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ contDiffOn_Ico_continuousOn_fderiv_slice
      (f := fun s y ↦ ρ s y * u s y i) (hρc.mul (contDiffOn_Ico_eucl_coord huc i))
      (EuclideanSpace.single i 1)).neg
  have heq_Ioo : ∀ t ∈ Ioo 0 T, ∀ x, derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t =
      -∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) :=
    fun t ht x ↦ by
      have hd : HasDerivAt (fun s ↦ ρ s x) (derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t) t := by
        have h1 := ((hder t (Ioo_subset_Ico_self ht) x).hasDerivAt (Ici_mem_nhds ht.1)).add_const 1
        simpa [hval t (Ioo_subset_Ico_self ht) x] using h1
      rw [← hd.deriv]; linarith [hmass t ht x]
  refine ⟨hder, hcont, fun t ht x ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 T] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self)
    have hlim : ∀ {g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn g (Ico 0 T ×ˢ univ) →
        Tendsto (fun s ↦ g (s, x)) (𝓝[>] 0) (𝓝 (g (0, x))) := fun hg ↦
      ((hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩) 0 (left_mem_Ico.mpr hT)).tendsto.mono_left hmono
    exact tendsto_nhds_unique (hlim hcont) ((hlim hdiv_cont).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hT) fun s hs ↦ (heq_Ioo s hs x).symm))
  · exact heq_Ioo t ⟨ht_pos, ht.2⟩ x

private lemma hasDerivWithinAt_integral_Ico {T₀ t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T₀)) (ht : t ∈ Ico 0 T₀) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (f t) (Ico 0 T₀) t := by
  have hae := hf.aestronglyMeasurable (μ := volume) measurableSet_Icc
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hmem : Icc 0 T₀ ∈ 𝓝[Ioi 0] 0 := mem_of_superset (Ioo_mem_nhdsGT ht.2) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (s := Ici 0)
      (t := Ioi 0) IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      ((hf 0 (left_mem_Icc.mpr ht.2.le)).mono_of_mem_nhdsWithin hmem)).mono Ico_subset_Ici_self
  · have hmem : Icc 0 T₀ ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht_pos ht.2) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht_pos.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      (hf.continuousAt hmem)).hasDerivWithinAt

private lemma exists_first_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfa : 0 < f a) (hfb : f b ≤ 0) :
    ∃ t₀ ∈ Ioc a b, (∀ t ∈ Ico a t₀, 0 < f t) ∧ f t₀ = 0 := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Iic 0
  have hSc := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
  have hSb : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let t₀ : ℝ := sInf S; have ht₀ := hSc.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hfb⟩ hSb
  have hat₀ : a < t₀ := lt_of_le_of_ne ht₀.1.1 fun h0 ↦ hfa.not_ge (h0 ▸ ht₀.2)
  have hpos : ∀ t ∈ Ico a t₀, 0 < f t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, hle⟩).not_gt ht.2
  have hf_ge : 0 ≤ f t₀ := ge_of_tendsto (((hfc.mono (Icc_subset_Icc_right ht₀.1.2)) t₀
    (right_mem_Icc.mpr hat₀.le)).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hat₀) Ioo_subset_Icc_self)))
    (eventually_of_mem (Ioo_mem_nhdsLT hat₀) fun t ht ↦ (hpos t ⟨ht.1.le, ht.2⟩).le)
  exact ⟨t₀, ⟨hat₀, ht₀.1.2⟩, hpos, le_antisymm ht₀.2 hf_ge⟩

end PrivateHelpers

/-! ### 1. Weighted Density Perturbation Functional `F(t)` and Second-Order ODE -/

section FunctionalODE

/-- Weighted density perturbation functional `F(t) = ∫_{ℝ^n} (ρ(t, x) - 1) ψ(t, x) dx`. -/
def yzFunctional (n : ℕ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (ρ t x - 1) * yzTestPsi n t x

/-- Definitional unfolding of `yzFunctional`. -/
theorem yzFunctional_def (n : ℕ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    yzFunctional n ρ t = ∫ x : EuclideanSpace ℝ (Fin n), (ρ t x - 1) * yzTestPsi n t x := rfl

/-- Explicit first time derivative of `yzFunctional` using the within-`[0, ∞)` time derivative:
`F'(t) = ∫_{ℝ^n} (∂_t^+ (ρ - 1))(t, x) ψ(t, x) dx - F(t)`. -/
def yzFunctionalDeriv (n : ℕ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin n),
      derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t * yzTestPsi n t x) - yzFunctional n ρ t

/-- Definitional unfolding of `yzFunctionalDeriv`. -/
theorem yzFunctionalDeriv_def (n : ℕ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    yzFunctionalDeriv n ρ t =
      (∫ x : EuclideanSpace ℝ (Fin n),
          derivWithin (fun s ↦ ρ s x - 1) (Ici 0) t * yzTestPsi n t x) - yzFunctional n ρ t := rfl

/-- For every `t > 0`, `yzFunctionalDeriv` agrees with the ordinary time-derivative expression. -/
theorem yzFunctionalDeriv_eq_deriv {n : ℕ} {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (ht : 0 < t) :
    yzFunctionalDeriv n ρ t =
      (∫ x : EuclideanSpace ℝ (Fin n), deriv (fun s ↦ ρ s x - 1) t * yzTestPsi n t x) -
        yzFunctional n ρ t := by
  simp_rw [yzFunctionalDeriv_def, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-- Initial value `F(0) = ε ∫_{ℝ^n} ρ₀(x) φ(x) dx`. -/
theorem yzFunctional_zero {n : ℕ} {γ A μ lam ε T : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ ρ u) :
    yzFunctional n ρ 0 = ε * ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x := by
  rw [yzFunctional_def, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [(hsol.2.2.2.2.2.2.2 x).2, yzTestPsi_apply]; simp [mul_assoc]

/-- Initial derivative-plus-value identity
`F'(0) + F(0) = ε ∫_{ℝ^n} (1 + ε ρ₀(x)) u₀(x) · ∇φ(x) dx`. -/
theorem yzFunctional_init_deriv_add_eq {n : ℕ} {γ A μ lam ε T R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ ρ u) :
    yzFunctionalDeriv n ρ 0 + yzFunctional n ρ 0 =
      ε * ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
  obtain ⟨hT, hρc, huc, _, _, _, _, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  have h0 : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  have hdt0 := (derivWithin_rho_sub_one_api hsol).2.2 0 h0
  rw [yzFunctionalDeriv_def, sub_add_cancel]
  have hfi : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ ρ 0 y * u 0 y i) := fun i ↦
    (contDiffOn_Ico_slice_space hρc h0).mul
      (contDiffOn_Ico_slice_space (contDiffOn_Ico_eucl_coord huc i) h0)
  have hvan : ∀ i : Fin n, ∀ x, R < ‖x‖ → ρ 0 x * u 0 x i = 0 := fun i x hx ↦ by
    rw [(hinit x).1, (hsupp x hx).2]; simp
  have hphi1 : ContDiff ℝ 1 (yzTestPhi n) := (contDiff_yzTestPhi n).of_le le_top
  have hi1 : ∀ i, Integrable (fun x ↦
      fderiv ℝ (fun y ↦ ρ 0 y * u 0 y i) x (EuclideanSpace.single i 1) * yzTestPhi n x) volume :=
    fun i ↦ integrable_of_vanish_outside_closedBall R
      ((((hfi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hphi1.continuous)
      fun x hx ↦ by rw [fderiv_eq_zero_of_vanish_outside R (hvan i) hx]; simp
  have hi2 : ∀ i, Integrable (fun x ↦
      ρ 0 x * u 0 x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) volume :=
    fun i ↦ integrable_of_vanish_outside_closedBall R
      ((hfi i).continuous.mul ((hphi1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ by simp [hvan i x hx]
  calc (∫ x, derivWithin (fun s ↦ ρ s x - 1) (Ici 0) 0 * yzTestPsi n 0 x)
      = -∫ x, ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ 0 y * u 0 y i) x
          (EuclideanSpace.single i 1) * yzTestPhi n x := by
        rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hdt0 x, yzTestPsi_apply]; simp [Finset.sum_mul]
    _ = ∫ x, ∑ i : Fin n,
          ρ 0 x * u 0 x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
        rw [integral_finsetSum _ fun i _ ↦ hi1 i, integral_finsetSum _ fun i _ ↦ hi2 i,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          linarith [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi1 i) (hi2 i)
            (integrable_of_vanish_outside_closedBall R ((hfi i).continuous.mul hphi1.continuous)
              fun x hx ↦ by simp [hvan i x hx])
            (fun x _ ↦ (hfi i).differentiable one_ne_zero x)
            (fun x _ ↦ hphi1.differentiable one_ne_zero x)]
    _ = ε * ∫ x, ∑ i : Fin n,
          (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hinit x).1, (hinit x).2]; simp [smul_eq_mul]; ring

/-- Small-amplitude positivity of both initial functional quantities `F(0) > 0` and
`F'(0) + F(0) > 0` under `0 < ∫ ρ₀ φ` and `0 < ∫ u₀ · ∇φ`. -/
theorem exists_eps_yzFunctional_init_pos {n : ℕ} {R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : Continuous ρ₀) (hu₀ : Continuous u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      0 < ε * (∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x) ∧
      0 < ε * ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
  have hphi_d : ∀ i : Fin n, Continuous fun x ↦
      fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := fun i ↦
    (((contDiff_yzTestPhi n).of_le le_top).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hui : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ u₀ x i := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).continuous.comp hu₀
  let g₁ := fun x ↦ ∑ i : Fin n, u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)
  let g₂ := fun x ↦ ∑ i : Fin n,
    ρ₀ x * u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)
  have hg₁_int : Integrable g₁ volume := integrable_of_vanish_outside_closedBall R
    (continuous_finsetSum _ fun i _ ↦ (hui i).mul (hphi_d i))
    fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by simp [(hsupp x hx).2]
  have hg₂_int : Integrable g₂ volume := integrable_of_vanish_outside_closedBall R
    (continuous_finsetSum _ fun i _ ↦ (hρ₀.mul (hui i)).mul (hphi_d i))
    fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by simp [(hsupp x hx).2]
  set I₁ : ℝ := ∫ x, g₁ x; set I₂ : ℝ := ∫ x, g₂ x
  refine ⟨I₁ / (2 * (|I₂| + 1)), div_pos hu₀_pos (by positivity), fun ε hε ↦
    ⟨mul_pos hε.1 hρ₀_pos, mul_pos hε.1 ?_⟩⟩
  have hsplit : (∫ x, ∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
        fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) = I₁ + ε * I₂ := by
    rw [← integral_const_mul, ← integral_add hg₁_int (hg₂_int.const_mul ε)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [g₁, g₂, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hbd : |ε * I₂| < I₁ / 2 := by
    rw [abs_mul, abs_of_pos hε.1]
    calc ε * |I₂| ≤ (I₁ / (2 * (|I₂| + 1))) * |I₂| := mul_le_mul_of_nonneg_right hε.2 (abs_nonneg _)
      _ < (I₁ / (2 * (|I₂| + 1))) * (|I₂| + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hu₀_pos (by positivity))
      _ = I₁ / 2 := by field_simp [(by positivity : |I₂| + 1 ≠ 0)]
  rw [hsplit]; linarith [(abs_lt.mp hbd).1]

/-- Nonlinear right-hand side of the second-order ODE for `yzFunctional`:
`∫ tr[(ρ u ⊗ u) ∇²ψ] dx + ∫ R(ρ - 1) ψ dx`. -/
def yzNonlinRHS (n : ℕ) (γ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n, ρ t x * u t x i * u t x j *
    fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n t) y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) +
  ∫ x : EuclideanSpace ℝ (Fin n), eulerPressureRem γ (ρ t x - 1) * yzTestPsi n t x

/-- Definitional unfolding of `yzNonlinRHS`. -/
theorem yzNonlinRHS_def (n : ℕ) (γ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    yzNonlinRHS n γ ρ u t =
      (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n, ρ t x * u t x i * u t x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n t) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) +
      ∫ x : EuclideanSpace ℝ (Fin n), eulerPressureRem γ (ρ t x - 1) * yzTestPsi n t x := rfl

section PrivateODE

variable {n : ℕ} {γ μ lam ε T R T₀ : ℝ}
  {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma fderiv_fderiv_yzTestPsi_continuous (n : ℕ) (v w : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n p.1) y v) p.2 w := by
  have hphi2 : ContDiff ℝ 2 (yzTestPhi n) := (contDiff_yzTestPhi n).of_le le_top
  have hphi1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (yzTestPhi n) y v) :=
    (hphi2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n p.1) y v) p.2 w) =
      fun p ↦ Real.exp (-p.1) * fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPhi n) y v) p.2 w := by
    ext ⟨s, x⟩
    have h1 : (fun y ↦ fderiv ℝ (yzTestPsi n s) y v) =
        fun y ↦ Real.exp (-s) * fderiv ℝ (yzTestPhi n) y v := funext fun y ↦ by
      rw [yzTestPsi_def, ((hphi2.differentiable two_ne_zero y).hasFDerivAt.const_mul
        (Real.exp (-s))).fderiv]; rfl
    rw [h1, ((hphi1.differentiable one_ne_zero x).hasFDerivAt.const_mul
      (Real.exp (-s))).fderiv]; rfl
  rw [heq]; exact (Real.continuous_exp.comp continuous_fst.neg).mul
    (((hphi1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd)

private lemma yzFunctional_ftc_on_Icc (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R) (hT₀ : T₀ ∈ Ioo 0 T)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) :
    ContinuousOn (yzFunctional n ρ) (Icc 0 T₀) ∧ ContinuousOn (yzFunctionalDeriv n ρ) (Icc 0 T₀) ∧
    (∀ t ∈ Icc 0 T₀, ∫ s in (0 : ℝ)..t, yzFunctionalDeriv n ρ s =
      yzFunctional n ρ t - yzFunctional n ρ 0) ∧
    (∀ t ∈ Ico 0 T₀, HasDerivWithinAt (yzFunctional n ρ) (yzFunctionalDeriv n ρ t) (Ico 0 T₀) t) ∧
    (∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ →
      ρ s x = 1 ∧ u s x = 0 ∧ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s = 0) := by
  obtain ⟨_, hρc, _, _, _, _, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨hρ_der, hdt_cont, hdt_div⟩ := derivWithin_rho_sub_one_api hsol
  have hfsp := dampedEuler_finite_speed_of_propagation hγ hμ hR hsupp hsol
  have hIcc_sub : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀.2⟩
  have hsub_prod : Icc 0 T₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono hIcc_sub Subset.rfl
  have hvan_ρu : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ → ρ s x = 1 ∧ u s x = 0 := fun s hs x hx ↦
    hfsp s (hIcc_sub hs) x (by linarith [hs.2])
  have hvan_dt : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ →
      derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s = 0 := fun s hs x hx ↦ by
    rw [hdt_div s (hIcc_sub hs) x, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [fderiv_eq_zero_of_vanish_outside (R + T₀) (fun y hy ↦ by simp [(hvan_ρu s hs y hy).2]) hx]
      simp
  let G := fun s x ↦ (ρ s x - 1) * yzTestPsi n s x
  let G₁ := fun s x ↦ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s * yzTestPsi n s x
  have hψ_c : ContinuousOn (Function.uncurry (yzTestPsi n)) (Icc 0 T₀ ×ˢ univ) :=
    (contDiff_yzTestPsi n).continuous.continuousOn
  have hG_c : ContinuousOn (Function.uncurry G) (Icc 0 T₀ ×ˢ univ) :=
    ((hρc.continuousOn.mono hsub_prod).sub continuousOn_const).mul hψ_c
  have hG₁_c : ContinuousOn (Function.uncurry G₁) (Icc 0 T₀ ×ˢ univ) :=
    (hdt_cont.mono hsub_prod).mul hψ_c
  have hG_v : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ → G s x = 0 := fun s hs x hx ↦ by
    simp [G, (hvan_ρu s hs x hx).1]
  have hG₁_v : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ → G₁ s x = 0 := fun s hs x hx ↦ by
    dsimp only [G₁]; rw [hvan_dt s hs x hx, zero_mul]
  have hF_c := continuousOn_spatial_integral_of_vanish hG_c hG_v
  have hF'_c : ContinuousOn (yzFunctionalDeriv n ρ) (Icc 0 T₀) :=
    (continuousOn_spatial_integral_of_vanish hG₁_c hG₁_v).sub hF_c
  have hF_ftc : ∀ t ∈ Icc 0 T₀, ∫ s in (0 : ℝ)..t, yzFunctionalDeriv n ρ s =
      yzFunctional n ρ t - yzFunctional n ρ 0 := fun t ht ↦ by
    have hsub_t : Icc 0 t ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Icc 0 T₀ ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl
    have hftc := integral_eq_sub_of_spatial_hasDerivAt (F := G) (F' := fun s x ↦ G₁ s x - G s x)
      ht.1 (hG_c.mono hsub_t) ((hG₁_c.sub hG_c).mono hsub_t)
      (fun s hs ↦ hG_v s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs x hx ↦ by
        rw [hG₁_v s ⟨hs.1, hs.2.trans ht.2⟩ x hx, hG_v s ⟨hs.1, hs.2.trans ht.2⟩ x hx, sub_self])
      fun s hs x ↦ by
        have hd := (hρ_der s ⟨hs.1.le, (hs.2.trans_le ht.2).trans hT₀.2⟩ x).hasDerivAt
          (Ici_mem_nhds hs.1)
        exact ((hd.congr_deriv (hd.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 s hs.1.le)).symm).mul (hasDerivAt_yzTestPsi_time n s x)).congr_deriv
          (by dsimp only [G₁, G]; ring)
    exact (intervalIntegral.integral_congr fun s hs ↦ (integral_sub
      (integrable_slice_of_vanish hG₁_c hG₁_v ⟨(uIcc_of_le ht.1 ▸ hs).1,
        (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩)
      (integrable_slice_of_vanish hG_c hG_v ⟨(uIcc_of_le ht.1 ▸ hs).1,
        (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩)).symm).trans hftc
  refine ⟨hF_c, hF'_c, hF_ftc, fun t ht ↦ ?_,
    fun s hs x hx ↦ ⟨(hvan_ρu s hs x hx).1, (hvan_ρu s hs x hx).2, hvan_dt s hs x hx⟩⟩
  have hcongr : ∀ s ∈ Ico 0 T₀, yzFunctional n ρ 0 + ∫ r in (0 : ℝ)..s, yzFunctionalDeriv n ρ r =
      yzFunctional n ρ s := fun s hs ↦ by rw [hF_ftc s (Ico_subset_Icc_self hs)]; ring
  exact ((hasDerivWithinAt_integral_Ico hF'_c ht).const_add (yzFunctional n ρ 0)).congr
    (fun s hs ↦ (hcongr s hs).symm) (hcongr t ht).symm

private lemma yzNonlinRHS_parts_continuousOn (hT₀ : T₀ ∈ Ioo 0 T)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (hvan : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ → ρ s x = 1 ∧ u s x = 0) :
    ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n,
      ρ s x * u s x i * u s x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n s) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) (Icc 0 T₀) ∧
    ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n),
      eulerPressureRem γ (ρ s x - 1) * yzTestPsi n s x) (Icc 0 T₀) := by
  obtain ⟨_, hρc, huc, hρpos, _, _, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  have hsub : Icc 0 T₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀.2⟩) Subset.rfl
  refine ⟨continuousOn_spatial_integral_of_vanish (R_sp := R + T₀)
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (((hρc.continuousOn.mono hsub).mul
          ((contDiffOn_Ico_eucl_coord huc i).continuousOn.mono hsub)).mul
          ((contDiffOn_Ico_eucl_coord huc j).continuousOn.mono hsub)).mul
          (fderiv_fderiv_yzTestPsi_continuous n _ _).continuousOn)
      fun s hs x hx ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [(hvan s hs x hx).2],
    continuousOn_spatial_integral_of_vanish (R_sp := R + T₀) (ContinuousOn.mul ?_
      (contDiff_yzTestPsi n).continuous.continuousOn) fun s hs x hx ↦ by
        simp [(hvan s hs x hx).1]⟩
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ eulerPressureRem γ (ρ p.1 p.2 - 1)) =
      fun p ↦ ((ρ p.1 p.2) ^ γ - 1) / γ - (ρ p.1 p.2 - 1) := by
    ext ⟨s, y⟩; rw [eulerPressureRem_def]; ring_nf
  rw [heq]; exact ((((hρc.continuousOn.mono hsub).rpow_const fun p hp ↦
    Or.inl (hρpos p.1 (hsub hp).1 p.2).ne').sub continuousOn_const).div_const γ).sub
    ((hρc.continuousOn.mono hsub).sub continuousOn_const)

private lemma yzFunctional_cutoff_lhs {t R₁ : ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ht : t ∈ Ioo 0 T₀)
    (hvan : ∀ s ∈ Icc 0 T₀, ∀ x, R₁ < ‖x‖ →
      ρ s x = 1 ∧ u s x = 0 ∧ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s = 0)
    (hΦ_eq : ∀ s x, ‖x‖ ≤ R₁ → Φ s x = yzTestPsi n s x)
    (hΦ_dt : ∀ s x, ‖x‖ ≤ R₁ → deriv (fun τ ↦ Φ τ x) s = -yzTestPsi n s x)
    (hΦ_lap : ∀ s x, ‖x‖ ≤ R₁ → Δ (Φ s) x = yzTestPsi n s x) :
    (∫ x, deriv (fun s ↦ ρ s x - 1) t * Φ t x) =
      yzFunctionalDeriv n ρ t + yzFunctional n ρ t ∧
    (∫ s in (0 : ℝ)..t, ∫ x, deriv (fun τ ↦ ρ τ x - 1) s * deriv (fun τ ↦ Φ τ x) s) =
      -(∫ s in (0 : ℝ)..t, yzFunctionalDeriv n ρ s + yzFunctional n ρ s) ∧
    (∫ s in (0 : ℝ)..t, ∫ x, (ρ s x - 1) * Δ (Φ s) x) =
      ∫ s in (0 : ℝ)..t, yzFunctional n ρ s ∧
    (∫ s in (0 : ℝ)..t, ∫ x,
        eulerDampingCoeff μ lam s * deriv (fun τ ↦ ρ τ x - 1) s * Φ s x) =
      ∫ s in (0 : ℝ)..t,
        eulerDampingCoeff μ lam s * (yzFunctionalDeriv n ρ s + yzFunctional n ρ s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [yzFunctionalDeriv_def, sub_add_cancel]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
    by_cases hx : ‖x‖ ≤ R₁
    · rw [hΦ_eq t x hx]
    · simp [(hvan t (Ioo_subset_Icc_self ht) x (lt_of_not_ge hx)).2.2]
  · rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs ↦ ?_
    rw [yzFunctionalDeriv_def, sub_add_cancel, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]
    by_cases hx : ‖x‖ ≤ R₁
    · rw [hΦ_dt s x hx]; ring
    · simp [(hvan s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ x (lt_of_not_ge hx)).2.2]
  · refine intervalIntegral.integral_congr fun s hs ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hs' : s ∈ Icc 0 T₀ :=
      ⟨(uIcc_of_le ht.1.le ▸ hs).1, (uIcc_of_le ht.1.le ▸ hs).2.trans ht.2.le⟩
    dsimp only
    by_cases hx : ‖x‖ ≤ R₁
    · rw [hΦ_lap s x hx]
    · simp [(hvan s hs' x (lt_of_not_ge hx)).1]
  · refine intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs ↦ ?_
    rw [yzFunctionalDeriv_def, sub_add_cancel, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)]
    by_cases hx : ‖x‖ ≤ R₁
    · rw [hΦ_eq s x hx]; ring
    · simp [(hvan s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ x (lt_of_not_ge hx)).2.2]

private lemma yzFunctional_cutoff_rhs {t : ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hT₀ : T₀ ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (hvan : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ →
      ρ s x = 1 ∧ u s x = 0 ∧ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s = 0)
    (hΦ_ev : ∀ s x, ‖x‖ ≤ R + T₀ → Φ s =ᶠ[𝓝 x] yzTestPsi n s)
    (hΦ_lap : ∀ s x, ‖x‖ ≤ R + T₀ → Δ (Φ s) x = yzTestPsi n s x) :
    -(ε * ∫ x, (∑ i : Fin n, fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x
        (EuclideanSpace.single i 1)) * Φ 0 x) = yzFunctionalDeriv n ρ 0 + yzFunctional n ρ 0 ∧
    (∫ s in (0 : ℝ)..t, ∫ x, ∑ i : Fin n, ∑ j : Fin n, ρ s x * u s x i * u s x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (Φ s) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) =
      ∫ s in (0 : ℝ)..t, ∫ x, ∑ i : Fin n, ∑ j : Fin n, ρ s x * u s x i * u s x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n s) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) ∧
    (∫ s in (0 : ℝ)..t, ∫ x, eulerPressureRem γ (ρ s x - 1) * Δ (Φ s) x) =
      ∫ s in (0 : ℝ)..t, ∫ x, eulerPressureRem γ (ρ s x - 1) * yzTestPsi n s x := by
  obtain ⟨hT, hρc, huc, _, _, _, _, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  have hdt_div := (derivWithin_rho_sub_one_api hsol).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [yzFunctionalDeriv_def, sub_add_cancel, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [hdt_div 0 (left_mem_Ico.mpr hT) x]
    have hf_eq : ∀ i : Fin n,
        ε * fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y ↦ ρ 0 y * u 0 y i) x (EuclideanSpace.single i 1) := fun i ↦ by
      by_cases hε : ε = 0
      · have hz : (fun y ↦ ρ 0 y * u 0 y i) = 0 := funext fun y ↦ by simp [(hinit y).1, hε]
        simp [hε, hz]
      · have h1 : (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) = fun y ↦ ε⁻¹ * (ρ 0 y * u 0 y i) :=
          funext fun y ↦ by rw [(hinit y).1, (hinit y).2]; simp [smul_eq_mul]; field_simp [hε]
        have hd := ((contDiffOn_Ico_slice_space hρc (left_mem_Ico.mpr hT)).mul
          (contDiffOn_Ico_slice_space (contDiffOn_Ico_eucl_coord huc i)
            (left_mem_Ico.mpr hT))).differentiable one_ne_zero x
        rw [h1, fderiv_const_mul hd]; simp [hε]
    by_cases hx : ‖x‖ ≤ R + T₀
    · rw [(hΦ_ev 0 x hx).eq_of_nhds]; simp only [← neg_mul, ← mul_assoc, Finset.mul_sum, hf_eq]
    · have hRlt : R < ‖x‖ := by linarith [hT₀.1, lt_of_not_ge hx]
      have hz1 : ∀ i, fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x
          (EuclideanSpace.single i 1) = 0 := fun i ↦ by
        rw [fderiv_eq_zero_of_vanish_outside R (fun y hy ↦ by simp [(hsupp y hy).2]) hRlt]; simp
      have hz2 : ∀ i, fderiv ℝ (fun y ↦ ρ 0 y * u 0 y i) x (EuclideanSpace.single i 1) = 0 :=
        fun i ↦ by rw [← hf_eq i, hz1 i, mul_zero]
      simp [hz1, hz2]
  · refine intervalIntegral.integral_congr fun s hs ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hs' : s ∈ Icc 0 T₀ :=
      ⟨(uIcc_of_le ht.1.le ▸ hs).1, (uIcc_of_le ht.1.le ▸ hs).2.trans ht.2.le⟩
    dsimp only
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hx : ‖x‖ ≤ R + T₀
      · have hfd : (fun y ↦ fderiv ℝ (Φ s) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
            (fun y ↦ fderiv ℝ (yzTestPsi n s) y (EuclideanSpace.single j 1)) :=
          ((hΦ_ev s x hx).fderiv (𝕜 := ℝ)).mono fun y hy ↦
            congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hy
        rw [hfd.fderiv_eq]
      · simp [(hvan s hs' x (lt_of_not_ge hx)).2.1]
  · refine intervalIntegral.integral_congr fun s hs ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hs' : s ∈ Icc 0 T₀ :=
      ⟨(uIcc_of_le ht.1.le ▸ hs).1, (uIcc_of_le ht.1.le ▸ hs).2.trans ht.2.le⟩
    dsimp only
    by_cases hx : ‖x‖ ≤ R + T₀
    · rw [hΦ_lap s x hx]
    · simp [(hvan s hs' x (lt_of_not_ge hx)).1]

private lemma laplacian_eq_of_eventuallyEq {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) : Δ f x = Δ g x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  have h2 : iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 g x :=
    (h.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h2]

private lemma contDiff_yzTestPsi_mul_bump (n : ℕ)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ContDiff ℝ 2 (Function.uncurry fun s x ↦ yzTestPsi n s x * χ x) := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ yzTestPsi n p.1 p.2) :=
    (contDiff_yzTestPsi n).of_le le_top
  have h2 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ χ p.2) :=
    (χ.contDiff (n := 2)).comp contDiff_snd
  exact h1.mul h2

private lemma exists_yzTestPsi_cutoff (n : ℕ) {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 (Function.uncurry Φ) ∧
      (∃ R_Φ : ℝ, ∀ s : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R_Φ < ‖x‖ → Φ s x = 0) ∧
      (∀ s x, ‖x‖ ≤ R₁ → Φ s =ᶠ[𝓝 x] yzTestPsi n s) ∧
      (∀ s x, ‖x‖ ≤ R₁ → deriv (fun τ ↦ Φ τ x) s = -yzTestPsi n s x) ∧
      (∀ s x, ‖x‖ ≤ R₁ → Δ (Φ s) x = yzTestPsi n s x) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨R₁ + 1, R₁ + 2, by linarith, by linarith⟩
  have hΦ_ev : ∀ s x, ‖x‖ ≤ R₁ → (fun y ↦ yzTestPsi n s y * χ y) =ᶠ[𝓝 x] yzTestPsi n s :=
    fun s x hx ↦ eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (show ‖x‖ < R₁ + 1 by linarith))) fun y hy ↦ by
      simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  refine ⟨fun s x ↦ yzTestPsi n s x * χ x, contDiff_yzTestPsi_mul_bump n χ,
    ⟨R₁ + 2, fun s x hx ↦ by
      simp [χ.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)]⟩,
    hΦ_ev, fun s x hx ↦ ?_,
    fun s x hx ↦ (laplacian_eq_of_eventuallyEq (hΦ_ev s x hx)).trans
      (congrFun (laplacian_yzTestPsi n s) x)⟩
  have hχ : χ x = 1 := χ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right]
    using (show ‖x‖ ≤ R₁ + 1 by linarith))
  simpa [hχ] using (hasDerivAt_yzTestPsi_time n s x).deriv

private lemma yzFunctional_integral_eq {t : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT₀ : T₀ ∈ Ioo 0 T)
    (ht : t ∈ Ioo 0 T₀) (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (hF_c : ContinuousOn (yzFunctional n ρ) (Icc 0 T₀))
    (hF'_c : ContinuousOn (yzFunctionalDeriv n ρ) (Icc 0 T₀))
    (hF_ftc : ∫ s in (0 : ℝ)..t, yzFunctionalDeriv n ρ s = yzFunctional n ρ t - yzFunctional n ρ 0)
    (hvan : ∀ s ∈ Icc 0 T₀, ∀ x, R + T₀ < ‖x‖ →
      ρ s x = 1 ∧ u s x = 0 ∧ derivWithin (fun τ ↦ ρ τ x - 1) (Ici 0) s = 0)
    (hTr_c : ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n,
      ρ s x * u s x i * u s x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n s) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) (Icc 0 T₀))
    (hPr_c : ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n),
      eulerPressureRem γ (ρ s x - 1) * yzTestPsi n s x) (Icc 0 T₀)) :
    yzFunctionalDeriv n ρ t = (yzFunctionalDeriv n ρ 0 + 2 * yzFunctional n ρ 0) -
      2 * yzFunctional n ρ t + ∫ s in (0 : ℝ)..t, (yzNonlinRHS n γ ρ u s -
        eulerDampingCoeff μ lam s * (yzFunctionalDeriv n ρ s + yzFunctional n ρ s)) := by
  obtain ⟨Φ, hΦ_cd, ⟨R_Φ, hΦ_supp⟩, hΦ_ev, hΦ_dt, hΦ_lap⟩ :=
    exists_yzTestPsi_cutoff n (add_pos hR hT₀.1)
  have hwe := dampedEuler_wave_energy_formulation_laplacian (Φ := Φ) hγ hsol
    ⟨ht.1, ht.2.trans hT₀.2⟩ hΦ_cd ⟨R_Φ, fun s _ x hx ↦ hΦ_supp s x hx⟩
  obtain ⟨hT1, hT2, hT3, hT4⟩ := yzFunctional_cutoff_lhs (μ := μ) (lam := lam) ht hvan
    (fun s x hx ↦ (hΦ_ev s x hx).eq_of_nhds) hΦ_dt hΦ_lap
  obtain ⟨hRHS1, hR2, hR3⟩ := yzFunctional_cutoff_rhs hT₀ ht hsupp hsol hvan hΦ_ev hΦ_lap
  have hI : Icc 0 t ⊆ Icc 0 T₀ := Icc_subset_Icc_right ht.2.le
  have hR23 : (∫ s in (0 : ℝ)..t, ∫ x, ∑ i : Fin n, ∑ j : Fin n, ρ s x * u s x i * u s x j *
        fderiv ℝ (fun y ↦ fderiv ℝ (yzTestPsi n s) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) +
      (∫ s in (0 : ℝ)..t, ∫ x, eulerPressureRem γ (ρ s x - 1) * yzTestPsi n s x) =
      ∫ s in (0 : ℝ)..t, yzNonlinRHS n γ ρ u s :=
    (intervalIntegral.integral_add ((hTr_c.mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
      ((hPr_c.mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le)).symm
  have hd_c : ContinuousOn (eulerDampingCoeff μ lam) (Icc 0 T₀) := fun s hs ↦
    (hasDerivAt_eulerDampingCoeff μ lam (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hRHS_i : IntervalIntegrable (yzNonlinRHS n γ ρ u) volume 0 t :=
    ((hTr_c.add hPr_c).mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hdF_i : IntervalIntegrable
      (fun s ↦ eulerDampingCoeff μ lam s * (yzFunctionalDeriv n ρ s + yzFunctional n ρ s))
      volume 0 t :=
    ((hd_c.mul (hF'_c.add hF_c)).mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hsub_int := intervalIntegral.integral_sub hRHS_i hdF_i
  have hsum_F := intervalIntegral.integral_add
    ((hF'_c.mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
    ((hF_c.mono hI).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
  rw [hT1, hT2, hT3, hT4, hRHS1, hR2, hR3, add_assoc, hR23, hsum_F, hF_ftc] at hwe
  rw [hsub_int]; linarith

end PrivateODE

/-- Exact second-order ODE for `yzFunctional`: for any damped Euler solution with `γ > 1`,
`μ ≥ 0`, and initial perturbations supported in `closedBall 0 R` (`R > 0`), `F` is twice
continuously differentiable on `[0, T)` and satisfies
`F''(t) + 2 F'(t) + d(t) (F'(t) + F(t)) = yzNonlinRHS n γ ρ u t`. -/
theorem yzFunctional_secondOrder_ode {n : ℕ} {γ μ lam ε T R : ℝ}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) :
    let F'' : ℝ → ℝ := fun t ↦
      yzNonlinRHS n γ ρ u t - 2 * yzFunctionalDeriv n ρ t -
        eulerDampingCoeff μ lam t * (yzFunctionalDeriv n ρ t + yzFunctional n ρ t)
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (yzFunctional n ρ) (yzFunctionalDeriv n ρ t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (yzFunctionalDeriv n ρ) (F'' t) (Ico 0 T) t) ∧
    ContinuousOn F'' (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, F'' t + 2 * yzFunctionalDeriv n ρ t +
      eulerDampingCoeff μ lam t * (yzFunctionalDeriv n ρ t + yzFunctional n ρ t) =
      yzNonlinRHS n γ ρ u t) := by
  intro F''
  have hsub_ode : ∀ T₀ ∈ Ioo 0 T,
      (∀ t ∈ Ico 0 T₀, HasDerivWithinAt (yzFunctional n ρ) (yzFunctionalDeriv n ρ t) (Ico 0 T₀) t) ∧
      (∀ t ∈ Ico 0 T₀, HasDerivWithinAt (yzFunctionalDeriv n ρ) (F'' t) (Ico 0 T₀) t) ∧
      ContinuousOn F'' (Icc 0 T₀) := fun T₀ hT₀ ↦ by
    obtain ⟨hF_c, hF'_c, hF_ftc, hF_d, hvan⟩ := yzFunctional_ftc_on_Icc hγ hμ hR hT₀ hsupp hsol
    obtain ⟨hTr_c, hPr_c⟩ := yzNonlinRHS_parts_continuousOn hT₀ hsol
      fun s hs x hx ↦ ⟨(hvan s hs x hx).1, (hvan s hs x hx).2.1⟩
    have hRHS_c : ContinuousOn (yzNonlinRHS n γ ρ u) (Icc 0 T₀) := hTr_c.add hPr_c
    have hd_c : ContinuousOn (eulerDampingCoeff μ lam) (Icc 0 T₀) := fun s hs ↦
      (hasDerivAt_eulerDampingCoeff μ lam (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hQ_c : ContinuousOn (fun s ↦ yzNonlinRHS n γ ρ u s -
        eulerDampingCoeff μ lam s * (yzFunctionalDeriv n ρ s + yzFunctional n ρ s)) (Icc 0 T₀) :=
      hRHS_c.sub (hd_c.mul (hF'_c.add hF_c))
    have hint : ∀ t ∈ Ico 0 T₀,
        yzFunctionalDeriv n ρ t = (yzFunctionalDeriv n ρ 0 + 2 * yzFunctional n ρ 0) -
          2 * yzFunctional n ρ t + ∫ s in (0 : ℝ)..t, (yzNonlinRHS n γ ρ u s -
            eulerDampingCoeff μ lam s * (yzFunctionalDeriv n ρ s + yzFunctional n ρ s)) := by
      intro t ht; rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · exact yzFunctional_integral_eq hγ hR hT₀ ⟨ht_pos, ht.2⟩ hsupp hsol hF_c hF'_c
          (hF_ftc t (Ico_subset_Icc_self ht)) hvan hTr_c hPr_c
    refine ⟨hF_d, fun t ht ↦ ?_,
      (hRHS_c.sub (continuousOn_const.mul hF'_c)).sub (hd_c.mul (hF'_c.add hF_c))⟩
    exact ((((hasDerivWithinAt_const t (Ico 0 T₀)
      (yzFunctionalDeriv n ρ 0 + 2 * yzFunctional n ρ 0)).sub
      ((hF_d t ht).const_mul 2)).add (hasDerivWithinAt_integral_Ico hQ_c ht)).congr
      (fun s hs ↦ hint s hs) (hint t ht)).congr_deriv (by simp only [F'']; ring)
  have hloc : ∀ t ∈ Ico 0 T, ∃ T₀ ∈ Ioo 0 T, t ∈ Ico 0 T₀ ∧ Ico 0 T₀ ∈ 𝓝[Ico 0 T] t :=
    fun t ht ↦ ⟨(t + T) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩,
      ⟨ht.1, by linarith [ht.2]⟩, by
        rw [show Ico 0 ((t + T) / 2) = Ico 0 T ∩ Iio ((t + T) / 2) by
          ext s; simp only [mem_Ico, mem_inter_iff, mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [ht.2]⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
        exact inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds (by linarith [ht.2]))⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ by dsimp only [F'']; ring⟩
  · obtain ⟨T₀, hT₀, ht₀, hmem⟩ := hloc t ht
    exact ((hsub_ode T₀ hT₀).1 t ht₀).mono_of_mem_nhdsWithin hmem
  · obtain ⟨T₀, hT₀, ht₀, hmem⟩ := hloc t ht
    exact ((hsub_ode T₀ hT₀).2.1 t ht₀).mono_of_mem_nhdsWithin hmem
  · obtain ⟨T₀, hT₀, ht₀, hmem⟩ := hloc t ht
    exact (((hsub_ode T₀ hT₀).2.2 t (Ico_subset_Icc_self ht₀)).mono
      Ico_subset_Icc_self).mono_of_mem_nhdsWithin hmem

/-- Positivity of the velocity-Hessian trace term yields
`∫ R(ρ(t, x) - 1) ψ(t, x) dx ≤ yzNonlinRHS n γ ρ u t` for every `t ∈ [0, T)`. -/
theorem integral_eulerPressureRem_le_yzNonlinRHS {n : ℕ} {γ A rhoBar μ lam ε T t : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u) (ht : t ∈ Ico 0 T) :
    ∫ x : EuclideanSpace ℝ (Fin n), eulerPressureRem γ (ρ t x - 1) * yzTestPsi n t x ≤
      yzNonlinRHS n γ ρ u t := by
  rw [yzNonlinRHS_def, le_add_iff_nonneg_left]
  exact integral_nonneg fun x ↦
    trace_outer_hessian_yzTestPsi_nonneg (hsol.2.2.2.1 t ht x).le t x (u t x)

end FunctionalODE

/-! ### 2. Shared Integrating-Multiplier Positivity and Integral Lower Bound -/

section MultiplierPositivity

/-- Positivity and integral lower bound for `F` via a positive `C¹` integrating multiplier `m`
solving `m' = d * m`: if `m > 0`, `m' = d * m` with `d ≥ 0`, `Rhs ≥ 0` is continuous on `[0, T)`,
`Rhs t ≤ F'' t + 2 * F' t + d t * (F' t + F t)` on `[0, T)`, `0 < F 0`, and `0 ≤ F' 0 + 2 * F 0`,
then `0 < F t` on `[0, T)` and the double-integral lower bound holds for every `t ∈ [0, T)`. -/
theorem multiplier_integral_lower_bound_and_pos {T : ℝ} (hT : 0 < T)
    {F F' F'' d m Rhs : ℝ → ℝ}
    (hF' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ico 0 T) t)
    (hF'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F' (F'' t) (Ico 0 T) t)
    (hF''_cont : ContinuousOn F'' (Ico 0 T))
    (hd_cont : ContinuousOn d (Ico 0 T)) (hd_nn : ∀ t ∈ Ico 0 T, 0 ≤ d t)
    (hm_pos : ∀ t ∈ Ico 0 T, 0 < m t)
    (hm' : ∀ t ∈ Ico 0 T, HasDerivWithinAt m (d t * m t) (Ico 0 T) t)
    (hRhs_cont : ContinuousOn Rhs (Ico 0 T)) (hRhs_nn : ∀ t ∈ Ico 0 T, 0 ≤ Rhs t)
    (hineq : ∀ t ∈ Ico 0 T, Rhs t ≤ F'' t + 2 * F' t + d t * (F' t + F t))
    (hF0 : 0 < F 0) (hF'0 : 0 ≤ F' 0 + 2 * F 0) :
    (∀ t ∈ Ico 0 T, 0 < F t) ∧
    ∀ t ∈ Ico 0 T,
      F 0 * Real.exp (-2 * t) +
        m 0 * (F' 0 + 2 * F 0) * Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (2 * s) / m s) +
        Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / m s) *
            (∫ r in (0 : ℝ)..s, m r * Rhs r)) ≤ F t := by
  have hFc : ContinuousOn F (Ico 0 T) := fun t ht ↦ (hF' t ht).continuousWithinAt
  have hF'c : ContinuousOn F' (Ico 0 T) := fun t ht ↦ (hF'' t ht).continuousWithinAt
  have hmc : ContinuousOn m (Ico 0 T) := fun t ht ↦ (hm' t ht).continuousWithinAt
  have hraw : ∀ t ∈ Ico 0 T,
      F 0 * Real.exp (-2 * t) + m 0 * (F' 0 + 2 * F 0) * Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (2 * s) / m s) +
        Real.exp (-2 * t) * (∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / m s) *
          (∫ r in (0 : ℝ)..s, d r * m r * F r)) +
        Real.exp (-2 * t) * (∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / m s) *
          (∫ r in (0 : ℝ)..s, m r * Rhs r)) ≤ F t := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hi : ∀ {b : ℝ} {g : ℝ → ℝ}, 0 ≤ b → ContinuousOn g (Icc 0 b) →
        IntervalIntegrable g volume 0 b := fun hb hg ↦ hg.intervalIntegrable_of_Icc hb
    have hdmF_c : ContinuousOn (fun r ↦ d r * m r * F r) (Icc 0 t) :=
      ((hd_cont.mono hsub).mul (hmc.mono hsub)).mul (hFc.mono hsub)
    have hmR_c : ContinuousOn (fun r ↦ m r * Rhs r) (Icc 0 t) :=
      (hmc.mono hsub).mul (hRhs_cont.mono hsub)
    have hF2_c : ContinuousOn (fun r ↦ F' r + 2 * F r) (Icc 0 t) :=
      (hF'c.mono hsub).add (continuousOn_const.mul (hFc.mono hsub))
    have hstep1 : ∀ s ∈ Icc 0 t, m 0 * (F' 0 + 2 * F 0) + (∫ r in (0 : ℝ)..s, d r * m r * F r) +
        (∫ r in (0 : ℝ)..s, m r * Rhs r) ≤ m s * (F' s + 2 * F s) := fun s hs ↦ by
      have hsub_s : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
      let g' := fun r ↦ d r * m r * (F' r + 2 * F r) + m r * (F'' r + 2 * F' r)
      have hg'_i : IntervalIntegrable g' volume 0 s := hi (g := g') hs.1
        ((((hd_cont.mono (hsub_s.trans hsub)).mul
          (hmc.mono (hsub_s.trans hsub))).mul (hF2_c.mono hsub_s)).add
          ((hmc.mono (hsub_s.trans hsub)).mul ((hF''_cont.mono (hsub_s.trans hsub)).add
            ((continuousOn_const (c := (2 : ℝ))).mul (hF'c.mono (hsub_s.trans hsub))))))
      have hftc : ∫ r in (0 : ℝ)..s, g' r = m s * (F' s + 2 * F s) - m 0 * (F' 0 + 2 * F 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          ((hmc.mono (hsub_s.trans hsub)).mul (hF2_c.mono hsub_s))
          (fun r hr ↦ by
            have hrT := hsub (hsub_s (Ioo_subset_Icc_self hr)); have hn := Ico_mem_nhds hr.1 hrT.2
            exact ((hm' r hrT).hasDerivAt hn).mul
              (((hF'' r hrT).hasDerivAt hn).add (((hF' r hrT).hasDerivAt hn).const_mul 2))) hg'_i
      have h1_i := hi hs.1 (hdmF_c.mono hsub_s); have h2_i := hi hs.1 (hmR_c.mono hsub_s)
      have hmono := intervalIntegral.integral_mono_on hs.1 (h1_i.add h2_i) hg'_i fun r hr ↦ by
        have hrT := hsub (hsub_s hr)
        have := mul_le_mul_of_nonneg_left (hineq r hrT) (hm_pos r hrT).le
        dsimp only [g']; linarith
      rw [intervalIntegral.integral_add h1_i h2_i, hftc] at hmono; linarith
    have he2_c : ContinuousOn (fun s ↦ Real.exp (2 * s)) (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hexp_c : ContinuousOn (fun s ↦ Real.exp (2 * s) / m s) (Icc 0 t) :=
      he2_c.div (hmc.mono hsub) fun s hs ↦ (hm_pos s (hsub hs)).ne'
    have hprim_c : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) →
        ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (Icc 0 t) := fun hg ↦ by
      simpa [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ))
        (b := t) (by rw [uIcc_of_le ht.1]; exact hg.integrableOn_Icc)
    have hA_i : IntervalIntegrable
        (fun s ↦ m 0 * (F' 0 + 2 * F 0) * (Real.exp (2 * s) / m s)) volume 0 t :=
      hi ht.1 (continuousOn_const.mul hexp_c)
    have hB_i : IntervalIntegrable
        (fun s ↦ (Real.exp (2 * s) / m s) * ∫ r in (0 : ℝ)..s, d r * m r * F r) volume 0 t :=
      hi ht.1 (hexp_c.mul (hprim_c hdmF_c))
    have hC_i : IntervalIntegrable
        (fun s ↦ (Real.exp (2 * s) / m s) * ∫ r in (0 : ℝ)..s, m r * Rhs r) volume 0 t :=
      hi ht.1 (hexp_c.mul (hprim_c hmR_c))
    have hE'_i : IntervalIntegrable (fun s ↦ Real.exp (2 * s) * (F' s + 2 * F s)) volume 0 t :=
      hi ht.1 (he2_c.mul hF2_c)
    have hftc2 : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (F' s + 2 * F s) =
        Real.exp (2 * t) * F t - F 0 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (he2_c.mul (hFc.mono hsub)) (fun s hs ↦ by
          have hsT := hsub (Ioo_subset_Icc_self hs)
          have hex : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * s)) s := by
            simpa [mul_comm] using (((hasDerivAt_id s).const_mul 2).congr_deriv (mul_one 2)).exp
          exact (hex.mul ((hF' s hsT).hasDerivAt (Ico_mem_nhds hs.1 hsT.2))).congr_deriv (by ring))
        hE'_i
    have hmono2 := intervalIntegral.integral_mono_on ht.1 ((hA_i.add hB_i).add hC_i) hE'_i
      fun s hs ↦ by
        have hmul := mul_le_mul_of_nonneg_left (hstep1 s hs)
          (div_nonneg (Real.exp_pos (2 * s)).le (hm_pos s (hsub hs)).le)
        have hcancel : (Real.exp (2 * s) / m s) * (m s * (F' s + 2 * F s)) =
            Real.exp (2 * s) * (F' s + 2 * F s) := by field_simp [(hm_pos s (hsub hs)).ne']
        rw [hcancel] at hmul
        linarith
    rw [intervalIntegral.integral_add (hA_i.add hB_i) hC_i, intervalIntegral.integral_add hA_i hB_i,
      intervalIntegral.integral_const_mul, hftc2] at hmono2
    have hmul := mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos (-2 * t)).le
    have hsc : Real.exp (-2 * t) * (Real.exp (2 * t) * F t - F 0) =
        F t - F 0 * Real.exp (-2 * t) := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add]; simp [mul_comm]
    rw [hsc] at hmul; linarith
  have hdbl_nn : ∀ {t : ℝ} (ht : t ∈ Ico 0 T) {g : ℝ → ℝ}, (∀ r ∈ Icc 0 t, 0 ≤ g r) →
      0 ≤ Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / m s) *
        ∫ r in (0 : ℝ)..s, g r := fun ht _ hg ↦
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (div_nonneg (Real.exp_pos _).le (hm_pos s ⟨hs.1, hs.2.trans_lt ht.2⟩).le)
        (intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hg r ⟨hr.1, hr.2.trans hs.2⟩))
  have hF_pos : ∀ t ∈ Ico 0 T, 0 < F t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hbad⟩ := hnot
    obtain ⟨t₀, ht₀, hpos, ht₀_eq⟩ :=
      exists_first_nonpos ht₁.1 (hFc.mono (Icc_subset_Ico_right ht₁.2)) hF0 hbad
    have ht₀T : t₀ ∈ Ico 0 T := ⟨ht₀.1.le, ht₀.2.trans_lt ht₁.2⟩
    have hT1 : 0 < F 0 * Real.exp (-2 * t₀) := mul_pos hF0 (Real.exp_pos _)
    have hT2 : 0 ≤ m 0 * (F' 0 + 2 * F 0) * Real.exp (-2 * t₀) *
        ∫ s in (0 : ℝ)..t₀, Real.exp (2 * s) / m s :=
      mul_nonneg (mul_nonneg (mul_nonneg (hm_pos 0 (left_mem_Ico.mpr hT)).le hF'0)
        (Real.exp_pos _).le) (intervalIntegral.integral_nonneg ht₀.1.le fun s hs ↦
          div_nonneg (Real.exp_pos _).le (hm_pos s ⟨hs.1, hs.2.trans_lt ht₀T.2⟩).le)
    have hT3 := hdbl_nn ht₀T (g := fun r ↦ d r * m r * F r) fun r hr ↦
      mul_nonneg (mul_nonneg (hd_nn r ⟨hr.1, hr.2.trans_lt ht₀T.2⟩)
        (hm_pos r ⟨hr.1, hr.2.trans_lt ht₀T.2⟩).le)
        (hr.2.eq_or_lt.elim (fun h ↦ h ▸ ht₀_eq.ge) fun h ↦ (hpos r ⟨hr.1, h⟩).le)
    have hT4 := hdbl_nn ht₀T (g := fun r ↦ m r * Rhs r) fun r hr ↦
      mul_nonneg (hm_pos r ⟨hr.1, hr.2.trans_lt ht₀T.2⟩).le
        (hRhs_nn r ⟨hr.1, hr.2.trans_lt ht₀T.2⟩)
    linarith [hraw t₀ ht₀T, ht₀_eq]
  refine ⟨hF_pos, fun t ht ↦ ?_⟩
  have hT3 := hdbl_nn ht (g := fun r ↦ d r * m r * F r) fun r hr ↦
    mul_nonneg (mul_nonneg (hd_nn r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (hm_pos r ⟨hr.1, hr.2.trans_lt ht.2⟩).le) (hF_pos r ⟨hr.1, hr.2.trans_lt ht.2⟩).le
  linarith [hraw t ht]

end MultiplierPositivity

/-! ### 3. Time-Halving Bridge to `ODE.liZhou_blowup_lifespan_le` -/

section LiZhouBridge

/-- Bridge from `c * (1 + t ^ 2) ^ (-(lam / 2)) * N (H t) ≤ H'' t + 2 * H' t` on `[0, T)` to
`ODE.liZhou_blowup_lifespan_le` via the time rescaling `I(τ) := H(τ / 2)`. -/
theorem liZhou_lifespan_le_of_damped_two {lam c α β : ℝ} {N : ℝ → ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hc : 0 < c) (hN : ODE.IsTwoPowerGrowth N α β) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0, ∀ H H' H'' : ℝ → ℝ,
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ico 0 T) t) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H' (H'' t) (Ico 0 T) t) →
      (∀ t ∈ Ico 0 T, c * (1 + t ^ 2) ^ (-(lam / 2)) * N (H t) ≤ H'' t + 2 * H' t) →
      H 0 = ε → 0 ≤ H' 0 →
      if lam < 1 then T ≤ C * ε ^ (-(α / (1 - lam))) else T ≤ Real.exp (C * ε ^ (-α)) := by
  obtain ⟨ε₀, hε₀, C, hC, hbound⟩ :=
    ODE.liZhou_blowup_lifespan_le hlam₀ hlam₁ (by positivity : 0 < c / 4) hN
  refine ⟨ε₀, hε₀, C, hC, fun ε hε T hT H H' H'' hH' hH'' hineq hH0 hH'0 ↦ ?_⟩
  have hH_pos : ∀ t ∈ Ico 0 T, 0 < H t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hbad⟩ := hnot
    obtain ⟨s, hs, hHp, hseq⟩ := exists_first_nonpos ht₁.1
      (fun t ht ↦ (hH' t ⟨ht.1, ht.2.trans_lt ht₁.2⟩).continuousWithinAt.mono
        (Icc_subset_Ico_right ht₁.2)) (hH0.symm ▸ hε.1) hbad
    have hsT : s < T := hs.2.trans_lt ht₁.2
    have hsub : Icc 0 s ⊆ Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hsT⟩
    have hsm : ∀ {g g' : ℝ → ℝ}, (∀ t ∈ Ico 0 T, HasDerivWithinAt g (g' t) (Ico 0 T) t) →
        (∀ t ∈ Ioo 0 s, 0 < g' t) → StrictMonoOn g (Icc 0 s) := fun hg hpos ↦
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 s)
        (fun t ht ↦ (hg t (hsub ht)).continuousWithinAt.mono hsub)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact ((hg t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
            (Ico_mem_nhds ht.1 (ht.2.trans hsT))).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hpos t ht)
    have hEm := hsm (g := fun t ↦ Real.exp (2 * t) * H' t)
      (fun t ht ↦ by
        have hex : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
          simpa [mul_comm] using (((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2)).exp
        exact (hex.hasDerivWithinAt.mul (hH'' t ht)).congr_deriv (by ring))
      fun t ht ↦ mul_pos (Real.exp_pos _) ((mul_pos (mul_pos hc
        (Real.rpow_pos_of_pos (by positivity) _))
        (hN.2.2.2.1 (H t) (hHp t ⟨ht.1.le, ht.2⟩)).1).trans_le
        (hineq t (hsub (Ioo_subset_Icc_self ht))))
    have hHm := hsm hH' fun t ht ↦ pos_of_mul_pos_right (lt_of_le_of_lt (by simp [hH'0])
      (hEm (left_mem_Icc.mpr hs.1.le) (Ioo_subset_Icc_self ht) ht.1)) (Real.exp_pos _).le
    linarith [hHm (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1, hseq, hH0, hε.1]
  have hmaps : MapsTo (fun τ : ℝ ↦ τ / 2) (Ico 0 (2 * T)) (Ico 0 T) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hhalf : ∀ τ : ℝ, HasDerivWithinAt (fun s : ℝ ↦ s / 2) (1 / 2) (Ico 0 (2 * T)) τ :=
    fun τ ↦ ((hasDerivAt_id τ).div_const 2).hasDerivWithinAt
  have h2T := hbound ε hε (2 * T) (by linarith) (fun τ ↦ H (τ / 2)) (fun τ ↦ (1 / 2) * H' (τ / 2))
    (fun τ ↦ (1 / 4) * H'' (τ / 2))
    (fun τ hτ ↦ ((hH' (τ / 2) (hmaps hτ)).comp τ (hhalf τ) hmaps).congr_deriv (by ring))
    (fun τ hτ ↦ (((hH'' (τ / 2) (hmaps hτ)).comp τ (hhalf τ) hmaps).const_mul (1 / 2)).congr_deriv
      (by ring))
    (fun τ hτ ↦ by
      have hpow : (1 + τ) ^ (-lam) ≤ (1 + (τ / 2) ^ 2) ^ (-(lam / 2)) := by
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + (τ / 2) ^ 2)
          (by nlinarith [hτ.1] : 1 + (τ / 2) ^ 2 ≤ (1 + τ) ^ 2) (by linarith : -(lam / 2) ≤ 0)
        rw [← Real.rpow_natCast (1 + τ) 2, ← Real.rpow_mul (by linarith [hτ.1])] at h2
        simpa [show (2 : ℝ) * -(lam / 2) = -lam by ring] using h2
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c / 4))
        (hN.2.2.2.1 _ (hH_pos (τ / 2) (hmaps hτ))).1.le
      have h2 := mul_le_mul_of_nonneg_left (hineq (τ / 2) (hmaps hτ))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith)
    (by simp [hH0]) (by linarith)
  split_ifs at h2T ⊢ <;> linarith

end LiZhouBridge

/-! ### 4. Smooth Compactly Supported Initial-Data Witness -/

section InitialDataWitness

/-- For every spatial dimension `n ≥ 1` and radius `R > 0`, there exist smooth compactly supported
initial perturbations `ρ₀, u₀ ∈ C_c^∞(ℝ^n)` supported in `closedBall 0 R` satisfying both initial
positivity conditions `0 < ∫ ρ₀ φ` and `0 < ∫ u₀ · ∇φ`. -/
theorem exists_datapositivity_bump {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ∃ (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ u₀ ∧
      (∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x) ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R / 2, R, by linarith, by linarith⟩
  let u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    ∑ i : Fin n, (b x * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) •
      EuclideanSpace.single i 1
  have hphi_inf : ContDiff ℝ ∞ (yzTestPhi n) := (contDiff_yzTestPhi n).of_le le_top
  have hphi_d : ∀ i : Fin n, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := fun i ↦
    (hphi_inf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsupp : ∀ x, R < ‖x‖ → b x = 0 ∧ u₀ x = 0 := fun x hx ↦ by
    have hb0 : b x = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)
    exact ⟨hb0, by simp [u₀, hb0]⟩
  have hρ_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), b x * yzTestPhi n x :=
    (b.continuous.mul hphi_inf.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦ by
        rw [(hsupp x (outside_closedBall_lt hx)).1, zero_mul])
      (fun x ↦ mul_nonneg (b.nonneg' x) (yzTestPhi_pos hn x).le)
      (x := 0) (by simp [b.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
        yzTestPhi_zero hn])
  let g := fun x : EuclideanSpace ℝ (Fin n) ↦
    b x * ∑ i : Fin n, (fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) ^ 2
  have hu_eq : (fun x ↦ ∑ i : Fin n,
        u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) = g := funext fun x ↦ by
    dsimp only [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : u₀ x i = b x * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1) := by
      simp [u₀, Finset.sum_apply, Pi.single_apply]
    rw [hc]; ring
  have hnz : ∃ x, g x ≠ 0 := by
    by_contra hall; push Not at hall
    have hgrad0 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2),
        fderiv ℝ (yzTestPhi n) y = 0 := fun y hy ↦ by
      have hsum0 : ∑ i : Fin n, (fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1)) ^ 2 = 0 := by
        simpa [g, b.one_of_mem_closedBall (ball_subset_closedBall hy)] using hall y
      have hc0 : ∀ i : Fin n, fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1) = 0 := fun i ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum0 i (Finset.mem_univ i))
      ext v
      have hv : (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [← hv, map_sum]; simp [hc0]
    have hev : fderiv ℝ (yzTestPhi n) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 0 :=
      eventually_of_mem (ball_mem_nhds 0 (half_pos hR)) hgrad0
    have hlap0 : Δ (yzTestPhi n) 0 = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (yzTestPhi n)
        (EuclideanSpace.basisFun (Fin n) ℝ)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [iteratedFDeriv_two_apply, hev.fderiv_eq, fderiv_zero]; simp
    linarith [congrFun (laplacian_yzTestPhi n) 0, yzTestPhi_zero hn]
  obtain ⟨x₀, hx₀⟩ := hnz
  refine ⟨b, u₀, b.contDiff,
    ContDiff.sum fun i _ ↦ (b.contDiff.mul (hphi_d i)).smul contDiff_const, hsupp, hρ_pos, ?_⟩
  rw [hu_eq]
  exact (b.continuous.mul (continuous_finsetSum _ fun i _ ↦
    (hphi_d i).continuous.pow 2)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦ by
      dsimp only [Pi.mul_apply]
      rw [(hsupp x (outside_closedBall_lt hx)).1, zero_mul])
    (fun x ↦ mul_nonneg (b.nonneg' x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hx₀

end InitialDataWitness

end Papers.arxiv_2211_11377

end
