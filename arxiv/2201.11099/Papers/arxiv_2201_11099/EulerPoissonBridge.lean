module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.CharacteristicFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reverse Bridge from Euler–Poisson (`\eqref{EP}`) to Polar Cold Plasma

Reverse bridge from classical radial Euler–Poisson solutions (`IsEulerPoissonSolOn` with
`k = 1, n₀ = 1` and `∇Φ = -radialField G`) to the polar cold-plasma PDE (`IsPolarColdPlasmaSolOn`),
along with initial-data extraction from radial vector fields (`radialField_eq_at_zero_on`) and a
consistency verification (`continuousOn_div_flux_of_contDiffOn_two`) for `C^2` radial profiles.

## Main declarations

* `radialField_eq_at_zero_on`: extracting pointwise initial profile equality
  `(F 0 r, G 0 r) = (F₀ r, G₀ r)` from radial vector-field equality on `EuclideanSpace ℝ (Fin d)`.
* `continuousOn_div_flux_of_contDiffOn_two`: verification that any `C^1` `F` and `C^2` `G` induce
  a jointly continuous mass-flux divergence `euclideanDiv (n t • radialField (F t)) x`.
* `polarSol_of_eulerPoissonSolOn_radial`: reverse Euler–Poisson bridge from `IsEulerPoissonSolOn` to
  `IsPolarColdPlasmaSolOn`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 1 (`\eqref{EP}`, `\eqref{n}`,
`\eqref{4}`, lines 196–198, 249–250) and Section 2 polar reduction (`\eqref{sys_pol1}`,
lines 287–300).

## Formalization Notes

None.
-/

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2201_11099

public noncomputable section

private def rayPt {d : ℕ} (hd : 1 ≤ d) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  r • EuclideanSpace.single ⟨0, by omega⟩ 1

private lemma norm_rayPt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) : ‖rayPt hd r‖ = r := by
  simp [rayPt, norm_smul, abs_of_nonneg hr]

/-- Extracts pointwise radial initial-data equality `F 0 r = F₀ r ∧ G 0 r = G₀ r` for all `r ≥ 0`
from equality of radial vector fields on `EuclideanSpace ℝ (Fin d)`. -/
theorem radialField_eq_at_zero_on {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} (h0_mem : (0 : ℝ) ∈ I)
    {F G : ℝ → ℝ → ℝ} {F₀ G₀ : ℝ → ℝ}
    (hF_c1 : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0))
    (hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hF₀ : ContinuousOn F₀ (Ici 0)) (hG₀ : ContinuousOn G₀ (Ici 0))
    (h0_sp : ∀ x : EuclideanSpace ℝ (Fin d),
      radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x) :
    ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := by
  have hpos : ∀ r > 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := fun r hr ↦ by
    let x := rayPt hd r
    have hc : ∀ {f g : ℝ → ℝ}, radialField f x = radialField g x → f r = g r := fun h ↦ by
      rw [radialField_def, radialField_def, norm_rayPt hd hr.le] at h
      have h' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩) h
      simp only [x, rayPt, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at h'
      exact mul_right_cancel₀ hr.ne' h'
    exact ⟨hc (h0_sp x).1, hc (h0_sp x).2⟩
  have ht0 : ∀ {f : ℝ → ℝ → ℝ} {f₀ : ℝ → ℝ},
      ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ Ici 0) → ContinuousOn f₀ (Ici 0) →
      (∀ y > 0, f 0 y = f₀ y) → f 0 0 = f₀ 0 := fun hf hf₀ heq ↦ by
    have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hc := (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦
      ⟨h0_mem, hr⟩).continuousOn
    exact tendsto_nhds_unique ((hc 0 le_rfl).mono Ioi_subset_Ici_self)
      (((hf₀ 0 le_rfl).mono Ioi_subset_Ici_self).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (heq y hy).symm))
  intro r hr; rcases hr.eq_or_lt with rfl | hr_pos
  · exact ⟨ht0 hF_c1 hF₀ fun y hy ↦ (hpos y hy).1, ht0 hG_c1 hG₀ fun y hy ↦ (hpos y hy).2⟩
  · exact hpos r hr_pos

private lemma hasDerivAt_mul_continuousAt_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s ↦ g s * s) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : slope (fun s ↦ g s * s) 0 =ᶠ[𝓝[≠] (0 : ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp [slope_def_field, hs]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma euclideanDiv_radialField_of_contDiff {d : ℕ} (hd : 1 ≤ d) {h : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hW : ContDiff ℝ 1 W)
    (hWeq : ∀ y : EuclideanSpace ℝ (Fin d), W y = h ‖y‖ • y) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt h (deriv h ρ) ρ ∧
      euclideanDiv W (rayPt hd ρ) = (d : ℝ) * h ρ + ρ * deriv h ρ := by
  let e₀ := rayPt hd 1; have he₀_norm : ‖e₀‖ = 1 := norm_rayPt hd zero_le_one
  let prj0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
  have hline : ContDiff ℝ 1 (fun u : ℝ ↦ (W (u • e₀)).ofLp ⟨0, by omega⟩) :=
    prj0.contDiff.comp (hW.comp (contDiff_id.smul contDiff_const))
  let φ : ℝ → ℝ := fun u ↦ (W (u • e₀)).ofLp ⟨0, by omega⟩
  have hφ_eq : ∀ u ≥ 0, φ u = u * h u := fun u hu ↦ by
    dsimp [φ]; rw [hWeq (u • e₀), norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hu]
    simp [e₀, rayPt]; ring
  have hφ_d : HasDerivAt φ (deriv φ ρ) ρ := (hline.differentiable one_ne_zero ρ).hasDerivAt
  have hh_eq : h =ᶠ[𝓝 ρ] fun u ↦ φ u / u := by
    filter_upwards [Ioi_mem_nhds hρ] with u hu
    rw [hφ_eq u hu.le, mul_div_cancel_left₀ _ hu.ne']
  have hh_diff : DifferentiableAt ℝ h ρ :=
    (hφ_d.fun_div (hasDerivAt_id' ρ) hρ.ne').differentiableAt.congr_of_eventuallyEq hh_eq
  have hh_d : HasDerivAt h (deriv h ρ) ρ := hh_diff.hasDerivAt
  have hφ_mul : deriv φ ρ = h ρ + ρ * deriv h ρ := by
    have h1 := ((hasDerivAt_id' ρ).fun_mul hh_d).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hρ) fun u hu ↦ hφ_eq u hu.le)
    rw [hφ_d.unique h1]; ring
  have hdiag : ∀ j : Fin d, (fderiv ℝ W (rayPt hd ρ) (EuclideanSpace.single j 1)).ofLp j =
      if j = ⟨0, by omega⟩ then h ρ + ρ * deriv h ρ else h ρ := fun j ↦ by
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj
      have hrp : rayPt hd ρ = ρ • e₀ := by simp [e₀, rayPt]
      have hc := (prj0.hasFDerivAt.comp (ρ • e₀)
        ((hW.differentiable one_ne_zero _).hasFDerivAt)).comp_hasDerivAt ρ
        ((hasDerivAt_id' ρ).smul_const e₀)
      change HasDerivAt φ _ ρ at hc
      have hev : deriv φ ρ = (fderiv ℝ W (ρ • e₀) ((1 : ℝ) • e₀)).ofLp ⟨0, by omega⟩ :=
        hφ_d.unique hc
      rw [hev] at hφ_mul; simpa [e₀, rayPt] using hφ_mul
    · let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ rayPt hd ρ + s • EuclideanSpace.single j 1
      have hγ_cont : ContinuousAt (fun s ↦ h ‖γ s‖) 0 := by
        have hγ0 : ‖γ 0‖ = ρ := by simp [γ, norm_rayPt hd hρ.le]
        have hγ_norm : ContinuousAt (fun s ↦ ‖γ s‖) 0 :=
          (continuous_norm.comp (by fun_prop : Continuous γ)).continuousAt
        exact hh_diff.continuousAt.comp_of_eq hγ_norm hγ0
      have hW_γ : HasDerivAt (fun s ↦ (W (γ s)).ofLp j) (h ρ) 0 := by
        have heq : (fun s ↦ (W (γ s)).ofLp j) = fun s ↦ h ‖γ s‖ * s := funext fun s ↦ by
          rw [hWeq (γ s)]; simp [γ, rayPt, hj]
        rw [heq]; simpa [γ, norm_rayPt hd hρ.le] using hasDerivAt_mul_continuousAt_zero hγ_cont
      let prj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hW_fd : HasDerivAt (fun s ↦ (W (γ s)).ofLp j)
          ((fderiv ℝ W (rayPt hd ρ) (EuclideanSpace.single j 1)).ofLp j) 0 := by
        have hγ0_eq : γ 0 = rayPt hd ρ := by simp [γ]
        have hγd : HasDerivAt γ (EuclideanSpace.single j 1) (0 : ℝ) := by
          simpa [γ] using (hasDerivAt_const (0 : ℝ) (rayPt hd ρ)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j 1))
        have hcomp := (prj.hasFDerivAt.comp (γ 0)
          ((hW.differentiable one_ne_zero _).hasFDerivAt)).comp_hasDerivAt (0 : ℝ) hγd
        exact hcomp.congr_deriv (by simp [prj, hγ0_eq])
      simp only [hj, ↓reduceIte]; exact hW_fd.unique hW_γ
  refine ⟨hh_d, ?_⟩; rw [euclideanDiv_def]; simp_rw [hdiag]
  have hsum : (∑ j : Fin d, if j = ⟨0, by omega⟩ then h ρ + ρ * deriv h ρ else h ρ) =
      (∑ j : Fin d, h ρ) + ∑ j : Fin d, if j = ⟨0, by omega⟩ then ρ * deriv h ρ else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq']; simp

private lemma continuous_euclideanDiv_of_contDiff {d : ℕ} {W : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} (hW : ContDiff ℝ 1 W) : Continuous (euclideanDiv W) := by
  rw [show euclideanDiv W = fun y ↦
      ∑ i : Fin d, (fderiv ℝ W y (EuclideanSpace.single i 1)).ofLp i from
    funext (euclideanDiv_def W)]
  have hcomp : ∀ i : Fin d, Continuous (fun y ↦
      (fderiv ℝ W y (EuclideanSpace.single i 1)).ofLp i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).continuous.comp (hW.continuous_fderiv one_ne_zero))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    convert (hcomp i).add ih using 1; ext y; simp [Finset.sum_insert hi]

private lemma derivWithin_time_eq_fderiv_bridge {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s ↦ H s r)
      (fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (1, 0)) I t ∧
      derivWithin (fun s ↦ H s r) I t =
        fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (1, 0) := by
  have hm : MapsTo (fun s : ℝ ↦ (s, r)) I (I ×ˢ Ici 0) := fun _ hs ↦ ⟨hs, hr⟩
  have hd := ((hH.differentiableOn one_ne_zero (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
    ).comp_hasDerivWithinAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r)).hasDerivWithinAt
      hm
  exact ⟨hd, hd.derivWithin (hI t ht)⟩

private lemma radialDensity_time_eq_polar_G {d : ℕ} (hd : 1 ≤ d) {t_star : WithTop ℝ}
    (ht_star : 0 < t_star) {F G : ℝ → ℝ → ℝ}
    {n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval t_star ×ˢ Ici 0))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (timeInterval t_star ×ˢ Ici 0))
    (hnt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (timeInterval t_star ×ˢ univ))
    (hep : IsEulerPoissonSolOn d 1 1 (timeInterval t_star) n Φ (fun t ↦ radialField (F t)))
    (hΦ : ∀ t ∈ timeInterval t_star, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x) :
    ∀ t ∈ timeInterval t_star, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) (timeInterval t_star) t +
        F t r * r * derivWithin (G t) (Ici 0) r = F t r - (d : ℝ) * F t r * G t r := by
  rcases (isEulerPoissonSolOn_def _ _ _ _ _ _ _).mp hep with
    ⟨hn_c, _, hflux_c1, _, hn_d, _, hΦ_lap⟩
  let I := timeInterval t_star
  let I₀ : Set ℝ := {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < t_star}
  have hI₀_open : IsOpen I₀ := by
    cases t_star with
    | top =>
      rw [show I₀ = Ioi (0 : ℝ) from (by ext t; simp [I₀])]
      exact isOpen_Ioi
    | coe T =>
      rw [show I₀ = Ioo (0 : ℝ) T from (by ext t; simp [I₀])]
      exact isOpen_Ioo
  have hI₀_sub : I₀ ⊆ I := fun _ ht ↦ (mem_timeInterval_iff _ _).mpr ⟨ht.1.le, ht.2⟩
  have hI_ud := uniqueDiffOn_timeInterval ht_star
  have hG_c1 : ∀ t ∈ I, ContDiffOn ℝ 1 (G t) (Ici 0) := fun t ht ↦
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩
  have hn_eq : ∀ t ∈ I, ∀ x, n t x = radialDensityProfile d (G t) ‖x‖ := fun t ht x ↦ by
    have h7 := hΦ_lap t ht x
    rw [euclideanLaplacian_def, show euclideanGrad (Φ t) = -radialField (G t) from
      funext (hΦ t ht), euclideanDiv_neg, euclideanDiv_radialField (hG_c1 t ht)] at h7
    rw [radialDensityProfile_def]; linarith
  let e₀ := rayPt hd 1
  have hpde_open : ∀ t ∈ I₀, ∀ r > 0,
      derivWithin (fun s ↦ G s r) I t + F t r * r * derivWithin (G t) (Ici 0) r =
        F t r - (d : ℝ) * F t r * G t r := fun t ht r hr ↦ by
    have htI : t ∈ I := hI₀_sub ht
    let g_fn : ℝ → ℝ → ℝ := fun s ρ ↦ ρ ^ (d - 1) * (1 - n s (ρ • e₀))
    let W : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun s y ↦ n s y • radialField (F s) y
    let g'_fn : ℝ → ℝ → ℝ := fun s ρ ↦ ρ ^ (d - 1) * euclideanDiv (W s) (ρ • e₀)
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (hI₀_open.mem_nhds ht)
    let δ := ε / 2; have hδ_pos : 0 < δ := half_pos hε
    let S_t : Set ℝ := Icc (t - δ) (t + δ)
    have hS_sub_I₀ : S_t ⊆ I₀ := fun s hs ↦ hε_sub (Metric.mem_ball.mpr (by
      dsimp [S_t, δ] at hs; rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hδ_pos]))
    have hg'_cont : ContinuousOn (Function.uncurry g'_fn) (S_t ×ˢ Icc 0 r) :=
      (continuousOn_snd.pow (d - 1)).mul (hnt_cont.comp
        (continuous_fst.prodMk (continuous_snd.smul continuous_const)).continuousOn
        fun _ hp ↦ ⟨hI₀_sub (hS_sub_I₀ hp.1), mem_univ _⟩)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg'_cont
    have hInt_d : HasDerivAt (fun s ↦ ∫ ρ in (0 : ℝ)..r, g_fn s ρ)
        (∫ ρ in (0 : ℝ)..r, g'_fn t ρ) t := by
      have hg_cont : ∀ s ∈ I, Continuous (g_fn s) := fun s hs ↦
        (continuous_pow (d - 1)).mul
          (continuous_const.sub ((hn_c s hs).comp (continuous_id.smul continuous_const)))
      have hg't_cont : Continuous (g'_fn t) :=
        (continuous_pow (d - 1)).mul ((continuous_euclideanDiv_of_contDiff
          (hflux_c1 t htI)).comp (continuous_id.smul continuous_const))
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (a := 0) (b := r) (Icc_mem_nhds (by linarith) (by linarith))
        (eventually_of_mem (hI₀_open.mem_nhds ht) fun s hs ↦
          (hg_cont s (hI₀_sub hs)).aestronglyMeasurable)
        ((hg_cont t htI).intervalIntegrable 0 r) hg't_cont.aestronglyMeasurable
        (Eventually.of_forall fun ρ hρ s hs ↦
          hC (s, ρ) ⟨hs, (uIoc_of_le hr.le ▸ hρ).1.le, (uIoc_of_le hr.le ▸ hρ).2⟩)
        (intervalIntegrable_const) (Eventually.of_forall fun ρ _ s hs ↦ ?_)).2
      have hsI₀ := hS_sub_I₀ hs
      have hnt_at : HasDerivAt (fun x ↦ n x (ρ • e₀)) (-euclideanDiv (W s) (ρ • e₀)) s :=
        (hn_d s (hI₀_sub hsI₀) (ρ • e₀)).hasDerivAt
          (mem_of_superset (hI₀_open.mem_nhds hsI₀) hI₀_sub)
      exact (((hasDerivAt_const s (1 : ℝ)).sub hnt_at).const_mul (ρ ^ (d - 1))).congr_deriv
        (by dsimp [g'_fn]; ring)
    have hg_id : ∀ s ∈ I₀, r ^ d * G s r = ∫ ρ in (0 : ℝ)..r, g_fn s ρ := fun s hs ↦ by
      have hsI : s ∈ I := hI₀_sub hs
      have hcont_powG : ContinuousOn (fun u ↦ u ^ d * G s u) (Icc 0 r) :=
        (continuousOn_pow d).mul ((hG_c1 s hsI).continuousOn.mono Icc_subset_Ici_self)
      have hfd : ∀ ρ ∈ Ioo 0 r, HasDerivAt (fun u ↦ u ^ d * G s u) (g_fn s ρ) ρ := fun ρ hρ ↦ by
        have hGd := ((hG_c1 s hsI).differentiableOn one_ne_zero ρ hρ.1.le).hasDerivWithinAt
        have hGd_at : HasDerivAt (G s) (derivWithin (G s) (Ici 0) ρ) ρ := by
          rw [← hGd.derivWithin (uniqueDiffOn_Ici 0 ρ hρ.1.le)]
          exact hGd.hasDerivAt (Ici_mem_nhds hρ.1)
        have hp_eq : ρ ^ d = ρ ^ (d - 1) * ρ := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        refine ((hasDerivAt_pow d ρ).mul hGd_at).congr_deriv ?_
        dsimp [g_fn]; rw [hn_eq s hsI (ρ • e₀), norm_smul, norm_rayPt hd zero_le_one,
          Real.norm_of_nonneg hρ.1.le, mul_one, radialDensityProfile_def, radialDivProfile_def,
          hp_eq]; ring
      have hg_cont : ContinuousOn (g_fn s) (uIcc 0 r) :=
        ((continuous_pow (d - 1)).mul (continuous_const.sub
          ((hn_c s hsI).comp (continuous_id.smul continuous_const)))).continuousOn
      have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right (uIcc_of_le hr.le ▸ hcont_powG)
        (fun ρ hρ ↦ (hfd ρ (by rwa [min_eq_left hr.le, max_eq_right hr.le] at hρ)).hasDerivWithinAt)
        hg_cont.intervalIntegrable
      rw [zero_pow (by omega : d ≠ 0), zero_mul, sub_zero] at heq; exact heq.symm
    have hLHS_d : HasDerivAt (fun s ↦ r ^ d * G s r)
        (r ^ d * derivWithin (fun s ↦ G s r) I t) t := by
      have hG_slice : ContDiffOn ℝ 1 (fun s ↦ G s r) I :=
        hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ h ↦ ⟨h, hr.le⟩
      have hGs := (hG_slice.differentiableOn one_ne_zero t htI).hasDerivWithinAt
      have hGd : HasDerivAt (fun s ↦ G s r) (derivWithin (fun s ↦ G s r) I t) t := by
        rw [← hGs.derivWithin (hI_ud t htI)]
        exact hGs.hasDerivAt (mem_of_superset (hI₀_open.mem_nhds ht) hI₀_sub)
      exact hGd.const_mul (r ^ d)
    have hW_c1 : ContDiff ℝ 1 (W t) := hflux_c1 t htI
    let h_fn : ℝ → ℝ := fun ρ ↦ radialDensityProfile d (G t) ρ * F t ρ
    have hWeq : ∀ y : EuclideanSpace ℝ (Fin d), W t y = h_fn ‖y‖ • y := fun y ↦ by
      dsimp [W, h_fn]; rw [hn_eq t htI y, radialField_def, smul_smul]
    have hF_c1 : ContDiffOn ℝ 1 (F t) (Ici 0) :=
      hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨htI, hρ⟩
    have h_cont : ContinuousOn h_fn (Ici 0) := by
      have h_eq : EqOn h_fn (fun ρ ↦ n t (ρ • e₀) * F t ρ) (Ici 0) := fun ρ hρ ↦ by
        dsimp [h_fn]; rw [hn_eq t htI (ρ • e₀), norm_smul, norm_rayPt hd zero_le_one,
          Real.norm_of_nonneg hρ, mul_one]
      have h_c : ContinuousOn (fun ρ ↦ n t (ρ • e₀) * F t ρ) (Ici 0) :=
        ((hn_c t htI).comp (continuous_id.smul continuous_const)).continuousOn.mul
          hF_c1.continuousOn
      exact h_c.congr h_eq
    have hdiv_cont : Continuous (g'_fn t) :=
      (continuous_pow (d - 1)).mul ((continuous_euclideanDiv_of_contDiff hW_c1).comp
        (continuous_id.smul continuous_const))
    have h_ftc : ∫ ρ in (0 : ℝ)..r, g'_fn t ρ = r ^ d * h_fn r := by
      have hderiv : ∀ ρ ∈ Ioo 0 r,
          HasDerivAt (fun u ↦ u ^ d * h_fn u) (g'_fn t ρ) ρ := fun ρ hρ ↦ by
        obtain ⟨hh_d, hdiv_eq⟩ := euclideanDiv_radialField_of_contDiff hd hW_c1 hWeq hρ.1
        have hrp : rayPt hd ρ = ρ • e₀ := by simp [e₀, rayPt]
        have hp_eq : ρ ^ d = ρ ^ (d - 1) * ρ := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        rw [hrp] at hdiv_eq
        refine ((hasDerivAt_pow d ρ).mul hh_d).congr_deriv ?_
        dsimp [g'_fn]; rw [hdiv_eq, hp_eq]; ring
      have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (uIcc_of_le hr.le ▸ ((continuousOn_pow d).mul (h_cont.mono Icc_subset_Ici_self)))
        (fun ρ hρ ↦ (hderiv ρ (by
          rwa [min_eq_left hr.le, max_eq_right hr.le] at hρ)).hasDerivWithinAt)
        (hdiv_cont.intervalIntegrable 0 r)
      rw [zero_pow (by omega : d ≠ 0), zero_mul, sub_zero] at heq; exact heq
    have h_deriv_eq := hLHS_d.unique (hInt_d.congr_of_eventuallyEq
      (Eventually.mono (hI₀_open.mem_nhds ht) fun s hs ↦ hg_id s hs))
    rw [h_ftc] at h_deriv_eq
    have h_cancel := mul_left_cancel₀ (pow_pos hr d).ne' h_deriv_eq
    dsimp [h_fn] at h_cancel; rw [radialDensityProfile_def, radialDivProfile_def] at h_cancel
    linarith
  have hS_ud : UniqueDiffOn ℝ (I ×ˢ Ici (0 : ℝ)) := hI_ud.prod (uniqueDiffOn_Ici 0)
  have hLHS_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      derivWithin (fun s ↦ G s p.2) I p.1 + F p.1 p.2 * p.2 * derivWithin (G p.1) (Ici 0) p.2)
      (I ×ˢ Ici 0) := by
    have hfd := hG.continuousOn_fderivWithin hS_ud le_rfl
    have hGt_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry G) (I ×ˢ Ici 0) p (1, 0))
        (I ×ˢ Ici 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hfd
    have hGr_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry G) (I ×ˢ Ici 0) p (0, 1))
        (I ×ˢ Ici 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd
    refine (hGt_c.congr fun p hp ↦ (derivWithin_time_eq_fderiv_bridge hI_ud hG hp.1 hp.2).2).add
      ((hF.continuousOn.mul continuousOn_snd).mul
        (hGr_c.congr fun p hp ↦ (derivWithin_rad_eq_fderiv hG hp.1 hp.2).2))
  have hRHS_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2 - (d : ℝ) * F p.1 p.2 * G p.1 p.2)
      (I ×ˢ Ici 0) :=
    hF.continuousOn.sub ((continuousOn_const.mul hF.continuousOn).mul hG.continuousOn)
  have hpde_I0 : ∀ t ∈ I₀, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) I t + F t r * r * derivWithin (G t) (Ici 0) r =
        F t r - (d : ℝ) * F t r * G t r := fun t ht r hr ↦ by
    rcases hr.eq_or_lt with rfl | hr_pos
    · have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hL := (hLHS_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hρ ↦ ⟨hI₀_sub ht, hρ⟩) 0 le_rfl).mono Ioi_subset_Ici_self
      have hR := (hRHS_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hρ ↦ ⟨hI₀_sub ht, hρ⟩) 0 le_rfl).mono Ioi_subset_Ici_self
      exact tendsto_nhds_unique hL (hR.congr' (eventually_nhdsWithin_of_forall fun ρ hρ ↦
        (hpde_open t ht ρ hρ).symm))
    · exact hpde_open t ht r hr_pos
  intro t ht r hr
  rcases ((mem_timeInterval_iff t_star t).mp ht).1.eq_or_lt with ht0_eq | ht_pos
  · have hI₀_mem : I₀ ∈ 𝓝[>] (0 : ℝ) := by
      cases t_star with
      | top =>
        rw [show I₀ = Ioi (0 : ℝ) from (by ext t; simp [I₀])]
        exact self_mem_nhdsWithin
      | coe T =>
        rw [show I₀ = Ioi (0 : ℝ) ∩ Iio T from (by ext t; simp [I₀])]
        exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (WithTop.coe_lt_coe.mp ht_star))
    have hsub_mem : I ∈ 𝓝[>] (0 : ℝ) := mem_of_superset hI₀_mem hI₀_sub
    have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hm : MapsTo (fun s : ℝ ↦ (s, r)) I (I ×ˢ Ici 0) := fun _ hs ↦ ⟨hs, hr⟩
    have hL := (hLHS_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      hm 0 (zero_mem_timeInterval ht_star)).mono_left (nhdsWithin_le_of_mem hsub_mem)
    have hR := (hRHS_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      hm 0 (zero_mem_timeInterval ht_star)).mono_left (nhdsWithin_le_of_mem hsub_mem)
    rw [← ht0_eq]
    exact tendsto_nhds_unique hL (hR.congr' (eventually_of_mem hI₀_mem fun s hs ↦
      (hpde_I0 s hs r hr).symm))
  · exact hpde_I0 t ⟨ht_pos, ((mem_timeInterval_iff t_star t).mp ht).2⟩ r hr

/-- Consistency check for `radialDensity_time_eq_polar_G`: any `C¹` `F` and `C²` `G` induce a
jointly continuous mass-flux divergence `euclideanDiv (n t • radialField (F t)) x`. -/
theorem continuousOn_div_flux_of_contDiffOn_two {d : ℕ} {t_star : WithTop ℝ}
    (ht_star : 0 < t_star) {F G : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval t_star ×ˢ Ici 0))
    (hG2 : ContDiffOn ℝ 2 (Function.uncurry G) (timeInterval t_star ×ˢ Ici 0)) :
    let I := timeInterval t_star
    let n := fun t (x : EuclideanSpace ℝ (Fin d)) ↦ 1 - euclideanDiv (radialField (G t)) x
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (I ×ˢ univ) := by
  intro I n
  have hS_ud : UniqueDiffOn ℝ (I ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_timeInterval ht_star).prod (uniqueDiffOn_Ici 0)
  have hG1 : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0) := hG2.of_le one_le_two
  have hGr_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ derivWithin (G p.1) (Ici 0) p.2)
      (I ×ˢ Ici 0) := by
    have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry G) (I ×ˢ Ici 0))
        (I ×ˢ Ici 0) :=
      hG2.fderivWithin hS_ud (m := 1) le_rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd).congr
      fun p hp ↦ (derivWithin_rad_eq_fderiv hG1 hp.1 hp.2).2
  let h : ℝ → ℝ → ℝ := fun t r ↦ radialDensityProfile d (G t) r * F t r
  have hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (I ×ˢ Ici 0) := by
    have heq : Function.uncurry h = fun p : ℝ × ℝ ↦
        (1 - ((d : ℝ) * G p.1 p.2 + p.2 * derivWithin (G p.1) (Ici 0) p.2)) * F p.1 p.2 :=
      funext fun p ↦ by
        dsimp [h, Function.uncurry]; rw [radialDensityProfile_def, radialDivProfile_def]
    rw [heq]
    exact (contDiffOn_const.sub ((contDiffOn_const.mul hG1).add
      (contDiffOn_snd.mul hGr_c1))).mul hF
  have hh_slice : ∀ t ∈ I, ContDiffOn ℝ 1 (h t) (Ici 0) := fun t ht ↦
    hh_c1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩
  have hdiv_eq : ∀ t ∈ I, ∀ y : EuclideanSpace ℝ (Fin d),
      euclideanDiv (fun z ↦ n t z • radialField (F t) z) y =
        (d : ℝ) * h t ‖y‖ +
          ‖y‖ * fderivWithin ℝ (Function.uncurry h) (I ×ˢ Ici 0) (t, ‖y‖) (0, 1) := by
    intro t ht y
    have hGt_c1 : ContDiffOn ℝ 1 (G t) (Ici 0) :=
      hG1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩
    have hW_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ n t z • radialField (F t) z) =
        radialField (h t) := funext fun z ↦ by
      dsimp [n, h]
      rw [radialField_def, radialField_def, euclideanDiv_radialField hGt_c1,
        radialDensityProfile_def, smul_smul]
    rw [hW_eq, euclideanDiv_radialField (hh_slice t ht), radialDivProfile_def,
      (derivWithin_rad_eq_fderiv hh_c1 ht (norm_nonneg y)).2]
  have hmap : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, ‖p.2‖)) (I ×ˢ univ)
      (I ×ˢ Ici 0) := fun p hp ↦ ⟨hp.1, norm_nonneg p.2⟩
  have hc_map : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, ‖p.2‖)) :=
    continuous_fst.prodMk (continuous_norm.comp continuous_snd)
  have hcont_rhs : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * h p.1 ‖p.2‖ +
        ‖p.2‖ * fderivWithin ℝ (Function.uncurry h) (I ×ˢ Ici 0) (p.1, ‖p.2‖) (0, 1))
      (I ×ˢ univ) :=
    (continuousOn_const.mul (hh_c1.continuousOn.comp hc_map.continuousOn hmap)).add
      ((continuous_norm.comp continuous_snd).continuousOn.mul
        (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          (hh_c1.continuousOn_fderivWithin hS_ud le_rfl)).comp hc_map.continuousOn hmap))
  exact hcont_rhs.congr fun p hp ↦ hdiv_eq p.1 hp.1 p.2

/-- **Reverse Euler–Poisson bridge**: any radial solution `(n, Φ, V)` (`V = radialField F`,
`∇Φ = -radialField G`) of `IsEulerPoissonSolOn d 1 1` on `timeInterval t_star` with `d ≥ 1`,
`F, G ∈ C¹`, and jointly continuous mass-flux divergence `div(n V)` yields a `C¹` polar solution
`IsPolarColdPlasmaSolOn d (timeInterval t_star) F G`. -/
theorem polarSol_of_eulerPoissonSolOn_radial {d : ℕ} (hd : 1 ≤ d) {t_star : WithTop ℝ}
    (ht_star : 0 < t_star) {F G : ℝ → ℝ → ℝ} {n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval t_star ×ˢ Ici 0))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (timeInterval t_star ×ˢ Ici 0))
    (hnt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (timeInterval t_star ×ˢ univ))
    (hep : IsEulerPoissonSolOn d 1 1 (timeInterval t_star) n Φ (fun t ↦ radialField (F t)))
    (hΦ : ∀ t ∈ timeInterval t_star, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x) :
    IsPolarColdPlasmaSolOn d (timeInterval t_star) F G := by
  let I := timeInterval t_star; have hI_ud := uniqueDiffOn_timeInterval ht_star
  rcases (isEulerPoissonSolOn_def _ _ _ _ _ _ _).mp hep with ⟨_, _, _, _, _, hV_d, _⟩
  have hG_pde := radialDensity_time_eq_polar_G hd ht_star hF hG hnt_cont hep hΦ
  have hF_pde : ∀ t ∈ I, ∀ r ≥ 0,
      derivWithin (fun s ↦ F s r) I t + F t r * r * derivWithin (F t) (Ici 0) r =
        -F t r ^ 2 - G t r := fun t ht r hr ↦ by
    have hF_c1 : ContDiffOn ℝ 1 (F t) (Ici 0) :=
      hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩
    have hFt_cont : ContinuousOn (fun ρ ↦
        derivWithin (fun s ↦ F s ρ) I t + F t ρ * ρ * derivWithin (F t) (Ici 0) ρ) (Ici 0) := by
      have hm : MapsTo (fun ρ : ℝ ↦ (t, ρ)) (Ici 0) (I ×ˢ Ici 0) := fun _ hρ ↦ ⟨ht, hρ⟩
      have hfd : ContinuousOn
          (fun ρ ↦ fderivWithin ℝ (Function.uncurry F) (I ×ˢ Ici 0) (t, ρ) (1, 0)) (Ici 0) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
          ((hF.continuousOn_fderivWithin (hI_ud.prod (uniqueDiffOn_Ici 0)) le_rfl).comp
            (continuous_const.prodMk continuous_id).continuousOn hm)
      exact (hfd.congr fun ρ hρ ↦ (derivWithin_time_eq_fderiv_bridge hI_ud hF ht hρ).2).add
        ((hF_c1.continuousOn.mul continuousOn_id).mul
          (hF_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl))
    have hFrhs_cont : ContinuousOn (fun ρ ↦ -F t ρ ^ 2 - G t ρ) (Ici 0) :=
      ((hF_c1.continuousOn.pow 2).neg).sub
        (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩).continuousOn
    have hpos : ∀ ρ > 0, derivWithin (fun s ↦ F s ρ) I t +
        F t ρ * ρ * derivWithin (F t) (Ici 0) ρ = -F t ρ ^ 2 - G t ρ := fun ρ hρ ↦ by
      let x := rayPt hd ρ
      have h6 := hV_d t ht x
      rw [one_smul, hΦ t ht x, convectiveDeriv_radialField hF_c1, radialField_def,
        norm_rayPt hd hρ.le] at h6
      have hLHS : HasDerivWithinAt (fun s ↦ radialField (F s) x)
          (derivWithin (fun s ↦ F s ρ) I t • x) I t := by
        have ht_d := (derivWithin_time_eq_fderiv_bridge hI_ud hF ht hρ.le).1
        rw [← (derivWithin_time_eq_fderiv_bridge hI_ud hF ht hρ.le).2] at ht_d
        simpa [x, radialField_def, norm_rayPt hd hρ.le] using ht_d.smul_const x
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩)
        ((hLHS.derivWithin (hI_ud t ht)).symm.trans (h6.derivWithin (hI_ud t ht)))
      simp only [x, rayPt, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith [mul_right_cancel₀ hρ.ne' (by linarith :
        derivWithin (fun s ↦ F s ρ) I t * ρ = (-F t ρ ^ 2 - G t ρ -
          F t ρ * ρ * derivWithin (F t) (Ici 0) ρ) * ρ)]
    rcases hr.eq_or_lt with rfl | hr_pos
    · have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique ((hFt_cont 0 le_rfl).mono Ioi_subset_Ici_self)
        (((hFrhs_cont 0 le_rfl).mono Ioi_subset_Ici_self).congr'
          (eventually_nhdsWithin_of_forall fun ρ hρ ↦ (hpos ρ hρ).symm))
    · exact hpos r hr_pos
  exact (isPolarColdPlasmaSolOn_def d I F G).mpr ⟨hF, hG, hG_pde, hF_pde⟩

end

end Papers.arxiv_2201_11099
