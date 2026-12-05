module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.SystemDefs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2203_10911.CapacityBounds
import Papers.arxiv_2203_10911.TailVanishing
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nonexistence of Nontrivial Weak Solutions for Coupled Evolution Systems

This module establishes the global nonexistence theorem for coupled higher-order nonlocal
evolution systems (`∂_t^k u + (-Δ)^m u ≥ (K * |v|^p) |v|^q`,
`∂_t^k v + (-Δ)^m v ≥ (L * |u|^n) |u|^s` on `ℝ^N × (0, ∞)`) from R. Filippucci and M. Ghergu,
*Higher order evolution inequalities with nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`), together with an intended-domain
joint non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2203.10911».thmainsystem_nonexistence_fst`: nonexistence of nontrivial weak
  solutions under the first asymmetric scaling condition (`\eqref{Ksup1}`).
- `Papers.«arxiv-2203.10911».thmainsystem_nonexistence`: main nonexistence theorem for coupled
  evolution systems under either scaling condition (`\eqref{Ksup1}` or `\eqref{Ksup2}`).
- `Papers.«arxiv-2203.10911».thmainsystem_nonexistence_witness`: concrete joint non-vacuity witness
  on `ℝ^3 × (0, ∞)` with `m = 1`, `k = 2`, `p = n = 1`, `q = s = 3 / 2`, and singular Riesz
  potentials `K(r) = L(r) = r ^ (-(1 / 2))`.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

- First `limsup` branch `\eqref{Ksup1}` of Theorem 2 (`\label{thmainsystem}`, lines 360–375;
  proof lines 824–952): `Papers.«arxiv-2203.10911».thmainsystem_nonexistence_fst`.
- Full Theorem 2 (`\label{thmainsystem}`, lines 360–375):
  `Papers.«arxiv-2203.10911».thmainsystem_nonexistence`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10911

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Distributions Topology

/-! ### 1. Measurability, Continuity, and Initial-Data Positivity -/

section Helpers

private lemma ae_swap_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {P : α × β → Prop} (hP : ∀ᵐ pt ∂(μ.prod ν), P pt) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hP)

private lemma prod_restrict_univ_Ioi {N : ℕ} :
    ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume).restrict
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private lemma contDiff_comp_norm_div' {N : ℕ} {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ ϱ (‖x‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ R with hx | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact ((isStandardRadialCutoff_iff ϱ).mp hϱ).2.2.2.1 (‖y‖ / R)
      ⟨by linarith [div_nonneg (norm_nonneg y) hR.le],
        (div_lt_one hR).mpr (mem_ball_zero_iff.mp hy)⟩
  · exact ((isStandardRadialCutoff_iff ϱ).mp hϱ).1.contDiffAt.comp x
      ((contDiffAt_norm ℝ (norm_pos_iff.mp (hR.trans_le hx))).div_const R)

private lemma continuous_iteratedDeriv_scaledSpaceTimeTest' {N k κ : ℕ} (hκ : 1 ≤ κ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R) :
    Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, s)) pt.2) := by
  have hϱ_cd := ((isStandardRadialCutoff_iff ϱ).mp hϱ).1
  have h1 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (‖pt.1‖ / R)) ^ κ) :=
    ((hϱ_cd.continuous.comp (continuous_norm.div_const R)).pow κ).comp continuous_fst
  have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ (ϱ (s / R ^ γ)) ^ κ) :=
    (hϱ_cd.comp (contDiff_id.div_const (R ^ γ))).pow κ
  have h2 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedDeriv k (fun s ↦ (ϱ (s / R ^ γ)) ^ κ) pt.2) :=
    (hcd.continuous_iteratedDeriv k (by simp)).comp continuous_snd
  refine (h1.mul h2).congr fun pt ↦ ?_
  rw [show (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, s)) =
      fun s ↦ (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (s / R ^ γ)) ^ κ from
    funext fun s ↦ scaledSpaceTimeTest_apply ϱ hϱ κ hκ R γ hR (pt.1, s)]
  rw [iteratedDeriv_const_mul_field]
  rfl

private lemma continuous_iteratedLaplacian_scaledSpaceTimeTest' {N m κ : ℕ} (hκ : 1 ≤ κ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R) :
    Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      InnerProductSpace.iteratedLaplacian m
        (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) pt.1) := by
  let η : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (ϱ (‖y‖ / R)) ^ κ
  have hη_cd : ContDiff ℝ ∞ η := (contDiff_comp_norm_div' hϱ hR).pow κ
  have hle : (0 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    rw [zero_add, ← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  have hlap_cd : ContDiff ℝ (0 : ℕ∞) (InnerProductSpace.iteratedLaplacian m η) :=
    hη_cd.iteratedLaplacian hle
  have h1 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (pt.2 / R ^ γ)) ^ κ) :=
    (((isStandardRadialCutoff_iff ϱ).mp hϱ).1.pow κ).continuous.comp
      (continuous_snd.div_const _)
  have h2 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      InnerProductSpace.iteratedLaplacian m η pt.1) :=
    hlap_cd.continuous.comp continuous_fst
  refine (h1.mul h2).congr fun pt ↦ ?_
  have hfun : (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) =
      (ϱ (pt.2 / R ^ γ)) ^ κ • η := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, scaledSpaceTimeTest_apply, mul_comm]
  have hcd : ContDiffAt ℝ (2 * m : ℕ) η pt.1 :=
    hη_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hfun, (InnerProductSpace.iteratedLaplacian_smul_nhds _ hcd).eq_of_nhds]
  rfl

private lemma exists_radius_init_integral_nonneg {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : (0 ≤ᵐ[volume] f) ∨ (Integrable f volume ∧ 0 < ∫ x, f x))
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {κ : ℕ} (hκ : 1 ≤ κ) (γ : ℝ) :
    ∃ R₀ > (1 : ℝ), ∀ (R : ℝ), R₀ ≤ R → ∀ (hR : 0 < R),
      0 ≤ ∫ x, f x * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0) := by
  rcases hf with hf_ae | ⟨hf_int, hf_pos⟩
  · refine ⟨2, by norm_num, fun R _ hR ↦ integral_nonneg_of_ae ?_⟩
    filter_upwards [hf_ae] with x hx
    exact mul_nonneg hx (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, 0))
  · let g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun R x ↦
      if hR : 0 < R then f x * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0) else 0
    have hg_meas : ∀ᶠ R in atTop, AEStronglyMeasurable (g R) volume := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0)) :=
        (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR).continuous.comp
          (continuous_id.prodMk continuous_const)
      have hprod := hf_int.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable
      exact hprod.congr (Eventually.of_forall fun x ↦ by simp [g, hR])
    have hg_bound : ∀ᶠ R in atTop, ∀ᵐ x ∂volume, ‖g R x‖ ≤ ‖f x‖ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine Eventually.of_forall fun x ↦ ?_
      simp only [g, hR, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
      have hφ_abs : |scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0)| ≤ 1 := by
        rw [abs_of_nonneg (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, 0))]
        exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ R γ hR (x, 0)
      exact mul_le_of_le_one_right (abs_nonneg _) hφ_abs
    have hg_lim : ∀ᵐ x ∂volume, Tendsto (fun R ↦ g R x) atTop (𝓝 (f x)) := by
      refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 ‖x‖)] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hx_lt : ‖x‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
      have ht_lt : |(0 : ℝ)| < R ^ γ := by
        rw [abs_zero]
        exact Real.rpow_pos_of_pos hR_pos γ
      simp only [g, hR_pos, ↓reduceDIte,
        scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ R γ hR_pos hx_lt ht_lt, mul_one]
    have htend : Tendsto (fun R ↦ ∫ x, g R x) atTop (𝓝 (∫ x, f x)) :=
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖) hg_meas hg_bound
        hf_int.norm hg_lim
    have hev_pos : ∀ᶠ R in atTop, 0 < ∫ x, g R x := (tendsto_order.1 htend).1 0 hf_pos
    rw [eventually_atTop] at hev_pos
    obtain ⟨R₁, hR₁⟩ := hev_pos
    refine ⟨max 2 R₁, by linarith [le_max_left (2 : ℝ) R₁], fun R hR hR_pos ↦ ?_⟩
    have h0 : 0 < ∫ x, g R x := hR₁ R ((le_max_right (2 : ℝ) R₁).trans hR)
    simpa [g, hR_pos] using h0.le

end Helpers

/-! ### 2. Localized Mass Integrability and Component Bounds -/

section ComponentBounds

private lemma scaledSpaceTimeTest_le_of_large {N κ : ℕ} (hκ : 1 ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {R R' γ : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hx_lt : 2 * R < R') (ht_lt : 2 * R ^ γ < R' ^ γ)
    (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt ≤
      scaledSpaceTimeTest ϱ hϱ κ hκ R' γ hR' pt := by
  by_cases hx : 2 * R < ‖pt.1‖
  · rw [scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx pt.2]
    exact scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R' γ hR' pt
  · by_cases ht : 2 * R ^ γ < |pt.2|
    · rw [scaledSpaceTimeTest_eq_zero_of_abs_gt ϱ hϱ κ hκ R γ hR pt.1 ht]
      exact scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R' γ hR' pt
    · have h1 : ‖pt.1‖ < R' := lt_of_le_of_lt (not_lt.mp hx) hx_lt
      have h2 : |pt.2| < R' ^ γ := lt_of_le_of_lt (not_lt.mp ht) ht_lt
      rw [scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ R' γ hR' h1 h2]
      exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ R γ hR pt

private lemma localizedMass_integrability_all_radii {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {K : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K)
    {R₀ : ℝ} (hR₀1 : 1 < R₀) (hR₀ : ∀ R > R₀, sInf (K '' Set.Ioo 0 R) = K R)
    {κ : ℕ} (hκ : 1 ≤ κ) {γ : ℝ} (hγ : 0 < γ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hloc : LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hae : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume) :
    (∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun t ↦
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (p + q) t) ^ 2)
        (Set.Ioo 0 (2 * R ^ γ)) volume) ∧
    (∀ (R : ℝ) (hR : 0 < R),
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          |u (x, t)| ^ ((p + q) / 2) *
            scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) volume) := by
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hu_loc.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have hu_prod : AEStronglyMeasurable u (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rwa [← prod_restrict_univ_Ioi]
  have h_all : ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun t ↦
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (p + q) t) ^ 2)
        (Set.Ioo 0 (2 * R ^ γ)) volume ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          |u (x, t)| ^ ((p + q) / 2) *
            scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) volume) := by
    intro R hR
    by_cases hRR₀ : R₀ ≤ R
    · obtain ⟨hpt, hmass, _⟩ := lemma_lk_general hN hp hq hK hR₀1 hR₀ hRR₀ hκ hϱ
        hu_meas hloc hae
      exact ⟨hmass, hpt.mono fun _ ht ↦ ht.1⟩
    · let R' : ℝ := max R₀ (max (2 * R + 1) ((2 : ℝ) ^ (1 / γ) * R + 1))
      have hR'R₀ : R₀ ≤ R' := le_max_left _ _
      have hR'pos : 0 < R' := lt_of_lt_of_le (zero_lt_one.trans hR₀1) hR'R₀
      have hx_lt : 2 * R < R' :=
        lt_of_lt_of_le (lt_add_one (2 * R)) ((le_max_left _ _).trans (le_max_right _ _))
      have hpow_lt : (2 : ℝ) ^ (1 / γ) * R < R' :=
        lt_of_lt_of_le (lt_add_one ((2 : ℝ) ^ (1 / γ) * R))
          ((le_max_right _ _).trans (le_max_right _ _))
      have ht_lt : 2 * R ^ γ < R' ^ γ := by
        have hbase_nn : 0 ≤ (2 : ℝ) ^ (1 / γ) * R :=
          mul_nonneg (Real.rpow_nonneg zero_le_two _) hR.le
        have h1 : ((2 : ℝ) ^ (1 / γ) * R) ^ γ < R' ^ γ :=
          Real.rpow_lt_rpow hbase_nn hpow_lt hγ
        have h2 : ((2 : ℝ) ^ (1 / γ) * R) ^ γ = 2 * R ^ γ := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hR.le, ← Real.rpow_mul zero_le_two,
            one_div_mul_cancel hγ.ne', Real.rpow_one]
        rwa [h2] at h1
      obtain ⟨hpt', hmass', _⟩ := lemma_lk_general hN hp hq hK hR₀1 hR₀ hR'R₀ hκ hϱ
        hu_meas hloc hae
      let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
      let φ' := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R' γ hR'pos
      have hφ_le : ∀ pt, φ pt ≤ φ' pt :=
        scaledSpaceTimeTest_le_of_large hκ hϱ hR hR'pos hx_lt ht_lt
      have hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          Integrable (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) volume := by
        filter_upwards [hu_prod.prodMk_right, hpt'] with t ht_u ht'
        have h_aesm : AEStronglyMeasurable
            (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) volume :=
          (ht_u.norm.aemeasurable.pow_const _).aestronglyMeasurable.mul
            (φ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        refine ht'.1.mono' h_aesm (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ |u (x, t)| ^ ((p + q) / 2) * φ (x, t) :=
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t))
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hφ_le (x, t)) (Real.rpow_nonneg (abs_nonneg _) _)
      have hIoo_sub : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioo 0 (2 * R' ^ γ) := fun t ht ↦
        ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [Real.rpow_pos_of_pos hR'pos γ])⟩
      have hIoo_Ioi : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
      have hmass_aesm : AEStronglyMeasurable (fun t ↦ (localizedMass u φ (p + q) t) ^ 2)
          (volume.restrict (Set.Ioo 0 (2 * R ^ γ))) := by
        have hF_aesm : AEStronglyMeasurable
            (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| ^ ((p + q) / 2) * φ pt)
            (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
          (hu_prod.norm.aemeasurable.pow_const _).aestronglyMeasurable.mul
            φ.continuous.aestronglyMeasurable
        exact ((hF_aesm.prod_swap.integral_prod_right'.mono_measure
          (Measure.restrict_mono hIoo_Ioi le_rfl)).congr
            (Eventually.of_forall fun _ ↦ by simp)).pow 2
      have hmass_int : IntegrableOn (fun t ↦ (localizedMass u φ (p + q) t) ^ 2)
          (Set.Ioo 0 (2 * R ^ γ)) volume := by
        refine (hmass'.mono_set hIoo_sub).mono' hmass_aesm ?_
        filter_upwards [ae_mono (Measure.restrict_mono hIoo_Ioi le_rfl) hslice,
          ae_mono (Measure.restrict_mono hIoo_Ioi le_rfl) hpt'] with t ht_sl ht'
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀
          (localizedMass_nonneg u (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR) (p + q) t) ?_ 2
        rw [localizedMass_def, localizedMass_def]
        exact integral_mono ht_sl ht'.1 fun x ↦
          mul_le_mul_of_nonneg_left (hφ_le (x, t)) (Real.rpow_nonneg (abs_nonneg _) _)
      exact ⟨hmass_int, hslice⟩
  exact ⟨fun R hR ↦ (h_all R hR).1, fun R hR ↦ (h_all R hR).2⟩

private lemma system_component_bound {N m k : ℕ} {p q n s : ℝ} {K L : ℝ → ℝ}
    {uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (hK : IsRadialDecreasingPotential N K)
    {R_K : ℝ} (hR_K1 : 1 < R_K) (hR_K : ∀ R > R_K, sInf (K '' Set.Ioo 0 R) = K R)
    {κ : ℕ} (hκ : 1 ≤ κ) {γ : ℝ} {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {R_init : ℝ}
    (hinit : ∀ (R : ℝ), R_init ≤ R → ∀ (hR : 0 < R),
      0 ≤ ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, 0))
    {R : ℝ} (hRR_K : R_K ≤ R) (hRR_init : R_init ≤ R) (hR : 0 < R)
    (h_rhs_int : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      |u pt| * (|iteratedDeriv k (fun t ↦
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, t)) pt.2| +
        |InnerProductSpace.iteratedLaplacian m (fun y ↦
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) pt.1|))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume)) :
    K (4 * R) * ∫ t in Set.Ioo 0 (2 * R ^ γ),
        (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (p + q) t) ^ 2 ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |u pt| * (|iteratedDeriv k (fun t ↦
            scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (pt.1, t)) pt.2| +
          |InnerProductSpace.iteratedLaplacian m (fun y ↦
            scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, pt.2)) pt.1|) := by
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
  have hv_meas : AEStronglyMeasurable v
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hsol.locallyIntegrableOn_snd.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have hlk := (lemma_lk_general (γ := γ) hsol.one_le_dim hsol.pos_p hsol.pos_q hK hR_K1 hR_K
    hRR_K hκ hϱ hv_meas hsol.locallyIntegrableOn_nonlin_fst hsol.ae_integrable_radialConv_fst).2.2
  have hweak := hsol.integral_ineq_fst_of_iteratedDeriv_zero φ
    (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR)
    (fun x j hj _ ↦ iteratedDeriv_scaledSpaceTimeTest_zero hj ϱ hϱ κ hκ R γ hR x)
  have hinit0 := hinit R hRR_init hR
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hsol.locallyIntegrableOn_fst.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have hD_cont : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
        (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) :=
    (continuous_const.mul (continuous_iteratedDeriv_scaledSpaceTimeTest' hκ hϱ hR)).add
      (continuous_const.mul (continuous_iteratedLaplacian_scaledSpaceTimeTest' hκ hϱ hR))
  have hD_le : ∀ pt : EuclideanSpace ℝ (Fin N) × ℝ,
      |(-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
        (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1| ≤
      |iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2| +
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1| := fun pt ↦
    (abs_add_le _ _).trans_eq (by simp [abs_mul])
  have h_signed_int : IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
        (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
    refine h_rhs_int.mono' (hu_meas.mul hD_cont.aestronglyMeasurable)
      (Eventually.of_forall fun pt ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD_le pt) (abs_nonneg _)
  have h_le_abs : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
          (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |u pt| * (|iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2| +
          |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1|) := by
    refine setIntegral_mono_on h_signed_int h_rhs_int
      (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD_le pt) (abs_nonneg _)
  rw [Measure.volume_eq_prod] at hlk hweak h_le_abs ⊢
  dsimp only [φ] at hweak h_le_abs
  linarith

end ComponentBounds

/-! ### 3. Algebraic Coupling, Limsup Sequence Extraction, and Zero Transfer -/

section Coupling

private lemma combine_system_rpow {R K4 L4 C₁ C₂ I J X θ₁ θ₂ σ a : ℝ}
    (hR : 0 < R) (hK4 : 0 < K4) (hL4 : 0 < L4) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hI : 0 ≤ I) (hX : 0 ≤ X) (ha : 0 < a)
    (hσ : θ₁ + θ₂ / a = σ)
    (h1 : K4 * J ≤ C₁ * R ^ (-θ₁) * I ^ (1 / a))
    (h2 : L4 * I ≤ C₂ * R ^ (-θ₂) * X) :
    J ≤ (C₁ * C₂ ^ (1 / a)) / (K4 * L4 ^ (1 / a) * R ^ σ) * X ^ (1 / a) := by
  have hI_le : I ≤ (C₂ / L4) * R ^ (-θ₂) * X := by
    exact ((le_div_iff₀' hL4).mpr h2).trans_eq (by ring)
  have hIa : I ^ (1 / a) ≤ ((C₂ / L4) * R ^ (-θ₂) * X) ^ (1 / a) :=
    Real.rpow_le_rpow hI hI_le (by positivity)
  have hpow : ((C₂ / L4) * R ^ (-θ₂) * X) ^ (1 / a) =
      (C₂ ^ (1 / a) / L4 ^ (1 / a)) * R ^ (-θ₂ / a) * X ^ (1 / a) := by
    rw [Real.mul_rpow (mul_nonneg (div_nonneg hC₂ hL4.le) (Real.rpow_nonneg hR.le _)) hX,
      Real.mul_rpow (div_nonneg hC₂ hL4.le) (Real.rpow_nonneg hR.le _),
      Real.div_rpow hC₂ hL4.le, ← Real.rpow_mul hR.le,
      show (-θ₂) * (1 / a) = -θ₂ / a by ring]
  have hKJ : K4 * J ≤ (C₁ * C₂ ^ (1 / a)) / (L4 ^ (1 / a) * R ^ σ) * X ^ (1 / a) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left (hIa.trans_eq hpow)
      (mul_nonneg hC₁ (Real.rpow_nonneg hR.le _))).trans_eq ?_)
    have hR_eq : R ^ (-θ₁) * R ^ (-θ₂ / a) = (R ^ σ)⁻¹ := by
      rw [← Real.rpow_add hR, ← Real.rpow_neg hR.le]
      congr 1
      rw [neg_div]
      linarith
    calc
      C₁ * R ^ (-θ₁) * (C₂ ^ (1 / a) / L4 ^ (1 / a) * R ^ (-θ₂ / a) * X ^ (1 / a))
        = (C₁ * C₂ ^ (1 / a) / L4 ^ (1 / a)) * (R ^ (-θ₁) * R ^ (-θ₂ / a)) * X ^ (1 / a) := by
          ring
      _ = (C₁ * C₂ ^ (1 / a) / L4 ^ (1 / a)) * (R ^ σ)⁻¹ * X ^ (1 / a) := by rw [hR_eq]
      _ = (C₁ * C₂ ^ (1 / a)) / (L4 ^ (1 / a) * R ^ σ) * X ^ (1 / a) := by ring
  exact ((le_div_iff₀' hK4).mpr hKJ).trans_eq (by ring)

private lemma rpow_self_le_bound {J B β : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hβ1 : β < 1) (h : J ≤ B * J ^ β) :
    J ≤ B ^ (1 / (1 - β)) := by
  rcases eq_or_lt_of_le hJ with rfl | hJpos
  · exact Real.rpow_nonneg hB _
  · have hJβ : 0 < J ^ β := Real.rpow_pos_of_pos hJpos β
    have h1 : J ^ (1 - β) ≤ B := by
      refine le_of_mul_le_mul_right ?_ hJβ
      calc
        J ^ (1 - β) * J ^ β = J ^ ((1 - β) + β) := (Real.rpow_add hJpos (1 - β) β).symm
        _ = J := by simp
        _ ≤ B * J ^ β := h
    have h2 : (J ^ (1 - β)) ^ (1 / (1 - β)) ≤ B ^ (1 / (1 - β)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hJ _) h1 (by positivity)
    rwa [← Real.rpow_mul hJ, mul_one_div_cancel (sub_ne_zero.mpr hβ1.ne'), Real.rpow_one] at h2

private lemma exists_seq_ge_of_lt_limsup {f : ℝ → ℝ}
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦ ((f R : ℝ) : EReal)) atTop)
    {R_min : ℝ} (hR_min : 1 ≤ R_min) :
    ∃ (c : ℝ) (R : ℕ → ℝ), 0 < c ∧ (∀ j, R_min ≤ R j) ∧
      (∀ j, 2 * R j ≤ R (j + 1)) ∧ (∀ j, c < f (4 * R j)) := by
  obtain ⟨c, hc0, hc_lt⟩ := EReal.exists_between_coe_real hlim
  have hc_pos : 0 < c := EReal.coe_pos.mp hc0
  have hfreq : ∃ᶠ r in atTop, (c : EReal) < ((f r : ℝ) : EReal) :=
    frequently_lt_of_lt_limsup (h := hc_lt)
  have hstep : ∀ M : ℝ, ∃ r ≥ M, c < f r := by
    intro M
    obtain ⟨r, hrM, hcr⟩ := (frequently_atTop.mp hfreq) M
    exact ⟨r, hrM, EReal.coe_lt_coe_iff.mp hcr⟩
  choose pick hpick_ge hpick_gt using hstep
  let r : ℕ → ℝ := Nat.rec (pick (4 * R_min)) (fun _ prev ↦ pick (2 * prev))
  let R : ℕ → ℝ := fun j ↦ r j / 4
  have hr_pos : ∀ j, 4 * R_min ≤ r j := by
    intro j
    induction j with
    | zero => exact hpick_ge (4 * R_min)
    | succ j ih => exact (by linarith : 4 * R_min ≤ 2 * r j).trans (hpick_ge (2 * r j))
  have hr_gt : ∀ j, c < f (r j) := by
    intro j
    cases j with
    | zero => exact hpick_gt (4 * R_min)
    | succ j => exact hpick_gt (2 * r j)
  refine ⟨c, R, hc_pos, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [R]; linarith [hr_pos j]
  · dsimp [R]; linarith [hpick_ge (2 * r j)]
  · simpa [R, show 4 * (r j / 4) = r j by ring] using hr_gt j

private lemma exponent_identity {N m k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / a - (N : ℝ) + 2 * (m : ℝ) * (1 - 1 / (k : ℝ))) +
      ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / b - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ))) / a =
      (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (a * b) + ((N : ℝ) + 2 * (m : ℝ)) / a -
        (N : ℝ) + 2 * (m : ℝ) * (1 - 1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma tendsto_atTop_of_two_mul_le {R : ℕ → ℝ} (hR0 : 0 < R 0)
    (hstep : ∀ j, 2 * R j ≤ R (j + 1)) : Tendsto R atTop atTop := by
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ j * R 0 ≤ R j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp2 : (2 : ℝ) ^ (j + 1) * R 0 = 2 * ((2 : ℝ) ^ j * R 0) := by ring
      linarith [ih, hstep j, hp2]
  exact tendsto_atTop_mono hpow
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).atTop_mul_const hR0)

private lemma tendsto_rpow_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j ↦ g j ^ r) atTop (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ r) 0 :=
    Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
  have h := hc.tendsto.comp hg
  rwa [Real.zero_rpow hr.ne'] at h

private lemma ae_eq_zero_fst_of_snd_ae_eq_zero {N κ : ℕ} (hκ : 1 ≤ κ) {p q n s γ C₂ θ₂ R_min : ℝ}
    (hpq : 0 < p + q) (hns : 0 < n + s) (hγ : 0 < γ) (hR_min : 1 < R_min)
    {L : ℝ → ℝ} (hL : IsRadialDecreasingPotential N L)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hu_mass_int : ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR)
        (n + s) t) ^ 2) (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ ((n + s) / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) volume)
    (hv_zero : v =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0)
    (hbound : ∀ (R : ℝ), R_min ≤ R → ∀ (hR : 0 < R),
      L (4 * R) * ∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (n + s) t) ^ 2 ≤
        C₂ * R ^ (-θ₂) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) (p + q) t) ^ 2) ^
            (1 / (p + q))) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hv_prod : v =ᵐ[volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))] 0 := by
    rwa [Measure.volume_eq_prod, prod_restrict_univ_Ioi] at hv_zero
  have hv_slice : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ᵐ x ∂volume, v (x, t) = 0 :=
    ae_swap_prod hv_prod
  let Rseq : ℕ → ℝ := fun j ↦ R_min + j
  have hRseq_ge : ∀ j, R_min ≤ Rseq j := fun j ↦ le_add_of_nonneg_right j.cast_nonneg
  have hRseq_pos : ∀ j, 0 < Rseq j :=
    fun j ↦ lt_of_lt_of_le (zero_lt_one.trans hR_min) (hRseq_ge j)
  have hRseq_tend : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_left atTop R_min tendsto_natCast_atTop_atTop
  have hI_zero : ∀ j, ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
      (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ (Rseq j) γ (hRseq_pos j)) (n + s) t) ^ 2 =
      0 := by
    intro j
    let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ (Rseq j) γ (hRseq_pos j)
    have hJ_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 (2 * Rseq j ^ γ))),
        (localizedMass v φ (p + q) t) ^ 2 = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hv_slice]
        with t ht
      have hmass0 : localizedMass v φ (p + q) t = 0 := by
        rw [localizedMass_def]
        refine integral_eq_zero_of_ae (ht.mono fun x hx ↦ ?_)
        change |v (x, t)| ^ ((p + q) / 2) * φ (x, t) = 0
        rw [hx, abs_zero, Real.zero_rpow (by positivity : (p + q) / 2 ≠ 0), zero_mul]
      rw [hmass0, zero_pow two_ne_zero]
    have hJ_int0 : ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ), (localizedMass v φ (p + q) t) ^ 2 = 0 :=
      integral_eq_zero_of_ae hJ_ae
    have hb := hbound (Rseq j) (hRseq_ge j) (hRseq_pos j)
    rw [hJ_int0, Real.zero_rpow (by positivity : 1 / (p + q) ≠ 0), mul_zero] at hb
    have hLpos : 0 < L (4 * Rseq j) := hL.pos _ (by linarith [hRseq_pos j])
    have hInn : 0 ≤ ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
        (localizedMass u φ (n + s) t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    exact le_antisymm ((mul_le_mul_iff_right₀ hLpos).mp (by simpa using hb)) hInn
  have htend : Tendsto (fun j ↦ ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
      (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ (Rseq j) γ (hRseq_pos j)) (n + s) t) ^ 2)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun j ↦ (hI_zero j).symm
  exact ae_eq_zero_of_tendsto_localizedMass_zero hκ hns hγ hϱ hRseq_pos hRseq_tend hu_loc
    (fun j ↦ hu_mass_int (Rseq j) (hRseq_pos j))
    (fun j ↦ hu_slice_int (Rseq j) (hRseq_pos j)) htend

private lemma ae_eq_zero_snd_along_limsup_seq {N m k κ : ℕ} (hκ1 : 1 ≤ κ)
    {p q n s γ C₁ C₂ θ₁ θ₂ σ R_L R_v R_min : ℝ} (hpq : 2 < p + q) (hns : 2 < n + s)
    (hγ_eq : γ = (2 * (m : ℝ)) / k)
    (hκ_v : (max (2 * m) k : ℝ) * ((p + q) / (p + q - 2)) ≤ κ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ_eq : θ₁ + θ₂ / (n + s) = σ)
    (hθ₂_eq : θ₂ = (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
      2 * (m : ℝ) * (1 - 1 / (k : ℝ)))
    (hR_L1 : 1 < R_L) (hR_min_L : R_L ≤ R_min) (hR_min_v : R_v ≤ R_min) (hR_min1 : 1 < R_min)
    {K L : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K) (hL : IsRadialDecreasingPotential N L)
    (hR_L : ∀ R > R_L, sInf (L '' Set.Ioo 0 R) = L R)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (hR_v : ∀ (R : ℝ), R_v ≤ R → ∀ (hR : 0 < R),
      0 ≤ ∫ x, vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, 0))
    (hv_mass_int : ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun t ↦ (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR)
        (p + q) t) ^ 2) (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hv_slice_int : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |v (x, t)| ^ ((p + q) / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) volume)
    (hv_rhs_int : ∀ (R : ℝ) (hR : 0 < R), IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      |v pt| * (|iteratedDeriv k (fun t ↦
          scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, t)) pt.2| +
        |InnerProductSpace.iteratedLaplacian m (fun y ↦
          scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1|))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume))
    (hbound_K : ∀ (R : ℝ), R_min ≤ R → ∀ (hR : 0 < R),
      K (4 * R) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (p + q) t) ^ 2) ≤
        C₁ * R ^ (-θ₁) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (n + s) t) ^ 2) ^
            (1 / (n + s)))
    (hbound_L : ∀ (R : ℝ), R_min ≤ R → ∀ (hR : 0 < R),
      L (4 * R) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (n + s) t) ^ 2) ≤
        C₂ * R ^ (-θ₂) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (p + q) t) ^ 2) ^
            (1 / (p + q)))
    {δ : ℝ} (hδ_pos : 0 < δ) {Rseq : ℕ → ℝ} (hRseq_ge : ∀ j, R_min ≤ Rseq j)
    (hRseq_step : ∀ j, 2 * Rseq j ≤ Rseq (j + 1))
    (hδ_le : ∀ j, δ ≤ K (4 * Rseq j) * L (4 * Rseq j) ^ (1 / (n + s)) * Rseq j ^ σ) :
    v =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim
  have hm := hsol.one_le_spaceOrder
  have hk := hsol.one_le_timeOrder
  have hγ : 0 < γ := by rw [hγ_eq]; positivity
  have hRseq_pos : ∀ j, 0 < Rseq j := fun j ↦
    lt_of_lt_of_le (zero_lt_one.trans hR_min1) (hRseq_ge j)
  obtain ⟨C_dt, hC_dt, hv_dt⟩ := exists_integral_abs_mul_iteratedDeriv_le hN hm hk hpq hγ_eq
    hκ_v hϱ hsol.locallyIntegrableOn_snd hv_mass_int hv_slice_int
  obtain ⟨C_lap, _, hv_lap⟩ := exists_integral_abs_mul_iteratedLaplacian_le hN hm hk hpq hγ_eq
    hκ_v hϱ hsol.locallyIntegrableOn_snd hv_mass_int hv_slice_int
  let φ := fun (R : ℝ) (hR : 0 < R) ↦ scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  let I : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
    (localizedMass u (φ (Rseq j) (hRseq_pos j)) (n + s) t) ^ 2
  let J : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
    (localizedMass v (φ (Rseq j) (hRseq_pos j)) (p + q) t) ^ 2
  have hI_nn : ∀ j, 0 ≤ I j := fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hJ_nn : ∀ j, 0 ≤ J j := fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  let B : ℝ := C₁ * C₂ ^ (1 / (n + s)) / δ
  let β : ℝ := 1 / ((n + s) * (p + q))
  have hβ1 : β < 1 := by dsimp [β]; rw [div_lt_one (by positivity)]; nlinarith
  have hJ_bdd : ∀ j, J j ≤ B ^ (1 / (1 - β)) := fun j ↦ by
    have hR := hRseq_pos j
    have hcomb := combine_system_rpow hR (hK.pos _ (by linarith)) (hL.pos _ (by linarith))
      hC₁.le hC₂.le (hI_nn j) (Real.rpow_nonneg (hJ_nn j) _) (by linarith) hσ_eq
      (hbound_K (Rseq j) (hRseq_ge j) hR) (hbound_L (Rseq j) (hRseq_ge j) hR)
    rw [← Real.rpow_mul (hJ_nn j), one_div_mul_one_div_rev (p + q) (n + s)] at hcomb
    have hden_le : (C₁ * C₂ ^ (1 / (n + s))) /
        (K (4 * Rseq j) * L (4 * Rseq j) ^ (1 / (n + s)) * Rseq j ^ σ) ≤ B :=
      div_le_div_of_nonneg_left (mul_nonneg hC₁.le (Real.rpow_nonneg hC₂.le _)) hδ_pos (hδ_le j)
    refine rpow_self_le_bound (hJ_nn j)
      (div_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hC₂.le _)) hδ_pos.le) hβ1 ?_
    exact hcomb.trans (mul_le_mul_of_nonneg_right hden_le (Real.rpow_nonneg (hJ_nn j) _))
  obtain ⟨ht_tail, hx_tail⟩ := tendsto_localizedMass_tail_zero_of_bdd hκ1 hγ hϱ hRseq_pos
    hRseq_step (hsol.locallyIntegrableOn_snd.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
    (fun j ↦ hv_mass_int (Rseq j) (hRseq_pos j)) (fun j ↦ hv_slice_int (Rseq j) (hRseq_pos j))
    ⟨B ^ (1 / (1 - β)), hJ_bdd⟩
  let T₁ : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo (Rseq j ^ γ) (2 * Rseq j ^ γ),
    (localizedMass v (φ (Rseq j) (hRseq_pos j)) (p + q) t) ^ 2
  let T₂ : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * Rseq j ^ γ),
    (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * Rseq j) \ ball 0 (Rseq j),
      |v (x, t)| ^ ((p + q) / 2) * φ (Rseq j) (hRseq_pos j) (x, t)) ^ 2
  let C_tail : ℝ := max C_dt C_lap
  have hC_tail_pos : 0 < C_tail := lt_of_lt_of_le hC_dt (le_max_left _ _)
  have hJ_tail_le : ∀ j, J j ≤ (C₁ * C_tail ^ (1 / (n + s)) / δ) *
      (T₁ j ^ (1 / (p + q)) + T₂ j ^ (1 / (p + q))) ^ (1 / (n + s)) := fun j ↦ by
    have hR := hRseq_pos j
    have h1 := system_component_bound hsol.symm hL hR_L1 hR_L hκ1 hϱ hR_v
      (hR_min_L.trans (hRseq_ge j)) (hR_min_v.trans (hRseq_ge j)) hR (hv_rhs_int _ hR)
    have hdt := hv_dt (Rseq j) hR
    have hlap := hv_lap (Rseq j) hR
    have hsplit : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |v pt| * (|iteratedDeriv k (fun t ↦ φ (Rseq j) hR (pt.1, t)) pt.2| +
          |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (Rseq j) hR (y, pt.2)) pt.1|) =
        (∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          |v pt| * |iteratedDeriv k (fun t ↦ φ (Rseq j) hR (pt.1, t)) pt.2|) +
        ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |v pt| *
          |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (Rseq j) hR (y, pt.2)) pt.1| := by
      rw [Measure.volume_eq_prod, ← integral_add hdt.1 hlap.1]
      exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by ring
    have hexp : (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / (p + q) =
        -θ₂ := by rw [hθ₂_eq]; ring
    have hdt_le : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |v pt| * |iteratedDeriv k (fun t ↦ φ (Rseq j) hR (pt.1, t)) pt.2| ≤
          C_tail * Rseq j ^ (-θ₂) * T₁ j ^ (1 / (p + q)) := by
      refine hdt.2.trans ?_; rw [hexp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _)
    have hlap_le : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |v pt| * |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (Rseq j) hR (y, pt.2)) pt.1| ≤
          C_tail * Rseq j ^ (-θ₂) * T₂ j ^ (1 / (p + q)) := by
      refine hlap.2.trans ?_; rw [hexp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _)
    have hL_tail : L (4 * Rseq j) * I j ≤
        C_tail * Rseq j ^ (-θ₂) * (T₁ j ^ (1 / (p + q)) + T₂ j ^ (1 / (p + q))) := by
      rw [hsplit] at h1; dsimp only [I, φ]; linarith
    have hX_nn : 0 ≤ T₁ j ^ (1 / (p + q)) + T₂ j ^ (1 / (p + q)) :=
      add_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _)
        (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _)
    have hcomb := combine_system_rpow hR (hK.pos _ (by linarith)) (hL.pos _ (by linarith))
      hC₁.le hC_tail_pos.le (hI_nn j) hX_nn (by linarith) hσ_eq
      (hbound_K (Rseq j) (hRseq_ge j) hR) hL_tail
    have hden_le : (C₁ * C_tail ^ (1 / (n + s))) /
        (K (4 * Rseq j) * L (4 * Rseq j) ^ (1 / (n + s)) * Rseq j ^ σ) ≤
        C₁ * C_tail ^ (1 / (n + s)) / δ :=
      div_le_div_of_nonneg_left (mul_nonneg hC₁.le (Real.rpow_nonneg hC_tail_pos.le _))
        hδ_pos (hδ_le j)
    exact hcomb.trans (mul_le_mul_of_nonneg_right hden_le (Real.rpow_nonneg hX_nn _))
  have hT_rhs_tend : Tendsto (fun j ↦ (C₁ * C_tail ^ (1 / (n + s)) / δ) *
      (T₁ j ^ (1 / (p + q)) + T₂ j ^ (1 / (p + q))) ^ (1 / (n + s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ T₁ j ^ (1 / (p + q))) atTop (𝓝 0) :=
      tendsto_rpow_zero ht_tail (by positivity)
    have h2 : Tendsto (fun j ↦ T₂ j ^ (1 / (p + q))) atTop (𝓝 0) :=
      tendsto_rpow_zero hx_tail (by positivity)
    have h3 : Tendsto (fun j ↦ (T₁ j ^ (1 / (p + q)) + T₂ j ^ (1 / (p + q))) ^ (1 / (n + s)))
        atTop (𝓝 0) :=
      tendsto_rpow_zero (by simpa using h1.add h2) (by positivity)
    simpa using tendsto_const_nhds.mul h3
  have hJ_tend : Tendsto J atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT_rhs_tend hJ_nn hJ_tail_le
  exact ae_eq_zero_of_tendsto_localizedMass_zero hκ1 (by linarith) hγ hϱ hRseq_pos
    (tendsto_atTop_of_two_mul_le (hRseq_pos 0) hRseq_step)
    hsol.locallyIntegrableOn_snd (fun j ↦ hv_mass_int (Rseq j) (hRseq_pos j))
    (fun j ↦ hv_slice_int (Rseq j) (hRseq_pos j)) hJ_tend

end Coupling

/-! ### 4. Main Nonexistence Theorems and Joint Non-Vacuity Witness -/

section MainTheorems

/-- Nonexistence of nontrivial weak solutions `(u, v)` of the coupled higher-order nonlocal
evolution system `∂_t^k u + (-Δ)^m u ≥ (K * |v|^p) |v|^q`,
`∂_t^k v + (-Δ)^m v ≥ (L * |u|^n) |u|^s` on `ℝ^N × (0, ∞)` when `min (p + q) (n + s) > 2`,
the first asymmetric scaling `limsup` condition holds, and `u_{k-1}, v_{k-1}` are each
nonnegative a.e. or integrable with strictly positive integral. -/
theorem thmainsystem_nonexistence_fst {N m k : ℕ} {p q n s : ℝ} {K L : ℝ → ℝ}
    {uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (hK : IsRadialDecreasingPotential N K) (hL : IsRadialDecreasingPotential N L)
    (hpqns : 2 < min (p + q) (n + s))
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦ ((K R * L R ^ (1 / (n + s)) *
      R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / ((n + s) * (p + q)) +
        ((N : ℝ) + 2 * (m : ℝ)) / (n + s) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop)
    (hu_init : (0 ≤ᵐ[volume] uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
      (Integrable (uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
        0 < ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x))
    (hv_init : (0 ≤ᵐ[volume] vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
      (Integrable (vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
        0 < ∫ x, vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 ∧
      v =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim
  have hm := hsol.one_le_spaceOrder
  have hk := hsol.one_le_timeOrder
  have hpq : 2 < p + q := (lt_min_iff.mp hpqns).1
  have hns : 2 < n + s := (lt_min_iff.mp hpqns).2
  let γ : ℝ := (2 * (m : ℝ)) / k
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨ϱ, hϱ⟩ := exists_isStandardRadialCutoff
  obtain ⟨κ, hκ⟩ := exists_nat_ge (max
    ((max (2 * m) k : ℝ) * ((n + s) / (n + s - 2)))
    ((max (2 * m) k : ℝ) * ((p + q) / (p + q - 2))))
  have hκ_u : (max (2 * m) k : ℝ) * ((n + s) / (n + s - 2)) ≤ κ := (le_max_left _ _).trans hκ
  have hκ_v : (max (2 * m) k : ℝ) * ((p + q) / (p + q - 2)) ≤ κ := (le_max_right _ _).trans hκ
  have hκ1 : 1 ≤ κ := Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
    ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _))
    ((one_le_div (sub_pos.mpr hns)).mpr (sub_le_self (n + s) zero_le_two))).trans hκ_u)
  obtain ⟨R_K, hR_K1, hR_K⟩ := hK.exists_sInf_eq
  obtain ⟨R_L, hR_L1, hR_L⟩ := hL.exists_sInf_eq
  obtain ⟨R_u, _, hR_u⟩ := exists_radius_init_integral_nonneg hu_init hϱ hκ1 γ
  obtain ⟨R_v, _, hR_v⟩ := exists_radius_init_integral_nonneg hv_init hϱ hκ1 γ
  obtain ⟨hv_mass_int, hv_slice_int⟩ := localizedMass_integrability_all_radii hN hsol.pos_p
    hsol.pos_q hK hR_K1 hR_K hκ1 hγ hϱ hsol.locallyIntegrableOn_snd
    hsol.locallyIntegrableOn_nonlin_fst hsol.ae_integrable_radialConv_fst
  obtain ⟨hu_mass_int, hu_slice_int⟩ := localizedMass_integrability_all_radii hN hsol.pos_n
    hsol.pos_s hL hR_L1 hR_L hκ1 hγ hϱ hsol.locallyIntegrableOn_fst
    hsol.locallyIntegrableOn_nonlin_snd hsol.ae_integrable_radialConv_snd
  obtain ⟨C₁, hC₁, hu_rhs⟩ := exists_integral_rhs_le_localizedMass hN hm hk hns (rfl : γ = _)
    hκ_u hϱ hsol.locallyIntegrableOn_fst hu_mass_int hu_slice_int
  obtain ⟨C₂, hC₂, hv_rhs⟩ := exists_integral_rhs_le_localizedMass hN hm hk hpq (rfl : γ = _)
    hκ_v hϱ hsol.locallyIntegrableOn_snd hv_mass_int hv_slice_int
  let θ₁ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (n + s) - (N : ℝ) +
    2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  let θ₂ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
    2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  let σ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / ((n + s) * (p + q)) +
    ((N : ℝ) + 2 * (m : ℝ)) / (n + s) - (N : ℝ) + 2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  have hσ_eq : θ₁ + θ₂ / (n + s) = σ := exponent_identity hk (by linarith) (by linarith)
  let R_min : ℝ := max (max R_K R_L) (max R_u R_v)
  have hR_min1 : 1 < R_min := lt_of_lt_of_le hR_K1 ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c, Rseq, hc_pos, hRseq_ge, hRseq_step, hRseq_gt⟩ :=
    exists_seq_ge_of_lt_limsup hlim hR_min1.le
  have hRseq_pos : ∀ j, 0 < Rseq j := fun j ↦
    lt_of_lt_of_le (zero_lt_one.trans hR_min1) (hRseq_ge j)
  let δ : ℝ := c / (4 : ℝ) ^ σ
  have hδ_pos : 0 < δ := div_pos hc_pos (Real.rpow_pos_of_pos (by norm_num) σ)
  have hδ_le : ∀ j, δ ≤ K (4 * Rseq j) * L (4 * Rseq j) ^ (1 / (n + s)) * Rseq j ^ σ := fun j ↦ by
    have h4R : (4 * Rseq j) ^ σ = (4 : ℝ) ^ σ * Rseq j ^ σ :=
      Real.mul_rpow (by norm_num) (hRseq_pos j).le
    have hgj := hRseq_gt j
    rw [h4R] at hgj
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) σ)).mpr (by linarith [hgj])
  have hbound_K : ∀ (R : ℝ), R_min ≤ R → ∀ (hR : 0 < R),
      K (4 * R) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (p + q) t) ^ 2) ≤
        C₁ * R ^ (-θ₁) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (n + s) t) ^ 2) ^
            (1 / (n + s)) := fun R hRR hR ↦ by
    have h1 := system_component_bound hsol hK hR_K1 hR_K hκ1 hϱ hR_u
      ((le_max_left _ _).trans (le_max_left _ _) |>.trans hRR)
      ((le_max_left _ _).trans (le_max_right _ _) |>.trans hRR) hR (hu_rhs R hR).1
    have h2 := (hu_rhs R hR).2
    rw [show (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / (n + s) = -θ₁ by
      dsimp [θ₁]; ring] at h2
    exact h1.trans h2
  have hbound_L : ∀ (R : ℝ), R_min ≤ R → ∀ (hR : 0 < R),
      L (4 * R) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (n + s) t) ^ 2) ≤
        C₂ * R ^ (-θ₂) * (∫ t in Set.Ioo 0 (2 * R ^ γ),
          (localizedMass v (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) (p + q) t) ^ 2) ^
            (1 / (p + q)) := fun R hRR hR ↦ by
    have h1 := system_component_bound hsol.symm hL hR_L1 hR_L hκ1 hϱ hR_v
      ((le_max_right _ _).trans (le_max_left _ _) |>.trans hRR)
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans hRR) hR (hv_rhs R hR).1
    have h2 := (hv_rhs R hR).2
    rw [show (N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / (p + q) = -θ₂ by
      dsimp [θ₂]; ring] at h2
    exact h1.trans h2
  have hv_zero : v =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 :=
    ae_eq_zero_snd_along_limsup_seq hκ1 hpq hns rfl hκ_v hC₁ hC₂ hσ_eq rfl hR_L1
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hR_min1 hK hL hR_L hϱ hsol hR_v
      hv_mass_int hv_slice_int (fun R hR ↦ (hv_rhs R hR).1) hbound_K hbound_L
      hδ_pos hRseq_ge hRseq_step hδ_le
  have hu_zero : u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 :=
    ae_eq_zero_fst_of_snd_ae_eq_zero (p := p) (q := q) (n := n) (s := s) hκ1 (by linarith)
      (by linarith) hγ hR_min1 hL hϱ hsol.locallyIntegrableOn_fst hu_mass_int hu_slice_int hv_zero
      hbound_L
  exact ⟨hu_zero, hv_zero⟩

/-- Main nonexistence theorem for coupled higher-order nonlocal evolution systems
`∂_t^k u + (-Δ)^m u ≥ (K * |v|^p) |v|^q`, `∂_t^k v + (-Δ)^m v ≥ (L * |u|^n) |u|^s` on
`ℝ^N × (0, ∞)`: when `min (p + q) (n + s) > 2`, either scaling `limsup` condition holds, and
the `(k - 1)`-th initial data `u_{k-1}, v_{k-1}` are nonnegative a.e. or integrable with positive
integral, then `u = 0` and `v = 0` almost everywhere on `ℝ^N × (0, ∞)`. -/
theorem thmainsystem_nonexistence {N m k : ℕ} {p q n s : ℝ} {K L : ℝ → ℝ}
    {uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (hK : IsRadialDecreasingPotential N K) (hL : IsRadialDecreasingPotential N L)
    (hpqns : 2 < min (p + q) (n + s))
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦ ((K R * L R ^ (1 / (n + s)) *
      R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / ((n + s) * (p + q)) +
        ((N : ℝ) + 2 * (m : ℝ)) / (n + s) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop ∨
      0 < Filter.limsup (fun R : ℝ ↦ ((K R ^ (1 / (p + q)) * L R *
        R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / ((n + s) * (p + q)) +
          ((N : ℝ) + 2 * (m : ℝ)) / (p + q) - (N : ℝ) +
          2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop)
    (hu_init : (0 ≤ᵐ[volume] uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
      (Integrable (uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
        0 < ∫ x, uInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x))
    (hv_init : (0 ≤ᵐ[volume] vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
      (Integrable (vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
        0 < ∫ x, vInit ⟨k - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 ∧
      v =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  rcases hlim with hlim1 | hlim2
  · exact thmainsystem_nonexistence_fst hsol hK hL hpqns hlim1 hu_init hv_init
  · have hlim2' : 0 < Filter.limsup (fun R : ℝ ↦ ((L R * K R ^ (1 / (p + q)) *
        R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / ((p + q) * (n + s)) +
          ((N : ℝ) + 2 * (m : ℝ)) / (p + q) - (N : ℝ) +
          2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop := by
      simpa only [mul_comm (L _) (K _ ^ (1 / (p + q))), mul_comm (p + q) (n + s)] using hlim2
    have hsym := thmainsystem_nonexistence_fst hsol.symm hL hK
      (by simpa [min_comm] using hpqns) hlim2' hv_init hu_init
    exact hsym.symm

/-- Joint intended-domain non-vacuity witness for `thmainsystem_nonexistence`: on `ℝ^3 × (0, ∞)`
with `m = 1`, `k = 2`, `p = n = 1`, `q = s = 3 / 2`, and singular Riesz kernels
`K(r) = L(r) = r ^ (-(1 / 2))`, the zero pair satisfies all hypotheses of
`thmainsystem_nonexistence` simultaneously. -/
theorem thmainsystem_nonexistence_witness :
    let K : ℝ → ℝ := fun r ↦ r ^ (-(1 / 2 : ℝ))
    let L : ℝ → ℝ := fun r ↦ r ^ (-(1 / 2 : ℝ))
    ∃ (hsol : IsWeakEvolutionSystemSol (N := 3) 1 2 1 (3 / 2) 1 (3 / 2) K L 0 0 0 0),
      IsRadialDecreasingPotential 3 K ∧ IsRadialDecreasingPotential 3 L ∧
        2 < min ((1 : ℝ) + 3 / 2) ((1 : ℝ) + 3 / 2) ∧
        (0 < Filter.limsup (fun R : ℝ ↦ ((K R * L R ^ (1 / ((1 : ℝ) + 3 / 2)) *
          R ^ ((2 * (3 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) /
              (((1 : ℝ) + 3 / 2) * ((1 : ℝ) + 3 / 2)) +
            ((3 : ℝ) + 2 * (1 : ℝ)) / ((1 : ℝ) + 3 / 2) - (3 : ℝ) +
            2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) : ℝ) : EReal)) atTop ∨
          0 < Filter.limsup (fun R : ℝ ↦ ((K R ^ (1 / ((1 : ℝ) + 3 / 2)) * L R *
            R ^ ((2 * (3 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) /
                (((1 : ℝ) + 3 / 2) * ((1 : ℝ) + 3 / 2)) +
              ((3 : ℝ) + 2 * (1 : ℝ)) / ((1 : ℝ) + 3 / 2) - (3 : ℝ) +
              2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) : ℝ) : EReal)) atTop) ∧
        ((0 ≤ᵐ[volume] (0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
            ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
          (Integrable ((0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
            ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
            0 < ∫ x, (0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
              ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) ∧
        ((0 ≤ᵐ[volume] (0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
            ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) ∨
          (Integrable ((0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
            ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩) volume ∧
            0 < ∫ x, (0 : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
              ⟨2 - 1, Nat.sub_lt hsol.one_le_timeOrder zero_lt_one⟩ x)) := by
  intro K L
  have hsol : IsWeakEvolutionSystemSol (N := 3) 1 2 1 (3 / 2) 1 (3 / 2) K L 0 0 0 0 :=
    isWeakEvolutionSystemSol_zero (by norm_num) le_rfl (by norm_num) zero_lt_one (by norm_num)
      zero_lt_one (by norm_num) K L
  have hK : IsRadialDecreasingPotential 3 K :=
    isRadialDecreasingPotential_rpow_neg (by norm_num) (by norm_num)
  have hL : IsRadialDecreasingPotential 3 L :=
    isRadialDecreasingPotential_rpow_neg (by norm_num) (by norm_num)
  have h_ge_one : ∀ R ≥ (1 : ℝ), (1 : ℝ) ≤ K R * L R ^ (1 / ((1 : ℝ) + 3 / 2)) *
      R ^ ((2 * (3 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) /
          (((1 : ℝ) + 3 / 2) * ((1 : ℝ) + 3 / 2)) +
        ((3 : ℝ) + 2 * (1 : ℝ)) / ((1 : ℝ) + 3 / 2) - (3 : ℝ) +
        2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hsimp : K R * L R ^ (1 / ((1 : ℝ) + 3 / 2)) *
        R ^ ((2 * (3 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) /
            (((1 : ℝ) + 3 / 2) * ((1 : ℝ) + 3 / 2)) +
          ((3 : ℝ) + 2 * (1 : ℝ)) / ((1 : ℝ) + 3 / 2) - (3 : ℝ) +
          2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) = R ^ (21 / 50 : ℝ) := by
      dsimp [K, L]
      rw [← Real.rpow_mul hR0.le, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1
      norm_num
    rw [hsimp]
    exact Real.one_le_rpow hR (by norm_num)
  have hfreq : ∃ᶠ R in atTop, (1 : EReal) ≤ ((K R * L R ^ (1 / ((1 : ℝ) + 3 / 2)) *
      R ^ ((2 * (3 : ℝ) + 2 * (1 : ℝ) / (2 : ℝ)) /
          (((1 : ℝ) + 3 / 2) * ((1 : ℝ) + 3 / 2)) +
        ((3 : ℝ) + 2 * (1 : ℝ)) / ((1 : ℝ) + 3 / 2) - (3 : ℝ) +
        2 * (1 : ℝ) * (1 - 1 / (2 : ℝ))) : ℝ) : EReal) :=
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
      EReal.coe_le_coe_iff.mpr (h_ge_one R hR)).frequently
  refine ⟨hsol, hK, hL, by norm_num,
    Or.inl (lt_of_lt_of_le (by norm_num : (0 : EReal) < 1) (le_limsup_of_frequently_le hfreq)),
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl),
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl)⟩

end MainTheorems

end Papers.arxiv_2203_10911

end
