module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ChartAsymptotics

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sphere Chart Partition and Away-From-Poles Decay for the Particular Solution

Formalizes the finite sphere partition decomposition `exists_nearChart_partition_sum` of
`particularNear hm f (s • θ, s • w)` into local chart principal-value integrals around $+w$, $-w$,
and away from $\pm w$, together with rapid $O(|s|^{-N})$ decay (`Lemma 2`) on
the away-from-poles charts (`nearChart_away_decay`) from Section 5 of M. N. Demchenko,
*Asymptotic properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `exists_nearChart_partition_sum`: decomposition of `particularNear hm f (s • θ, s • w)` into a
  sum of local chart principal-value integrals around $+w$, $-w$, and finitely many charts bounded
  away from $\pm w$ (covering both $n = 1$ and $n \ge 2$).
- `nearChart_away_decay`: rapid $O(|s|^{-N})$ decay (`Lemma 2`) on charts
  supported away from $\pm w$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 744–765.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section ChartPartitionAndAwayDecay

private instance instIsFiniteMeasureUnitSpherePart (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

/-- Integral over a 0-dimensional real inner product space equals evaluation at `0`. -/
private lemma integral_subsingleton_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hH : Module.finrank ℝ H = 0) (g : H → ℂ) :
    ∫ x : H, g x = g 0 := by
  have hsub : Subsingleton H := Module.finrank_zero_iff.mp hH
  have hfin : IsFiniteMeasure (volume : Measure H) := by
    refine ⟨?_⟩
    have huniv : (univ : Set H) ⊆ closedBall (0 : H) 1 := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; simp
    exact (measure_mono huniv).trans_lt measure_closedBall_lt_top
  have hvol_univ : (volume : Measure H) univ = 1 := by
    have hb := stdOrthonormalBasis ℝ H
    have hmp := hb.measurePreserving_repr_symm
    have hpre : (volume : Measure H) univ =
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ H)))) univ := by
      have h1 := hmp.measure_preimage (MeasurableSet.univ (α := H))
      rw [preimage_univ] at h1
      have hb_eq : (‹MeasurableSpace H›) = borel H := BorelSpace.measurable_eq
      subst hb_eq
      exact h1.symm
    rw [hpre]
    have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
      have h2 := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin 0)))
      have h3 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ =
          (volume : Measure (Fin 0 → ℝ)) univ := by simpa using h2.symm
      have huniv_eq : (univ : Set (Fin 0 → ℝ)) =
          Set.pi univ (fun _ : Fin 0 ↦ (univ : Set ℝ)) := by ext x; simp
      rw [h3, huniv_eq, volume_pi_pi]
      simp
    generalize hd_eq : Module.finrank ℝ H = k at hH ⊢
    subst hH
    exact h0
  have hconst : g = fun _ : H ↦ g 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  rw [hconst, integral_const]
  simp [Measure.real, hvol_univ]

/-- Decomposition of `particularNear hm f (s • θ, s • w)` into a sum of local spherical chart
principal-value integrals around $+w$, $-w$, and finitely many charts bounded away from $\pm w$,
valid for all $n \ge 1$ (covering both $n = 1$ and $n \ge 2$). -/
theorem exists_nearChart_partition_sum {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1)
    {δ_cap : ℝ} (hδ0 : 0 < δ_cap) (hδ1 : δ_cap < 1 / 4) :
    ∃ (χ_plus : SphereTangent n w → ℝ)
      (χ_minus : SphereTangent n (-w) → ℝ)
      (k : ℕ) (u_away : Fin k → sphere (0 : TimeVec n) 1)
      (ψ_away : ∀ i : Fin k, SphereTangent n (u_away i) → ℝ)
      (hχp_cd : ContDiff ℝ ∞ χ_plus)
      (hχm_cd : ContDiff ℝ ∞ χ_minus)
      (hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ_away i))
      (hχp_supp : tsupport χ_plus ⊆ ball (0 : SphereTangent n w) (7 / 8))
      (hχm_supp : tsupport χ_minus ⊆ ball (0 : SphereTangent n (-w)) (7 / 8))
      (hψ_supp : ∀ i, tsupport (ψ_away i) ⊆ ball (0 : SphereTangent n (u_away i)) (7 / 8)),
      χ_plus 0 = 1 ∧
      χ_minus 0 = 1 ∧
      (∀ γ ∈ tsupport χ_plus, 1 - δ_cap ≤ ⟪(w : TimeVec n), (sphereGraphPt w γ : TimeVec n)⟫_ℝ) ∧
      (∀ γ ∈ tsupport χ_minus,
        1 - δ_cap ≤ ⟪(-w : TimeVec n), (sphereGraphPt (-w) γ : TimeVec n)⟫_ℝ) ∧
      (∀ i, ∀ γ ∈ tsupport (ψ_away i),
        |⟪(w : TimeVec n), (sphereGraphPt (u_away i) γ : TimeVec n)⟫_ℝ| ≤ 1 - δ_cap / 2) ∧
      ∀ s : ℝ,
        particularNear hm f (s • θ, s • (w : TimeVec n)) =
          nearChartPrincipalValue hm f θ w w hχp_cd hχp_supp s +
            nearChartPrincipalValue hm f θ w (-w) hχm_cd hχm_supp s +
            ∑ i : Fin k, nearChartPrincipalValue hm f θ w (u_away i) (hψ_cd i) (hψ_supp i) s := by
  obtain ⟨χp_sph, χm_sph, k, u_away, ψ_sph,
    hχp_cd0, hχm_cd0, hψ_cd0, hsum, hχp_one, hχm_one, hχp_s, hχm_s, hψ_s⟩ :=
    exists_sphere_chart_partition w hδ0 hδ1
  let χ_plus : SphereTangent n w → ℝ :=
    fun γ ↦ sphereChartCutoff w γ * χp_sph (sphereGraphPt w γ)
  let χ_minus : SphereTangent n (-w) → ℝ :=
    fun γ ↦ sphereChartCutoff (-w) γ * χm_sph (sphereGraphPt (-w) γ)
  let ψ_away : ∀ i : Fin k, SphereTangent n (u_away i) → ℝ :=
    fun i γ ↦ sphereChartCutoff (u_away i) γ * ψ_sph i (sphereGraphPt (u_away i) γ)
  have hχp_supp : tsupport χ_plus ⊆ ball (0 : SphereTangent n w) (7 / 8) :=
    (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset w)
  have hχm_supp : tsupport χ_minus ⊆ ball (0 : SphereTangent n (-w)) (7 / 8) :=
    (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset (-w))
  have hψ_supp : ∀ i, tsupport (ψ_away i) ⊆ ball (0 : SphereTangent n (u_away i)) (7 / 8) :=
    fun i ↦ (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset (u_away i))
  have hχp_0 : χ_plus 0 = 1 := by
    simp [χ_plus, sphereChartCutoff_zero, sphereGraphPt_zero, hχp_one]
  have hχm_0 : χ_minus 0 = 1 := by
    simp [χ_minus, sphereChartCutoff_zero, sphereGraphPt_zero, hχm_one]
  have hsupp_map : ∀ (u : sphere (0 : TimeVec n) 1) (φ_sph : sphere (0 : TimeVec n) 1 → ℝ),
      ∀ γ ∈ tsupport (fun η : SphereTangent n u ↦
        sphereChartCutoff u η * φ_sph (sphereGraphPt u η)),
      sphereGraphPt u γ ∈ tsupport φ_sph := by
    intro u φ_sph γ hγ
    by_contra hnot
    have hγ_lt : ‖γ‖ < 1 := by
      have hb := tsupport_sphereChartCutoff_subset u (tsupport_mul_subset_left hγ)
      rw [mem_ball_zero_iff] at hb; linarith
    have hev : (fun η : SphereTangent n u ↦
        sphereChartCutoff u η * φ_sph (sphereGraphPt u η)) =ᶠ[𝓝 γ] 0 := by
      filter_upwards [((continuousOn_sphereGraphPt u).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hγ_lt))).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hnot)] with η hη
      simp [hη]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hγ
  refine ⟨χ_plus, χ_minus, k, u_away, ψ_away,
    hχp_cd0, hχm_cd0, hψ_cd0, hχp_supp, hχm_supp, hψ_supp,
    hχp_0, hχm_0,
    fun γ hγ ↦ hχp_s (hsupp_map w χp_sph γ hγ),
    fun γ hγ ↦ hχm_s (hsupp_map (-w) χm_sph γ hγ),
    fun i γ hγ ↦ (hψ_s i (hsupp_map (u_away i) (ψ_sph i) γ hγ)).2,
    fun s ↦ ?_⟩
  let p : SpacetimeVec d n := (s • θ, s • (w : TimeVec n))
  let I_pv : sphere (0 : TimeVec n) 1 → ℂ := fun σ ↦
    pvIntegral (nearKernelSchwartz hm f p σ)
  have hI_cont : Continuous I_pv := by
    have heq : I_pv = fun σ : sphere (0 : TimeVec n) 1 ↦
        pvIntegral (nearKernelDerivSchwartz hm f σ 0 p Fin.elim0) := by
      ext σ; dsimp only [I_pv]
      congr 1; ext x; rw [← iteratedFDeriv_nearKernelSchwartz hm]; simp
    rw [heq]
    exact continuous_pvIntegral_nearKernelDeriv hm f 0 p Fin.elim0
  have hcont_of_chart : ∀ (u : sphere (0 : TimeVec n) 1)
      (φ_sph : sphere (0 : TimeVec n) 1 → ℝ)
      (_hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
        sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)))
      (_hφ_supp : tsupport φ_sph ⊆
        {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}),
      Continuous φ_sph := by
    intro u φ_sph hφ_cd hφ_supp
    let χ_loc : SphereTangent n u → ℝ :=
      fun γ ↦ sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)
    rw [continuous_iff_continuousAt]; intro σ₀
    by_cases hσ₀ : 1 / 2 < ⟪(u : TimeVec n), (σ₀ : TimeVec n)⟫_ℝ
    · have hopen : IsOpen {σ : sphere (0 : TimeVec n) 1 |
          1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ} :=
        isOpen_lt continuous_const
          ((innerSL ℝ (u : TimeVec n)).continuous.comp continuous_subtype_val)
      let proj_u : sphere (0 : TimeVec n) 1 → SphereTangent n u := fun σ ↦
        ⟨(σ : TimeVec n) - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ • (u : TimeVec n), by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          simp [inner_sub_left, inner_smul_left, norm_eq_of_mem_sphere, real_inner_comm]⟩
      have hproj_cont : Continuous proj_u :=
        Continuous.subtype_mk
          ((continuous_subtype_val).sub
            (((innerSL ℝ (u : TimeVec n)).continuous.comp continuous_subtype_val).smul
              continuous_const)) _
      have hev : φ_sph =ᶠ[𝓝 σ₀] χ_loc ∘ proj_u := by
        filter_upwards [hopen.mem_nhds hσ₀] with σ
          (hσ : 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ)
        have hle1 : ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ≤ 1 := by
          calc ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ≤ ‖(u : TimeVec n)‖ * ‖(σ : TimeVec n)‖ :=
                real_inner_le_norm _ _
            _ = 1 := by simp [norm_eq_of_mem_sphere]
        have hnorm_sq : ‖proj_u σ‖ ^ 2 = 1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2 := by
          dsimp [proj_u]
          rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere σ, norm_eq_of_mem_sphere u,
            mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm (σ : TimeVec n)]
          ring
        have hγ_le : ‖proj_u σ‖ ≤ Real.sqrt 3 / 2 := by
          have h4 : ‖proj_u σ‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]
            nlinarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
        have hγ_le1 : ‖proj_u σ‖ ≤ 1 := by
          have h4 : ‖proj_u σ‖ ^ 2 ≤ 1 ^ 2 := by nlinarith
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp h4
        have hcut1 : sphereChartCutoff u (proj_u σ) = 1 :=
          sphereChartCutoff_eq_one_of_norm_le u hγ_le
        have hsg_eq : sphereGraphPt u (proj_u σ) = σ := by
          ext i
          rw [sphereGraphPt_coe_of_le u hγ_le1]
          rw [sphereGraph_def]; dsimp only [proj_u]
          rw [hnorm_sq, show 1 - (1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2) =
            ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2 by ring,
            Real.sqrt_sq (by linarith)]
          simp
        simp [χ_loc, hcut1, hsg_eq]
      exact (hφ_cd.continuous.comp hproj_cont).continuousAt.congr_of_eventuallyEq hev
    · have hnot_mem : σ₀ ∉ tsupport φ_sph := fun hm' ↦ hσ₀ (hφ_supp hm')
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hnot_mem)
  have hchart_term : ∀ (u : sphere (0 : TimeVec n) 1)
      (φ_sph : sphere (0 : TimeVec n) 1 → ℝ)
      (hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
        sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)))
      (hφ_supp : tsupport φ_sph ⊆
        {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}),
      (∫ σ : sphere (0 : TimeVec n) 1, ((φ_sph σ : ℝ) : ℂ) * I_pv σ ∂(unitSphereMeasure n)) =
        nearChartPrincipalValue hm f θ w u hφ_cd
          ((tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset u)) s := by
    intro u φ_sph hφ_cd hφ_supp
    let χ_loc : SphereTangent n u → ℝ :=
      fun γ ↦ sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)
    have hχ_loc_supp : tsupport χ_loc ⊆ ball (0 : SphereTangent n u) (7 / 8) :=
      (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset u)
    have hφ_sph_cont : Continuous φ_sph := hcont_of_chart u φ_sph hφ_cd hφ_supp
    have hrew_integrand :
        (fun γ : SphereTangent n u ↦
          ((sphereChartCutoff u γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (((φ_sph (sphereGraphPt u γ) : ℝ) : ℂ) * I_pv (sphereGraphPt u γ))) =
        fun γ : SphereTangent n u ↦
          ((chartJacobianCut u χ_loc γ : ℝ) : ℂ) * I_pv (sphereGraphPt u γ) := by
      ext γ
      by_cases hγ : ‖γ‖ ≤ 7 / 8
      · rw [chartJacobianCut_eq_of_le u χ_loc hγ]
        dsimp only [χ_loc]
        push_cast
        ring
      · push Not at hγ
        have hnot_c : γ ∉ tsupport (sphereChartCutoff u) := fun hm' ↦ by
          have hb := tsupport_sphereChartCutoff_subset u hm'; rw [mem_ball_zero_iff] at hb; linarith
        have hc0 : sphereChartCutoff u γ = 0 := image_eq_zero_of_notMem_tsupport hnot_c
        have hj0 : chartJacobianCut u χ_loc γ = 0 := by
          rw [chartJacobianCut_def]; split_ifs <;> simp [χ_loc, hc0]
        simp [hc0, hj0]
    rw [← integral_sphere_chart_pv_eq hm f θ w u hφ_cd hχ_loc_supp s]
    by_cases hn2 : 2 ≤ n
    · rw [integral_sphere_chart_of_tsupport_subset (g := fun σ ↦ ((φ_sph σ : ℝ) : ℂ) * I_pv σ)
        hn2 u ((Complex.continuous_ofReal.comp hφ_sph_cont).mul hI_cont)
        (fun σ hσ ↦ hφ_supp (closure_minimal (fun τ hτ ↦ subset_tsupport φ_sph fun h0 ↦
          (Function.mem_support.mp hτ) (by simp [h0])) isClosed_closure hσ))]
      exact integral_congr_ae (ae_of_all _ fun γ ↦ congrFun hrew_integrand γ)
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [integral_sphere_one_dim u]
      have hneg_zero : φ_sph (-u) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm' ↦ ?_
        have hlt := hφ_supp hm'
        dsimp only [mem_ofPred_eq] at hlt
        rw [show ((-u : sphere (0 : TimeVec 1) 1) : TimeVec 1) = -(u : TimeVec 1) from rfl,
          inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at hlt
        linarith
      simp only [hneg_zero, Complex.ofReal_zero, zero_mul, add_zero]
      rw [integral_subsingleton_innerProductSpace (finrank_sphereTangent u)]
      have h0_le : ‖(0 : SphereTangent 1 u)‖ ≤ 7 / 8 := by norm_num
      rw [chartJacobianCut_eq_of_le u χ_loc h0_le]
      simp [χ_loc, sphereChartCutoff_zero, sphereGraphPt_zero, I_pv, p]
  have hint_sph : ∀ φ_sph : sphere (0 : TimeVec n) 1 → ℝ, Continuous φ_sph →
      Integrable (fun σ : sphere (0 : TimeVec n) 1 ↦ ((φ_sph σ : ℝ) : ℂ) * I_pv σ)
        (unitSphereMeasure n) := fun φ_sph hφ ↦
    ((Complex.continuous_ofReal.comp hφ).mul hI_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hχp_supp' : tsupport χp_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ} :=
    fun σ hσ ↦ by have h1 := hχp_s hσ; dsimp only [mem_ofPred_eq] at h1 ⊢; linarith
  have hχm_supp' : tsupport χm_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n),
        (σ : TimeVec n)⟫_ℝ} := fun σ hσ ↦ by
    have h1 := hχm_s hσ; dsimp only [mem_ofPred_eq] at h1 ⊢
    rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl]
    linarith
  have hχp_sph_cont : Continuous χp_sph := hcont_of_chart w χp_sph hχp_cd0 hχp_supp'
  have hχm_sph_cont : Continuous χm_sph := hcont_of_chart (-w) χm_sph hχm_cd0 hχm_supp'
  have hψ_sph_cont : ∀ i : Fin k, Continuous (ψ_sph i) := fun i ↦
    hcont_of_chart (u_away i) (ψ_sph i) (hψ_cd0 i) (fun σ hσ ↦ (hψ_s i hσ).1)
  rw [particularNear_def]
  have hpoint : (fun σ : sphere (0 : TimeVec n) 1 ↦ I_pv σ) =
      fun σ : sphere (0 : TimeVec n) 1 ↦
        (((χp_sph σ : ℝ) : ℂ) * I_pv σ + ((χm_sph σ : ℝ) : ℂ) * I_pv σ) +
          ∑ i : Fin k, ((ψ_sph i σ : ℝ) : ℂ) * I_pv σ := by
    ext σ
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ) * I_pv σ) (hsum σ)
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one,
      add_mul, Finset.sum_mul, one_mul] at h1
    exact h1.symm
  change ∫ σ : sphere (0 : TimeVec n) 1, I_pv σ ∂(unitSphereMeasure n) = _
  have hint_finset : ∀ s : Finset (Fin k), Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦ ∑ i ∈ s, ((ψ_sph i σ : ℝ) : ℂ) * I_pv σ)
      (unitSphereMeasure n) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hint_sph (ψ_sph i) (hψ_sph_cont i)).add ih
  have hint_sum : Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦ ∑ i : Fin k, ((ψ_sph i σ : ℝ) : ℂ) * I_pv σ)
      (unitSphereMeasure n) := hint_finset Finset.univ
  have hint_pm : Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦
        ((χp_sph σ : ℝ) : ℂ) * I_pv σ + ((χm_sph σ : ℝ) : ℂ) * I_pv σ)
      (unitSphereMeasure n) :=
    (hint_sph χp_sph hχp_sph_cont).add (hint_sph χm_sph hχm_sph_cont)
  have hintegral_sum :
      (∫ σ : sphere (0 : TimeVec n) 1,
        ∑ i : Fin k, ((ψ_sph i σ : ℝ) : ℂ) * I_pv σ ∂(unitSphereMeasure n)) =
        ∑ i : Fin k,
          ∫ σ : sphere (0 : TimeVec n) 1,
            ((ψ_sph i σ : ℝ) : ℂ) * I_pv σ ∂(unitSphereMeasure n) := by
    classical
    induction Finset.univ (α := Fin k) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hint_sph (ψ_sph i) (hψ_sph_cont i)) (hint_finset s), ih]
  rw [hpoint, integral_add hint_pm hint_sum,
    integral_add (hint_sph χp_sph hχp_sph_cont) (hint_sph χm_sph hχm_sph_cont),
    hintegral_sum]
  rw [hchart_term w χp_sph hχp_cd0 hχp_supp', hchart_term (-w) χm_sph hχm_cd0 hχm_supp']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hchart_term (u_away i) (ψ_sph i) (hψ_cd0 i) (fun σ hσ ↦ (hψ_s i hσ).1)

/-- Rapid $O(|s|^{-N})$ decay (`Lemma 2`) for a local spherical chart
principal-value integral supported away from the poles $\pm w$ (lines 747–758 of `main.tex`). -/
theorem nearChart_away_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    {δ_cap : ℝ} (hδ0 : 0 < δ_cap)
    (haway : ∀ γ ∈ tsupport χ,
      |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ| ≤ 1 - δ_cap / 2)
    (N : ℕ) :
    (fun s : ℝ ↦ nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let A : 𝓢(E' × ℝ, ℂ) := nearChartAmpSchwartz hm f u hχ_cd hχ_supp
  let Φ : E' × ℝ → ℝ := nearChartPhaseLp m θ w u
  have hΦ : HasPolyDerivativeBound Φ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  by_cases hχ_empty : (tsupport χ).Nonempty
  · let g_ang : SphereTangent n u → ℝ :=
      fun γ ↦ ‖fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ‖
    have hg_cont : ContinuousOn g_ang (tsupport χ) := by
      have hcd_sph : ContDiffOn ℝ ∞
          (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
          (ball (0 : SphereTangent n u) 1) :=
        (innerSL ℝ (w : TimeVec n)).contDiff.comp_contDiffOn (contDiffOn_sphereGraph u)
      have hfd_cont : ContinuousOn
          (fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ))
          (ball (0 : SphereTangent n u) 1) :=
        (hcd_sph.fderiv_of_isOpen (m := 1) isOpen_ball (by simp)).continuousOn
      exact hfd_cont.norm.mono (hχ_supp.trans (ball_subset_ball (by norm_num)))
    have hK_comp : IsCompact (tsupport χ) :=
      (isCompact_closedBall (0 : SphereTangent n u) 1).of_isClosed_subset isClosed_closure
        (hχ_supp.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
    obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ := hK_comp.exists_isMinOn hχ_empty hg_cont
    have hγ₀_lt : ‖γ₀‖ < 1 := by
      have hb := hχ_supp hγ₀_mem; rw [mem_ball_zero_iff] at hb; linarith
    have hγ₀_le : ‖γ₀‖ ≤ 1 := hγ₀_lt.le
    have haway0 := haway γ₀ hγ₀_mem
    rw [sphereGraphPt_coe_of_le u hγ₀_le] at haway0
    have hne_pos : sphereGraph u γ₀ ≠ (w : TimeVec n) := by
      intro heq
      rw [heq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, abs_one] at haway0
      linarith
    have hne_neg : sphereGraph u γ₀ ≠ -(w : TimeVec n) := by
      intro heq
      rw [heq, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
        abs_neg, abs_one] at haway0
      linarith
    have hc_ang_pos : 0 < g_ang γ₀ :=
      norm_pos_iff.mpr (fderiv_inner_sphereGraph_ne_zero u w hγ₀_lt hne_pos hne_neg)
    let c_grad : ℝ := (7 / 8) * m * g_ang γ₀
    have hc_grad_pos : 0 < c_grad := by positivity
    have hgrad_lb : ∀ q ∈ tsupport (A : E' × ℝ → ℂ),
        c_grad * (1 + ‖q‖) ^ (-((0 : ℕ) : ℝ)) ≤ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ := by
      intro q hq
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      have hq_sub := tsupport_nearChartAmpSchwartz_subset hm f u hχ_cd hχ_supp hq
      have hγ_mem : q.1.ofLp.2 ∈ tsupport χ := hq_sub.1
      have hy_le : |q.2| ≤ 1 / 8 := hq_sub.2
      have hγ_lt : ‖q.1.ofLp.2‖ < 7 / 8 := by
        simpa [mem_ball_zero_iff] using hχ_supp hγ_mem
      have hPhi_ev : (fun x' : E' ↦ Φ (x', q.2)) =ᶠ[𝓝 q.1]
          fun x' : E' ↦ ⟪θ, x'.ofLp.1⟫_ℝ -
            ⟪(w : TimeVec n), sphereGraph u x'.ofLp.2⟫_ℝ * radialBridge q.2 *
              energyFactor m x'.ofLp.1 := by
        have hopen : IsOpen {x' : E' | ‖x'.ofLp.2‖ < 7 / 8} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hγ_lt] with x' (hx' : ‖x'.ofLp.2‖ < 7 / 8)
        dsimp only [Φ]; rw [nearChartPhaseLp_def]
        rw [sphereGraphGlobal_eq_of_le u hx'.le]
      let L_grad := ∇ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
        q.1.ofLp.2
      have hL_norm : ‖L_grad‖ = g_ang q.1.ofLp.2 := by
        dsimp only [L_grad, g_ang, gradient]
        rw [LinearIsometryEquiv.norm_map]
      have hL_ne : L_grad ≠ 0 := by
        rw [← norm_ne_zero_iff, hL_norm]
        exact ne_of_gt (lt_of_lt_of_le hc_ang_pos (hγ₀_min hγ_mem))
      let η : SphereTangent n u := ‖L_grad‖⁻¹ • L_grad
      have hη_norm : ‖η‖ = 1 := by
        have hL_pos : 0 < ‖L_grad‖ := norm_pos_iff.mpr hL_ne
        simpa [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)] using
          inv_mul_cancel₀ hL_pos.ne'
      have hfd_η : fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
          q.1.ofLp.2 η = g_ang q.1.ofLp.2 := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
        change ⟪L_grad, ‖L_grad‖⁻¹ • L_grad⟫_ℝ = g_ang q.1.ofLp.2
        rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hL_ne), hL_norm]
      let v_test : E' := WithLp.toLp 2 ((0 : SpaceVec d), η)
      have hv_norm : ‖v_test‖ = 1 := by
        have hsq : ‖v_test‖ ^ 2 = 1 ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [v_test, hη_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hfd_eval : fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1 v_test =
          -(radialBridge q.2 * energyFactor m q.1.ofLp.1 * g_ang q.1.ofLp.2) := by
        rw [hPhi_ev.fderiv_eq]
        have hcd_sph : DifferentiableAt ℝ
            (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) q.1.ofLp.2 :=
          ((innerSL ℝ (w : TimeVec n)).contDiff.comp_contDiffOn (contDiffOn_sphereGraph u)
            |>.differentiableOn (by simp)).differentiableAt
              (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
        let L_to : E' →L[ℝ] SpaceVec d × SphereTangent n u :=
          (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
        let pξ : E' →L[ℝ] SpaceVec d :=
          (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp L_to
        let pγ : E' →L[ℝ] SphereTangent n u :=
          (ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u)).comp L_to
        have hd1 : HasFDerivAt (fun x' : E' ↦ ⟪θ, x'.ofLp.1⟫_ℝ) ((innerSL ℝ θ).comp pξ) q.1 :=
          (innerSL ℝ θ).hasFDerivAt.comp q.1 pξ.hasFDerivAt
        have hd2 : HasFDerivAt (fun x' : E' ↦
            ⟪(w : TimeVec n), sphereGraph u x'.ofLp.2⟫_ℝ * radialBridge q.2 *
              energyFactor m x'.ofLp.1)
            (((fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
              q.1.ofLp.2).comp pγ).smulRight (radialBridge q.2 * energyFactor m q.1.ofLp.1) +
              (⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2) •
                (((Real.sqrt (‖q.1.ofLp.1‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ q.1.ofLp.1).comp pξ))
            q.1 := by
          have ha := (hcd_sph.hasFDerivAt.comp q.1 pγ.hasFDerivAt).mul_const (radialBridge q.2)
          have hb : HasFDerivAt (fun x' : E' ↦ energyFactor m x'.ofLp.1)
              (((Real.sqrt (‖q.1.ofLp.1‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ q.1.ofLp.1).comp pξ) q.1 := by
            have heq_f : (fun x' : E' ↦ energyFactor m x'.ofLp.1) =
                (fun η : SpaceVec d ↦ Real.sqrt (‖η‖ ^ 2 + m ^ 2)) ∘ pξ := by
              ext x'; rw [energyFactor_def]; rfl
            rw [heq_f]
            exact (hasFDerivAt_energy hm q.1.ofLp.1).comp q.1 pξ.hasFDerivAt
          refine (ha.mul hb).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro y
          have hpγ_q : pγ q.1 = q.1.ofLp.2 := rfl
          simp only [add_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, smul_eq_mul, Function.comp_apply, hpγ_q, energyFactor_def]
          ring
        have hd_sub := hd1.sub hd2
        have hpξ : pξ v_test = 0 := rfl
        have hpγ : pγ v_test = η := rfl
        rw [show (fun x' : E' ↦ ⟪θ, x'.ofLp.1⟫_ℝ -
            ⟪(w : TimeVec n), sphereGraph u x'.ofLp.2⟫_ℝ * radialBridge q.2 *
              energyFactor m x'.ofLp.1) =
            (fun x' : E' ↦ ⟪θ, x'.ofLp.1⟫_ℝ) -
            (fun x' : E' ↦ ⟪(w : TimeVec n), sphereGraph u x'.ofLp.2⟫_ℝ * radialBridge q.2 *
              energyFactor m x'.ofLp.1) from rfl, hd_sub.fderiv]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          hpξ, hpγ, map_zero, zero_sub, mul_zero, hfd_η]
        ring
      have hrb_ge : 7 / 8 ≤ radialBridge q.2 := by
        rw [radialBridge_eq_one_sub_of_abs_le (by linarith)]
        linarith [(abs_le.mp hy_le).2]
      have hrb_nn : 0 ≤ radialBridge q.2 := by linarith
      have hm_le : m ≤ energyFactor m q.1.ofLp.1 :=
        Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖q.1.ofLp.1‖])
      have he_pos : 0 < energyFactor m q.1.ofLp.1 := energyFactor_pos hm _
      have hg_nn : 0 ≤ g_ang q.1.ofLp.2 := norm_nonneg _
      have hg_ge : g_ang γ₀ ≤ g_ang q.1.ofLp.2 := hγ₀_min hγ_mem
      calc c_grad = (7 / 8) * m * g_ang γ₀ := rfl
        _ ≤ radialBridge q.2 * energyFactor m q.1.ofLp.1 * g_ang q.1.ofLp.2 := by gcongr
        _ = ‖fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1 v_test‖ := by
            rw [hfd_eval, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by positivity)]
        _ ≤ ‖fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ * ‖v_test‖ :=
            (fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1).le_opNorm _
        _ = ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ := by
            rw [hv_norm, mul_one, ← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact transversalNonstationaryPhase_pv_decay A hΦ hc_grad_pos hgrad_lb N
  · rw [not_nonempty_iff_eq_empty] at hχ_empty
    refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [nearChartPrincipalValue_def]
    have hA0 : ∀ q : E' × ℝ, A q = 0 := fun q ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hq ↦ ?_
      have h1 := (tsupport_nearChartAmpSchwartz_subset hm f u hχ_cd hχ_supp hq).1
      rw [hχ_empty] at h1
      exact h1
    have hfun0 : (fun q : E' × ℝ ↦ A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
        (0 : 𝓢(E' × ℝ, ℂ)) := by
      ext q; simp [hA0 q]
    change 0 = pvIntegral (fun q : E' × ℝ ↦ A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))
    rw [hfun0]
    exact (tendsto_nhds_unique (tendsto_pvTruncated 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun ε ↦ by
        rw [pvTruncated_def]; simp))).symm

end ChartPartitionAndAwayDecay

end Papers.arxiv_2210_17413
