/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chau, Ben Weinkove, "Instantaneous
   convexity breaking for the quasi-static droplet model", arXiv:2210.12281v2,
   https://arxiv.org/abs/2210.12281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.DropletFlow
public import PaperLib.Analysis.PDE.FreeBoundary.EscherGuidotti
public import Papers.arxiv_2210_12281.InitialData

import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import PaperLib.Analysis.FreeBoundary.BoundaryHolder
import PaperLib.Analysis.FreeBoundary.NormalGraph
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Instantaneous Convexity Breaking for the Quasi-Static Droplet Model

Formalizes Theorem 2.1 (via
`PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`) and proves Theorem 1.1 and
its concrete power-law specializations (`F(r) = r³ - 1` and `F(r) = r² - 1`) from Chau and
Weinkove, *Instantaneous convexity breaking for the quasi-static droplet model*
(`arXiv:2210.12281v2`, `main.tex`, Sections 1–3, lines 133–195 and 278–290).

Using the smooth convex initial domain `Ω₀ ⊆ ℝ²` and flat bottom segment `[x₀, x₁] × {0}`
constructed in `Papers.arxiv_2210_12281.InitialData`, together with short-time classical
well-posedness from `PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`, we
identify the outward unit normal along `[x₀, x₁] × {0}` as `(0, -1)`, extract the initial normal
velocity identity `∂_t ρ(0)(x, 0) = F(‖∇ u(x, 0)‖)`, deduce strict midpoint convexity of
`x ↦ ρ(t)(x, 0)` on `{x₀, (x₀ + x₁)/2, x₁}` for all `t ∈ (0, δ]`, and refute convexity of the
evolving droplet domain `normalGraphDomain _ _ (ρ t)` via the tubular collar closure
characterization.

## Main declarations

* `Papers.arxiv_2210_12281.escher_guidotti_short_time_existence`: Theorem 2.1,
  exposing short-time existence and overlap uniqueness from
  `PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`.
* `Papers.arxiv_2210_12281.instantaneous_convexity_breaking`: Theorem 1.1,
  proving instantaneous convexity breaking on `(0, δ]` for any speed law satisfying
  `TauCeti.PDE.IsConcavityGrowthSpeed`.
* `Papers.arxiv_2210_12281.instantaneous_convexity_breaking_cube_sub_one`,
  `Papers.arxiv_2210_12281.instantaneous_convexity_breaking_sq_sub_one`: concrete instantiations
  of Theorem 1.1 for the canonical droplet mobilities `F(r) = r³ - 1` and
  `F(r) = r² - 1`.

## Source correspondence

* `main.tex`:
  * Section 2, Theorem 2.1 (lines 187–191) —
    `Papers.arxiv_2210_12281.escher_guidotti_short_time_existence`.
  * Section 1, Question 1.1 & Theorem 1.1 (lines 133–151), and
    Section 3 proof (lines 278–290) —
    `Papers.arxiv_2210_12281.instantaneous_convexity_breaking`,
    `Papers.arxiv_2210_12281.instantaneous_convexity_breaking_cube_sub_one`,
    `Papers.arxiv_2210_12281.instantaneous_convexity_breaking_sq_sub_one`.

## Formalization notes

* See `Papers.arxiv_2210_12281.TriangleBase` and `README.md`
  (`## Formalization Notes`) regarding line 215 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12281

open Filter Metric Set Topology PaperLib.Analysis.FreeBoundary TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma chart_coord0_eq_zero_of_mem_frontier {n : ℕ} {hn : 0 < n}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hU : IsOpen U) (hΦ_cont : ContinuousOn Φ U)
    (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) (hzf : z ∈ frontier Ω) :
    Φ z ⟨0, hn⟩ = 0 := by
  have hnot_pos : ¬ 0 < Φ z ⟨0, hn⟩ := fun hpos ↦ by
    have hzΩ : z ∈ Ω := (hchart z hzU).mpr hpos
    exact hzf.2 (by rwa [hΩ_open.interior_eq])
  have hnot_neg : ¬ Φ z ⟨0, hn⟩ < 0 := fun hneg ↦ by
    let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
    have hcont0 : ContinuousOn (fun w ↦ Φ w ⟨0, hn⟩) U :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn hΦ_cont
    have hW_open : IsOpen W := hcont0.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨w, hwW, hwΩ⟩ := mem_closure_iff.mp hzf.1 W hW_open ⟨hzU, hneg⟩
    have hpos : 0 < Φ w ⟨0, hn⟩ := (hchart w hwW.1).mp hwΩ
    have hneg' : Φ w ⟨0, hn⟩ < 0 := hwW.2
    linarith
  exact le_antisymm (not_lt.mp hnot_pos) (not_lt.mp hnot_neg)

private lemma c1OutwardNormal_flat_bottom {Ω₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ₀ : IsSmoothConnectedDomain Ω₀) {x₀ x₁ : ℝ} (hx₀₁ : x₀ < x₁)
    (hupper : ∀ p ∈ Ω₀, 0 ≤ p 1)
    (hbot : ∀ x ∈ Icc x₀ x₁, WithLp.toLp 2 ![x, 0] ∈ frontier Ω₀) :
    ∀ x ∈ Icc x₀ x₁,
      c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![0, -1] := by
  have hC1 : IsC1Domain (by decide) Ω₀ := hΩ₀.isC1Domain (by decide)
  have h_open : ∀ x ∈ Ioo x₀ x₁,
      c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![0, -1] := by
    intro x hx
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    have hz : z ∈ frontier Ω₀ := hbot x (Ioo_subset_Icc_self hx)
    obtain ⟨U, V, Φ, Ψ, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
      ((isC1Domain_iff (by decide) Ω₀).mp hC1).2.2.2 z hz
    let ν : EuclideanSpace ℝ (Fin 2) := c1OutwardNormal (by decide) Ω₀ z
    have hν_eq : ν = -(‖∇ (fun w ↦ Φ w ⟨0, by decide⟩) z‖⁻¹ •
        ∇ (fun w ↦ Φ w ⟨0, by decide⟩) z) :=
      c1OutwardNormal_eq_of_chart hC1.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hzU hz
    have hν_norm : ‖ν‖ = 1 := norm_c1OutwardNormal hC1 hz
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ z + s • e₀
    have hγ_eq : ∀ s : ℝ, γ s = WithLp.toLp 2 ![x + s, 0] := fun s ↦ by
      ext i
      fin_cases i <;> simp [γ, z, e₀, PiLp.add_apply, PiLp.smul_apply]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hev_Ioo : ∀ᶠ s : ℝ in 𝓝 0, x + s ∈ Ioo x₀ x₁ :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_Ioo.mem_nhds hx)
    have hev_U : ∀ᶠ s : ℝ in 𝓝 0, γ s ∈ U :=
      hγ_cont.continuousAt.preimage_mem_nhds (by simpa [γ] using hU.mem_nhds hzU)
    have hev_zero : (fun s : ℝ ↦ Φ (γ s) ⟨0, by decide⟩) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hev_Ioo, hev_U] with s hs_Ioo hs_U
      exact chart_coord0_eq_zero_of_mem_frontier hC1.isOpen hU hΦcd.continuousOn hchart hs_U
        (by rw [hγ_eq s]; exact hbot (x + s) (Ioo_subset_Icc_self hs_Ioo))
    let gΦ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Φ w ⟨0, by decide⟩
    have hgΦ_diff : DifferentiableAt ℝ gΦ z := by
      let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) ⟨0, by decide⟩
      have hΦ_diff : DifferentiableAt ℝ Φ z :=
        (hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
      exact pr.differentiableAt.comp z hΦ_diff
    have hγ_deriv : HasDerivAt γ e₀ 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z).congr_deriv (one_smul ℝ e₀)
    have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ gΦ (γ s)) ⟪∇ gΦ z, e₀⟫_ℝ 0 := by
      have hf0 : HasFDerivAt gΦ (InnerProductSpace.toDual ℝ _ (∇ gΦ z)) (γ 0) := by
        simpa [γ] using hasGradientAt_iff_hasFDerivAt.mp hgΦ_diff.hasGradientAt
      exact (hf0.comp_hasDerivAt 0 hγ_deriv).congr_deriv (by simp)
    have hgrad_e₀ : ⟪∇ gΦ z, e₀⟫_ℝ = 0 :=
      (hcomp_deriv.congr_of_eventuallyEq hev_zero.symm).unique (hasDerivAt_const 0 (0 : ℝ))
    have hν_e₀ : ⟪ν, e₀⟫_ℝ = 0 := by
      rw [hν_eq, inner_neg_left, real_inner_smul_left, hgrad_e₀, mul_zero, neg_zero]
    have hν0 : ν 0 = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e₀] using hν_e₀
    have hν1_sq : ν 1 ^ 2 = 1 := by
      have hsq : ‖ν‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hν0] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rcases sq_eq_one_iff.mp hν1_sq with hν1 | hν1
    · exfalso
      have hν_pos : ν = WithLp.toLp 2 ![0, 1] := by
        ext i; fin_cases i <;> simp [hν0, hν1]
      obtain ⟨ε, hε_pos, hspec⟩ :=
        (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hC1)).2 z hz
      have hin := (hspec (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩).1
      have hnonneg := hupper (z - (ε / 2) • ν) hin
      have hval : (z - (ε / 2) • ν) 1 = -(ε / 2) := by
        simp [z, hν_pos, PiLp.sub_apply, PiLp.smul_apply]
      linarith
    · ext i
      dsimp only [ν] at hν0 hν1
      fin_cases i
      · simpa using hν0
      · simpa using hν1
  have hcont_fr : ContinuousOn (c1OutwardNormal (by decide) Ω₀) (frontier Ω₀) :=
    continuousOn_c1OutwardNormal hC1
  intro x hx
  have hx_cl : x ∈ closure (Ioo x₀ x₁) := by
    rw [closure_Ioo hx₀₁.ne]
    exact hx
  have hne : NeBot (𝓝[Ioo x₀ x₁] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  have hline_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) =
        fun s : ℝ ↦ WithLp.toLp 2 ![0, 0] + s • WithLp.toLp 2 ![1, 0] := by
      funext s; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have htend_fr : Tendsto (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0])
      (𝓝[Ioo x₀ x₁] x) (𝓝[frontier Ω₀] (WithLp.toLp 2 ![x, 0])) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hline_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbot s (Ioo_subset_Icc_self hs)
  have htend_val : Tendsto (fun s : ℝ ↦ c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![s, 0]))
      (𝓝[Ioo x₀ x₁] x) (𝓝 (c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![x, 0]))) :=
    (hcont_fr _ (hbot x hx)).tendsto.comp htend_fr
  have htend_const : Tendsto (fun s : ℝ ↦ c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![s, 0]))
      (𝓝[Ioo x₀ x₁] x) (𝓝 (WithLp.toLp 2 ![0, -1])) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h_open s hs).symm)
  exact tendsto_nhds_unique htend_val htend_const

/-- **Theorem 2.1 (Escher–Guidotti short-time classical well-posedness)**:
exposes short-time existence and overlap uniqueness for classical solutions to the quasi-static
droplet model with smooth connected bounded initial domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`) and real-analytic
increasing speed law `F : (0, ∞) → ℝ` (`F' > 0`), via
`PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`. -/
theorem escher_guidotti_short_time_existence {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hFa : AnalyticOnNhd ℝ F (Set.Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r) :
    (∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ) ∧
    (∀ (T₁ T₂ : ℝ) (ρ₁ ρ₂ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₁ ρ₁ →
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₂ ρ₂ →
        ∀ t ∈ Set.Icc 0 (min T₁ T₂), ρ₁ t = ρ₂ t) :=
  ⟨exists_classicalDropletSolution hn hΩ₀ hα hα1 hFa hFp,
   fun _ _ _ _ h₁ h₂ _ ht ↦
     eqOn_Icc_of_isClassicalDropletSolution hn hΩ₀ hα hα1 hFa hFp h₁ h₂ ht⟩

/-- **Theorem 1.1 (Instantaneous convexity breaking)**: assuming `F` satisfies the
contact-line concavity growth condition `TauCeti.PDE.IsConcavityGrowthSpeed F γ` (`F` real
analytic on `(0, ∞)`, `F' > 0`, `lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`), for any Hölder exponent
`α ∈ (0, 1)` there exist `δ > 0` and a smooth bounded convex domain `Ω₀ ⊆ ℝ²` such that the
classical droplet solution `Ω_t = normalGraphDomain _ _ (ρ t)` starting at `Ω₀` is non-convex
for every `t ∈ (0, δ]` (and likewise for every classical solution on its overlap with `(0, δ]`). -/
theorem instantaneous_convexity_breaking {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {F : ℝ → ℝ} {γ : ℝ} (hF : IsConcavityGrowthSpeed F γ) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      ∃ hΩ₀ : IsSmoothConnectedDomain Ω₀,
        Convex ℝ Ω₀ ∧ 0 < δ ∧
        ∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
          δ ≤ T ∧ IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 F T ρ ∧
          (∀ t ∈ Set.Ioc 0 δ, ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ t))) ∧
          ∀ (T' : ℝ) (ρ' : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
            IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 F T' ρ' →
              ∀ t ∈ Set.Ioc 0 (min δ T'),
                ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ' t)) := by
  rcases (isConcavityGrowthSpeed_iff F γ).mp hF with ⟨hγ, hFa, hFp, hlim⟩
  obtain ⟨Ω₀, x₀, x₁, hΩ₀, hconv, _, hx₀₁, hupper, hbot, hV_fun⟩ :=
    lemma_initialData_torsion hγ hFa hFp hlim
  have hV := hV_fun hΩ₀ hα hα1
  obtain ⟨⟨T, ρ, hsol⟩, huniq⟩ :=
    escher_guidotti_short_time_existence (by decide) hΩ₀ hα hα1 hFa hFp
  have hT : 0 < T := hsol.pos_time
  have h0 : ρ 0 = 0 := hsol.init_eq_zero
  let xm : ℝ := (x₀ + x₁) / 2
  have hxm_mem : xm ∈ Icc x₀ x₁ := ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩
  have hx₀_mem : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hx₀₁.le⟩
  have hx₁_mem : x₁ ∈ Icc x₀ x₁ := ⟨hx₀₁.le, le_rfl⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, 0]
  let zm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xm, 0]
  have hz₀ : z₀ ∈ frontier Ω₀ := hbot x₀ hx₀_mem
  have hz₁ : z₁ ∈ frontier Ω₀ := hbot x₁ hx₁_mem
  have hzm : zm ∈ frontier Ω₀ := hbot xm hxm_mem
  have hd₀ := hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution hsol hz₀
  have hd₁ := hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution hsol hz₁
  have hdm := hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution hsol hzm
  let φ : ℝ → ℝ := fun t ↦
    (boundaryEval hΩ₀.isBounded (ρ t) z₀ + boundaryEval hΩ₀.isBounded (ρ t) z₁) / 2 -
      boundaryEval hΩ₀.isBounded (ρ t) zm
  let hΩ₀_c2 : IsC2AlphaDomain (by decide) Ω₀ α := hΩ₀.toIsC2AlphaDomain (by decide) hα1.le
  let c : ℝ :=
    (F ‖normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2 z₀‖ +
      F ‖normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2 z₁‖) / 2 -
      F ‖normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2 zm‖
  have hc_pos : 0 < c := by
    dsimp only [c, zm, xm]
    linarith
  have hφ_deriv : HasDerivWithinAt φ c (Icc 0 T) 0 :=
    ((hd₀.add hd₁).div_const 2).sub hdm
  have hφ0 : φ 0 = 0 := by
    simp [φ, h0, boundaryEval_zero]
  have htend_slope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 c) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv
    refine hs.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < slope φ 0 t :=
    htend_slope (Ioi_mem_nhds hc_pos)
  obtain ⟨r₀, hr₀_pos, hr₀_prop⟩ :=
    (nhdsGT_basis 0).mem_iff.mp (hev_pos.and (Ioo_mem_nhdsGT hT))
  let δ : ℝ := min (r₀ / 2) (T / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (half_pos hT)
  have hδ_le_T : δ ≤ T := (min_le_right _ _).trans (half_le_self hT.le)
  have hδ_lt_r₀ : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have h_nonconv : ∀ (T' : ℝ) (ρ' : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 F T' ρ' →
      ∀ t ∈ Ioc 0 (min δ T'), ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ' t)) := by
    intro T' ρ' hsol' t ht hconv_t
    have ht_eq : ρ' t = ρ t :=
      huniq T' T ρ' ρ hsol' hsol t ⟨ht.1.le, le_min (ht.2.trans (min_le_right _ _))
        ((ht.2.trans (min_le_left _ _)).trans hδ_le_T)⟩
    rw [ht_eq] at hconv_t
    have ht_Ioo_r₀ : t ∈ Ioo 0 r₀ := ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans_lt hδ_lt_r₀⟩
    have hslope_pos : 0 < slope φ 0 t := (hr₀_prop ht_Ioo_r₀).1
    have hφt_pos : 0 < φ t := by
      rw [slope_def_field, sub_zero, hφ0, sub_zero] at hslope_pos
      exact (div_pos_iff_of_pos_right ht.1).mp hslope_pos
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans (min_le_left _ _)).trans hδ_le_T⟩
    have htNorm : boundaryC1Norm Ω₀ (ρ t) ≤ normalGraphThreshold (by decide) hΩ₀ :=
      hsol.boundaryC1Norm_le_threshold ht_Icc
    have hν_bot : ∀ x ∈ Icc x₀ x₁,
        c1OutwardNormal (by decide) Ω₀ (WithLp.toLp 2 ![x, 0]) = WithLp.toLp 2 ![0, -1] :=
      c1OutwardNormal_flat_bottom hΩ₀ hx₀₁ hupper hbot
    let ν₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    have hνz₀ : c1OutwardNormal (by decide) Ω₀ z₀ = ν₀ := hν_bot x₀ hx₀_mem
    have hνz₁ : c1OutwardNormal (by decide) Ω₀ z₁ = ν₀ := hν_bot x₁ hx₁_mem
    have hνzm : c1OutwardNormal (by decide) Ω₀ zm = ν₀ := hν_bot xm hxm_mem
    let y₀ : EuclideanSpace ℝ (Fin 2) := z₀ + boundaryEval hΩ₀.isBounded (ρ t) z₀ • ν₀
    let y₁ : EuclideanSpace ℝ (Fin 2) := z₁ + boundaryEval hΩ₀.isBounded (ρ t) z₁ • ν₀
    have hy₀_cl : y₀ ∈ closure (normalGraphDomain (by decide) hΩ₀ (ρ t)) := by
      refine frontier_subset_closure ?_
      rw [frontier_normalGraphDomain (by decide) hΩ₀ (ρ t) htNorm, mem_normalGraphSurface_iff]
      exact ⟨z₀, hz₀, by rw [hνz₀]⟩
    have hy₁_cl : y₁ ∈ closure (normalGraphDomain (by decide) hΩ₀ (ρ t)) := by
      refine frontier_subset_closure ?_
      rw [frontier_normalGraphDomain (by decide) hΩ₀ (ρ t) htNorm, mem_normalGraphSurface_iff]
      exact ⟨z₁, hz₁, by rw [hνz₁]⟩
    let q_mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₁
    have hq_cl : q_mid ∈ closure (normalGraphDomain (by decide) hΩ₀ (ρ t)) :=
      hconv_t.closure hy₀_cl hy₁_cl (by norm_num) (by norm_num) (by norm_num)
    let s_mid : ℝ :=
      (boundaryEval hΩ₀.isBounded (ρ t) z₀ + boundaryEval hΩ₀.isBounded (ρ t) z₁) / 2
    have hq_eq : q_mid = zm + s_mid • c1OutwardNormal (by decide) Ω₀ zm := by
      rw [hνzm]
      ext i
      fin_cases i
      · simp [q_mid, y₀, y₁, z₀, z₁, zm, xm, ν₀, s_mid, PiLp.add_apply, PiLp.smul_apply]
        ring
      · simp [q_mid, y₀, y₁, z₀, z₁, zm, ν₀, s_mid, PiLp.add_apply, PiLp.smul_apply]
        ring
    have hbd_eval : ∀ z, |boundaryEval hΩ₀.isBounded (ρ t) z| ≤
        tubularCollarRadius (by decide) hΩ₀ / 8 := fun z ↦ by
      have hle := (abs_boundaryEval_le_boundaryC1Norm hΩ₀.isBounded (ρ t) z).trans htNorm
      rw [normalGraphThreshold_def] at hle
      exact hle.trans (min_le_left _ _)
    have hs_mid_Ioo : s_mid ∈ Ioo (-(tubularCollarRadius (by decide) hΩ₀))
        (tubularCollarRadius (by decide) hΩ₀) := by
      have h0 := abs_le.mp (hbd_eval z₀)
      have h1 := abs_le.mp (hbd_eval z₁)
      have hδ₀ := tubularCollarRadius_pos (by decide) hΩ₀
      dsimp only [s_mid]
      exact ⟨by linarith, by linarith⟩
    have hq_N : q_mid ∈ tubularCollar (by decide) hΩ₀ := by
      rw [hq_eq, mem_tubularCollar_iff]
      exact ⟨zm, hzm, s_mid, hs_mid_Ioo, rfl⟩
    have hq_le := (mem_closure_normalGraphDomain_tubularCollar_iff (by decide) hΩ₀ htNorm hq_N).mp
      hq_cl
    rw [hq_eq, tubularProj_add_smul (by decide) hΩ₀ hzm hs_mid_Ioo,
      tubularSignedDist_add_smul (by decide) hΩ₀ hzm hs_mid_Ioo] at hq_le
    dsimp only [s_mid] at hq_le
    dsimp only [φ] at hφt_pos
    linarith
  refine ⟨Ω₀, δ, hΩ₀, hconv, hδ_pos, T, ρ, hδ_le_T, hsol, fun t ht ↦ ?_, h_nonconv⟩
  exact h_nonconv T ρ hsol t ⟨ht.1, le_min ht.2 (ht.2.trans hδ_le_T)⟩

/-- Concrete instantiation of Theorem 1.1 (`instantaneous_convexity_breaking`) for the
cubic-minus-one mobility `F(r) = r³ - 1` and any Hölder exponent `α ∈ (0, 1)`. -/
theorem instantaneous_convexity_breaking_cube_sub_one {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      ∃ hΩ₀ : IsSmoothConnectedDomain Ω₀,
        Convex ℝ Ω₀ ∧ 0 < δ ∧
        ∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
          δ ≤ T ∧
          IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 (fun r ↦ r ^ 3 - 1) T ρ ∧
          (∀ t ∈ Set.Ioc 0 δ, ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ t))) ∧
          ∀ (T' : ℝ) (ρ' : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
            IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 (fun r ↦ r ^ 3 - 1) T' ρ' →
              ∀ t ∈ Set.Ioc 0 (min δ T'), ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ' t)) :=
  instantaneous_convexity_breaking hα hα1 (isConcavityGrowthSpeed_cube_sub_one zero_lt_one)

/-- Concrete instantiation of Theorem 1.1 (`instantaneous_convexity_breaking`) for the
square-minus-one mobility `F(r) = r² - 1` and any Hölder exponent `α ∈ (0, 1)`. -/
theorem instantaneous_convexity_breaking_sq_sub_one {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      ∃ hΩ₀ : IsSmoothConnectedDomain Ω₀,
        Convex ℝ Ω₀ ∧ 0 < δ ∧
        ∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
          δ ≤ T ∧
          IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 (fun r ↦ r ^ 2 - 1) T ρ ∧
          (∀ t ∈ Set.Ioc 0 δ, ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ t))) ∧
          ∀ (T' : ℝ) (ρ' : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
            IsClassicalDropletSolution (by decide) hΩ₀ hα hα1 (fun r ↦ r ^ 2 - 1) T' ρ' →
              ∀ t ∈ Set.Ioc 0 (min δ T'), ¬ Convex ℝ (normalGraphDomain (by decide) hΩ₀ (ρ' t)) :=
  instantaneous_convexity_breaking hα hα1 (isConcavityGrowthSpeed_sq_sub_one zero_lt_one)

end Papers.arxiv_2210_12281

end
