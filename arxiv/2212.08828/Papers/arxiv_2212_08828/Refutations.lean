module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1),
   https://arxiv.org/abs/2212.08828, DOI: https://doi.org/10.1007/s40818-025-00228-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08828.Defs
public import Papers.arxiv_2212_08828.BalanceLaws
public import Papers.arxiv_2212_08828.HardyAndEnergy
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import all Papers.arxiv_2212_08828.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity, Classical/Energy Refutations, and Typo Counterexamples for `arXiv:2212.08828v1`

This module formalizes the joint standing-hypothesis non-vacuity witnesses, the counterexample
theorems refuting Theorem 1.3 (with origin boundary condition `φ_t|_{r=0} = 0`) and the Section 6
energy induction `(6.4)` and `(6.18)` of `arXiv:2212.08828v1` under standard Lean axioms, and
numerical/functional counterexamples to the four minor algebraic typos in `main.tex:439, 806, 974,
1004` repaired in `BalanceLaws.lean`. Strong-solution refutations (Theorems 1.4 and 1.5) live in
`Papers.«arxiv-2212.08828».StrongSolutionNoExistence`.

## Main declarations

- `nonvacuity_initialData_theorems_1_3_1_4_1_5`: smooth radial Gaussian initial data
  `((ε / 2) e^{-r²}, 0)` satisfy every initial-data hypothesis of Theorems 1.3, 1.4, and 1.5.
- `nonvacuity_classicalRadialSolution`: explicit constant-velocity affine witness showing that
  `IsClassicalRadialSolution` is non-vacuous.
- `dttW_zero_zero_eq_two_drr_zero`: exact origin acceleration identity `u_tt(0, 0) = 2 u_rr(0, 0)`
  whenever `u_t(0, 0) = 0`.
- `refutation_theorem_1_3_with_origin_bc`: refutes Theorem 1.3 under `φ_t|_{r=0} = 0`.
- `refutation_section6_energy_E1_and_M`: shows `φ_t(t, 0) < 0`, `E₁(t) = +∞`, and `M(t) = +∞`
  for every classical radial solution from `((ε / 2) e^{-r²}, 0)` without imposing `r = 0` BC for
  `t > 0`.
- `counterexample_balanceW1_line439`, `counterexample_detB_line806`,
  `counterexample_detD_line974`, `counterexample_hessian_eq_6_2_line1004`: concrete
  counterexamples to the compiled algebraic typos at `main.tex:439, 806, 974, 1004`.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

/-! ### 1. Standing-Hypothesis Non-Vacuity Witness -/

/-- For every `ε > 0`, the smooth radial Gaussian datum `((ε / 2) e^{-r²}, 0)` satisfies every
initial-data hypothesis of Theorems 1.3, 1.4, and 1.5 (`main.tex:159-191`), including
`‖(φ₀, φ₁)‖² = ε² / 2 < ε²` and strict time-likeness `Δ ≥ 1`. -/
theorem nonvacuity_initialData_theorems_1_3_1_4_1_5 {ε : ℝ} (hε : 0 < ε) :
    let φ₀ : R2 → ℝ := gaussianInitial (ε / 2)
    let φ₁ : R2 → ℝ := 0
    Function.IsRadial φ₀ ∧ Function.IsRadial φ₁ ∧
    ContDiff ℝ ⊤ φ₀ ∧ ContDiff ℝ ⊤ φ₁ ∧
    radialProfile1 φ₁ 0 = 0 ∧
    MemH2Rad (radialProfile1 φ₀) ∧ MemH1Rad (radialProfile1 φ₁) ∧
    initialDataNormSq φ₀ φ₁ = ε ^ 2 / 2 ∧
    initialDataNormSq φ₀ φ₁ < ε ^ 2 ∧
    ∀ r ≥ 0,
      1 ≤ 1 + (deriv (radialProfile1 φ₀) r) ^ 2 - (radialProfile1 φ₁ r) ^ 2 := by
  dsimp only
  have hrad0 : Function.IsRadial (gaussianInitial (ε / 2)) := isRadial_gaussianInitial (ε / 2)
  have hrad1 : Function.IsRadial (0 : R2 → ℝ) := fun _ _ _ ↦ rfl
  have hc0 : ContDiff ℝ ⊤ (gaussianInitial (ε / 2)) := contDiff_gaussianInitial (ε / 2)
  have hc1 : ContDiff ℝ ⊤ (0 : R2 → ℝ) := contDiff_const
  have h0 : radialProfile1 (0 : R2 → ℝ) 0 = 0 := by rw [radialProfile1_def]; rfl
  have hmem2 : MemH2Rad (radialProfile1 (gaussianInitial (ε / 2))) := by
    rw [radialProfile1_gaussianInitial]
    exact memH2Rad_gaussianProfile (ε / 2)
  have hmem1 : MemH1Rad (radialProfile1 (0 : R2 → ℝ)) := by
    have h0eq : radialProfile1 (0 : R2 → ℝ) = 0 := funext fun r ↦ by rw [radialProfile1_def]; rfl
    rw [h0eq]
    exact memH1Rad_zero
  have hnorm : initialDataNormSq (gaussianInitial (ε / 2)) 0 = ε ^ 2 / 2 := by
    rw [initialDataNormSq_gaussian]
    ring
  have hlt : initialDataNormSq (gaussianInitial (ε / 2)) 0 < ε ^ 2 := by
    rw [hnorm]
    nlinarith [sq_pos_of_pos hε]
  have htl : ∀ r ≥ 0,
      1 ≤ 1 + (deriv (radialProfile1 (gaussianInitial (ε / 2))) r) ^ 2 -
        (radialProfile1 (0 : R2 → ℝ) r) ^ 2 := by
    intro r _
    have hz : radialProfile1 (0 : R2 → ℝ) r = 0 := by rw [radialProfile1_def]; rfl
    rw [hz]
    nlinarith [sq_nonneg (deriv (radialProfile1 (gaussianInitial (ε / 2))) r)]
  exact ⟨hrad0, hrad1, hc0, hc1, h0, hmem2, hmem1, hnorm, hlt, htl⟩

/-- Explicit constant-velocity affine witness `(t, x) ↦ 1 + t / 2` showing that
`IsClassicalRadialSolution` is non-vacuous with `Δ = 3 / 4 > 0`. -/
theorem nonvacuity_classicalRadialSolution :
    IsClassicalRadialSolution (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) 1
      (fun t _ ↦ 1 + t / 2) := by
  let φ : ℝ → R2 → ℝ := fun t _ ↦ 1 + t / 2
  let u : ℝ → ℝ → ℝ := radialProfile φ
  have hu_eq : ∀ t r, u t r = 1 + t / 2 := fun t r ↦ by
    dsimp [u]
    rw [radialProfile_def]
  have hdt_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, dtW 1 u t r = 1 / 2 := by
    intro t ht r
    rw [dtW_def]
    have hd : HasDerivWithinAt (fun s : ℝ ↦ u s r) (1 / 2) (Icc 0 1) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s / 2) (1 / 2) t := by
        simpa using ((hasDerivAt_id t).div_const 2).const_add (1 : ℝ)
      exact hlin.hasDerivWithinAt.congr (fun s _ ↦ hu_eq s r) (hu_eq t r)
    exact hd.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  have hdr_eq : ∀ t r : ℝ, dr u t r = 0 := by
    intro t r
    rw [dr_def]
    have hfun : (fun ρ : ℝ ↦ u t ρ) = fun _ ↦ 1 + t / 2 := funext (hu_eq t)
    rw [hfun, deriv_const]
  have hΔ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, radialDelta 1 u t r = 3 / 4 := by
    intro t ht r
    rw [radialDelta_def, hdr_eq t r, hdt_eq t ht r]
    norm_num
  refine ⟨one_pos, fun _ _ _ _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : Function.uncurry φ = fun p : ℝ × R2 ↦ (1 : ℝ) + p.1 / 2 := rfl
    rw [heq]
    exact (contDiff_const.add (contDiff_fst.div_const 2)).contDiffOn
  · intro t ht r _
    rw [hΔ_eq t ht r]
    norm_num
  · intro t ht r _
    have h1 : derivWithin (fun s ↦ r * dtW 1 u s r / Real.sqrt (radialDelta 1 u s r))
        (Icc 0 1) t = 0 := by
      have hc : HasDerivWithinAt
          (fun s ↦ r * dtW 1 u s r / Real.sqrt (radialDelta 1 u s r))
          0 (Icc 0 1) t := by
        refine (hasDerivWithinAt_const t (Icc 0 1)
          (r * (1 / 2) / Real.sqrt (3 / 4))).congr ?_ ?_
        · intro s hs
          rw [hdt_eq s hs r, hΔ_eq s hs r]
        · rw [hdt_eq t ht r, hΔ_eq t ht r]
      exact hc.derivWithin (uniqueDiffOn_Icc one_pos t ht)
    have h2 : deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta 1 u t ρ)) r = 0 := by
      have hfun : (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta 1 u t ρ)) = fun _ ↦ (0 : ℝ) := by
        ext ρ
        rw [hdr_eq t ρ]
        simp
      rw [hfun, deriv_const]
    rw [h1, h2, sub_zero]
  · intro x
    norm_num
  · intro r _
    rw [hdt_eq 0 ⟨le_rfl, zero_le_one⟩ r, radialProfile1_def]

/-! ### 2. Origin Acceleration Identity and Refutation of Theorem 1.3 -/

/-- Exact origin acceleration identity `u_tt(0, 0) = 2 u_rr(0, 0)` for any classical radial
solution with `φ₁(0) = 0`, obtained by dividing `(1.5)` by `r > 0` and taking `r → 0⁺`. -/
theorem dttW_zero_zero_eq_two_drr_zero {φ₀ φ₁ : R2 → ℝ} {T : ℝ}
    {φ : ℝ → R2 → ℝ}
    (hsol : IsClassicalRadialSolution φ₀ φ₁ T φ)
    (hvel0 : radialProfile1 φ₁ 0 = 0) :
    dttW T (radialProfile φ) 0 0 = 2 * deriv (deriv (radialProfile1 φ₀)) 0 := by
  let u : ℝ → ℝ → ℝ := radialProfile φ
  have hT : 0 < T := hsol.hT
  have hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    contDiffOn_radialProfile hsol.contDiff
  have hq : IsQuasilinearRadialEq T u :=
    (isRadialExtremalEq_iff_isQuasilinearRadialEq hT hu hsol.timelike).mp hsol.pde
  obtain ⟨_, _, _, _, _, hdrr⟩ := radialProfile_partials hT hu
  obtain ⟨hdt_c, hdr_c, hdtt_c, hdtr_c, hdrr_c⟩ := radialProfile_cont_partials hT hu
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hdt0 : dtW T u 0 0 = 0 := (hsol.init_vel 0 le_rfl).trans hvel0
  have hdr0 : dr u 0 0 = 0 := dr_radialProfile_zero hsol.radial hsol.contDiff h0T
  have hline : Continuous (fun r : ℝ ↦ ((0 : ℝ), r)) := continuous_const.prodMk continuous_id
  have hsub : ∀ r : ℝ, ((0 : ℝ), r) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := fun r ↦ ⟨h0T, mem_univ r⟩
  have hlim_dt : Tendsto (fun r ↦ dtW T u 0 r) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r ↦ dtW T u 0 r) := hdt_c.comp_continuous hline hsub
    simpa [hdt0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dr : Tendsto (fun r ↦ dr u 0 r) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r ↦ dr u 0 r) := hdr_c.comp_continuous hline hsub
    simpa [hdr0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_dtt : Tendsto (fun r ↦ dttW T u 0 r) (𝓝[>] 0) (𝓝 (dttW T u 0 0)) :=
    ((hdtt_c.comp_continuous hline hsub).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_dtr : Tendsto (fun r ↦ dtrW T u 0 r) (𝓝[>] 0) (𝓝 (dtrW T u 0 0)) :=
    ((hdtr_c.comp_continuous hline hsub).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_drr : Tendsto (fun r ↦ drr u 0 r) (𝓝[>] 0) (𝓝 (drr u 0 0)) :=
    ((hdrr_c.comp_continuous hline hsub).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_Δ : Tendsto (fun r ↦ radialDelta T u 0 r) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun r ↦ radialDelta T u 0 r) =
        fun r ↦ 1 + (dr u 0 r) ^ 2 - (dtW T u 0 r) ^ 2 := funext fun r ↦ radialDelta_def T u 0 r
    rw [heq]
    simpa using ((tendsto_const_nhds.add (hlim_dr.pow 2)).sub (hlim_dt.pow 2))
  have hlim_slope : Tendsto (fun r ↦ dr u 0 r / r) (𝓝[>] 0) (𝓝 (drr u 0 0)) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hdrr 0 h0T 0)).mono_left
      (nhdsWithin_mono 0 fun (r : ℝ) (h : r ∈ Ioi (0 : ℝ)) ↦ ne_of_gt h)
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope, hdr0, smul_eq_mul, div_eq_inv_mul]
  have heq_pos :
      (fun r ↦ (1 - (dtW T u 0 r) ^ 2) * drr u 0 r) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r ↦ dttW T u 0 r * (1 + (dr u 0 r) ^ 2) -
        2 * dtW T u 0 r * dr u 0 r * dtrW T u 0 r -
        (dr u 0 r / r) * radialDelta T u 0 r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hqr := hq 0 h0T r hr
    apply mul_left_cancel₀ (hr.ne' : r ≠ 0)
    calc r * ((1 - (dtW T u 0 r) ^ 2) * drr u 0 r)
        = r * (1 - (dtW T u 0 r) ^ 2) * drr u 0 r := by ring
      _ = r * dttW T u 0 r * (1 + (dr u 0 r) ^ 2) -
            2 * r * dtW T u 0 r * dr u 0 r * dtrW T u 0 r -
            dr u 0 r * radialDelta T u 0 r := hqr
      _ = r * (dttW T u 0 r * (1 + (dr u 0 r) ^ 2) -
            2 * dtW T u 0 r * dr u 0 r * dtrW T u 0 r -
            (dr u 0 r / r) * radialDelta T u 0 r) := by
          field_simp [hr.ne']
  have hL : Tendsto (fun r ↦ (1 - (dtW T u 0 r) ^ 2) * drr u 0 r)
      (𝓝[>] 0) (𝓝 (drr u 0 0)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_dt.pow 2)).mul hlim_drr
  have hR : Tendsto (fun r ↦ dttW T u 0 r * (1 + (dr u 0 r) ^ 2) -
      2 * dtW T u 0 r * dr u 0 r * dtrW T u 0 r -
      (dr u 0 r / r) * radialDelta T u 0 r)
      (𝓝[>] 0) (𝓝 (dttW T u 0 0 - drr u 0 0)) := by
    have h1 := hlim_dtt.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hlim_dr.pow 2))
    have h2 := (((tendsto_const_nhds (x := (2 : ℝ))).mul hlim_dt).mul hlim_dr).mul hlim_dtr
    have h3 := hlim_slope.mul hlim_Δ
    simpa using (h1.sub h2).sub h3
  have huniq := tendsto_nhds_unique hL (hR.congr' heq_pos.symm)
  have hu0 : (fun r ↦ u 0 r) = radialProfile1 φ₀ :=
    funext fun r ↦ by
      rw [show u 0 r = radialProfile φ 0 r from rfl, radialProfile_def,
        radialProfile1_def, hsol.init_pos]
  have hdr_eq : (fun r ↦ dr u 0 r) = deriv (radialProfile1 φ₀) :=
    funext fun r ↦ by rw [dr_def, hu0]
  have hdrr_eq : drr u 0 0 = deriv (deriv (radialProfile1 φ₀)) 0 := by
    rw [drr_def, hdr_eq]
  linarith

/-- Refutation of Theorem 1.3 (`\label{1.3}`, `main.tex:174-176`) under the paper's standing
boundary condition `φ_t|_{r=0} = 0`: no classical radial solution exists for any `ε > 0` and
`T > 0` from initial data `((ε / 2) e^{-r²}, 0)`. -/
theorem refutation_theorem_1_3_with_origin_bc {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ¬ ∃ φ : ℝ → R2 → ℝ,
      IsClassicalRadialSolution (gaussianInitial (ε / 2)) 0 T φ ∧
      ∀ t ∈ Icc 0 T, dtW T (radialProfile φ) t 0 = 0 := by
  rintro ⟨φ, hsol, hbc⟩
  have hdtt := dttW_zero_zero_eq_two_drr_zero hsol (by rw [radialProfile1_def]; rfl)
  rw [radialProfile1_gaussianInitial, deriv_deriv_gaussianProfile] at hdtt
  have hdtt_neg : dttW T (radialProfile φ) 0 0 = -2 * ε := by
    rw [hdtt]
    norm_num
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hd0 : HasDerivWithinAt (fun t ↦ dtW T (radialProfile φ) t 0) 0 (Icc 0 T) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (0 : ℝ)).congr
      (fun t ht ↦ hbc t ht) (hbc 0 h0T)
  have hdtt_zero : dttW T (radialProfile φ) 0 0 = 0 := by
    rw [dttW_def]
    exact hd0.derivWithin (uniqueDiffOn_Icc hT 0 h0T)
  linarith

/-! ### 3. Refutation of Section 6 Energy Induction `(6.4)` and `(6.18)` -/

private lemma not_integrableOn_const_div_r {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ¬ IntegrableOn (fun r : ℝ ↦ c * r⁻¹) (Ioc 0 δ) := by
  intro hint
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 0 δ) :=
    IntegrableOn.congr_fun (hint.const_mul c⁻¹)
      (fun r _ ↦ by field_simp [hc.ne']) measurableSet_Ioc
  have hivl : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr hint_inv
  rw [intervalIntegrable_inv_iff, uIcc_of_le hδ.le] at hivl
  rcases hivl with h0 | h0
  · exact hδ.ne h0
  · exact h0 ⟨le_rfl, hδ.le⟩

private lemma not_integrableOn_of_lower_bound_div_r {f : ℝ → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hf : ∀ r ∈ Ioc 0 δ, c * r⁻¹ ≤ f r) :
    ¬ IntegrableOn f (Ioc 0 δ) := by
  intro hint
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ c * r⁻¹) (volume.restrict (Ioc 0 δ)) :=
    (continuousOn_const.fun_mul
      (continuousOn_id.inv₀ fun r (hr : r ∈ Ioc 0 δ) ↦ hr.1.ne')).aestronglyMeasurable
      measurableSet_Ioc
  have hmono : IntegrableOn (fun r : ℝ ↦ c * r⁻¹) (Ioc 0 δ) :=
    hint.mono' hmeas <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := hr.1
      have hpos : 0 ≤ c * r⁻¹ := by positivity
      rw [Real.norm_of_nonneg hpos]
      exact hf r hr
  exact not_integrableOn_const_div_r hc hδ hmono

/-- Refutation of Section 6 energy induction `(6.18)` (`\label{sme}`, `main.tex:1136-1147`) and
`(6.4)` (`main.tex:1015-1021`): for EVERY classical radial solution from
`((ε / 2) e^{-r²}, 0)` (assuming `φ_t|_{r=0} = 0` only at `t = 0`), `φ_t(t, 0) < 0` on an
initial interval `(0, t₁]`, forcing `φ_t(t) ∉ H¹_rad`, `E₁(t) = +∞`, and `M(t) = +∞`. -/
theorem refutation_section6_energy_E1_and_M {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {φ : ℝ → R2 → ℝ}
    (hsol : IsClassicalRadialSolution (gaussianInitial (ε / 2)) 0 T φ) :
    ∃ t₁ ∈ Ioc 0 T,
      (∀ t ∈ Ioc 0 t₁,
        dtW T (radialProfile φ) t 0 < 0 ∧
        ¬ MemH1Rad (dtW T (radialProfile φ) t) ∧
        ¬ IntegrableOn
          (fun r : ℝ ↦ ((dtW T (radialProfile φ) t r) ^ 2 +
            (dr (radialProfile φ) t r) ^ 2) / r)
          (Ioi 0)) ∧
      (∀ t ∈ Ioc 0 T,
        ¬ IntegrableOn
          (fun p : ℝ × ℝ ↦ ((dtW T (radialProfile φ) p.1 p.2) ^ 2 +
            (dr (radialProfile φ) p.1 p.2) ^ 2) / p.2 ^ 2)
          (Ioc 0 t ×ˢ Ioi 0)) := by
  let u : ℝ → ℝ → ℝ := radialProfile φ
  have hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    contDiffOn_radialProfile hsol.contDiff
  obtain ⟨_, _, hdtt, _, _, _⟩ := radialProfile_partials hT hu
  obtain ⟨hdt_c, _, _, _, _⟩ := radialProfile_cont_partials hT hu
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hdt0 : dtW T u 0 0 = 0 := (hsol.init_vel 0 le_rfl).trans (by rw [radialProfile1_def]; rfl)
  have hdtt0 : dttW T u 0 0 = -2 * ε := by
    have h1 := dttW_zero_zero_eq_two_drr_zero hsol (by rw [radialProfile1_def]; rfl)
    rw [radialProfile1_gaussianInitial, deriv_deriv_gaussianProfile] at h1
    rw [h1]
    norm_num
  have hsl : Tendsto (slope (fun s ↦ dtW T u s 0) 0) (𝓝[Icc 0 T \ {0}] 0) (𝓝 (-2 * ε)) := by
    have hderiv := hdtt 0 h0T 0
    rw [hdtt0] at hderiv
    exact hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ t in 𝓝[Icc 0 T \ {0}] (0 : ℝ),
      slope (fun s ↦ dtW T u s 0) 0 t < 0 :=
    hsl (Iio_mem_nhds (by linarith : -2 * ε < 0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t₁ : ℝ := min T (δ / 2)
  have ht₁_pos : 0 < t₁ := lt_min hT (half_pos hδ_pos)
  have ht₁_le_T : t₁ ≤ T := min_le_left _ _
  have ht₁_lt_δ : t₁ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hneg : ∀ t ∈ Ioc 0 t₁, dtW T u t 0 < 0 := by
    intro t ht
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt ht₁_lt_δ
    have ht_mem : t ∈ Icc 0 T \ ({0} : Set ℝ) :=
      ⟨⟨ht.1.le, ht.2.trans ht₁_le_T⟩, mem_singleton_iff.not.mpr ht.1.ne'⟩
    have hsl_neg : slope (fun s ↦ dtW T u s 0) 0 t < 0 :=
      hδ ⟨Metric.mem_ball.mpr ht_dist, ht_mem⟩
    rw [slope_def_field, hdt0, sub_zero, sub_zero] at hsl_neg
    exact (div_neg_iff.mp hsl_neg).elim (fun h ↦ absurd ht.1 (not_lt.mpr h.2.le)) (fun h ↦ h.1)
  refine ⟨t₁, ⟨ht₁_pos, ht₁_le_T⟩, ?_, ?_⟩
  · intro t ht
    have ht_neg : dtW T u t 0 < 0 := hneg t ht
    have ht_T : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.trans ht₁_le_T⟩
    have hcont_r : Continuous (fun r : ℝ ↦ dtW T u t r) :=
      hdt_c.comp_continuous (continuous_const.prodMk continuous_id) fun r ↦ ⟨ht_T, mem_univ r⟩
    have hnot_h1 : ¬ MemH1Rad (dtW T u t) := by
      intro hmem
      exact ht_neg.ne (eval_zero_eq_zero_of_memH1Rad hcont_r.continuousWithinAt hmem)
    have hnot_E1 : ¬ IntegrableOn
        (fun r : ℝ ↦ ((dtW T u t r) ^ 2 + (dr u t r) ^ 2) / r) (Ioi 0) := by
      intro hint
      let c : ℝ := -dtW T u t 0 / 2
      have hc : 0 < c := by dsimp [c]; linarith
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp (hcont_r.continuousAt (x := 0)) c hc
      refine not_integrableOn_of_lower_bound_div_r (sq_pos_of_pos hc) (half_pos hr₀_pos)
        (fun r hr ↦ ?_) (hint.mono_set Ioc_subset_Ioi_self)
      have hdist : dist r 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans_lt (half_lt_self hr₀_pos)
      have hdiff := hr₀ hdist
      rw [Real.dist_eq] at hdiff
      have hle : dtW T u t r ≤ -c := by
        linarith [(abs_lt.mp hdiff).2, show c = -dtW T u t 0 / 2 from rfl]
      have hsq : c ^ 2 ≤ (dtW T u t r) ^ 2 := by nlinarith
      calc c ^ 2 * r⁻¹ = c ^ 2 / r := by ring
        _ ≤ ((dtW T u t r) ^ 2 + (dr u t r) ^ 2) / r :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg (dr u t r)]) hr.1.le
    exact ⟨ht_neg, hnot_h1, hnot_E1⟩
  · intro t ht hint
    let t₂ : ℝ := min t t₁
    have ht₂_pos : 0 < t₂ := lt_min ht.1 ht₁_pos
    let s₀ : ℝ := t₂ / 2
    have hs₀_mem : s₀ ∈ Ioc 0 t₁ :=
      ⟨half_pos ht₂_pos, (half_le_self ht₂_pos.le).trans (min_le_right _ _)⟩
    have hs₀_Ioo : s₀ ∈ Ioo 0 T := ⟨hs₀_mem.1, (half_lt_self ht₂_pos).trans_le
      ((min_le_left _ _).trans ht.2)⟩
    have hs₀_neg : dtW T u s₀ 0 < 0 := hneg s₀ hs₀_mem
    let c : ℝ := -dtW T u s₀ 0 / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hca : ContinuousAt (Function.uncurry (dtW T u)) (s₀, 0) :=
      hdt_c.continuousAt (prod_mem_nhds (Icc_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2) univ_mem)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hca c hc
    let η : ℝ := min (s₀ / 2) (min (δ' / 2) (1 / 2))
    have hη_pos : 0 < η := lt_min (half_pos hs₀_mem.1) (lt_min (half_pos hδ'_pos) (by norm_num))
    have hη_le_s₀ : η ≤ s₀ / 2 := min_le_left _ _
    have hη_lt_δ' : η < δ' := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self hδ'_pos))
    have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let a : ℝ := s₀ - η
    let b : ℝ := s₀ + η
    have hab : a < b := by dsimp [a, b]; linarith
    have hsub_t : Ioc a b ⊆ Ioc 0 t := fun s hs ↦ by
      have ha_pos : 0 < a := by dsimp [a]; linarith [hs₀_mem.1]
      have hb_le : b ≤ t := by
        have hη_le_t₂ : η ≤ t₂ / 4 := by dsimp [s₀] at hη_le_s₀; linarith
        have ht₂_le_t : t₂ ≤ t := min_le_left _ _
        dsimp [b, s₀]
        linarith
      exact ⟨ha_pos.trans_le hs.1.le, hs.2.trans hb_le⟩
    have hsub_prod : Ioc a b ×ˢ Ioc 0 η ⊆ Ioc 0 t ×ˢ Ioi 0 :=
      Set.prod_mono hsub_t fun _ hr ↦ hr.1
    have hint_sub : IntegrableOn (fun p : ℝ × ℝ ↦
        ((dtW T u p.1 p.2) ^ 2 + (dr u p.1 p.2) ^ 2) / p.2 ^ 2) (Ioc a b ×ˢ Ioc 0 η) :=
      hint.mono_set hsub_prod
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_sub
    have hae := hint_sub.prod_right_ae
    have hne_bot : (ae (volume.restrict (Ioc a b))).NeBot :=
      ae_neBot.mpr (by simp [Real.volume_Ioc, hab])
    obtain ⟨s, hs_int, hs_mem⟩ := (hae.and (ae_restrict_mem measurableSet_Ioc)).exists
    refine not_integrableOn_of_lower_bound_div_r (sq_pos_of_pos hc) hη_pos (fun r hr ↦ ?_) hs_int
    have hdist : dist (s, r) (s₀, 0) < δ' := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      refine ⟨?_, hr.2.trans_lt hη_lt_δ'⟩
      rw [abs_lt]
      exact ⟨by dsimp [a] at hs_mem; linarith [hs_mem.1],
        by dsimp [b] at hs_mem; linarith [hs_mem.2]⟩
    have hdiff := hδ' hdist
    rw [Real.dist_eq] at hdiff
    dsimp only [Function.uncurry] at hdiff
    have hle : dtW T u s r ≤ -c := by
      linarith [(abs_lt.mp hdiff).2, show c = -dtW T u s₀ 0 / 2 from rfl]
    have hsq : c ^ 2 ≤ (dtW T u s r) ^ 2 := by nlinarith
    have hr1 : r ≤ 1 := hr.2.trans (hη_le_half.trans (by norm_num))
    have hr2_le : r ^ 2 ≤ r := by nlinarith [hr.1]
    have hinv : r⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr.1) hr2_le
    calc c ^ 2 * r⁻¹ ≤ c ^ 2 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = c ^ 2 / r ^ 2 := by ring
      _ ≤ ((dtW T u s r) ^ 2 + (dr u s r) ^ 2) / r ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg (dr u s r)]) (sq_nonneg r)

/-! ### 4. Counterexamples to Compiled Algebraic Typos in `main.tex` -/

/-- Counterexample to the omitted factor `1 / 2` in `(3.11)` (`main.tex:439`), repaired in
`balanceW1_eq_simplified`: for `u(t, r) = t / 4 + t² / 8` at `T = 2, t = 1, r = 1`,
`balanceW1 2 u 1 1` differs from the expression printed in `main.tex:439`. -/
theorem counterexample_balanceW1_line439 :
    let u : ℝ → ℝ → ℝ := fun t _ ↦ t / 4 + t ^ 2 / 8
    0 < radialDelta 2 u 1 1 ∧
      balanceW1 2 u 1 1 ≠
        derivWithin
            (fun s ↦ (1 : ℝ) / (radialDelta 2 u s 1 * Real.sqrt (radialDelta 2 u s 1)))
            (Icc 0 2) 1 *
          ((dtrW 2 u 1 1) ^ 2 * (1 - (dtW 2 u 1 1) ^ 2) +
            2 * dttW 2 u 1 1 * dtrW 2 u 1 1 * dtW 2 u 1 1 * dr u 1 1 -
            (dttW 2 u 1 1) ^ 2 * (1 + (dr u 1 1) ^ 2)) := by
  intro u
  have h02 : (1 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, by norm_num⟩
  have hdt : ∀ s ∈ Icc (0 : ℝ) 2, dtW 2 u s 1 = 1 / 4 + s / 4 := fun s hs ↦ by
    rw [dtW_def]
    have hd : HasDerivWithinAt (fun τ : ℝ ↦ u τ 1) (1 / 4 + s / 4) (Icc 0 2) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ / 4) (1 / 4) s := by
        simpa using (hasDerivAt_id s).div_const 4
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 8) (s / 4) s := by
        convert (hasDerivAt_pow 2 s).div_const 8 using 1
        norm_num; ring
      exact (hlin.add hsq).hasDerivWithinAt
    exact hd.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)
  have hdr : ∀ s : ℝ, dr u s 1 = 0 := fun s ↦ by rw [dr_def, deriv_const]
  have hdtr : dtrW 2 u 1 1 = 0 := by rw [dtrW_def]; exact deriv_const (1 : ℝ) (dtW 2 u 1 1)
  have hd_dt : HasDerivWithinAt (fun s ↦ dtW 2 u s 1) (1 / 4) (Icc 0 2) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) + s / 4) (1 / 4) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).div_const 4).const_add (1 / 4 : ℝ)
    exact hlin.hasDerivWithinAt.congr (fun s hs ↦ hdt s hs) (hdt 1 h02)
  have hdtt : dttW 2 u 1 1 = 1 / 4 := by
    rw [dttW_def]
    exact hd_dt.derivWithin (uniqueDiffOn_Icc (by norm_num) 1 h02)
  have hpt_t : HasDerivWithinAt (fun s ↦ dtW 2 u s 1) (dttW 2 u 1 1) (Icc 0 2) 1 := by
    rw [hdtt]; exact hd_dt
  have hpr_t : HasDerivWithinAt (fun s ↦ dr u s 1) (dtrW 2 u 1 1) (Icc 0 2) 1 := by
    rw [hdtr]
    exact (hasDerivWithinAt_const (1 : ℝ) (Icc 0 2) (0 : ℝ)).congr (fun s _ ↦ hdr s) (hdr 1)
  have hΔ_eq : ∀ s ∈ Icc (0 : ℝ) 2, radialDelta 2 u s 1 = 1 - (1 / 4 + s / 4) ^ 2 := fun s hs ↦ by
    rw [radialDelta_def, hdr s, hdt s hs]; ring
  have hΔ1 : radialDelta 2 u 1 1 = 3 / 4 := by rw [hΔ_eq 1 h02]; norm_num
  have hΔ_pos : 0 < radialDelta 2 u 1 1 := by rw [hΔ1]; norm_num
  refine ⟨hΔ_pos, ?_⟩
  have hbw := balanceW1_eq_simplified (by norm_num : (0 : ℝ) < 2) h02 hΔ_pos hpt_t hpr_t
  rw [hbw]
  have hΔd : HasDerivWithinAt (fun s ↦ radialDelta 2 u s 1) (-1 / 4) (Icc 0 2) 1 := by
    have hg : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 4 + s / 4) ^ 2) (-1 / 4) 1 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) + s / 4) (1 / 4) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).div_const 4).const_add (1 / 4 : ℝ)
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (h1.pow 2) using 1
      norm_num
    exact hg.hasDerivWithinAt.congr (fun s hs ↦ hΔ_eq s hs) (hΔ_eq 1 h02)
  have hden_d :
      HasDerivWithinAt (fun s ↦ radialDelta 2 u s 1 * Real.sqrt (radialDelta 2 u s 1))
        ((-1 / 4) * Real.sqrt (3 / 4) + (3 / 4) * ((-1 / 4) / (2 * Real.sqrt (3 / 4))))
        (Icc 0 2) 1 := by
    have hm := hΔd.mul (hΔd.sqrt hΔ_pos.ne')
    rw [hΔ1] at hm
    exact hm
  have hden_ne : radialDelta 2 u 1 1 * Real.sqrt (radialDelta 2 u 1 1) ≠ 0 :=
    mul_ne_zero hΔ_pos.ne' (Real.sqrt_pos.mpr hΔ_pos).ne'
  have hinv := (hasDerivWithinAt_const (1 : ℝ) (Icc 0 2) (1 : ℝ)).div hden_d hden_ne
  have hk_eq :
      derivWithin (fun s ↦ (1 : ℝ) / (radialDelta 2 u s 1 * Real.sqrt (radialDelta 2 u s 1)))
          (Icc 0 2) 1 =
        (0 * (radialDelta 2 u 1 1 * Real.sqrt (radialDelta 2 u 1 1)) -
          1 * ((-1 / 4) * Real.sqrt (3 / 4) + (3 / 4) * ((-1 / 4) / (2 * Real.sqrt (3 / 4))))) /
          (radialDelta 2 u 1 1 * Real.sqrt (radialDelta 2 u 1 1)) ^ 2 :=
    hinv.derivWithin (uniqueDiffOn_Icc (by norm_num) 1 h02)
  have hsqrt_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hk_pos :
      0 < derivWithin (fun s ↦ (1 : ℝ) / (radialDelta 2 u s 1 * Real.sqrt (radialDelta 2 u s 1)))
        (Icc 0 2) 1 := by
    rw [hk_eq]
    have hnum : 0 < 0 * (radialDelta 2 u 1 1 * Real.sqrt (radialDelta 2 u 1 1)) -
        1 * ((-1 / 4) * Real.sqrt (3 / 4) + (3 / 4) * ((-1 / 4) / (2 * Real.sqrt (3 / 4)))) := by
      have hdiv : 0 < (3 / 4 : ℝ) * ((1 / 4 : ℝ) / (2 * Real.sqrt (3 / 4))) := by positivity
      have hneg : (3 / 4 : ℝ) * ((-1 / 4 : ℝ) / (2 * Real.sqrt (3 / 4))) =
          -((3 / 4 : ℝ) * ((1 / 4 : ℝ) / (2 * Real.sqrt (3 / 4)))) := by ring
      linarith
    exact div_pos hnum (sq_pos_of_pos (mul_pos hΔ_pos (Real.sqrt_pos.mpr hΔ_pos)))
  have hx_eq :
      (dtrW 2 u 1 1) ^ 2 * (1 - (dtW 2 u 1 1) ^ 2) +
          2 * dttW 2 u 1 1 * dtrW 2 u 1 1 * dtW 2 u 1 1 * dr u 1 1 -
          (dttW 2 u 1 1) ^ 2 * (1 + (dr u 1 1) ^ 2) =
        -1 / 16 := by
    rw [hdtr, hdr 1, hdtt]
    norm_num
  rw [hx_eq]
  nlinarith

/-- Counterexample to the omitted `1 / Δ³` factor in `det B_m` (`main.tex:806`), repaired in
`detB_leading_eq`: at `r = 1, pt = 0, pr = 1, ptt = 2, ptr = 0` (`Δ = 2 > 0`),
`(matBLeading 1 0 1 2 0).det = 2 ≠ 16`. -/
theorem counterexample_detB_line806 :
    let r : ℝ := 1
    let pt : ℝ := 0
    let pr : ℝ := 1
    let ptt : ℝ := 2
    let ptr : ℝ := 0
    0 < 1 + pr ^ 2 - pt ^ 2 ∧
      (matBLeading r pt pr ptt ptr).det ≠
        r ^ 2 * ((ptr ^ 2 * (1 - pt ^ 2) - ptt ^ 2 * (1 + pr ^ 2)) / 2 +
          pt * pr * ptt * ptr) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [detB_leading_eq (by norm_num)]
  norm_num

/-- Counterexample to the omitted exponent `^ 2` on the second parenthesis in `det D_m`
(`main.tex:974`), repaired in `detD_leading_eq`: at `r = 1, pt = 0, pr = 0, ptt = 1, ptr = 0,
pttt = 1, pttr = 0` (`Δ = 1 > 0`), `(matDLeading 1 0 0 1 0 1 0).det = 1 / 4 ≠ -1 / 4`. -/
theorem counterexample_detD_line974 :
    let r : ℝ := 1
    let pt : ℝ := 0
    let pr : ℝ := 0
    let ptt : ℝ := 1
    let ptr : ℝ := 0
    let pttt : ℝ := 1
    let pttr : ℝ := 0
    let Δ : ℝ := 1 + pr ^ 2 - pt ^ 2
    0 < Δ ∧
      (matDLeading r pt pr ptt ptr pttt pttr).det ≠
        (r ^ 2 / (4 * Δ ^ 3)) * (1 + pr ^ 2) * (1 - pt ^ 2) * (pttt * ptr - ptt * pttr) ^ 2 +
          (r ^ 2 / (4 * Δ ^ 3)) *
            (pttr * ptr * (1 - pt ^ 2) - pttt * ptt * (1 + pr ^ 2) +
              2 * pttt * ptr * pt * pr) := by
  refine ⟨by norm_num, ?_⟩
  rw [detD_leading_eq (by norm_num)]
  norm_num

/-- Counterexample to the `-` sign on the boundary term of the second identity in `(6.2)`
(`main.tex:1004`), repaired in `hessian_det_identity`: at `r = 1, pt = 0, pr = 1, ptt = 0, ptr = 0,
prr = -2`, the quasilinear PDE holds (`-2 = -2`), yet `0 ≠ 4`. -/
theorem counterexample_hessian_eq_6_2_line1004 :
    let r : ℝ := 1
    let pt : ℝ := 0
    let pr : ℝ := 1
    let ptt : ℝ := 0
    let ptr : ℝ := 0
    let prr : ℝ := -2
    let Δ : ℝ := 1 + pr ^ 2 - pt ^ 2
    0 < r ∧ 1 - pt ^ 2 ≠ 0 ∧ 0 < Δ ∧
      r * (1 - pt ^ 2) * prr =
        r * ptt * (1 + pr ^ 2) - 2 * r * pt * pr * ptr - pr * Δ ∧
      ptt * prr - ptr ^ 2 ≠
        ((1 - pt ^ 2) * prr ^ 2 + 2 * pt * pr * ptr * prr - (1 + pr ^ 2) * ptr ^ 2) /
            (1 + pr ^ 2) -
          (pr * prr / r) * (Δ / (1 + pr ^ 2)) := by
  norm_num

end Papers.arxiv_2212_08828

end
