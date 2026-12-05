module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.TravellingWave.GreenIdentity

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# QGSW Biot–Savart Velocity Representation and Cocompact Decay

Integrability of the screened Biot–Savart kernel `qgswVelocityKernel`, perpendicular-gradient
representation of the Lamb dipole velocity `qgswVelocity (oddExtendSecond (lambVorticity lam W))`,
and cocompact velocity decay `(1.2)` (`\label{1.33}`) from Shanfa Lai, Guolin Qin, and Weicheng
Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water
Equations* (`main.tex`, `arXiv:2206.02174v1`), proved under standard
Lean axioms:

1. **Biot–Savart kernel integrability** (`integrable_qgswVelocityKernel`): proof that
   `qgswVelocityKernel ∈ L¹(ℝ²)` via singular `K₁(r) ≤ (e⁻ʳ + r) / r` bounds near the origin and
   exponential Bessel decay at infinity.
2. **Lamb dipole Biot–Savart identity** (`qgswVelocity_oddExtendSecond_lambVorticity`): proof that
   `qgswVelocity (oddExtendSecond (lambVorticity lam W)) x = ∇^⊥ (lambStreamFun lam W) x` for all
   `x ∈ ℝ²` by differentiating `besselStreamWhole` along coordinate lines via Fubini and the
   fundamental theorem of calculus.
3. **Steady dipole velocity asymptotics `(1.2)` (`\label{1.33}`)** (`lambVelocity`,
   `continuous_lambVelocity`, `tendsto_qgswVelocity_oddExtendSecond_lambVorticity_cocompact`,
   `tendsto_lambVelocity_cocompact`).

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.1 (`(1.1)` / `\label{1.1}`) and Section 1.2 (`(1.2)` / `\label{1.33}`):
    `integrable_qgswVelocityKernel`, `qgswVelocity_oddExtendSecond_lambVorticity`, `lambVelocity`,
    `tendsto_qgswVelocity_oddExtendSecond_lambVorticity_cocompact`,
    `tendsto_lambVelocity_cocompact`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric PDE Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Integrability of `qgswVelocityKernel` -/

private def planeProdEquiv : ℝ × ℝ ≃ᵐ E2 :=
  (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planeProdEquiv_apply (p : ℝ × ℝ) :
    planeProdEquiv p = !₂[p.1, p.2] := rfl

private lemma measurePreserving_planeProdEquiv :
    MeasurePreserving planeProdEquiv (volume.prod volume) volume := by
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h2

private lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    volume {x : E2 | x i = c} = 0 := by
  have hm : MeasurableSet {x : E2 | x i = c} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable measurable_const
  rw [← measurePreserving_planeProdEquiv.map_eq,
    Measure.map_apply planeProdEquiv.measurable hm]
  fin_cases i
  · change (volume.prod volume) (planeProdEquiv ⁻¹' {x : E2 | x 0 = c}) = 0
    have hpre : planeProdEquiv ⁻¹' {x : E2 | x 0 = c} = ({c} : Set ℝ) ×ˢ univ := by
      ext ⟨a, b⟩; simp [planeProdEquiv_apply]
    rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]
  · change (volume.prod volume) (planeProdEquiv ⁻¹' {x : E2 | x 1 = c}) = 0
    have hpre : planeProdEquiv ⁻¹' {x : E2 | x 1 = c} = univ ×ˢ ({c} : Set ℝ) := by
      ext ⟨a, b⟩; simp [planeProdEquiv_apply]
    rw [hpre, Measure.prod_prod, measure_singleton, mul_zero]

private lemma mul_besselK_one_le {r : ℝ} (hr : 0 < r) :
    r * Real.besselK 1 r ≤ Real.exp (-r) + r := by
  rw [Real.besselK_def]
  simp only [one_mul]
  rw [← integral_const_mul]
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ r * (Real.exp (-r * Real.cosh t) * Real.cosh t)) (Ioi 0) volume := by
    have h1 := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hr
    simp only [one_mul] at h1
    exact h1.const_mul r
  let f₁ : ℝ → ℝ := fun t ↦ r * Real.sinh t * Real.exp (-r * Real.cosh t)
  let F₁ : ℝ → ℝ := fun t ↦ -Real.exp (-r * Real.cosh t)
  have hF₁_cont : ContinuousWithinAt F₁ (Ici 0) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).neg.continuousWithinAt
  have hF₁_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F₁ (f₁ t) t := fun t _ ↦ by
    have hd := (((Real.hasDerivAt_cosh t).const_mul (-r)).exp).neg
    exact hd.congr_deriv (by dsimp only [f₁]; ring)
  have hF₁_top : Tendsto F₁ atTop (𝓝 0) := by
    have hcosh_top : Tendsto Real.cosh atTop atTop :=
      tendsto_atTop_mono (fun t ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)])
        (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
    have hc : Tendsto (fun t : ℝ ↦ r * Real.cosh t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hr hcosh_top
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(r * Real.cosh t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hc
    simpa only [F₁, neg_mul, neg_zero] using hexp.neg
  have hf₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₁ t := fun t (ht : 0 < t) ↦
    mul_nonneg (mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr ht.le)) (Real.exp_pos _).le
  have hf₁_int : IntegrableOn f₁ (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hF₁_cont hF₁_deriv hf₁_nn hF₁_top
  have hf₁_val : ∫ t in Ioi (0 : ℝ), f₁ t = Real.exp (-r) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF₁_cont hF₁_deriv hf₁_int hF₁_top]
    simp [F₁]
  let f₂ : ℝ → ℝ := fun t ↦ r * Real.exp (-t)
  let F₂ : ℝ → ℝ := fun t ↦ -r * Real.exp (-t)
  have hF₂_cont : ContinuousWithinAt F₂ (Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have hF₂_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F₂ (f₂ t) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id' t).neg.exp).const_mul (-r))
    exact hd.congr_deriv (by dsimp only [f₂]; simp)
  have hF₂_top : Tendsto F₂ atTop (𝓝 0) := by
    simpa only [F₂, mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (-r)
  have hf₂_int : IntegrableOn f₂ (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hF₂_cont hF₂_deriv
      (fun t _ ↦ mul_nonneg hr.le (Real.exp_pos _).le) hF₂_top
  have hf₂_val : ∫ t in Ioi (0 : ℝ), f₂ t = r := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF₂_cont hF₂_deriv hf₂_int hF₂_top]
    simp [F₂]
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      r * (Real.exp (-r * Real.cosh t) * Real.cosh t) ≤ f₁ t + f₂ t := fun t _ ↦ by
    have hcs : Real.cosh t = Real.sinh t + Real.exp (-t) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_le : Real.exp (-r * Real.cosh t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.one_le_cosh t]
    have hmul : r * Real.exp (-r * Real.cosh t) * Real.exp (-t) ≤ r * 1 * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hr.le) (Real.exp_pos _).le
    calc r * (Real.exp (-r * Real.cosh t) * Real.cosh t)
        = r * (Real.exp (-r * Real.cosh t) * (Real.sinh t + Real.exp (-t))) := by rw [hcs]
      _ = f₁ t + r * Real.exp (-r * Real.cosh t) * Real.exp (-t) := by dsimp only [f₁]; ring
      _ ≤ f₁ t + f₂ t := by dsimp only [f₂]; linarith
  calc ∫ t in Ioi (0 : ℝ), r * (Real.exp (-r * Real.cosh t) * Real.cosh t)
      ≤ ∫ t in Ioi (0 : ℝ), (f₁ t + f₂ t) :=
        setIntegral_mono_on hint_lhs (hf₁_int.add hf₂_int) measurableSet_Ioi hle
    _ = (∫ t in Ioi (0 : ℝ), f₁ t) + ∫ t in Ioi (0 : ℝ), f₂ t :=
        integral_add hf₁_int hf₂_int
    _ = Real.exp (-r) + r := by rw [hf₁_val, hf₂_val]

private lemma norm_perp_vec (z : E2) : ‖(!₂[-z 1, z 0] : E2)‖ = ‖z‖ := by
  have hsq : ‖(!₂[-z 1, z 0] : E2)‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_qgswVelocityKernel (z : E2) :
    ‖qgswVelocityKernel z‖ = if z = 0 then 0 else Real.besselK 1 ‖z‖ / (2 * π) := by
  rw [qgswVelocityKernel_apply]
  split_ifs with hz
  · exact norm_zero
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpos : 0 < Real.besselK 1 ‖z‖ / (2 * π * ‖z‖) :=
      div_pos (Real.besselK_pos 1 hr) (by positivity)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, norm_perp_vec]
    field_simp [hr.ne', Real.pi_ne_zero]

private lemma measurable_qgswVelocityKernel : Measurable qgswVelocityKernel := by
  have hcont : ContinuousOn
      (fun z : E2 ↦ (Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • (!₂[-z 1, z 0] : E2)) ({0}ᶜ) := by
    have hK : ContinuousOn (fun z : E2 ↦ Real.besselK 1 ‖z‖) ({0}ᶜ) :=
      (Real.contDiffOn_besselK_Ioi 1).continuousOn.comp continuous_norm.continuousOn
        fun z (hz : z ≠ 0) ↦ norm_pos_iff.mpr hz
    have hd : ContinuousOn (fun z : E2 ↦ 2 * π * ‖z‖) ({0}ᶜ) :=
      continuousOn_const.mul continuous_norm.continuousOn
    have hperp : Continuous (fun z : E2 ↦ (!₂[-z 1, z 0] : E2)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact (hK.div hd fun z (hz : z ≠ 0) ↦
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (norm_ne_zero_iff.mpr hz)).smul
      hperp.continuousOn
  have hpw : qgswVelocityKernel =
      Set.piecewise ({0} : Set E2) (fun _ ↦ (0 : E2))
        (fun z : E2 ↦ (Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • (!₂[-z 1, z 0] : E2)) := by
    ext z; simp [Set.piecewise, qgswVelocityKernel_apply]
  rw [hpw]
  exact continuous_const.continuousOn.measurable_piecewise hcont isClosed_singleton.measurableSet

/-- `qgswVelocityKernel` belongs to `L¹(ℝ²)`. -/
theorem integrable_qgswVelocityKernel : Integrable qgswVelocityKernel volume := by
  rw [← measurePreserving_planeProdEquiv.integrable_comp_emb
    planeProdEquiv.measurableEmbedding]
  have hmeas : AEStronglyMeasurable (qgswVelocityKernel ∘ planeProdEquiv) (volume.prod volume) :=
    (measurable_qgswVelocityKernel.comp planeProdEquiv.measurable).aestronglyMeasurable
  set B : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hrpow_Icc : IntegrableOn (fun s : ℝ ↦ |s| ^ (-(1 / 2 : ℝ))) (Icc (-1 : ℝ) 1) volume := by
    have hIoo : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    have hIcc_pos : IntegrableOn (fun s : ℝ ↦ |s| ^ (-(1 / 2 : ℝ))) (Icc (0 : ℝ) 1) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hIoo.congr_fun (fun s hs ↦ by rw [abs_of_pos hs.1]) measurableSet_Ioo
    have hIcc_neg : IntegrableOn (fun s : ℝ ↦ |s| ^ (-(1 / 2 : ℝ))) (Icc (-1 : ℝ) 0) volume := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun s : ℝ ↦ |s| ^ (-(1 / 2 : ℝ)))
        (s := Icc (0 : ℝ) 1)
      have hpre : Neg.neg ⁻¹' Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 0 := by
        ext s
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [hpre] at hcomp
      exact (hcomp.mpr hIcc_pos).congr_fun (fun s _ ↦ by simp) measurableSet_Icc
    have hun : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 1 := Icc_union_Icc_eq_Icc
      (by norm_num) zero_le_one
    rw [← hun]
    exact hIcc_neg.union hIcc_pos
  have hint_B : IntegrableOn (qgswVelocityKernel ∘ planeProdEquiv) B (volume.prod volume) := by
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (3 / (2 * π)) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))) B
        (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (hrpow_Icc.mul_prod hrpow_Icc).const_mul (3 / (2 * π))
    refine hprod_int.mono' hmeas.restrict ?_
    have hnull_axes : (volume.prod volume)
        (({0} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0} : Set ℝ)) = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, measure_singleton, zero_mul]
      · rw [Measure.prod_prod, measure_singleton, mul_zero]
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_axes),
      ae_restrict_mem hB_meas] with p hp_nz hpB
    have hp1 : p.1 ≠ 0 := fun h ↦ hp_nz (Or.inl ⟨h, trivial⟩)
    have hp2 : p.2 ≠ 0 := fun h ↦ hp_nz (Or.inr ⟨trivial, h⟩)
    set z : E2 := planeProdEquiv p
    have hz_sq : ‖z‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    have hz_le2 : ‖z‖ ≤ 2 := by
      have h1 : p.1 ^ 2 ≤ 1 := by nlinarith [hpB.1.1, hpB.1.2]
      have h2 : p.2 ^ 2 ≤ 1 := by nlinarith [hpB.2.1, hpB.2.2]
      have h4 : ‖z‖ ^ 2 ≤ 2 ^ 2 := by linarith
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := by
      intro h0
      have : p.1 = 0 := by simpa [z, planeProdEquiv_apply] using congr_arg (fun w : E2 ↦ w 0) h0
      exact hp1 this
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hK_le : Real.besselK 1 ‖z‖ ≤ 3 / ‖z‖ := by
      rw [le_div_iff₀ hr, mul_comm]
      have hm := mul_besselK_one_le hr
      have hexp : Real.exp (-‖z‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hamgm : |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) ≤ ‖z‖ := by
      have prod_le : |p.1| * |p.2| ≤ ‖z‖ ^ 2 := by
        have habs_sq : |p.1| ^ 2 + |p.2| ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by simp [sq_abs]
        nlinarith [sq_nonneg (|p.1| - |p.2|)]
      calc |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)
          = (|p.1| * |p.2|) ^ (1 / 2 : ℝ) :=
            (Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2)).symm
        _ = Real.sqrt (|p.1| * |p.2|) := (Real.sqrt_eq_rpow _).symm
        _ ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt prod_le
        _ = ‖z‖ := Real.sqrt_sq hr.le
    have hpos_prod : 0 < |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hp1) _) (Real.rpow_pos_of_pos (abs_pos.mpr hp2) _)
    have hinv_le : ‖z‖⁻¹ ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
      calc ‖z‖⁻¹
          ≤ (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ hpos_prod hamgm
        _ = (|p.1| ^ (1 / 2 : ℝ))⁻¹ * (|p.2| ^ (1 / 2 : ℝ))⁻¹ := mul_inv _ _
        _ = |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
    dsimp only [Function.comp_apply]
    rw [norm_qgswVelocityKernel z, ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    calc Real.besselK 1 ‖z‖ / (2 * π)
        ≤ (3 / ‖z‖) / (2 * π) := div_le_div_of_nonneg_right hK_le (by positivity)
      _ = (3 / (2 * π)) * ‖z‖⁻¹ := by ring
      _ ≤ (3 / (2 * π)) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hexp_R : Integrable (fun s : ℝ ↦ Real.exp (-|s| / 2)) volume := by
    have hIoi : IntegrableOn (fun s : ℝ ↦ Real.exp (-(s / 2))) (Ioi (0 : ℝ)) volume := by
      let F : ℝ → ℝ := fun s ↦ -2 * Real.exp (-(s / 2))
      have hcont : ContinuousWithinAt F (Ici 0) 0 :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).continuousWithinAt
      have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (Real.exp (-(s / 2))) s := fun s _ ↦ by
        have hd := ((((hasDerivAt_id' s).div_const 2).neg.exp).const_mul (-2))
        exact hd.congr_deriv (by simp; ring)
      have htop : Tendsto F atTop (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
        simpa only [F, Function.comp_def, mul_zero] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp hc).const_mul (-2)
      exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ ↦ (Real.exp_pos _).le) htop
    have hIci : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s| / 2)) (Ici (0 : ℝ)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hIoi.congr_fun (fun s (hs : 0 < s) ↦ by rw [abs_of_pos hs, neg_div]) measurableSet_Ioi
    have hIic : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s| / 2)) (Iic (0 : ℝ)) volume := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun s : ℝ ↦ Real.exp (-|s| / 2))
        (s := Ici (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext s; simp
      rw [hpre] at hcomp
      exact (hcomp.mpr hIci).congr_fun (fun s _ ↦ by simp) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ici]
    exact hIic.union hIci
  have hint_Bc : IntegrableOn (qgswVelocityKernel ∘ planeProdEquiv) Bᶜ (volume.prod volume) := by
    set C_out : ℝ := Real.sqrt (2 * π) * Real.exp (1 / 2) / (2 * π)
    have hprod_exp : Integrable (fun p : ℝ × ℝ ↦
        C_out * (Real.exp (-|p.1| / 2) * Real.exp (-|p.2| / 2))) (volume.prod volume) :=
      (hexp_R.mul_prod hexp_R).const_mul C_out
    refine hprod_exp.integrableOn.mono' hmeas.restrict ?_
    refine ae_restrict_of_forall_mem hB_meas.compl fun p hp ↦ ?_
    set z : E2 := planeProdEquiv p
    have hz_sq : ‖z‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    have hr1 : 1 < ‖z‖ := by
      have hgt1 : 1 < p.1 ^ 2 + p.2 ^ 2 := by
        by_contra! hle1
        apply hp
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      nlinarith [norm_nonneg z]
    have hr0 : 0 < ‖z‖ := zero_lt_one.trans hr1
    have hz0 : z ≠ 0 := norm_pos_iff.mp hr0
    have hsum_le : |p.1| / 2 + |p.2| / 2 ≤ ‖z‖ := by
      have hsq4 : (|p.1| + |p.2|) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
        have hdiff : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
        have habs : |p.1| ^ 2 + |p.2| ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by simp [sq_abs]
        nlinarith
      have hle2 : |p.1| + |p.2| ≤ 2 * ‖z‖ := by nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      linarith
    have hexp_le : Real.exp (-‖z‖) ≤ Real.exp (-|p.1| / 2) * Real.exp (-|p.2| / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hK_le : Real.besselK 1 ‖z‖ ≤
        Real.sqrt (2 * π) * Real.exp (1 / 2) * Real.exp (-‖z‖) := by
      calc Real.besselK 1 ‖z‖
          ≤ Real.sqrt (2 * π / ‖z‖) * Real.exp (-‖z‖ + 1 ^ 2 / (2 * ‖z‖)) :=
            Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hr0
        _ ≤ Real.sqrt (2 * π) * (Real.exp (1 / 2) * Real.exp (-‖z‖)) := by
            refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.sqrt_nonneg _)
            · exact Real.sqrt_le_sqrt (div_le_self (by positivity) hr1.le)
            · rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hd : (1 : ℝ) ^ 2 / (2 * ‖z‖) ≤ 1 / 2 := by
                rw [one_pow]; exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
              linarith
        _ = Real.sqrt (2 * π) * Real.exp (1 / 2) * Real.exp (-‖z‖) := by ring
    dsimp only [Function.comp_apply]
    rw [norm_qgswVelocityKernel z, ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    calc Real.besselK 1 ‖z‖ / (2 * π)
        ≤ (Real.sqrt (2 * π) * Real.exp (1 / 2) * Real.exp (-‖z‖)) / (2 * π) :=
          div_le_div_of_nonneg_right hK_le (by positivity)
      _ = C_out * Real.exp (-‖z‖) := by dsimp only [C_out]; ring
      _ ≤ C_out * (Real.exp (-|p.1| / 2) * Real.exp (-|p.2| / 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  rw [← integrableOn_univ, ← union_compl_self B]
  exact hint_B.union hint_Bc

/-! ### 2. Biot–Savart representation of `qgswVelocity` for the Lamb dipole -/

/-- Continuity of `oddExtendSecond (lambVorticity lam W)` on `ℝ²` for `1 < lam`. -/
theorem continuous_oddExtendSecond_lambVorticity {lam W : ℝ} (hlam : 1 < lam) :
    Continuous (oddExtendSecond (lambVorticity lam W)) := by
  have heq : oddExtendSecond (lambVorticity lam W) = fun x : E2 ↦
      if 0 ≤ x 1 then lambVorticity lam W x else -lambVorticity lam W (reflectSecond x) := by
    ext x
    rcases lt_trichotomy 0 (x 1) with hpos | hzero | hneg
    · rw [oddExtendSecond_of_pos _ hpos, ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]
    · have hx0 : x 1 = 0 := hzero.symm
      rw [oddExtendSecond_of_zero _ hx0, ite_eq_left_iff.mpr fun h ↦ absurd hx0.ge h,
        lambVorticity_def, lambStreamFun_boundary_eq_zero lam W hx0, hx0]
      simp
    · rw [oddExtendSecond_of_neg _ hneg, ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_ge]
  rw [heq]
  refine continuous_if_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    (continuous_lambVorticity hlam).continuousOn
    ((continuous_lambVorticity hlam).comp reflectSecond.continuous).neg.continuousOn ?_
  intro x hx
  have hx0 : x 1 = 0 := hx.symm
  have hr0 : (reflectSecond x) 1 = 0 := by simp [hx0]
  rw [lambVorticity_def, lambStreamFun_boundary_eq_zero lam W hx0, hx0,
    lambVorticity_def, lambStreamFun_boundary_eq_zero lam W hr0, hr0]
  simp

/-- Compact support of `oddExtendSecond (lambVorticity lam W)` inside
`closedBall 0 (lambRadius lam)` for `1 < lam` and `0 < W`. -/
theorem hasCompactSupport_oddExtendSecond_lambVorticity {lam W : ℝ} (hlam : 1 < lam)
    (hW : 0 < W) :
    HasCompactSupport (oddExtendSecond (lambVorticity lam W)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E2) (lambRadius lam)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! hgt
  apply hx
  rcases le_or_gt 0 (x 1) with hge | hlt
  · rcases hge.eq_or_lt with hx0 | hpos
    · exact oddExtendSecond_of_zero _ hx0.symm
    · rw [oddExtendSecond_of_pos _ hpos]
      exact lambVorticity_eq_zero_of_le hlam hW hpos.le hgt.le
  · rw [oddExtendSecond_of_neg _ hlt, neg_eq_zero]
    have hr_pos : 0 ≤ (reflectSecond x) 1 := by simp [hlt.le]
    have hr_norm : lambRadius lam ≤ ‖reflectSecond x‖ := by rw [norm_reflectSecond]; exact hgt.le
    exact lambVorticity_eq_zero_of_le hlam hW hr_pos hr_norm

private def gradBessel2D (z : E2) : E2 :=
  if z = 0 then 0 else -(Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • z

private lemma norm_gradBessel2D (z : E2) : ‖gradBessel2D z‖ = ‖qgswVelocityKernel z‖ := by
  dsimp only [gradBessel2D]
  rw [norm_qgswVelocityKernel]
  split_ifs with hz
  · exact norm_zero
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpos : 0 < Real.besselK 1 ‖z‖ / (2 * π * ‖z‖) :=
      div_pos (Real.besselK_pos 1 hr) (by positivity)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hpos.le]
    field_simp [hr.ne', Real.pi_ne_zero]

private lemma measurable_gradBessel2D : Measurable gradBessel2D := by
  have heq : gradBessel2D = fun z : E2 ↦
      !₂[-((qgswVelocityKernel z) 1), (qgswVelocityKernel z) 0] := by
    ext z i
    dsimp only [gradBessel2D]
    rw [qgswVelocityKernel_apply]
    split_ifs with hz
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  rw [heq]
  have hperp : Continuous (fun w : E2 ↦ (!₂[-w 1, w 0] : E2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  exact hperp.measurable.comp measurable_qgswVelocityKernel

private lemma integrable_gradBessel2D : Integrable gradBessel2D volume :=
  integrable_qgswVelocityKernel.mono measurable_gradBessel2D.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (norm_gradBessel2D z).le)

private lemma hasFDerivAt_besselFundamental2D {z : E2} (hz : z ≠ 0) :
    HasFDerivAt besselFundamental2D (innerSL ℝ (gradBessel2D z)) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hK0 : HasDerivAt (Real.besselK 0) (-Real.besselK 1 ‖z‖) ‖z‖ := by
    refine (Real.hasDerivAt_besselK 0 hr).congr_deriv ?_
    have hm1 : Real.besselK (0 - 1) ‖z‖ = Real.besselK 1 ‖z‖ := by
      rw [zero_sub, Real.besselK_neg_left]
    rw [hm1, zero_add]
    ring
  have hsq : HasFDerivAt (fun w : E2 ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖z‖)) (‖z‖ ^ 2) := by
    simpa [Real.sqrt_sq hr.le] using Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.ne')
  have hnorm : HasFDerivAt (norm : E2 → ℝ) (‖z‖⁻¹ • innerSL ℝ z) z := by
    have hc := hsqrt.comp_hasFDerivAt z hsq
    have heq : (Real.sqrt ∘ fun w : E2 ↦ ‖w‖ ^ 2) = norm := by
      ext w; exact Real.sqrt_sq (norm_nonneg w)
    rw [heq] at hc
    refine hc.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hr.ne']
  have hcomp := (hK0.comp_hasFDerivAt z hnorm).const_mul (2 * π)⁻¹
  have hfun : (fun w : E2 ↦ (2 * π)⁻¹ * (Real.besselK 0 ∘ norm) w) = besselFundamental2D := by
    ext w; exact (besselFundamental2D_def w).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [gradBessel2D, hz, ↓reduceIte, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  field_simp [hr.ne', Real.pi_ne_zero]

private lemma measurePreserving_sub_left_plane (c : E2) :
    MeasurePreserving (fun y : E2 ↦ c - y) volume volume := by
  have heq : (fun y : E2 ↦ c - y) = (fun z : E2 ↦ c + z) ∘ Neg.neg := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)

private lemma directional_besselStreamWhole_eq {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (x v : E2) (hnull : volume {y : E2 | ∀ s : ℝ, x + s • v - y ≠ 0}ᶜ = 0) :
    fderiv ℝ (lambStreamFun lam W) x v =
      ∫ y : E2, ⟪gradBessel2D (x - y), v⟫ * oddExtendSecond (lambVorticity lam W) y := by
  set q₀ := oddExtendSecond (lambVorticity lam W)
  have hq_cont : Continuous q₀ := continuous_oddExtendSecond_lambVorticity hlam
  have hq_supp : HasCompactSupport q₀ := hasCompactSupport_oddExtendSecond_lambVorticity hlam hW
  obtain ⟨Mq, hMq⟩ := hq_supp.exists_bound_of_continuous hq_cont
  have hMq_nn : 0 ≤ Mq := (norm_nonneg (q₀ 0)).trans (hMq 0)
  let H : E2 → ℝ := fun w ↦ ∫ y : E2, ⟪gradBessel2D (w - y), v⟫ * q₀ y
  have hH_sub : ∀ w : E2, H w = ∫ z : E2, ⟪gradBessel2D z, v⟫ * q₀ (w - z) := fun w ↦ by
    have hs := integral_sub_left_eq_self (fun z : E2 ↦ ⟪gradBessel2D z, v⟫ * q₀ (w - z)) volume w
    simpa only [H, sub_sub_cancel] using hs
  have hgv_meas : AEStronglyMeasurable (fun z : E2 ↦ ⟪gradBessel2D z, v⟫) volume :=
    ((innerSL ℝ v).continuous.comp_aestronglyMeasurable
      integrable_gradBessel2D.aestronglyMeasurable).congr
      (Eventually.of_forall fun z ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have hgv_int : Integrable (fun z : E2 ↦ ‖gradBessel2D z‖ * (‖v‖ * Mq)) volume :=
    integrable_gradBessel2D.norm.mul_const (‖v‖ * Mq)
  have hH_cont : Continuous H := by
    rw [funext hH_sub]
    refine MeasureTheory.continuous_of_dominated
      (fun w ↦ hgv_meas.mul
        (hq_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun w ↦ Eventually.of_forall fun z ↦ ?_) hgv_int
      (Eventually.of_forall fun z ↦ continuous_const.mul
        (hq_cont.comp (continuous_id.sub continuous_const)))
    rw [norm_mul]
    calc ‖⟪gradBessel2D z, v⟫‖ * ‖q₀ (w - z)‖
        ≤ (‖gradBessel2D z‖ * ‖v‖) * Mq :=
          mul_le_mul (norm_inner_le_norm _ _) (hMq (w - z)) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖gradBessel2D z‖ * (‖v‖ * Mq) := by ring
  have hI_eq : ∀ δ ≥ (0 : ℝ),
      ∫ s in (0 : ℝ)..δ, H (x + s • v) =
        lambStreamFun lam W (x + δ • v) - lambStreamFun lam W x := by
    intro δ hδ
    rcases hδ.eq_or_lt with rfl | hδ_pos
    · simp
    · rw [intervalIntegral.integral_of_le hδ, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      let Φ : ℝ → E2 → ℝ := fun s y ↦ ⟪gradBessel2D (x + s • v - y), v⟫ * q₀ y
      have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
          ((volume.restrict (Icc 0 δ)).prod volume) := by
        have hg_m : Measurable (fun p : ℝ × E2 ↦ ⟪gradBessel2D (x + p.1 • v - p.2), v⟫) := by
          have hsub_c : Continuous (fun p : ℝ × E2 ↦ x + p.1 • v - p.2) :=
            (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd
          exact (Continuous.inner continuous_id continuous_const).measurable.comp
            (measurable_gradBessel2D.comp hsub_c.measurable)
        exact (hg_m.mul (hq_cont.comp continuous_snd).measurable).aestronglyMeasurable
      have hslice : ∀ s : ℝ, Integrable (fun y : E2 ↦ Φ s y) volume := fun s ↦ by
        have hcomp : Integrable (fun y : E2 ↦ gradBessel2D (x + s • v - y)) volume :=
          (measurePreserving_sub_left_plane (x + s • v)).integrable_comp_of_integrable
            integrable_gradBessel2D
        have h1 : Integrable (fun y : E2 ↦ q₀ y * ⟪gradBessel2D (x + s • v - y), v⟫) volume := by
          have hinner : Integrable (fun y : E2 ↦ ⟪gradBessel2D (x + s • v - y), v⟫) volume := by
            have h := (innerSL ℝ v).integrable_comp hcomp
            exact h.congr (Eventually.of_forall fun y ↦ by
              simp [innerSL_apply_apply, real_inner_comm])
          exact hinner.bdd_mul hq_cont.aestronglyMeasurable (Eventually.of_forall hMq)
        exact h1.congr (Eventually.of_forall fun y ↦ mul_comm _ _)
      have hΦ_int : Integrable (Function.uncurry Φ)
          ((volume.restrict (Icc 0 δ)).prod volume) := by
        refine integrable_prod_iff hΦ_meas |>.mpr ⟨Eventually.of_forall hslice, ?_⟩
        set C_s : ℝ := (∫ z : E2, ‖gradBessel2D z‖) * (‖v‖ * Mq)
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ C_s) (Icc 0 δ) volume :=
          integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        refine hconst_int.mono' hΦ_meas.norm.integral_prod_right' ?_
        refine Eventually.of_forall fun s ↦ ?_
        dsimp only [Function.uncurry_apply_pair]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hdom : Integrable (fun y : E2 ↦ ‖gradBessel2D (x + s • v - y)‖ * (‖v‖ * Mq)) volume :=
          (measurePreserving_sub_left_plane (x + s • v)).integrable_comp_of_integrable hgv_int
        have hpt : ∀ y : E2, ‖Φ s y‖ ≤ ‖gradBessel2D (x + s • v - y)‖ * (‖v‖ * Mq) := fun y ↦ by
          dsimp only [Φ]; rw [norm_mul]
          calc ‖⟪gradBessel2D (x + s • v - y), v⟫‖ * ‖q₀ y‖
              ≤ (‖gradBessel2D (x + s • v - y)‖ * ‖v‖) * Mq :=
                mul_le_mul (norm_inner_le_norm _ _) (hMq y) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖gradBessel2D (x + s • v - y)‖ * (‖v‖ * Mq) := by ring
        calc ∫ y : E2, ‖Φ s y‖
            ≤ ∫ y : E2, ‖gradBessel2D (x + s • v - y)‖ * (‖v‖ * Mq) :=
              integral_mono (hslice s).norm hdom hpt
          _ = ∫ z : E2, ‖gradBessel2D z‖ * (‖v‖ * Mq) :=
              integral_sub_left_eq_self (fun z ↦ ‖gradBessel2D z‖ * (‖v‖ * Mq)) volume (x + s • v)
          _ = C_s := integral_mul_const _ _
      have hswap := MeasureTheory.integral_integral_swap hΦ_int
      change (∫ s in Icc 0 δ, H (x + s • v)) = _
      have hLHS : (∫ s in Icc 0 δ, H (x + s • v)) = ∫ s in Icc 0 δ, ∫ y : E2, Φ s y := rfl
      rw [hLHS, hswap]
      have hae_y : ∀ᵐ y : E2 ∂volume,
          (∫ s in Icc 0 δ, Φ s y) =
            (besselFundamental2D (x + δ • v - y) - besselFundamental2D (x - y)) * q₀ y := by
        filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
        rw [compl_compl] at hy
        have hy' : ∀ s : ℝ, x + s • v - y ≠ 0 := hy
        dsimp only [Φ]
        rw [integral_mul_const, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hδ]
        have hftc : ∫ s in (0 : ℝ)..δ, ⟪gradBessel2D (x + s • v - y), v⟫ =
            besselFundamental2D (x + δ • v - y) - besselFundamental2D (x + (0 : ℝ) • v - y) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ ↦ besselFundamental2D (x + s • v - y))
            (fun s _ ↦ ?_) ?_
          · have hlin : HasDerivAt (fun τ : ℝ ↦ x + τ • v - y) v s := by
              simpa using (((hasDerivAt_id' s).smul_const v).const_add x).sub_const y
            have hd := (hasFDerivAt_besselFundamental2D (hy' s)).comp_hasDerivAt s hlin
            exact hd.congr_deriv (by simp [innerSL_apply_apply])
          · refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hδ]
            have hcont_seg : ContinuousOn
                (fun s : ℝ ↦ ⟪gradBessel2D (x + s • v - y), v⟫) (Icc 0 δ) := by
              refine ContinuousOn.congr (f := fun s : ℝ ↦
                  -(Real.besselK 1 ‖x + s • v - y‖ / (2 * π * ‖x + s • v - y‖)) *
                    ⟪x + s • v - y, v⟫) ?_ fun s hs ↦ ?_
              · have hc_z : Continuous (fun s : ℝ ↦ x + s • v - y) :=
                  (continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const
                have hc_n : Continuous (fun s : ℝ ↦ ‖x + s • v - y‖) := continuous_norm.comp hc_z
                have hc_K : ContinuousOn (fun s : ℝ ↦ Real.besselK 1 ‖x + s • v - y‖) (Icc 0 δ) :=
                  (Real.contDiffOn_besselK_Ioi 1).continuousOn.comp hc_n.continuousOn
                    fun s _ ↦ norm_pos_iff.mpr (hy' s)
                exact ((hc_K.div (continuousOn_const.mul hc_n.continuousOn) fun s _ ↦
                  mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                    (norm_ne_zero_iff.mpr (hy' s))).neg).mul
                  (Continuous.inner hc_z continuous_const).continuousOn
              · dsimp only [gradBessel2D]
                rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hy' s), real_inner_smul_left]
            exact hcont_seg
        rw [hftc, zero_smul, add_zero]
      rw [integral_congr_ae hae_y]
      have hint_d : Integrable
          (fun y : E2 ↦ besselFundamental2D (x + δ • v - y) * q₀ y) volume := by
        have hg : Integrable (fun y : E2 ↦ besselFundamental2D (x + δ • v - y)) volume :=
          (measurePreserving_sub_left_plane (x + δ • v)).integrable_comp_of_integrable
            integrable_besselFundamental2D
        exact (hg.bdd_mul hq_cont.aestronglyMeasurable (Eventually.of_forall hMq)).congr
          (Eventually.of_forall fun y ↦ mul_comm _ _)
      have hint_0 : Integrable (fun y : E2 ↦ besselFundamental2D (x - y) * q₀ y) volume := by
        have hg : Integrable (fun y : E2 ↦ besselFundamental2D (x - y)) volume :=
          (measurePreserving_sub_left_plane x).integrable_comp_of_integrable
            integrable_besselFundamental2D
        exact (hg.bdd_mul hq_cont.aestronglyMeasurable (Eventually.of_forall hMq)).congr
          (Eventually.of_forall fun y ↦ mul_comm _ _)
      have hsub_int : (∫ y : E2,
            (besselFundamental2D (x + δ • v - y) - besselFundamental2D (x - y)) * q₀ y) =
          besselStreamWhole q₀ (x + δ • v) - besselStreamWhole q₀ x := by
        simp_rw [sub_mul]
        rw [integral_sub hint_d hint_0, besselStreamWhole_apply, besselStreamWhole_apply]
      rw [hsub_int, besselStreamWhole_oddExtendSecond_lambVorticity hlam hW,
        besselStreamWhole_oddExtendSecond_lambVorticity hlam hW]
  have hcont_line : Continuous (fun s : ℝ ↦ H (x + s • v)) :=
    hH_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hd_lhs : HasDerivWithinAt
      (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, H (x + s • v)) (H x) (Ici 0) 0 := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hcont_line.intervalIntegrable 0 0)
      (hcont_line.stronglyMeasurableAtFilter volume (𝓝 0)) hcont_line.continuousAt
    simpa using hd.hasDerivWithinAt
  have hd_rhs : HasDerivWithinAt
      (fun δ : ℝ ↦ lambStreamFun lam W (x + δ • v) - lambStreamFun lam W x)
      (fderiv ℝ (lambStreamFun lam W) x v) (Ici 0) 0 := by
    have hpsi : HasFDerivAt (lambStreamFun lam W) (fderiv ℝ (lambStreamFun lam W) x)
        (x + (0 : ℝ) • v) := by
      simpa using
        ((contDiff_lambStreamFun (W := W) hlam).differentiable (by norm_num) x).hasFDerivAt
    have hlin : HasDerivAt (fun δ : ℝ ↦ x + δ • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    exact ((hpsi.comp_hasDerivAt 0 hlin).sub_const (lambStreamFun lam W x)).hasDerivWithinAt
  have hd_congr : HasDerivWithinAt
      (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, H (x + s • v))
      (fderiv ℝ (lambStreamFun lam W) x v) (Ici 0) 0 :=
    hd_rhs.congr hI_eq (hI_eq 0 le_rfl)
  exact (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv (Ici 0) hd_congr hd_lhs

/-- **Biot–Savart / QGSW velocity representation for the Lamb dipole**: for `1 < lam` and `0 < W`,
`qgswVelocity (oddExtendSecond (lambVorticity lam W)) x = ∇^⊥ (lambStreamFun lam W) x` for every
`x ∈ ℝ²`. -/
theorem qgswVelocity_oddExtendSecond_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (x : E2) :
    qgswVelocity (oddExtendSecond (lambVorticity lam W)) x =
      !₂[fderiv ℝ (lambStreamFun lam W) x !₂[0, 1],
        -(fderiv ℝ (lambStreamFun lam W) x !₂[1, 0])] := by
  set q₀ := oddExtendSecond (lambVorticity lam W)
  have hq_cont : Continuous q₀ := continuous_oddExtendSecond_lambVorticity hlam
  have hq_supp := hasCompactSupport_oddExtendSecond_lambVorticity hlam hW
  obtain ⟨Mq, hMq⟩ := hq_supp.exists_bound_of_continuous hq_cont
  have hint_vel : Integrable (fun y : E2 ↦ q₀ y • qgswVelocityKernel (x - y)) volume := by
    have hk : Integrable (fun y : E2 ↦ qgswVelocityKernel (x - y)) volume :=
      (measurePreserving_sub_left_plane x).integrable_comp_of_integrable
        integrable_qgswVelocityKernel
    exact hk.bdd_smul Mq hq_cont.aestronglyMeasurable (Eventually.of_forall hMq)
  have hnull0 : volume {y : E2 | ∀ s : ℝ, x + s • (!₂[0, 1] : E2) - y ≠ 0}ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_coord_eq_zero 0 (x 0))
    change ¬ ∀ s : ℝ, x + s • (!₂[0, 1] : E2) - y ≠ 0 at hy
    push Not at hy
    obtain ⟨s, hs⟩ := hy
    have h0 := congr_arg (fun w : E2 ↦ w 0) (sub_eq_zero.mp hs)
    simpa using h0.symm
  have hnull1 : volume {y : E2 | ∀ s : ℝ, x + s • (!₂[1, 0] : E2) - y ≠ 0}ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_coord_eq_zero 1 (x 1))
    change ¬ ∀ s : ℝ, x + s • (!₂[1, 0] : E2) - y ≠ 0 at hy
    push Not at hy
    obtain ⟨s, hs⟩ := hy
    have h1 := congr_arg (fun w : E2 ↦ w 1) (sub_eq_zero.mp hs)
    simpa using h1.symm
  have hd0 := directional_besselStreamWhole_eq hlam hW x !₂[0, 1] hnull0
  have hd1 := directional_besselStreamWhole_eq hlam hW x !₂[1, 0] hnull1
  ext i
  fin_cases i
  · have hproj := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hint_vel
    rw [qgswVelocity_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (∫ y : E2, q₀ y • qgswVelocityKernel (x - y)) =
      fderiv ℝ (lambStreamFun lam W) x !₂[0, 1]
    rw [← hproj, hd0]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, gradBessel2D]
    rw [qgswVelocityKernel_apply]
    split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  · have hproj := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hint_vel
    rw [qgswVelocity_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (∫ y : E2, q₀ y • qgswVelocityKernel (x - y)) =
      -(fderiv ℝ (lambStreamFun lam W) x !₂[1, 0])
    rw [← hproj, hd1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, gradBessel2D]
    rw [qgswVelocityKernel_apply]
    split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-! ### 3. Steady velocity decay `(1.2)` (`\label{1.33}`) -/

/-- Co-moving velocity field `u_L(x) = v_L(x) - W e₁` of the QGSW Lamb dipole. -/
def lambVelocity (lam W : ℝ) (x : E2) : E2 :=
  qgswVelocity (oddExtendSecond (lambVorticity lam W)) x - W • horizUnit

/-- Unapplied formula for `lambVelocity`. -/
theorem lambVelocity_def (lam W : ℝ) :
    lambVelocity lam W = fun x ↦
      qgswVelocity (oddExtendSecond (lambVorticity lam W)) x - W • horizUnit := by rfl

@[simp, grind =]
theorem lambVelocity_apply (lam W : ℝ) (x : E2) :
    lambVelocity lam W x =
      qgswVelocity (oddExtendSecond (lambVorticity lam W)) x - W • horizUnit := by rfl

/-- Continuity of the co-moving dipole velocity `lambVelocity lam W` on `ℝ²` for `1 < lam` and
`0 < W`. -/
theorem continuous_lambVelocity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    Continuous (lambVelocity lam W) := by
  rw [lambVelocity_def]
  refine Continuous.sub ?_ continuous_const
  rw [funext (qgswVelocity_oddExtendSecond_lambVorticity hlam hW)]
  have hcd := (contDiff_lambStreamFun (W := W) hlam).continuous_fderiv (by norm_num)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_eval_const !₂[0, 1]).comp hcd
  · exact ((continuous_eval_const !₂[1, 0]).comp hcd).neg

/-- Cocompact decay `qgswVelocity (oddExtendSecond (lambVorticity lam W)) x → 0` as `‖x‖ → ∞`. -/
theorem tendsto_qgswVelocity_oddExtendSecond_lambVorticity_cocompact {lam W : ℝ}
    (hlam : 1 < lam) (hW : 0 < W) :
    Tendsto (qgswVelocity (oddExtendSecond (lambVorticity lam W))) (cocompact E2) (𝓝 0) := by
  let P : (E2 →L[ℝ] ℝ) → E2 := fun L ↦ !₂[L !₂[0, 1], -(L !₂[1, 0])]
  have hP_cont : Continuous P := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_eval_const !₂[0, 1]
    · exact (continuous_eval_const !₂[1, 0]).neg
  have hP0 : P 0 = 0 := by ext i; fin_cases i <;> simp [P]
  have heq : qgswVelocity (oddExtendSecond (lambVorticity lam W)) =
      P ∘ fderiv ℝ (lambStreamFun lam W) := by
    ext x i; rw [qgswVelocity_oddExtendSecond_lambVorticity hlam hW x]; rfl
  rw [heq, ← hP0]
  exact hP_cont.tendsto 0 |>.comp (tendsto_fderiv_lambStreamFun_cocompact hlam)

/-- Asymptotic steady velocity condition `lambVelocity lam W x → -W • horizUnit` as `‖x‖ → ∞`. -/
theorem tendsto_lambVelocity_cocompact {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    Tendsto (lambVelocity lam W) (cocompact E2) (𝓝 (-W • horizUnit)) := by
  rw [lambVelocity_def]
  simpa using (tendsto_qgswVelocity_oddExtendSecond_lambVorticity_cocompact hlam hW).sub_const
    (W • horizUnit)

end Papers.arxiv_2206_02174

end
