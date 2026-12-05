module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Gaussian Superposition Bounds for Conditional and Iterated Simplex Measures

This module establishes unconditional support bounds for the normalized conditional spherical
measures `condSphereMeasure v lam j x`, derives single-step Gaussian superposition convolution
estimates, and iterates them inductively along `simplexPrefixMeasure` to obtain the `lintegral`
superposition bounds for `simplexMeasureConvGaussian` and the last-edge partial derivative integral
needed for Lemma 2 (`error_lemma`) under standard Lean axioms.

## Main declarations

- `condSphereSupportBound`, `condSphereSupportBound_nonneg`, `ae_norm_le_condSphereSupportBound`
- `condSphere_rescaledKernel_superposition`
- `simplexPrefixMeasure_rescaledKernel_le_superposition`
- `simplexMeasureConvGaussian_le_superposition`
- `simplexMeasure_lastPartial_le_superposition`

## Source correspondence

Formalizes the measure-convolution superposition estimates of Section 4 (`\eqref{estmeasure}`–
`\eqref{guassianineq}`, lines 366–402) in `main.tex`
(Polona Durcik and Mario Stipčić, *Quantitative bounds for products of simplices in subsets of the
unit cube*, arXiv:2206.10004v1).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

/-! ### Support Bound and Single-Step Superposition for Conditional Spherical Measures -/

section ConditionalSupport

/-- Unconditional Euclidean support radius for the normalized conditional spherical measure
`(condSphereMeasure v lam j x).map (lam⁻¹ • ·)`, depending only on `v`. -/
@[expose] def condSphereSupportBound {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ‖embedFinSucc d (v j)‖ *
    (∑ r : Fin j.1, |simplexProjCoeff v j r| + simplexStepRadius v j)

/-- Definitional unfolding of `condSphereSupportBound`. -/
lemma condSphereSupportBound_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    condSphereSupportBound v =
      ∑ j : Fin d, ‖embedFinSucc d (v j)‖ *
        (∑ r : Fin j.1, |simplexProjCoeff v j r| + simplexStepRadius v j) := rfl

/-- `condSphereSupportBound v` is nonnegative for any `v`. -/
lemma condSphereSupportBound_nonneg {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    0 ≤ condSphereSupportBound v :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (simplexStepRadius_nonneg v j))

private lemma norm_inv_norm_smul_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Almost every vector `u` under `(condSphereMeasure v lam j x).map (lam⁻¹ • ·)` satisfies
`‖u‖ ≤ condSphereSupportBound v`. -/
theorem ae_norm_le_condSphereSupportBound {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ u ∂((condSphereMeasure v lam j x).map (lam⁻¹ • ·)),
      ‖u‖ ≤ condSphereSupportBound v := by
  have hpos : 0 < d + 1 - j.1 := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - j.1))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  let f₁ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x +
      simplexStepRadius v j • simplexOrthoComp (Nat.le_succ_of_le j.2.le) x (z : _))
  have hf₁ : Measurable f₁ :=
    ((continuous_const.add (((simplexOrthoComp (Nat.le_succ_of_le j.2.le)
      x).continuous.comp continuous_subtype_val).const_smul
      (simplexStepRadius v j))).const_smul (lam * ‖embedFinSucc d (v j)‖)).measurable
  have hf₂ : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ lam⁻¹ • p) :=
    (continuous_const_smul lam⁻¹).measurable
  have hball : MeasurableSet
      {u : EuclideanSpace ℝ (Fin (d + 1)) | ‖u‖ ≤ condSphereSupportBound v} := by
    rw [show {u : EuclideanSpace ℝ (Fin (d + 1)) | ‖u‖ ≤ condSphereSupportBound v} =
        closedBall 0 (condSphereSupportBound v) from by ext u; simp [dist_zero_right]]
    exact measurableSet_closedBall
  rw [condSphereMeasure_def, Measure.map_map hf₂ hf₁,
    ae_map_iff (hf₂.comp hf₁).aemeasurable hball]
  refine ae_of_all _ fun z ↦ ?_
  have hz1 : ‖simplexOrthoComp (Nat.le_succ_of_le j.2.le) x (z : _)‖ = 1 := by
    rw [LinearIsometry.norm_map, mem_sphere_zero_iff_norm.mp z.2]
  have hcenter : ‖simplexCenter v j x‖ ≤ ∑ r : Fin j.1, |simplexProjCoeff v j r| := by
    rw [simplexCenter_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_inv_norm_smul_le_one (x r))
  have hstep : ‖lam⁻¹ • f₁ z‖ ≤ ‖embedFinSucc d (v j)‖ *
      (∑ r : Fin j.1, |simplexProjCoeff v j r| + simplexStepRadius v j) := by
    dsimp only [f₁]
    rw [smul_smul, show lam⁻¹ * (lam * ‖embedFinSucc d (v j)‖) = ‖embedFinSucc d (v j)‖ by
      field_simp [hlam.ne'], norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add hcenter ?_)
    rw [norm_smul, Real.norm_of_nonneg (simplexStepRadius_nonneg v j), hz1, mul_one]
  have hsum : ‖embedFinSucc d (v j)‖ *
      (∑ r : Fin j.1, |simplexProjCoeff v j r| + simplexStepRadius v j) ≤
      condSphereSupportBound v := by
    rw [condSphereSupportBound_def]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖embedFinSucc d (v i)‖ *
        (∑ r : Fin i.1, |simplexProjCoeff v i r| + simplexStepRadius v i))
      (fun (i : Fin d) _ ↦ mul_nonneg (norm_nonneg (embedFinSucc d (v i)))
        (add_nonneg (Finset.sum_nonneg fun r _ ↦ abs_nonneg (simplexProjCoeff v i r))
          (simplexStepRadius_nonneg v i)))
      (Finset.mem_univ j)
  exact hstep.trans hsum

/-- Rewriting integration against `condSphereMeasure v lam j x` via the normalized pushforward
`(condSphereMeasure v lam j x).map (lam⁻¹ • ·)`. -/
lemma integral_condSphereMeasure_eq_map {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) {lam : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hF : Measurable F) :
    ∫ p, F p ∂condSphereMeasure v lam j x =
      ∫ u, F (lam • u) ∂((condSphereMeasure v lam j x).map (lam⁻¹ • ·)) := by
  have hf₂ : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ lam⁻¹ • p) :=
    (continuous_const_smul lam⁻¹).measurable
  have hcomp_meas : AEStronglyMeasurable (fun u ↦ F (lam • u))
      ((condSphereMeasure v lam j x).map (lam⁻¹ • ·)) :=
    (hF.comp (continuous_const_smul lam).measurable).aestronglyMeasurable
  rw [integral_map hf₂.aemeasurable hcomp_meas]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [smul_inv_smul₀ hlam.ne']

/-- Pointwise integrability of `rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) y * β ^ (-2)`
on `Set.Ioi (1 : ℝ)`. -/
lemma integrableOn_Ioi_rescaledKernel_mul_rpow (d : ℕ) {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun β : ℝ ↦ rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun β : ℝ ↦ s ^ (-(d : ℝ)) * β ^ (-((d : ℝ) + 2)))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hcont : ContinuousOn
      (fun β : ℝ ↦ rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ))
      (Set.Ioi (1 : ℝ)) := by
    intro β hβ
    have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
    have hβs0 : β * s ≠ 0 := mul_ne_zero hβ0 hs.ne'
    refine ((ContinuousAt.mul ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inl hβs0))
      ((continuous_unitGaussian d).continuousAt.comp
        (((continuousAt_id.mul continuousAt_const).inv₀ hβs0).smul continuousAt_const))).mul
      (continuousAt_id.rpow_const (Or.inl hβ0))).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with β (hβ : 1 < β)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hnn : 0 ≤ rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) :=
    mul_nonneg (rescaledKernel_nonneg (mul_pos hβ0 hs).le unitGaussian_nonneg y)
      (Real.rpow_nonneg hβ0.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, rescaledKernel_apply]
  calc (β * s) ^ (-(d : ℝ)) * unitGaussian d ((β * s)⁻¹ • y) * β ^ (-2 : ℝ)
      ≤ (β * s) ^ (-(d : ℝ)) * 1 * β ^ (-2 : ℝ) := by gcongr; exact unitGaussian_le_one _
    _ = s ^ (-(d : ℝ)) * β ^ (-((d : ℝ) + 2)) := by
        rw [mul_one, Real.mul_rpow hβ0.le hs.le]
        calc β ^ (-(d : ℝ)) * s ^ (-(d : ℝ)) * β ^ (-2 : ℝ)
            = s ^ (-(d : ℝ)) * (β ^ (-(d : ℝ)) * β ^ (-2 : ℝ)) := by ring
          _ = s ^ (-(d : ℝ)) * β ^ (-((d : ℝ) + 2)) := by
              rw [← Real.rpow_add hβ0, show -(d : ℝ) + (-2 : ℝ) = -((d : ℝ) + 2) by ring]

/-- **Single-step Gaussian superposition bound for `condSphereMeasure`.**
There exists `C > 0` depending only on `v` (independent of `j`, `x`, `φ`, `M`, `eps`, `s`, `r`,
`lam`, and `y`) controlling `(condSphereMeasure v lam j x) * (φ_r)(y)`. -/
theorem condSphere_rescaledKernel_superposition {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1)))
      {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {M eps s r lam : ℝ},
      0 ≤ M → Measurable φ → (∀ z, 0 ≤ φ z) →
      (∀ z, |φ z| ≤ M * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ))) →
      0 < eps → eps ≤ 1 → 0 < s → 15 * s ≤ r → r ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s → ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ p, rescaledKernel (d + 1) r φ (y - p) ∂condSphereMeasure v lam j x ≤
          C * M * eps ^ (-((d + 2 : ℕ) : ℝ)) *
            ∫ β in Set.Ioi (1 : ℝ),
              rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) y * β ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hsup⟩ := abs_integral_rescaledKernel_conv_le_superposition (d + 1)
    (R := condSphereSupportBound v) (M := 1) (c_lam := 64) (c_lo := 15) (c_hi := 64)
    (condSphereSupportBound_nonneg v) zero_le_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun j x {φ M eps s r lam} hM hφm hφ_nn hφ_bd heps0 heps1 hs hrlo hrhi
      hlam0 hlam1 y ↦ ?_⟩
  rcases hM.eq_or_lt with rfl | hM0
  · have hφ0 : ∀ z, φ z = 0 := fun z ↦ by
      have h := hφ_bd z; rw [zero_mul] at h; exact abs_nonpos_iff.mp h
    simp [rescaledKernel_apply, hφ0]
  · let φ₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ M⁻¹ * φ z
    have hφ₀_meas : Measurable φ₀ := measurable_const.mul hφm
    have hexp_eq : -(((d + 1 : ℕ) : ℝ) + 1) = -((d + 2 : ℕ) : ℝ) := by push_cast; ring
    have hφ₀_bd : ∀ z, |φ₀ z| ≤ 1 * (1 + ‖z‖) ^ (-(((d + 1 : ℕ) : ℝ) + 1)) := fun z ↦ by
      dsimp only [φ₀]
      rw [abs_mul, abs_of_pos (inv_pos.2 hM0), one_mul, hexp_eq]
      calc M⁻¹ * |φ z| ≤ M⁻¹ * (M * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hφ_bd z) (inv_pos.2 hM0).le
        _ = (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ)) := by field_simp [hM0.ne']
    let μ := (condSphereMeasure v lam j x).map (lam⁻¹ • ·)
    have hprob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_const_smul lam⁻¹).measurable.aemeasurable).2 inferInstance
    have hae := ae_norm_le_condSphereSupportBound v j x hlam0
    have hmeas_rk : Measurable (fun p ↦ rescaledKernel (d + 1) r φ (y - p)) :=
      (measurable_const.mul (hφm.comp (measurable_const_smul r⁻¹))).comp
        (measurable_const.sub measurable_id)
    rw [integral_condSphereMeasure_eq_map v j x hlam0 hmeas_rk]
    have hscale : (fun u ↦ rescaledKernel (d + 1) r φ (y - lam • u)) =
        fun u ↦ M * rescaledKernel (d + 1) r φ₀ (y - lam • u) := by
      ext u; simp only [rescaledKernel_apply, φ₀]; field_simp [hM0.ne']
    rw [hscale, integral_const_mul]
    have hbd0 := hsup (μ := μ) hae hφ₀_meas hφ₀_bd heps0 heps1 hs hrlo hrhi hlam0.le hlam1 y
    rw [hexp_eq, show C * 1 = C from mul_one C] at hbd0
    calc M * ∫ u, rescaledKernel (d + 1) r φ₀ (y - lam • u) ∂μ
        ≤ M * |∫ u, rescaledKernel (d + 1) r φ₀ (y - lam • u) ∂μ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hM0.le
      _ ≤ M * (C * eps ^ (-((d + 2 : ℕ) : ℝ)) * ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) y * β ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd0 hM0.le
      _ = C * M * eps ^ (-((d + 2 : ℕ) : ℝ)) * ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) y * β ^ (-2 : ℝ) := by ring

end ConditionalSupport

/-! ### Inductive Product-Convolution Superposition on `simplexPrefixMeasure` -/

section PrefixSuperposition

private lemma measurable_snoc_prod_local {d m : ℕ} :
    Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast r => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply r).comp measurable_fst

private lemma measurable_snoc_left_local {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin (d + 1))) :
    Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) :=
  measurable_snoc_prod_local.comp (measurable_const.prodMk measurable_id)

private lemma measurable_map_const_measure_local {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure β) [SFinite ν]
    {F : α × β → γ} (hF : Measurable F) : Measurable fun a ↦ ν.map (fun b ↦ F (a, b)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hFa : ∀ a, Measurable (fun b ↦ F (a, b)) := fun a ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hind : Measurable fun p : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F p) :=
    (measurable_const.indicator hs).comp hF
  have hfun : (fun a ↦ (ν.map (fun b ↦ F (a, b))) s) =
      fun a ↦ ∫⁻ b, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (a, b)) ∂ν := by
    ext1 a; rw [Measure.map_apply (hFa a) hs, ← lintegral_indicator_one (hFa a hs)]
    exact lintegral_congr fun b ↦ by by_cases hb : F (a, b) ∈ s <;> simp [hb]
  rw [hfun]; exact hind.lintegral_prod_right'

private lemma measurable_condSphereMeasure_map_snoc_local {d m : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hm : m < d) :
    Measurable fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) := by
  have hpos : 0 < d + 1 - m := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - m))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  have hΦ : Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin (d + 1))) ×
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
      (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) • (simplexCenter v ⟨m, hm⟩ p.1 +
        simplexStepRadius v ⟨m, hm⟩ •
          simplexOrthoComp (Nat.le_succ_of_le hm.le) p.1 (p.2 : _)) :=
    (((measurable_simplexCenter v ⟨m, hm⟩).comp measurable_fst).add
      (((measurable_simplexOrthoComp_apply (Nat.le_succ_of_le hm.le)).comp
        (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))).const_smul
        (simplexStepRadius v ⟨m, hm⟩))).const_smul (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖)
  have hF := measurable_snoc_prod_local.comp (measurable_fst.prodMk hΦ)
  have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) =
      fun x ↦ (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1 - m)))).map
          (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
            Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x
              ((lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
                (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
                  simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)))) := by
    ext1 x
    have hstep : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
        (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
          (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
            simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)) :=
      (measurable_const.add (((simplexOrthoComp (Nat.le_succ_of_le hm.le)
        x).continuous.measurable.comp continuous_subtype_val.measurable).const_smul
          (simplexStepRadius v ⟨m, hm⟩))).const_smul (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖)
    rw [condSphereMeasure_def, Measure.map_map (measurable_snoc_left_local x) hstep]; rfl
  rw [heq]; exact measurable_map_const_measure_local (TauCeti.Probability.uniformSphereMeasure _) hF

private lemma integrable_condSphere_rescaledKernel {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1)))
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {M r lam : ℝ}
    (hφm : Measurable φ) (hM : 0 ≤ M)
    (hφ_bd : ∀ z, |φ z| ≤ M * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ)))
    (hr : 0 < r) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    Integrable (fun p ↦ rescaledKernel (d + 1) r φ (y - p)) (condSphereMeasure v lam j x) := by
  have hm : Measurable (fun p ↦ rescaledKernel (d + 1) r φ (y - p)) :=
    (measurable_const.mul (hφm.comp (measurable_const_smul r⁻¹))).comp
      (measurable_const.sub measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable (r ^ (-((d + 1 : ℕ) : ℝ)) * M) ?_
  refine ae_of_all _ fun p ↦ ?_
  rw [Real.norm_eq_abs, rescaledKernel_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have h1 : |φ (r⁻¹ • (y - p))| ≤ M := by
    have hrpow : (1 + ‖r⁻¹ • (y - p)‖) ^ (-((d + 2 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (r⁻¹ • (y - p))])
        (neg_nonpos.mpr (Nat.cast_nonneg _))
    exact (hφ_bd _).trans (mul_le_of_le_one_right hM hrpow)
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hr _).le

private lemma lintegral_prod_rescaledKernel_mul_rpow_eq_prod (d n' : ℕ) {s : ℝ} (hs : 0 < s)
    (y : Fin n' → EuclideanSpace ℝ (Fin d)) :
    (∫⁻ β : Fin n' → ℝ, ENNReal.ofReal (∏ i : Fin n',
        rescaledKernel d (β i * s) (unitGaussian d) (y i) * (β i) ^ (-2 : ℝ))
      ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioi (1 : ℝ)))) =
    ∏ i : Fin n', ∫⁻ βi : ℝ, ENNReal.ofReal
      (rescaledKernel d (βi * s) (unitGaussian d) (y i) * βi ^ (-2 : ℝ))
      ∂(volume.restrict (Set.Ioi (1 : ℝ))) := by
  let iOi : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  have hm_eq : (fun β : Fin n' → ℝ ↦ ENNReal.ofReal (∏ i : Fin n',
      rescaledKernel d (β i * s) (unitGaussian d) (y i) * (β i) ^ (-2 : ℝ))) =ᵐ[Measure.pi
      (fun _ ↦ iOi)]
      fun β ↦ ∏ i : Fin n', ENNReal.ofReal
        (rescaledKernel d (β i * s) (unitGaussian d) (y i) * (β i) ^ (-2 : ℝ)) := by
    have hae_coord : ∀ i : Fin n', ∀ᵐ β : Fin n' → ℝ ∂Measure.pi (fun _ ↦ iOi),
        β i ∈ Set.Ioi (1 : ℝ) := fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ ↦ iOi) i).ae
        (ae_restrict_mem measurableSet_Ioi)
    rw [← ae_all_iff] at hae_coord
    filter_upwards [hae_coord] with β hβ
    refine ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_
    have hβi := hβ i
    exact mul_nonneg (rescaledKernel_nonneg (mul_pos (zero_lt_one.trans hβi) hs).le
      unitGaussian_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hβi).le _)
  rw [lintegral_congr_ae hm_eq]
  exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ iOi) fun i ↦
    ENNReal.measurable_ofReal.comp
      ((((measurable_id.mul measurable_const).pow_const _).mul
        ((continuous_unitGaussian _).measurable.comp
          (((measurable_id.mul measurable_const).inv).smul measurable_const))).mul
        (measurable_id.pow_const _))

private lemma ofReal_superposition_const_mul (d m' : ℕ) {C₀ eps : ℝ} (hC₀ : 0 ≤ C₀)
    (heps : 0 < eps) {M' : Fin (m' + 1) → ℝ} (hM' : ∀ i, 0 ≤ M' i) :
    ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
      ENNReal.ofReal (C₀ ^ m' * (∏ i : Fin m', M' i.castSucc) *
        eps ^ (-((m' * (d + 2) : ℕ) : ℝ))) =
      ENNReal.ofReal (C₀ ^ (m' + 1) * (∏ i : Fin (m' + 1), M' i) *
        eps ^ (-(((m' + 1) * (d + 2) : ℕ) : ℝ))) := by
  have h1 : 0 ≤ C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg hC₀ (hM' (Fin.last m'))) (Real.rpow_nonneg heps.le _)
  rw [← ENNReal.ofReal_mul h1]
  congr 1
  rw [Fin.prod_univ_castSucc, pow_succ,
    show (((m' + 1) * (d + 2) : ℕ) : ℝ) = ((m' * (d + 2) : ℕ) : ℝ) + ((d + 2 : ℕ) : ℝ) by
      push_cast; ring,
    neg_add, Real.rpow_add heps]
  ring

private lemma lintegral_simplexPrefixMeasure_le_superposition {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstep : ∀ (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1)))
      {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {M eps s r lam : ℝ},
      0 ≤ M → Measurable φ → (∀ z, 0 ≤ φ z) →
      (∀ z, |φ z| ≤ M * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ))) →
      0 < eps → eps ≤ 1 → 0 < s → 15 * s ≤ r → r ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s → ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ p, rescaledKernel (d + 1) r φ (y - p) ∂condSphereMeasure v lam j x ≤
          C₀ * M * eps ^ (-((d + 2 : ℕ) : ℝ)) *
            ∫ β in Set.Ioi (1 : ℝ),
              rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) y * β ^ (-2 : ℝ))
    {eps s lam : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hs : 0 < s)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 64 * eps⁻¹ * s) :
    ∀ (m' : ℕ) (hm' : m' ≤ d)
      (ψ' : Fin m' → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (M' r' : Fin m' → ℝ)
      (y' : Fin m' → EuclideanSpace ℝ (Fin (d + 1))),
      (∀ i, 0 ≤ M' i) → (∀ i, Measurable (ψ' i)) → (∀ i z, 0 ≤ ψ' i z) →
      (∀ i z, |ψ' i z| ≤ M' i * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ))) →
      (∀ i, 15 * s ≤ r' i ∧ r' i ≤ 64 * s) →
      ∫⁻ p, ENNReal.ofReal (∏ i : Fin m', rescaledKernel (d + 1) (r' i) (ψ' i) (y' i - p i))
        ∂simplexPrefixMeasure v lam m' hm' ≤
        ENNReal.ofReal (C₀ ^ m' * (∏ i : Fin m', M' i) *
          eps ^ (-((m' * (d + 2) : ℕ) : ℝ))) *
          ∫⁻ β : Fin m' → ℝ, ENNReal.ofReal (∏ i : Fin m',
            rescaledKernel (d + 1) (β i * s) (unitGaussian (d + 1)) (y' i) *
              (β i) ^ (-2 : ℝ))
            ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioi (1 : ℝ)))
  | 0, _, _, _, _, _, _, _, _, _, _ => by
      simp only [simplexPrefixMeasure_zero, Finset.univ_eq_empty, Finset.prod_empty,
        ENNReal.ofReal_one, pow_zero, zero_mul, Nat.cast_zero, neg_zero, Real.rpow_zero,
        mul_one, lintegral_const, Measure.pi_univ]
      simp
  | m' + 1, hm', ψ', M', r', y', hM', hψm', hψ_nn', hψ_bd', hr' => by
      have hm'_le : m' ≤ d := Nat.le_of_lt hm'
      have hr'_pos : ∀ i, 0 < r' i := fun i ↦ lt_of_lt_of_le (mul_pos (by positivity) hs) (hr' i).1
      have hκ : Measurable (fun x : Fin m' → EuclideanSpace ℝ (Fin (d + 1)) ↦
          (condSphereMeasure v lam ⟨m', hm'⟩ x).map
            (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) :=
        measurable_condSphereMeasure_map_snoc_local v lam hm'
      have hf_meas : Measurable (fun p : Fin (m' + 1) → EuclideanSpace ℝ (Fin (d + 1)) ↦
          ENNReal.ofReal (∏ i : Fin (m' + 1),
            rescaledKernel (d + 1) (r' i) (ψ' i) (y' i - p i))) := by
        refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
        exact (measurable_const.mul ((hψm' i).comp (measurable_const_smul (r' i)⁻¹))).comp
          (measurable_const.sub (measurable_pi_apply i))
      rw [simplexPrefixMeasure_succ, Measure.lintegral_bind hκ.aemeasurable hf_meas.aemeasurable]
      let pref : (Fin m' → EuclideanSpace ℝ (Fin (d + 1))) → ℝ := fun x ↦
        ∏ i : Fin m', rescaledKernel (d + 1) (r' i.castSucc) (ψ' i.castSucc)
          (y' i.castSucc - x i)
      have hpref_nn : ∀ x, 0 ≤ pref x := fun x ↦ Finset.prod_nonneg fun i _ ↦
        rescaledKernel_nonneg (hr'_pos i.castSucc).le (hψ_nn' i.castSucc) _
      let iOi : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
      have hinner_bd : ∀ x : Fin m' → EuclideanSpace ℝ (Fin (d + 1)),
          (∫⁻ p, ENNReal.ofReal (∏ i : Fin (m' + 1),
              rescaledKernel (d + 1) (r' i) (ψ' i) (y' i - p i))
            ∂((condSphereMeasure v lam ⟨m', hm'⟩ x).map
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x))) ≤
          ENNReal.ofReal (pref x) *
            (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
              ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi) := by
        intro x
        rw [lintegral_map hf_meas (measurable_snoc_left_local x)]
        have hsplit : (fun p_last : EuclideanSpace ℝ (Fin (d + 1)) ↦
            ENNReal.ofReal (∏ i : Fin (m' + 1),
              rescaledKernel (d + 1) (r' i) (ψ' i) (y' i -
                Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x p_last i))) =
            fun p_last ↦ ENNReal.ofReal (pref x) *
              ENNReal.ofReal (rescaledKernel (d + 1) (r' (Fin.last m')) (ψ' (Fin.last m'))
                (y' (Fin.last m') - p_last)) := by
          ext p_last
          rw [Fin.prod_univ_castSucc, ← ENNReal.ofReal_mul (hpref_nn x)]
          congr 1
          simp only [Fin.snoc_castSucc, Fin.snoc_last, pref]
        rw [hsplit, lintegral_const_mul' (ENNReal.ofReal (pref x)) _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left ?_ (by simp)
        have hint_cs : Integrable (fun p_last ↦ rescaledKernel (d + 1) (r' (Fin.last m'))
            (ψ' (Fin.last m')) (y' (Fin.last m') - p_last))
            (condSphereMeasure v lam ⟨m', hm'⟩ x) :=
          integrable_condSphere_rescaledKernel v ⟨m', hm'⟩ x (hψm' _) (hM' _) (hψ_bd' _)
            (hr'_pos _) _
        have hnn_cs : 0 ≤ᵐ[condSphereMeasure v lam ⟨m', hm'⟩ x] fun p_last ↦
            rescaledKernel (d + 1) (r' (Fin.last m')) (ψ' (Fin.last m'))
              (y' (Fin.last m') - p_last) :=
          ae_of_all _ fun _ ↦ rescaledKernel_nonneg (hr'_pos _).le (hψ_nn' _) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_cs hnn_cs]
        have hstep_last := hstep ⟨m', hm'⟩ x (hM' (Fin.last m')) (hψm' (Fin.last m'))
          (hψ_nn' (Fin.last m')) (hψ_bd' (Fin.last m')) heps0 heps1 hs
          (hr' (Fin.last m')).1 (hr' (Fin.last m')).2 hlam0 hlam1 (y' (Fin.last m'))
        have hint_β := integrableOn_Ioi_rescaledKernel_mul_rpow (d + 1) hs (y' (Fin.last m'))
        have hnn_β : 0 ≤ᵐ[iOi] fun β ↦ rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
            (y' (Fin.last m')) * β ^ (-2 : ℝ) :=
          (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun β (hβ : 1 < β) ↦
            mul_nonneg (rescaledKernel_nonneg (mul_pos (zero_lt_one.trans hβ) hs).le
              unitGaussian_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hβ).le _))
        have hβ_eq : ENNReal.ofReal (∫ β in Set.Ioi (1 : ℝ),
              rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1)) (y' (Fin.last m')) *
                β ^ (-2 : ℝ)) =
            ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
              (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi :=
          ofReal_integral_eq_lintegral_ofReal hint_β hnn_β
        refine (ENNReal.ofReal_le_ofReal hstep_last).trans_eq ?_
        have hcoeff_nn : 0 ≤ C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ)) :=
          mul_nonneg (mul_nonneg hC₀.le (hM' (Fin.last m'))) (Real.rpow_nonneg heps0.le _)
        rw [ENNReal.ofReal_mul hcoeff_nn, hβ_eq]
      calc (∫⁻ x, ∫⁻ p, ENNReal.ofReal (∏ i : Fin (m' + 1),
              rescaledKernel (d + 1) (r' i) (ψ' i) (y' i - p i))
            ∂((condSphereMeasure v lam ⟨m', hm'⟩ x).map
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x))
            ∂simplexPrefixMeasure v lam m' hm'_le)
          ≤ ∫⁻ x, ENNReal.ofReal (pref x) *
              (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
                ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                  (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi)
              ∂simplexPrefixMeasure v lam m' hm'_le :=
            lintegral_mono hinner_bd
        _ = (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
                ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                  (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi) *
              ∫⁻ x, ENNReal.ofReal (pref x) ∂simplexPrefixMeasure v lam m' hm'_le := by
            have hpref_m : Measurable (fun x ↦ ENNReal.ofReal (pref x)) :=
              ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun (i : Fin m') _ ↦
                (measurable_const.mul ((hψm' i.castSucc).comp
                  (measurable_const_smul (r' i.castSucc)⁻¹))).comp
                  (measurable_const.sub (measurable_pi_apply i)))
            rw [show (fun x ↦ ENNReal.ofReal (pref x) *
                (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
                  ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                    (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi)) =
                fun x ↦ (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
                  ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                    (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi) * ENNReal.ofReal (pref x) from
              funext fun _ ↦ mul_comm _ _]
            exact lintegral_const_mul _ hpref_m
        _ ≤ (ENNReal.ofReal (C₀ * M' (Fin.last m') * eps ^ (-((d + 2 : ℕ) : ℝ))) *
                ∫⁻ β : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (β * s) (unitGaussian (d + 1))
                  (y' (Fin.last m')) * β ^ (-2 : ℝ)) ∂iOi) *
              (ENNReal.ofReal (C₀ ^ m' * (∏ i : Fin m', M' i.castSucc) *
                  eps ^ (-((m' * (d + 2) : ℕ) : ℝ))) *
                ∏ i : Fin m', ∫⁻ βi : ℝ, ENNReal.ofReal (rescaledKernel (d + 1) (βi * s)
                  (unitGaussian (d + 1)) (y' i.castSucc) * βi ^ (-2 : ℝ)) ∂iOi) := by
            gcongr
            rw [← lintegral_prod_rescaledKernel_mul_rpow_eq_prod (d + 1) m' hs]
            exact lintegral_simplexPrefixMeasure_le_superposition v hC₀ hstep heps0 heps1 hs
              hlam0 hlam1 m' hm'_le (fun i ↦ ψ' i.castSucc) (fun i ↦ M' i.castSucc)
              (fun i ↦ r' i.castSucc) (fun i ↦ y' i.castSucc)
              (fun i ↦ hM' i.castSucc) (fun i ↦ hψm' i.castSucc) (fun i z ↦ hψ_nn' i.castSucc z)
              (fun i z ↦ hψ_bd' i.castSucc z) (fun i ↦ hr' i.castSucc)
        _ = ENNReal.ofReal (C₀ ^ (m' + 1) * (∏ i : Fin (m' + 1), M' i) *
              eps ^ (-(((m' + 1) * (d + 2) : ℕ) : ℝ))) *
              ∫⁻ β : Fin (m' + 1) → ℝ, ENNReal.ofReal (∏ i : Fin (m' + 1),
                rescaledKernel (d + 1) (β i * s) (unitGaussian (d + 1)) (y' i) *
                  (β i) ^ (-2 : ℝ)) ∂Measure.pi (fun _ ↦ iOi) := by
            rw [lintegral_prod_rescaledKernel_mul_rpow_eq_prod (d + 1) (m' + 1) hs y',
              ← ofReal_superposition_const_mul d m' hC₀.le heps0 hM', Fin.prod_univ_castSucc]
            dsimp only [iOi]; ring

/-- **Inductive `simplexPrefixMeasure` Gaussian superposition bound.**
For every `m ≤ d`, there exists `C > 0` depending only on `v` and `m` such that the `lintegral`
of `∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i)` against
`simplexPrefixMeasure v lam m hm` is bounded by `ENNReal.ofReal (C * (∏ i, M i) * ...)` times
the `m`-fold Gaussian superposition `lintegral` over `Ioi 1`. -/
theorem simplexPrefixMeasure_rescaledKernel_le_superposition {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (m : ℕ) (hm : m ≤ d) :
    ∃ C > 0, ∀ {ψ : Fin m → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {M r : Fin m → ℝ}
      {y : Fin m → EuclideanSpace ℝ (Fin (d + 1))} {eps s lam : ℝ},
      (∀ i, 0 ≤ M i) → (∀ i, Measurable (ψ i)) → (∀ i z, 0 ≤ ψ i z) →
      (∀ i z, |ψ i z| ≤ M i * (1 + ‖z‖) ^ (-((d + 2 : ℕ) : ℝ))) →
      0 < eps → eps ≤ 1 → 0 < s → (∀ i, 15 * s ≤ r i ∧ r i ≤ 64 * s) →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
        ENNReal.ofReal (∫ p, (∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i))
          ∂simplexPrefixMeasure v lam m hm) ≤
          ENNReal.ofReal (C * (∏ i : Fin m, M i) * eps ^ (-((m * (d + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin m → ℝ, ENNReal.ofReal (∏ i : Fin m,
              rescaledKernel (d + 1) (β i * s) (unitGaussian (d + 1)) (y i) *
                (β i) ^ (-2 : ℝ))
              ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioi (1 : ℝ))) := by
  obtain ⟨C₀, hC₀, hstep⟩ := condSphere_rescaledKernel_superposition v
  refine ⟨C₀ ^ m, pow_pos hC₀ m, fun {ψ M r y eps s lam} hM hψm hψ_nn hψ_bd heps0 heps1 hs hr
      hlam0 hlam1 ↦ ?_⟩
  have hint_fn : Integrable (fun p : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      ∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i))
      (simplexPrefixMeasure v lam m hm) := by
    have hm_fn : Measurable (fun p : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
        ∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i)) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_const.mul ((hψm i).comp (measurable_const_smul (r i)⁻¹))).comp
          (measurable_const.sub (measurable_pi_apply i))
    have hbd : ∀ p : Fin m → EuclideanSpace ℝ (Fin (d + 1)),
        ‖∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i)‖ ≤
          ∏ i : Fin m, (r i) ^ (-((d + 1 : ℕ) : ℝ)) * M i := fun p ↦ by
      have hnn : 0 ≤ ∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i) :=
        Finset.prod_nonneg fun i _ ↦
          rescaledKernel_nonneg (lt_of_lt_of_le (mul_pos (by positivity) hs) (hr i).1).le
            (hψ_nn i) _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine Finset.prod_le_prod₀ (fun i _ ↦
        rescaledKernel_nonneg (lt_of_lt_of_le (mul_pos (by positivity) hs) (hr i).1).le
          (hψ_nn i) _) fun i _ ↦ ?_
      have hri : 0 < r i := lt_of_lt_of_le (mul_pos (by positivity) hs) (hr i).1
      rw [rescaledKernel_apply]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hri _).le
      have hrpow : (1 + ‖(r i)⁻¹ • (y i - p i)‖) ^ (-((d + 2 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ((r i)⁻¹ • (y i - p i))])
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      exact ((le_abs_self _).trans (hψ_bd i _)).trans (mul_le_of_le_one_right (hM i) hrpow)
    exact Integrable.of_bound hm_fn.aestronglyMeasurable _ (ae_of_all _ hbd)
  have hnn_fn : 0 ≤ᵐ[simplexPrefixMeasure v lam m hm] fun p ↦
      ∏ i : Fin m, rescaledKernel (d + 1) (r i) (ψ i) (y i - p i) :=
    ae_of_all _ fun p ↦ Finset.prod_nonneg fun i _ ↦
      rescaledKernel_nonneg (lt_of_lt_of_le (mul_pos (by positivity) hs) (hr i).1).le (hψ_nn i) _
  rw [ofReal_integral_eq_lintegral_ofReal hint_fn hnn_fn]
  exact lintegral_simplexPrefixMeasure_le_superposition v hC₀ hstep heps0 heps1 hs hlam0 hlam1
    m hm ψ M r y hM hψm hψ_nn hψ_bd hr

end PrefixSuperposition

/-! ### Specializations for `simplexMeasureConvGaussian` and Last-Edge Partial Kernels -/

section Specializations

/-- **Gaussian superposition bound for `simplexMeasureConvGaussian v lam r z`.** -/
theorem simplexMeasureConvGaussian_le_superposition {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ {eps s r lam : ℝ}, 0 < eps → eps ≤ 1 → 0 < s → 15 * s ≤ r → r ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s → ∀ z : Fin d → EuclideanSpace ℝ (Fin (d + 1)),
        ENNReal.ofReal (simplexMeasureConvGaussian v lam r z) ≤
          ENNReal.ofReal (C * eps ^ (-((d * (d + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin d → ℝ, ENNReal.ofReal (∏ i : Fin d,
              rescaledKernel (d + 1) (β i * s) (unitGaussian (d + 1)) (z i) *
                (β i) ^ (-2 : ℝ))
              ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioi (1 : ℝ))) := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_bound_abs_unitGaussian_mul_rpow (d + 1)
  obtain ⟨C₀, hC₀, hpref⟩ := simplexPrefixMeasure_rescaledKernel_le_superposition v d le_rfl
  refine ⟨C₀ * M₀ ^ d, mul_pos hC₀ (pow_pos hM₀ d),
    fun {eps s r lam} heps0 heps1 hs hrlo hrhi hlam0 hlam1 z ↦ ?_⟩
  have hbd' : ∀ (_ : Fin d) x, |unitGaussian (d + 1) x| ≤ M₀ * (1 + ‖x‖) ^ (-((d + 2 : ℕ) : ℝ)) :=
    fun _ x ↦ by
      have hexp : -(((d + 1 : ℕ) : ℝ) + 1) = -((d + 2 : ℕ) : ℝ) := by push_cast; ring
      simpa only [hexp] using hbd x
  have hres := hpref (ψ := fun _ ↦ unitGaussian (d + 1)) (M := fun _ ↦ M₀)
    (r := fun _ ↦ r) (y := z) (fun _ ↦ hM₀.le)
    (fun _ ↦ (continuous_unitGaussian (d + 1)).measurable) (fun _ _ ↦ unitGaussian_nonneg _)
    hbd' heps0 heps1 hs (fun _ ↦ ⟨hrlo, hrhi⟩) hlam0 hlam1
  simp only [Finset.prod_const, Finset.card_fin] at hres
  rw [show C₀ * M₀ ^ d * eps ^ (-((d * (d + 2) : ℕ) : ℝ)) =
      C₀ * (M₀ ^ d) * eps ^ (-((d * (d + 2) : ℕ) : ℝ)) by ring]
  refine le_trans (le_of_eq ?_) hres
  rw [simplexMeasureConvGaussian_def, simplexMeasure_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [prodRescaledGaussian_apply, mul_one]; rfl

/-- **Gaussian superposition bound for `simplexMeasure` with one partial derivative at `Fin.last m`
and Gaussians on the preceding coordinates `i.castSucc`.** -/
theorem simplexMeasure_lastPartial_le_superposition {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (m_coord : Fin (m + 2)) :
    ∃ C > 0, ∀ {eps s r_pref r_last lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s →
      15 * s ≤ r_pref → r_pref ≤ 64 * s →
      15 * s ≤ r_last → r_last ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ (y_pref : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
        (y_last : EuclideanSpace ℝ (Fin (m + 2))),
        ENNReal.ofReal (∫ p : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)),
            |rescaledKernel (m + 2) r_last (unitGaussianPartial (m + 2) m_coord)
                (y_last - p (Fin.last m))| *
              ∏ i : Fin m, rescaledKernel (m + 2) r_pref (unitGaussian (m + 2))
                (y_pref i - p i.castSucc)
            ∂simplexMeasure v lam) ≤
          ENNReal.ofReal (C * eps ^ (-(((m + 1) * (m + 3) : ℕ) : ℝ))) *
            ∫⁻ β : Fin (m + 1) → ℝ, ENNReal.ofReal (∏ i : Fin (m + 1),
              rescaledKernel (m + 2) (β i * s) (unitGaussian (m + 2))
                (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2))) y_pref y_last i) *
                (β i) ^ (-2 : ℝ))
              ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioi (1 : ℝ))) := by
  obtain ⟨M_g, hMg, hbd_g⟩ := exists_bound_abs_unitGaussian_mul_rpow (m + 2)
  obtain ⟨M_p, hMp, hbd_p⟩ := exists_bound_abs_unitGaussianPartial_mul_rpow (m + 2) m_coord
  obtain ⟨C₀, hC₀, hpref⟩ :=
    simplexPrefixMeasure_rescaledKernel_le_superposition v (m + 1) le_rfl
  refine ⟨C₀ * (M_g ^ m * M_p), mul_pos hC₀ (mul_pos (pow_pos hMg m) hMp),
    fun {eps s r_pref r_last lam} heps0 heps1 hs hrp1 hrp2 hrl1 hrl2 hlam0 hlam1 y_pref y_last ↦ ?_⟩
  let ψ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)) → ℝ :=
    Fin.snoc (fun _ : Fin m ↦ unitGaussian (m + 2))
      (fun z ↦ |unitGaussianPartial (m + 2) m_coord z|)
  let M : Fin (m + 1) → ℝ := Fin.snoc (fun _ : Fin m ↦ M_g) M_p
  let r : Fin (m + 1) → ℝ := Fin.snoc (fun _ : Fin m ↦ r_pref) r_last
  let y : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)) := Fin.snoc y_pref y_last
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [M, hMp.le]
    | cast j => simp [M, hMg.le]
  have hψm : ∀ i, Measurable (ψ i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      dsimp only [ψ]; rw [Fin.snoc_last]
      exact continuous_abs.measurable.comp
        (continuous_unitGaussianPartial (m + 2) m_coord).measurable
    | cast j =>
      dsimp only [ψ]; rw [Fin.snoc_castSucc]
      exact (continuous_unitGaussian (m + 2)).measurable
  have hψ_nn : ∀ i z, 0 ≤ ψ i z := fun i z ↦ by
    induction i using Fin.lastCases with
    | last => dsimp only [ψ]; rw [Fin.snoc_last]; exact abs_nonneg _
    | cast j => dsimp only [ψ]; rw [Fin.snoc_castSucc]; exact unitGaussian_nonneg z
  have hexp : -(((m + 2 : ℕ) : ℝ) + 1) = -((m + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
  have hψ_bd : ∀ i z, |ψ i z| ≤ M i * (1 + ‖z‖) ^ (-((m + 1 + 2 : ℕ) : ℝ)) := fun i z ↦ by
    induction i using Fin.lastCases with
    | last => simp only [ψ, M, Fin.snoc_last, abs_abs]; rw [← hexp]; exact hbd_p z
    | cast j => simp only [ψ, M, Fin.snoc_castSucc]; rw [← hexp]; exact hbd_g z
  have hr_bd : ∀ i, 15 * s ≤ r i ∧ r i ≤ 64 * s := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [r] using ⟨hrl1, hrl2⟩
    | cast j => simpa [r] using ⟨hrp1, hrp2⟩
  have hres := hpref (ψ := ψ) (M := M) (r := r) (y := y) hM_nn hψm hψ_nn hψ_bd
    heps0 heps1 hs hr_bd hlam0 hlam1
  have hM_prod : (∏ i : Fin (m + 1), M i) = M_g ^ m * M_p := by
    rw [Fin.prod_univ_castSucc]
    simp [M]
  have hr_last : 0 < r_last := lt_of_lt_of_le (mul_pos (by positivity) hs) hrl1
  have heq_int : (∫ p : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)),
        |rescaledKernel (m + 2) r_last (unitGaussianPartial (m + 2) m_coord)
            (y_last - p (Fin.last m))| *
          ∏ i : Fin m, rescaledKernel (m + 2) r_pref (unitGaussian (m + 2))
            (y_pref i - p i.castSucc)
        ∂simplexMeasure v lam) =
      ∫ p : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)),
        (∏ i : Fin (m + 1), rescaledKernel (m + 2) (r i) (ψ i) (y i - p i))
        ∂simplexPrefixMeasure v lam (m + 1) le_rfl := by
    rw [simplexMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_castSucc]
    simp only [ψ, r, y, Fin.snoc_castSucc, Fin.snoc_last]
    rw [rescaledKernel_apply, rescaledKernel_apply, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr_last _)]
    ring
  rw [heq_int]
  refine hres.trans_eq ?_
  rw [hM_prod, show C₀ * (M_g ^ m * M_p) * eps ^ (-(((m + 1) * (m + 1 + 2) : ℕ) : ℝ)) =
      C₀ * (M_g ^ m * M_p) * eps ^ (-(((m + 1) * (m + 3) : ℕ) : ℝ)) by ring_nf]

end Specializations

end Papers.arxiv_2206_10004

end
end
