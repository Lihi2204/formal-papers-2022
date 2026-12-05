/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.TimeDomainChainRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Appendix A Saddle-Point Envelope Theorem Along Forward State Curves

This module formalizes the saddle-point envelope theorem along forward state solution curves in
Appendix A (`\label{sec:appendix}`, lines 672–679 of
`CSEM_inversion.tex`) of Pengliang Yang's *3D fictitious wave domain
CSEM inversion by adjoint source estimation* (`arXiv:2211.16665`):

* Pure multi-source, multi-frequency electromagnetic data misfit functional $\phi(E, H)$:
  `timeDomainDataMisfit`, `timeDomainDataMisfit_def`.
* Equality of $\phi(E, H)$ and the constrained Lagrangian $\mathcal{L}$ along forward DTFT and
  time-domain Maxwell state solutions: `timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs`.
* Saddle-point envelope theorem for directional permittivity perturbations
  $\epsilon \mapsto \epsilon + \tau\,\delta\epsilon$ (`hasDerivAt_timeDomainDataMisfit_eps`) and
  repaired $(i, j)$ conductivity entry perturbations
  $\sigma \mapsto \sigma + \tau\,w\,e_i e_j^{\mathrm{T}}$
  (`hasDerivAt_timeDomainDataMisfit_sigmaEntry`, `\label{eq:chainrule}`, lines 676–679).

A non-vacuous 3D space-frequency-time state-curve witness is formalized in
`Papers.arxiv_2211_16665.TimeDomainEnvelopeWitness`.

## Main declarations

* `timeDomainDataMisfit`, `timeDomainDataMisfit_def`.
* `timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs`.
* `hasDerivAt_timeDomainDataMisfit_eps`, `hasDerivAt_timeDomainDataMisfit_sigmaEntry`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* Saddle-point envelope identity and sensitivity `\label{eq:chainrule}` (lines 672–679):
  `timeDomainDataMisfit`, `timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs`,
  `hasDerivAt_timeDomainDataMisfit_eps`, `hasDerivAt_timeDomainDataMisfit_sigmaEntry`.
-/

public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Private Parametric-Integral and Quadratic-Form Helpers -/

section Helpers

private lemma continuousOn_finset_sum_env {X β ι : Type*} [TopologicalSpace X]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → X → β}
    {K : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x; rw [Finset.sum_insert ha]; rfl

private lemma continuousAt_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) :
    ContinuousAt (fun τ ↦ ∑ i ∈ s, f i τ) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext τ; rw [Finset.sum_insert ha]; rfl

private lemma continuousOn_dotProductR_env {X : Type*} [TopologicalSpace X] {u v : X → Vec3R}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun x ↦ u x i * v x i) s := fun i ↦
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuousOn_hermitianDot_env {X : Type*} [TopologicalSpace X] {u v : X → Vec3C}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ hermitianDot (u x) (v x)) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun x ↦ star (u x i) * v x i) s := fun i ↦
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hu)).mul ((continuous_apply i).comp_continuousOn hv)
  simp only [hermitianDot_def, Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuousOn_mat3R_mulVec_env {X : Type*} [TopologicalSpace X] {A : X → Mat3R}
    {v : X → Vec3R} {s : Set X} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ A x *ᵥ v x) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hc : ∀ j : Fin 3, ContinuousOn (fun x ↦ A x i j * v x j) s := fun j ↦
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)).mul
      ((continuous_apply j).comp_continuousOn hv)
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuousOn_fictitiousWaveDTFT_env {a b : Vec3R} {T_max ω₀ ω : ℝ}
    (hT : 0 ≤ T_max) {u : Vec3R → ℝ → Vec3R}
    (hu : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    ContinuousOn (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ realToComplexVec (u x t)))
      (Set.Icc a b) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hreal_cont : Continuous realToComplexVec :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hF_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ w p.2 • realToComplexVec (u p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) :=
    (hw_cont.comp continuous_snd).continuousOn.smul (hreal_cont.comp_continuousOn hu)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
  have heq : (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ realToComplexVec (u x t))) =
      fun x ↦ ∫ t in Set.Icc (0 : ℝ) T_max, w t • realToComplexVec (u x t) := by
    ext x
    rw [fictitiousWaveDTFT_def, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [heq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx, ht⟩).aestronglyMeasurable measurableSet_Icc
  · intro x hx
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC (x, t) ⟨hx, ht⟩
  · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩

private lemma norm_dotProductR_le_env (u v : Vec3R) :
    ‖u ⬝ᵥ v‖ ≤ 3 * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs]
  simp only [dotProduct, Fin.sum_univ_three]
  have hi : ∀ i : Fin 3, |u i * v i| ≤ ‖u‖ * ‖v‖ := fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
  calc |u 0 * v 0 + u 1 * v 1 + u 2 * v 2|
      ≤ |u 0 * v 0 + u 1 * v 1| + |u 2 * v 2| := abs_add_le _ _
    _ ≤ |u 0 * v 0| + |u 1 * v 1| + |u 2 * v 2| := add_le_add_left (abs_add_le _ _) _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add (add_le_add (hi 0) (hi 1)) (hi 2)
    _ = 3 * ‖u‖ * ‖v‖ := by ring

private lemma norm_hermitianDot_le_env (z w : Vec3C) :
    ‖hermitianDot z w‖ ≤ 3 * ‖z‖ * ‖w‖ := by
  simp only [hermitianDot_def, Fin.sum_univ_three]
  have hi : ∀ i : Fin 3, ‖star (z i) * w i‖ ≤ ‖z‖ * ‖w‖ := fun i ↦ by
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_le_pi_norm z i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
  calc ‖star (z 0) * w 0 + star (z 1) * w 1 + star (z 2) * w 2‖
      ≤ ‖star (z 0) * w 0 + star (z 1) * w 1‖ + ‖star (z 2) * w 2‖ := norm_add_le _ _
    _ ≤ ‖star (z 0) * w 0‖ + ‖star (z 1) * w 1‖ + ‖star (z 2) * w 2‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖z‖ * ‖w‖ + ‖z‖ * ‖w‖ + ‖z‖ * ‖w‖ := add_le_add (add_le_add (hi 0) (hi 1)) (hi 2)
    _ = 3 * ‖z‖ * ‖w‖ := by ring

private lemma single_mulVec_dotProduct_env (u v : Vec3R) (i j : Fin 3) :
    u ⬝ᵥ ((Matrix.single i j (1 : ℝ)) *ᵥ v) = u i * v j := by
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hr
    have h0 : (∑ c : Fin 3, (if i = r ∧ j = c then (1 : ℝ) else 0) * v c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hr]
    rw [h0, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private def dotVec3RCLM (g : Vec3R) : Vec3R →L[ℝ] ℝ where
  toFun v := g ⬝ᵥ v
  map_add' u v := dotProduct_add g u v
  map_smul' c v := by simp [dotProduct_smul]
  cont := by
    change Continuous fun v : Vec3R ↦ ∑ i : Fin 3, g i * v i
    simp only [Fin.sum_univ_three]
    exact ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add
      (continuous_const.mul (continuous_apply 2))

private def hermitianDotVec3CCLM (z : Vec3C) : Vec3C →L[ℝ] ℂ where
  toFun v := hermitianDot z v
  map_add' u v := hermitianDot_add_right z u v
  map_smul' c v := by
    dsimp
    have hsmul : c • v = (c : ℂ) • v := by ext i; simp [Complex.real_smul]
    rw [hsmul, hermitianDot_smul_right]
  cont := by
    change Continuous fun v : Vec3C ↦ ∑ i : Fin 3, star (z i) * v i
    simp only [Fin.sum_univ_three]
    exact ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add
      (continuous_const.mul (continuous_apply 2))

private lemma hasDerivAt_setIntegral_dotProductR_env {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
    {K : Set α} (hK_comp : IsCompact K) (hK_meas : MeasurableSet K)
    {g : α → Vec3R} (hg : ContinuousOn g K)
    {u u' : ℝ → α → Vec3R} {s_nhds : Set ℝ} (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hu_cont : ∀ τ ∈ s_nhds, ContinuousOn (u τ) K)
    (hu'_cont : ContinuousOn (u' 0) K)
    (hu'_bound : ∃ C : ℝ, ∀ p ∈ K, ∀ τ ∈ s_nhds, ‖u' τ p‖ ≤ C)
    (hu_deriv : ∀ p ∈ K, ∀ τ ∈ s_nhds, HasDerivAt (fun r ↦ u r p) (u' τ p) τ) :
    HasDerivAt (fun τ ↦ ∫ p in K, g p ⬝ᵥ u τ p ∂μ)
      (∫ p in K, g p ⬝ᵥ u' 0 p ∂μ) 0 := by
  have h0_mem : (0 : ℝ) ∈ s_nhds := mem_of_mem_nhds hs_nhds
  rcases hu'_bound with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ p ∈ K, ∀ τ ∈ s_nhds, ‖u' τ p‖ ≤ C₀ := fun p hp τ hτ ↦
    (hC p hp τ hτ).trans (le_max_left C 0)
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ, ∀ p ∈ K, ‖g p‖ ≤ M_g := by
    rcases eq_empty_or_nonempty K with hemp | hne
    · exact ⟨0, by simp [hemp]⟩
    · obtain ⟨M, hM⟩ := hK_comp.bddAbove_image (continuous_norm.comp_continuousOn hg)
      exact ⟨max M 0, fun p hp ↦ (hM (mem_image_of_mem _ hp)).trans (le_max_left M 0)⟩
  let M_g₀ : ℝ := max M_g 0
  have hM_g₀ : ∀ p ∈ K, ‖g p‖ ≤ M_g₀ := fun p hp ↦ (hM_g p hp).trans (le_max_left M_g 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := fun τ p ↦ g p ⬝ᵥ u τ p) (F' := fun τ p ↦ g p ⬝ᵥ u' τ p)
    (bound := fun _ ↦ 3 * M_g₀ * C₀) hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs_nhds] with τ hτ
    exact (continuousOn_dotProductR_env hg (hu_cont τ hτ)).aestronglyMeasurable hK_meas
  · exact (continuousOn_dotProductR_env hg (hu_cont 0 h0_mem)).integrableOn_compact hK_comp
  · exact (continuousOn_dotProductR_env hg hu'_cont).aestronglyMeasurable hK_meas
  · filter_upwards [ae_restrict_mem hK_meas] with p hp τ hτ
    calc ‖g p ⬝ᵥ u' τ p‖ ≤ 3 * ‖g p‖ * ‖u' τ p‖ := norm_dotProductR_le_env _ _
      _ ≤ 3 * M_g₀ * C₀ := by
          gcongr
          · exact hM_g₀ p hp
          · exact hC₀ p hp τ hτ
  · exact integrableOn_const hK_comp.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK_meas] with p hp τ hτ
    exact (dotVec3RCLM (g p)).hasFDerivAt.comp_hasDerivAt τ (hu_deriv p hp τ hτ)

private lemma hasDerivAt_setIntegral_re_hermitianDot_env {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsLocallyFiniteMeasure μ] {K : Set α} (hK_comp : IsCompact K) (hK_meas : MeasurableSet K)
    {z : α → Vec3C} (hz : ContinuousOn z K)
    {w w' : ℝ → α → Vec3C} {s_nhds : Set ℝ} (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hw_cont : ∀ τ ∈ s_nhds, ContinuousOn (w τ) K)
    (hw'_cont : ContinuousOn (w' 0) K)
    (hw'_bound : ∃ C : ℝ, ∀ x ∈ K, ∀ τ ∈ s_nhds, ‖w' τ x‖ ≤ C)
    (hw_deriv : ∀ x ∈ K, ∀ τ ∈ s_nhds, HasDerivAt (fun r ↦ w r x) (w' τ x) τ) :
    HasDerivAt (fun τ ↦ Complex.re (∫ x in K, hermitianDot (z x) (w τ x) ∂μ))
      (Complex.re (∫ x in K, hermitianDot (z x) (w' 0 x) ∂μ)) 0 := by
  have h0_mem : (0 : ℝ) ∈ s_nhds := mem_of_mem_nhds hs_nhds
  rcases hw'_bound with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x ∈ K, ∀ τ ∈ s_nhds, ‖w' τ x‖ ≤ C₀ := fun x hx τ hτ ↦
    (hC x hx τ hτ).trans (le_max_left C 0)
  obtain ⟨M_z, hM_z⟩ : ∃ M_z : ℝ, ∀ x ∈ K, ‖z x‖ ≤ M_z := by
    rcases eq_empty_or_nonempty K with hemp | hne
    · exact ⟨0, by simp [hemp]⟩
    · obtain ⟨M, hM⟩ := hK_comp.bddAbove_image (continuous_norm.comp_continuousOn hz)
      exact ⟨max M 0, fun x hx ↦ (hM (mem_image_of_mem _ hx)).trans (le_max_left M 0)⟩
  let M_z₀ : ℝ := max M_z 0
  have hM_z₀ : ∀ x ∈ K, ‖z x‖ ≤ M_z₀ := fun x hx ↦ (hM_z x hx).trans (le_max_left M_z 0)
  have h_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := fun τ x ↦ hermitianDot (z x) (w τ x)) (F' := fun τ x ↦ hermitianDot (z x) (w' τ x))
    (bound := fun _ ↦ 3 * M_z₀ * C₀) hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h_int
  · filter_upwards [hs_nhds] with τ hτ
    exact (continuousOn_hermitianDot_env hz (hw_cont τ hτ)).aestronglyMeasurable hK_meas
  · exact (continuousOn_hermitianDot_env hz (hw_cont 0 h0_mem)).integrableOn_compact hK_comp
  · exact (continuousOn_hermitianDot_env hz hw'_cont).aestronglyMeasurable hK_meas
  · filter_upwards [ae_restrict_mem hK_meas] with x hx τ hτ
    calc ‖hermitianDot (z x) (w' τ x)‖ ≤ 3 * ‖z x‖ * ‖w' τ x‖ := norm_hermitianDot_le_env _ _
      _ ≤ 3 * M_z₀ * C₀ := by
          gcongr
          · exact hM_z₀ x hx
          · exact hC₀ x hx τ hτ
  · exact integrableOn_const hK_comp.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK_meas] with x hx τ hτ
    exact (hermitianDotVec3CCLM (z x)).hasFDerivAt.comp_hasDerivAt τ (hw_deriv x hx τ hτ)

private lemma hasDerivAt_spatialSensorOp_env {Rec : Type*} {a b : Vec3R}
    {χ : Rec → Vec3R → ℝ} (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    {u u' : ℝ → Vec3R → Vec3C} {s_nhds : Set ℝ} (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hu_cont : ∀ τ ∈ s_nhds, ContinuousOn (u τ) (Set.Icc a b))
    (hu'_cont : ContinuousOn (u' 0) (Set.Icc a b))
    (hu'_bound : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖u' τ x‖ ≤ C)
    (hu_deriv : ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, HasDerivAt (fun r ↦ u r x) (u' τ x) τ)
    (r : Rec) :
    HasDerivAt (fun τ ↦ spatialSensorOp a b χ (u τ) r)
      (spatialSensorOp a b χ (u' 0) r) 0 := by
  have h0_mem : (0 : ℝ) ∈ s_nhds := mem_of_mem_nhds hs_nhds
  rcases hu'_bound with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖u' τ x‖ ≤ C₀ := fun x hx τ hτ ↦
    (hC x hx τ hτ).trans (le_max_left C 0)
  obtain ⟨M_χ, hM_χ⟩ : ∃ M_χ : ℝ, ∀ x ∈ Set.Icc a b, ‖χ r x‖ ≤ M_χ := by
    rcases eq_empty_or_nonempty (Set.Icc a b) with hemp | hne
    · exact ⟨0, by simp [hemp]⟩
    · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn (hχ r))
      exact ⟨max M 0, fun x hx ↦ (hM (mem_image_of_mem _ hx)).trans (le_max_left M 0)⟩
  let M_χ₀ : ℝ := max M_χ 0
  have hM_χ₀ : ∀ x ∈ Set.Icc a b, ‖χ r x‖ ≤ M_χ₀ := fun x hx ↦ (hM_χ x hx).trans (le_max_left M_χ 0)
  simp_rw [spatialSensorOp_def]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc a b))
    (F := fun τ x ↦ χ r x • u τ x) (F' := fun τ x ↦ χ r x • u' τ x)
    (bound := fun _ ↦ M_χ₀ * C₀) hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs_nhds] with τ hτ
    exact ((hχ r).smul (hu_cont τ hτ)).aestronglyMeasurable measurableSet_Icc
  · exact ((hχ r).smul (hu_cont 0 h0_mem)).integrableOn_Icc
  · exact ((hχ r).smul hu'_cont).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx τ hτ
    rw [norm_smul]
    exact mul_le_mul (hM_χ₀ x hx) (hC₀ x hx τ hτ) (norm_nonneg _)
      ((norm_nonneg _).trans (hM_χ₀ x hx))
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx τ hτ
    exact (hu_deriv x hx τ hτ).const_smul (χ r x)

private lemma hasDerivAt_complexVecNormSq_env {u : ℝ → Vec3C} {δu : Vec3C}
    (hu : HasDerivAt u δu 0) :
    HasDerivAt (fun τ ↦ complexVecNormSq (u τ))
      (2 * Complex.re (hermitianDot (u 0) δu)) 0 := by
  have hcomp : ∀ i : Fin 3,
      HasDerivAt (fun τ ↦ ((u τ i).re) ^ 2 + ((u τ i).im) ^ 2)
        (2 * ((u 0 i).re * (δu i).re + (u 0 i).im * (δu i).im)) 0 := by
    intro i
    have hi : HasDerivAt (fun τ ↦ u τ i) (δu i) 0 := by
      let p : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj i
      simpa [p, Function.comp_def] using p.hasFDerivAt.comp_hasDerivAt 0 hu
    have hre : HasDerivAt (fun τ ↦ (u τ i).re) (δu i).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi
    have him : HasDerivAt (fun τ ↦ (u τ i).im) (δu i).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hi
    convert (hre.fun_pow 2).fun_add (him.fun_pow 2) using 1
    simp only [Nat.cast_ofNat]
    ring
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin 3, (((u τ i).re) ^ 2 + ((u τ i).im) ^ 2))
      (∑ i : Fin 3, (2 * ((u 0 i).re * (δu i).re + (u 0 i).im * (δu i).im))) 0 := by
    convert HasDerivAt.sum fun i _ ↦ hcomp i using 1
    ext τ; simp
  have heq_fn : (fun τ ↦ complexVecNormSq (u τ)) =
      fun τ ↦ ∑ i : Fin 3, (((u τ i).re) ^ 2 + ((u τ i).im) ^ 2) := by
    ext τ
    simp only [complexVecNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq_fn]
  convert hsum using 1
  simp only [hermitianDot_def, Complex.re_sum, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.mul_sum]

private lemma hasDerivAt_sensorMisfitTerm_env {Rec : Type*} [Fintype Rec]
    {a b : Vec3R} (χ : Rec → Vec3R → ℝ) (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W : Rec → Mat3C) (d_obs : Rec → Vec3C)
    {u u' : ℝ → Vec3R → Vec3C} {s_nhds : Set ℝ} (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hu_cont : ∀ τ ∈ s_nhds, ContinuousOn (u τ) (Set.Icc a b))
    (hu'_cont : ContinuousOn (u' 0) (Set.Icc a b))
    (hu'_bound : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖u' τ x‖ ≤ C)
    (hu_deriv : ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, HasDerivAt (fun r ↦ u r x) (u' τ x) τ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∑ r : Rec,
        complexVecNormSq (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u τ) r)))
      (-Complex.re (∫ x in Set.Icc a b,
        hermitianDot (spatialSensorOpAdjoint χ (fun r ↦
          (W r)ᴴ *ᵥ (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r))) x) (u' 0 x))) 0 := by
  have hterm : ∀ r : Rec,
      HasDerivAt (fun τ ↦ complexVecNormSq (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u τ) r)))
        (-2 * Complex.re (hermitianDot
          ((W r)ᴴ *ᵥ (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r)))
          (spatialSensorOp a b χ (u' 0) r))) 0 := by
    intro r
    have hsop := hasDerivAt_spatialSensorOp_env hχ hs_nhds hu_cont hu'_cont hu'_bound hu_deriv r
    have hdiff : HasDerivAt (fun τ ↦ d_obs r - spatialSensorOp a b χ (u τ) r)
        (-spatialSensorOp a b χ (u' 0) r) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (d_obs r)).fun_sub hsop
    let W_clm : Vec3C →L[ℝ] Vec3C :=
      { toFun := fun v ↦ W r *ᵥ v
        map_add' := fun v₁ v₂ ↦ Matrix.mulVec_add (W r) v₁ v₂
        map_smul' := fun c v ↦ by
          ext i
          simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_left_comm]
        cont := by
          change Continuous fun v : Vec3C ↦ fun i : Fin 3 ↦ ∑ j : Fin 3, W r i j * v j
          refine continuous_pi fun i ↦ ?_
          simp only [Fin.sum_univ_three]
          exact ((continuous_const.mul (continuous_apply 0)).add
            (continuous_const.mul (continuous_apply 1))).add
            (continuous_const.mul (continuous_apply 2)) }
    have hmul : HasDerivAt (fun τ ↦ W r *ᵥ (d_obs r - spatialSensorOp a b χ (u τ) r))
        (-(W r *ᵥ spatialSensorOp a b χ (u' 0) r)) 0 := by
      have h1 := W_clm.hasFDerivAt.comp_hasDerivAt 0 hdiff
      dsimp [W_clm] at h1
      rwa [Matrix.mulVec_neg] at h1
    have hsq := hasDerivAt_complexVecNormSq_env hmul
    convert hsq using 1
    have hneg : hermitianDot (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r))
        (-(W r *ᵥ spatialSensorOp a b χ (u' 0) r)) =
        -hermitianDot (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r))
          (W r *ᵥ spatialSensorOp a b χ (u' 0) r) := by
      simp [hermitianDot_def]
    have hadj : hermitianDot (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r))
        (W r *ᵥ spatialSensorOp a b χ (u' 0) r) =
        hermitianDot ((W r)ᴴ *ᵥ (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r)))
          (spatialSensorOp a b χ (u' 0) r) := by
      simp only [hermitianDot_def, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [star_star]
      ring
    rw [hneg, Complex.neg_re, hadj]
    ring
  have hsum : HasDerivAt
      (fun τ ↦ ∑ r : Rec, complexVecNormSq (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u τ) r)))
      (∑ r : Rec, (-2 * Complex.re (hermitianDot
        ((W r)ᴴ *ᵥ (W r *ᵥ (d_obs r - spatialSensorOp a b χ (u 0) r)))
        (spatialSensorOp a b χ (u' 0) r)))) 0 := by
    convert HasDerivAt.sum fun r _ ↦ hterm r using 1
    ext τ; simp
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  convert hscaled using 1
  rw [← Finset.mul_sum, ← Complex.re_sum,
    ← sum_hermitianDot_spatialSensorOp_eq χ hχ (u' 0) hu'_cont]
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset Rec) = Finset.univ) fun r _ ↦ ?_
  ring

private lemma dtft_proj_sum_env {N_ω : ℕ} {a b : Vec3R} (T_max ω₀ : ℝ) (hT : 0 ≤ T_max)
    (ω : Fin N_ω → ℝ) (α : Fin N_ω → ℂ)
    (F : Fin N_ω → Vec3R → Vec3C) (lam : Fin N_ω → Vec3R → Vec3C) (u : Vec3R → ℝ → Vec3R)
    (hF : ∀ k, ContinuousOn (F k) (Set.Icc a b))
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc a b))
    (hu : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
      hermitianDot (lam k x)
        (F k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (u x t))))) =
    (∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b, hermitianDot (lam k x) (F k x))) -
    ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      (∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) *
        (α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (p.2 : ℂ)))))) ⬝ᵥ
          u p.1 p.2 := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  let w : Fin N_ω → ℝ → ℂ := fun k t ↦
    α k * Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))
  have hw_cont : ∀ k, Continuous (w k) := fun k ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hsk : ∀ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lam k x)
        (F k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (u x t)))) =
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lam k x) (F k x)) -
        ∫ p in K, (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) * w k p.2)) ⬝ᵥ u p.1 p.2 := by
    intro k
    have hintF : IntegrableOn (fun x ↦ hermitianDot (lam k x) (F k x)) (Set.Icc a b) :=
      (continuousOn_hermitianDot_env (hlam k) (hF k)).integrableOn_Icc
    have hintD : IntegrableOn
        (fun x ↦ hermitianDot (lam k x)
          (α k • fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (u x t))))
        (Set.Icc a b) :=
      (continuousOn_hermitianDot_env (hlam k)
        ((continuousOn_const (c := α k)).smul
          (continuousOn_fictitiousWaveDTFT_env hT hu))).integrableOn_Icc
    have hsub : (∫ x in Set.Icc a b, hermitianDot (lam k x)
          (F k x - α k • fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (u x t)))) =
        (∫ x in Set.Icc a b, hermitianDot (lam k x) (F k x)) -
        (∫ x in Set.Icc a b, hermitianDot (lam k x)
          (α k • fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (u x t)))) := by
      rw [← integral_sub hintF hintD]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      simp only [hermitianDot_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, Complex.sub_re,
      re_integral_box_hermitianDot_fictitiousWaveDTFT ω₀ (ω k) hT (hlam k) (α k) hu]
  simp_rw [hsk, Finset.sum_sub_distrib]
  congr 1
  have hint_k : ∀ k : Fin N_ω, IntegrableOn
      (fun p : Vec3R × ℝ ↦
        (fun i : Fin 3 ↦ Complex.re (star (lam k p.1 i) * w k p.2)) ⬝ᵥ u p.1 p.2) K := by
    intro k
    refine (continuousOn_dotProductR_env ?_ hu).integrableOn_compact hK_comp
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hli : ContinuousOn (fun p : Vec3R × ℝ ↦ lam k p.1 i) K :=
      (continuous_apply i).comp_continuousOn
        ((hlam k).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    have hwi : ContinuousOn (fun p : Vec3R × ℝ ↦ w k p.2) K :=
      (hw_cont k).comp continuous_snd |>.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hli).mul hwi)
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  refine setIntegral_congr_fun hK_meas fun p _ ↦ ?_
  simp [w, sum_dotProduct]

private lemma hasDerivAt_mul_continuousAt_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun τ : ℝ ↦ τ * g τ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto]
  have hsimp : (fun τ : ℝ ↦ ‖τ - 0‖⁻¹ * ‖τ * g τ - 0 * g 0 - (τ - 0) • g 0‖) =
      fun τ : ℝ ↦ ‖g τ - g 0‖ := by
    ext τ
    by_cases hτ : τ = 0
    · simp [hτ]
    · have hnorm : ‖τ‖ ≠ 0 := norm_ne_zero_iff.mpr hτ
      rw [sub_zero, zero_mul, sub_zero, smul_eq_mul]
      have hfac : τ * g τ - τ * g 0 = τ * (g τ - g 0) := by ring
      rw [hfac, norm_mul, ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
  rw [hsimp, ← tendsto_iff_norm_sub_tendsto_zero]
  exact hg.tendsto

private lemma continuousAt_integral_eps_pert {a b : Vec3R} {T_max : ℝ}
    {E_adj' : Vec3R → ℝ → Vec3R} (hEadj' : ContinuousOn (fun p : Vec3R × ℝ ↦ E_adj' p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    {δε : Vec3R → Mat3R} (hδε : ContinuousOn δε (Set.Icc a b))
    {dE' : ℝ → Vec3R → ℝ → Vec3R} {s_nhds : Set ℝ} (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hdE'_cont : ∀ τ ∈ s_nhds, ContinuousOn (fun p : Vec3R × ℝ ↦ dE' τ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hdE'_tend : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      Tendsto (fun τ ↦ dE' τ p.1 p.2) (𝓝 0) (𝓝 (dE' 0 p.1 p.2)))
    (hdE'_bound : ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖dE' τ p.1 p.2‖ ≤ C) :
    ContinuousAt (fun τ ↦ ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ dE' τ p.1 p.2)) 0 := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hδε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ δε p.1) K :=
    hδε.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  rcases hdE'_bound with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ p ∈ K, ∀ τ ∈ s_nhds, ‖dE' τ p.1 p.2‖ ≤ C₀ := fun p hp τ hτ ↦
    (hC p hp τ hτ).trans (le_max_left C 0)
  obtain ⟨M_ea, hM_ea⟩ : ∃ M_ea : ℝ, ∀ p ∈ K, ‖E_adj' p.1 p.2‖ ≤ M_ea := by
    rcases eq_empty_or_nonempty K with hemp | hne
    · exact ⟨0, by simp [hemp]⟩
    · obtain ⟨M, hM⟩ := hK_comp.bddAbove_image (continuous_norm.comp_continuousOn hEadj')
      exact ⟨max M 0, fun p hp ↦ (hM (mem_image_of_mem _ hp)).trans (le_max_left M 0)⟩
  let M_ea₀ : ℝ := max M_ea 0
  have hM_ea₀ : ∀ p ∈ K, ‖E_adj' p.1 p.2‖ ≤ M_ea₀ := fun p hp ↦
    (hM_ea p hp).trans (le_max_left M_ea 0)
  obtain ⟨M_δε, hM_δε⟩ : ∃ M_δε : ℝ, ∀ p ∈ K, ∀ i j : Fin 3, |δε p.1 i j| ≤ M_δε := by
    rcases eq_empty_or_nonempty K with hemp | hne
    · exact ⟨0, by simp [hemp]⟩
    · have hij : ∀ i j : Fin 3, ∃ M : ℝ, ∀ p ∈ K, |δε p.1 i j| ≤ M := fun i j ↦ by
        have hc : ContinuousOn (fun p : Vec3R × ℝ ↦ |δε p.1 i j|) K :=
          continuous_abs.comp_continuousOn
            ((continuous_apply j).comp_continuousOn
              ((continuous_apply i).comp_continuousOn hδε_prod))
        obtain ⟨M, hM⟩ := hK_comp.bddAbove_image hc
        exact ⟨M, fun p hp ↦ hM (mem_image_of_mem _ hp)⟩
      choose M hM using hij
      refine ⟨∑ i : Fin 3, ∑ j : Fin 3, max (M i j) 0, fun p hp i j ↦ ?_⟩
      have hle : max (M i j) 0 ≤ ∑ r : Fin 3, ∑ c : Fin 3, max (M r c) 0 :=
        (Finset.single_le_sum (fun c _ ↦ le_max_right (M i c) 0) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ le_max_right (M r c) 0)
            (Finset.mem_univ i))
      exact ((hM i j p hp).trans (le_max_left (M i j) 0)).trans hle
  let M_δε₀ : ℝ := max M_δε 0
  have hM_δε₀ : ∀ p ∈ K, ∀ i j : Fin 3, |δε p.1 i j| ≤ M_δε₀ := fun p hp i j ↦
    (hM_δε p hp i j).trans (le_max_left M_δε 0)
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
    (bound := fun _ ↦ 3 * M_ea₀ * (3 * M_δε₀ * C₀)) ?_ ?_ ?_ ?_
  · filter_upwards [hs_nhds] with τ hτ
    exact (continuousOn_dotProductR_env hEadj'
      (continuousOn_mat3R_mulVec_env hδε_prod (hdE'_cont τ hτ))).aestronglyMeasurable hK_meas
  · filter_upwards [hs_nhds] with τ hτ
    filter_upwards [ae_restrict_mem hK_meas] with p hp
    have hmv : ‖δε p.1 *ᵥ dE' τ p.1 p.2‖ ≤ 3 * M_δε₀ * C₀ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hj : ∀ j : Fin 3, |δε p.1 i j * dE' τ p.1 p.2 j| ≤ M_δε₀ * C₀ := fun j ↦ by
        rw [abs_mul]
        exact mul_le_mul (hM_δε₀ p hp i j) ((norm_le_pi_norm (dE' τ p.1 p.2) j).trans
          (hC₀ p hp τ hτ)) (abs_nonneg _) ((abs_nonneg _).trans (hM_δε₀ p hp i j))
      calc |δε p.1 i 0 * dE' τ p.1 p.2 0 + δε p.1 i 1 * dE' τ p.1 p.2 1 +
              δε p.1 i 2 * dE' τ p.1 p.2 2|
          ≤ |δε p.1 i 0 * dE' τ p.1 p.2 0 + δε p.1 i 1 * dE' τ p.1 p.2 1| +
              |δε p.1 i 2 * dE' τ p.1 p.2 2| := abs_add_le _ _
        _ ≤ |δε p.1 i 0 * dE' τ p.1 p.2 0| + |δε p.1 i 1 * dE' τ p.1 p.2 1| +
              |δε p.1 i 2 * dE' τ p.1 p.2 2| := add_le_add_left (abs_add_le _ _) _
        _ ≤ M_δε₀ * C₀ + M_δε₀ * C₀ + M_δε₀ * C₀ := add_le_add (add_le_add (hj 0) (hj 1)) (hj 2)
        _ = 3 * M_δε₀ * C₀ := by ring
    calc ‖E_adj' p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ dE' τ p.1 p.2)‖
        ≤ 3 * ‖E_adj' p.1 p.2‖ * ‖δε p.1 *ᵥ dE' τ p.1 p.2‖ := norm_dotProductR_le_env _ _
      _ ≤ 3 * M_ea₀ * (3 * M_δε₀ * C₀) := by gcongr; exact hM_ea₀ p hp
  · exact integrableOn_const hK_comp.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK_meas] with p hp
    let L_ea : Vec3R →L[ℝ] ℝ := dotVec3RCLM (E_adj' p.1 p.2)
    let L_δε : Vec3R →L[ℝ] Vec3R :=
      { toFun := fun v ↦ δε p.1 *ᵥ v
        map_add' := fun v₁ v₂ ↦ Matrix.mulVec_add (δε p.1) v₁ v₂
        map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
        cont := by
          change Continuous fun v : Vec3R ↦ fun i : Fin 3 ↦ ∑ j : Fin 3, δε p.1 i j * v j
          refine continuous_pi fun i ↦ ?_
          simp only [Fin.sum_univ_three]
          exact ((continuous_const.mul (continuous_apply 0)).add
            (continuous_const.mul (continuous_apply 1))).add
            (continuous_const.mul (continuous_apply 2)) }
    exact (L_ea.continuous.comp L_δε.continuous).continuousAt.tendsto.comp (hdE'_tend p hp)

end Helpers

/-! ### Data Misfit Functional and Saddle-Point Envelope Theorems -/

section EnvelopeTheorems

/-- Multi-source, multi-frequency electromagnetic data misfit functional $\phi(E, H)$ of
Appendix A (line 627), evaluated at the spatial receiver sampling operator `spatialSensorOp`. -/
@[expose] noncomputable def timeDomainDataMisfit {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    {N_ω : ℕ} (a b : Vec3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (E H : Src → Fin N_ω → Vec3R → Vec3C) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
    (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
      complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r)))

theorem timeDomainDataMisfit_def {Src Rec : Type*} [Fintype Src] [Fintype Rec] {N_ω : ℕ}
    (a b : Vec3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (E H : Src → Fin N_ω → Vec3R → Vec3C) :
    timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs E H =
      (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
        (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E s k) r)) +
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H s k) r))) := rfl

/-- Along any forward state $(E, H, E', H')$ satisfying the fictitious-wave DTFT relations and the
time-domain Maxwell PDEs on $[a, b] \times [0, T_{\max}]$, the pure data misfit $\phi(E, H)$ equals
the constrained Lagrangian $\mathcal{L}$ for arbitrary Lagrange multipliers
$(\lambda_1, \lambda_2, \underline{E}', \underline{H}')$. -/
theorem timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs
    {Src Rec : Type*} [Fintype Src] [Fintype Rec] {N_ω : ℕ}
    (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ : Vec3R → Mat3R) (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (hE_dtft : ∀ s k, ∀ x ∈ Set.Icc a b,
      E s k x = fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' s x t)))
    (hH_dtft : ∀ s k, ∀ x ∈ Set.Icc a b,
      H s k x = (mittetMagneticScale (ω k) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))
    (hMaxwell : ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' s y t) x + μ x *ᵥ deriv (H' s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' s y t) x - ε x *ᵥ deriv (E' s x) t = J' s x t) :
    timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs E H =
      timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M'
        E H E' H' lambda₁ lambda₂ E_adj' H_adj' := by
  rw [timeDomainDataMisfit_def, timeDomainLagrangian_def]
  have h1 : (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
      hermitianDot (lambda₁ s k x)
        (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (E' s x t))))) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hint : (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x)
        (E s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
          (fun t ↦ realToComplexVec (E' s x t)))) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hE_dtft s k x hx]
    rw [hint, Complex.zero_re]
  have h2 : (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
      hermitianDot (lambda₂ s k x)
        (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
          fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t))))) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hint : (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x)
        (H s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
          fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t)))) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hH_dtft s k x hx]
    rw [hint, Complex.zero_re]
  have h3 : (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      H_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ E' s y p.2) p.1 + μ p.1 *ᵥ deriv (H' s p.1) p.2 - M' s p.1 p.2)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
      simp [(hMaxwell s p.1 hp.1 p.2 hp.2).1]
  have h4 : (∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
      simp [(hMaxwell s p.1 hp.1 p.2 hp.2).2]
  rw [h1, h2, h3, h4]
  ring

/-- **Saddle-point envelope theorem for permittivity perturbations (`\label{eq:chainrule}`, lines
672–675)**: along any differentiable family of forward state solutions
$(E(\tau), H(\tau), E'(\tau), H'(\tau))$ solving the perturbed Maxwell and DTFT equations for
$\epsilon + \tau\,\delta\epsilon$ near $\tau = 0$ with homogeneous initial/boundary conditions,
if $(\lambda_1, \lambda_2, \underline{E}', \underline{H}')$ solves the frequency- and
time-domain adjoint equations at $\tau = 0$ with terminal condition
$\underline{E}'(T_{\max}) = \underline{H}'(T_{\max}) = 0$, then
$$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} \phi(E(\tau), H(\tau)) =
-\sum_s \int_0^{T_{\max}} \mathrm{d}t' \int_X \mathrm{d}\mathbf{x}\,
\underline{E}'(\mathbf{x}, t'; \mathbf{x}_s) \cdot
(\delta\epsilon(\mathbf{x})\,\partial_t E'(0, \mathbf{x}, t'; \mathbf{x}_s)).$$ -/
theorem hasDerivAt_timeDomainDataMisfit_eps {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    {N_ω : ℕ} (a b : Vec3R) (hab : a ≤ b) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (ε μ δε : Vec3R → Mat3R)
    (hε_cont : ContinuousOn ε (Set.Icc a b))
    (hε_symm : ∀ x ∈ Set.Icc a b, (ε x).IsSymm)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hμ_symm : ∀ x ∈ Set.Icc a b, (μ x).IsSymm)
    (hδε_cont : ContinuousOn δε (Set.Icc a b))
    (χ : Rec → Vec3R → ℝ) (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (hJ'_cont : ∀ s : Src, ContinuousOn (fun p : Vec3R × ℝ ↦ J' s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (E H : ℝ → Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : ℝ → Src → Vec3R → ℝ → Vec3R)
    (δE δH : ℝ → Src → Fin N_ω → Vec3R → Vec3C)
    (δE' δH' : ℝ → Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s_nhds : Set ℝ) (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hE_cont : ∀ τ ∈ s_nhds, ∀ s k, ContinuousOn (E τ s k) (Set.Icc a b))
    (hH_cont : ∀ τ ∈ s_nhds, ∀ s k, ContinuousOn (H τ s k) (Set.Icc a b))
    (hE'_C1 : ∀ τ ∈ s_nhds, ∀ s, IsBoxTimeC1 a b T_max (E' τ s))
    (hH'_C1 : ∀ τ ∈ s_nhds, ∀ s, IsBoxTimeC1 a b T_max (H' τ s))
    (hE'_init : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, E' τ s x 0 = 0)
    (hH'_init : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, H' τ s x 0 = 0)
    (hE_dtft : ∀ τ ∈ s_nhds, ∀ s k, ∀ x ∈ Set.Icc a b,
      E τ s k x = fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' τ s x t)))
    (hH_dtft : ∀ τ ∈ s_nhds, ∀ s k, ∀ x ∈ Set.Icc a b,
      H τ s k x = (mittetMagneticScale (ω k) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' τ s x t)))
    (hMaxwell : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' τ s y t) x + μ x *ᵥ deriv (H' τ s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' τ s y t) x - (ε x + τ • δε x) *ᵥ deriv (E' τ s x) t = J' s x t)
    (hδE_cont : ∀ s k, ContinuousOn (δE 0 s k) (Set.Icc a b))
    (hδE_bound : ∀ s k, ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖δE τ s k x‖ ≤ C)
    (hδE_deriv : ∀ s k, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ E r s k x) (δE τ s k x) τ)
    (hδH_cont : ∀ s k, ContinuousOn (δH 0 s k) (Set.Icc a b))
    (hδH_bound : ∀ s k, ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖δH τ s k x‖ ≤ C)
    (hδH_deriv : ∀ s k, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ H r s k x) (δH τ s k x) τ)
    (hδE'_cont : ∀ s, ContinuousOn (fun p : Vec3R × ℝ ↦ δE' 0 s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hδE'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖δE' τ s p.1 p.2‖ ≤ C)
    (hδE'_deriv : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ E' r s p.1 p.2) (δE' τ s p.1 p.2) τ)
    (hδH'_cont : ∀ s, ContinuousOn (fun p : Vec3R × ℝ ↦ δH' 0 s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hδH'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖δH' τ s p.1 p.2‖ ≤ C)
    (hδH'_deriv : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ H' r s p.1 p.2) (δH' τ s p.1 p.2) τ)
    (hdE'_tend : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      Tendsto (fun τ ↦ deriv (E' τ s p.1) p.2) (𝓝 0) (𝓝 (deriv (E' 0 s p.1) p.2)))
    (hdE'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖deriv (E' τ s p.1) p.2‖ ≤ C)
    (hlam₁_cont : ∀ s k, ContinuousOn (lambda₁ s k) (Set.Icc a b))
    (hlam₂_cont : ∀ s k, ContinuousOn (lambda₂ s k) (Set.Icc a b))
    (hEadj'_C1 : ∀ s, IsBoxTimeC1 a b T_max (E_adj' s))
    (hHadj'_C1 : ∀ s, IsBoxTimeC1 a b T_max (H_adj' s))
    (hEadj'_T : ∀ s, ∀ x ∈ Set.Icc a b, E_adj' s x T_max = 0)
    (hHadj'_T : ∀ s, ∀ x ∈ Set.Icc a b, H_adj' s x T_max = 0)
    (hbdy_HE : ∀ τ ∈ s_nhds, ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i = a i ∨ x i = b i) → (H_adj' s x t ⨯₃ E' τ s x t) i = 0)
    (hbdy_EH : ∀ τ ∈ s_nhds, ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i = a i ∨ x i = b i) → (E_adj' s x t ⨯₃ H' τ s x t) i = 0)
    (hAdjFreq : ∀ s k, ∀ x ∈ Set.Icc a b,
      lambda₁ s k x = electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x ∧
      lambda₂ s k x = magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
    (hAdjTime : ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ H_adj' s y t) x + ε x *ᵥ deriv (E_adj' s x) t =
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s k x i) *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))) ∧
      -(μ x *ᵥ deriv (H_adj' s x) t) + curl3DR (fun y ↦ E_adj' s y t) x =
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s k x i) *
          ((mittetMagneticScale (ω k) ω₀)⁻¹ *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))) :
    HasDerivAt (fun τ : ℝ ↦ timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs (E τ) (H τ))
      (-∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' 0 s p.1) p.2)) 0 := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ ε p.1) K :=
    hε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hμ_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ μ p.1) K :=
    hμ_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hδε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ δε p.1) K :=
    hδε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  let w₁ : Fin N_ω → ℝ → ℂ := fun k t ↦
    Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))
  let w₂ : Fin N_ω → ℝ → ℂ := fun k t ↦
    (mittetMagneticScale (ω k) ω₀)⁻¹ *
      Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ))
  let ker₁ : Src → Vec3R × ℝ → Vec3R := fun s p ↦
    ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s k p.1 i) * w₁ k p.2))
  let ker₂ : Src → Vec3R × ℝ → Vec3R := fun s p ↦
    ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s k p.1 i) * w₂ k p.2))
  let adjResE : Src → Vec3R × ℝ → Vec3R := fun s p ↦
    curl3DR (fun y ↦ H_adj' s y p.2) p.1 + ε p.1 *ᵥ deriv (E_adj' s p.1) p.2 - ker₁ s p
  let adjResH : Src → Vec3R × ℝ → Vec3R := fun s p ↦
    -(μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) + curl3DR (fun y ↦ E_adj' s y p.2) p.1 - ker₂ s p
  have hw₁_cont : ∀ k, Continuous (w₁ k) := fun k ↦
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hw₂_cont : ∀ k, Continuous (w₂ k) := fun k ↦ continuous_const.mul (hw₁_cont k)
  have hker₁_cont : ∀ s, ContinuousOn (ker₁ s) K := by
    intro s
    refine continuousOn_finset_sum_env Finset.univ fun k _ ↦ continuousOn_pi.mpr fun i ↦ ?_
    have hli : ContinuousOn (fun p : Vec3R × ℝ ↦ lambda₁ s k p.1 i) K :=
      (continuous_apply i).comp_continuousOn
        ((hlam₁_cont s k).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    have hwi : ContinuousOn (fun p : Vec3R × ℝ ↦ w₁ k p.2) K :=
      (hw₁_cont k).comp continuous_snd |>.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hli).mul hwi)
  have hker₂_cont : ∀ s, ContinuousOn (ker₂ s) K := by
    intro s
    refine continuousOn_finset_sum_env Finset.univ fun k _ ↦ continuousOn_pi.mpr fun i ↦ ?_
    have hli : ContinuousOn (fun p : Vec3R × ℝ ↦ lambda₂ s k p.1 i) K :=
      (continuous_apply i).comp_continuousOn
        ((hlam₂_cont s k).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    have hwi : ContinuousOn (fun p : Vec3R × ℝ ↦ w₂ k p.2) K :=
      (hw₂_cont k).comp continuous_snd |>.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn hli).mul hwi)
  have hadjResE_cont : ∀ s, ContinuousOn (adjResE s) K := fun s ↦
    ((hHadj'_C1 s).2.2.1.add (continuousOn_mat3R_mulVec_env hε_prod (hEadj'_C1 s).2.2.2.2)).sub
      (hker₁_cont s)
  have hadjResH_cont : ∀ s, ContinuousOn (adjResH s) K := fun s ↦
    (((continuousOn_mat3R_mulVec_env hμ_prod (hHadj'_C1 s).2.2.2.2).neg).add
      (hEadj'_C1 s).2.2.1).sub (hker₂_cont s)
  let C_src : ℝ :=
    -(∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) -
    (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2)
  generalize hΦ_def : (fun τ : ℝ ↦
    ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
      complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r))) +
    ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
      complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r))) +
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (E τ s k x))) +
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (H τ s k x))) +
    (∑ s : Src, ∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2) +
    (∑ s : Src, ∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2) +
    C_src +
    (-τ * ∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2))) = Φ
  have hev_eq : (fun τ : ℝ ↦ timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs (E τ) (H τ)) =ᶠ[𝓝 0]
      Φ := by
    refine Filter.eventually_of_mem hs_nhds fun τ hτ ↦ ?_
    rw [← hΦ_def]
    dsimp only
    rw [timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs a b T_max ω₀ ω
      (fun x ↦ ε x + τ • δε x) μ χ W₁ W₂ E_obs H_obs J' M' (E τ) (H τ) (E' τ) (H' τ)
      lambda₁ lambda₂ E_adj' H_adj' (hE_dtft τ hτ) (hH_dtft τ hτ) (hMaxwell τ hτ),
      timeDomainLagrangian_def]
    have hdtft₁ : (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x)
          (E τ s k x - fictitiousWaveDTFT T_max ω₀ (ω k)
            (fun t ↦ realToComplexVec (E' τ s x t))))) =
      (∑ s : Src, ∑ k : Fin N_ω,
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (E τ s k x))) -
      (∑ s : Src, ∫ p in K, ker₁ s p ⬝ᵥ E' τ s p.1 p.2) := by
      have hs := fun s : Src ↦ dtft_proj_sum_env T_max ω₀ hT ω (fun _ ↦ (1 : ℂ))
        (E τ s) (lambda₁ s) (E' τ s) (hE_cont τ hτ s) (hlam₁_cont s) (hE'_C1 τ hτ s).1
      simp only [one_smul, one_mul] at hs
      rw [Finset.sum_congr rfl fun s _ ↦ hs s, Finset.sum_sub_distrib]
    have hdtft₂ : (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x)
          (H τ s k x - (mittetMagneticScale (ω k) ω₀)⁻¹ •
            fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' τ s x t))))) =
      (∑ s : Src, ∑ k : Fin N_ω,
        Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (H τ s k x))) -
      (∑ s : Src, ∫ p in K, ker₂ s p ⬝ᵥ H' τ s p.1 p.2) := by
      have hs := fun s : Src ↦ dtft_proj_sum_env T_max ω₀ hT ω
        (fun k ↦ (mittetMagneticScale (ω k) ω₀)⁻¹)
        (H τ s) (lambda₂ s) (H' τ s) (hH_cont τ hτ s) (hlam₂_cont s) (hH'_C1 τ hτ s).1
      rw [Finset.sum_congr rfl fun s _ ↦ hs s, Finset.sum_sub_distrib]
    have hpde₁ : (∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ E' τ s y p.2) p.1 + μ p.1 *ᵥ deriv (H' τ s p.1) p.2 - M' s p.1 p.2)) =
      (∑ s : Src, ∫ p in K, curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2) -
      (∑ s : Src, ∫ p in K, (μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) ⬝ᵥ H' τ s p.1 p.2) -
      (∑ s : Src, ∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) := by
      have hs : ∀ s : Src,
          (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ E' τ s y p.2) p.1 + μ p.1 *ᵥ deriv (H' τ s p.1) p.2 -
              M' s p.1 p.2)) =
          (∫ p in K, curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2) -
          (∫ p in K, (μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) ⬝ᵥ H' τ s p.1 p.2) -
          (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) := by
        intro s
        have hintA : IntegrableOn
            (fun p : Vec3R × ℝ ↦ H_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ E' τ s y p.2) p.1) K :=
          (continuousOn_dotProductR_env (hHadj'_C1 s).1 (hE'_C1 τ hτ s).2.2.1).integrableOn_compact
            hK_comp
        have hintB : IntegrableOn
            (fun p : Vec3R × ℝ ↦ H_adj' s p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (H' τ s p.1) p.2)) K :=
          (continuousOn_dotProductR_env (hHadj'_C1 s).1
            (continuousOn_mat3R_mulVec_env hμ_prod (hH'_C1 τ hτ s).2.2.2.2)).integrableOn_compact
            hK_comp
        have hintAB : IntegrableOn
            (fun p : Vec3R × ℝ ↦ H_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ E' τ s y p.2) p.1 +
              H_adj' s p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (H' τ s p.1) p.2)) K := hintA.add hintB
        have hintC : IntegrableOn (fun p : Vec3R × ℝ ↦ H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) K := by
          have hM_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ M' s p.1 p.2) K := by
            have hM_congr : ContinuousOn (fun p : Vec3R × ℝ ↦
                curl3DR (fun y ↦ E' τ s y p.2) p.1 + μ p.1 *ᵥ deriv (H' τ s p.1) p.2) K :=
              (hE'_C1 τ hτ s).2.2.1.add
                (continuousOn_mat3R_mulVec_env hμ_prod (hH'_C1 τ hτ s).2.2.2.2)
            exact hM_congr.congr fun p hp ↦ (hMaxwell τ hτ s p.1 hp.1 p.2 hp.2).1.symm
          exact (continuousOn_dotProductR_env (hHadj'_C1 s).1 hM_cont).integrableOn_compact hK_comp
        have hsplit : (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ E' τ s y p.2) p.1 + μ p.1 *ᵥ deriv (H' τ s p.1) p.2 -
                M' s p.1 p.2)) =
            (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ E' τ s y p.2) p.1) +
            (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (H' τ s p.1) p.2)) -
            (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) := by
          have h1 : (∫ p in K, H_adj' s p.1 p.2 ⬝ᵥ
                (curl3DR (fun y ↦ E' τ s y p.2) p.1 + μ p.1 *ᵥ deriv (H' τ s p.1) p.2 -
                  M' s p.1 p.2)) =
              (∫ p in K, (H_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ E' τ s y p.2) p.1 +
                H_adj' s p.1 p.2 ⬝ᵥ (μ p.1 *ᵥ deriv (H' τ s p.1) p.2)) -
                H_adj' s p.1 p.2 ⬝ᵥ M' s p.1 p.2) :=
            setIntegral_congr_fun hK_meas fun p _ ↦ by simp only [dotProduct_add, dotProduct_sub]
          rw [h1, integral_sub hintAB hintC, integral_add hintA hintB]
        have hcurl_ibp := integral_box_time_curl3DR_dot_eq hab
          (hHadj'_C1 s).1 (hE'_C1 τ hτ s).1 (hHadj'_C1 s).2.1 (hE'_C1 τ hτ s).2.1
          (hHadj'_C1 s).2.2.1 (hE'_C1 τ hτ s).2.2.1 (hbdy_HE τ hτ s)
        have htime_ibp := integral_box_time_symm_mat_deriv_eq hT hμ_cont hμ_symm
          (hHadj'_C1 s).1 (hH'_C1 τ hτ s).1 (hHadj'_C1 s).2.2.2.1 (hH'_C1 τ hτ s).2.2.2.1
          (hHadj'_C1 s).2.2.2.2 (hH'_C1 τ hτ s).2.2.2.2
          (fun x hx ↦ by simp [hH'_init τ hτ s x hx])
          (fun x hx ↦ by simp [hHadj'_T s x hx])
        rw [hsplit, hcurl_ibp, htime_ibp]
        ring
      simp_rw [hs, Finset.sum_sub_distrib]
    have hpde₂ : (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
        (curl3DR (fun y ↦ H' τ s y p.2) p.1 - (ε p.1 + τ • δε p.1) *ᵥ deriv (E' τ s p.1) p.2 -
          J' s p.1 p.2)) =
      (∑ s : Src, ∫ p in K, curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) +
      (∑ s : Src, ∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) -
      (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) +
      (-τ * ∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) := by
      have hs : ∀ s : Src,
          (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' τ s y p.2) p.1 - (ε p.1 + τ • δε p.1) *ᵥ deriv (E' τ s p.1) p.2 -
              J' s p.1 p.2)) =
          (∫ p in K, curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) +
          (∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) -
          (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) -
          τ * (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) := by
        intro s
        have hintA : IntegrableOn
            (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ H' τ s y p.2) p.1) K :=
          (continuousOn_dotProductR_env (hEadj'_C1 s).1 (hH'_C1 τ hτ s).2.2.1).integrableOn_compact
            hK_comp
        have hintB : IntegrableOn
            (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (E' τ s p.1) p.2)) K :=
          (continuousOn_dotProductR_env (hEadj'_C1 s).1
            (continuousOn_mat3R_mulVec_env hε_prod (hE'_C1 τ hτ s).2.2.2.2)).integrableOn_compact
            hK_comp
        have hintC : IntegrableOn (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) K :=
          (continuousOn_dotProductR_env (hEadj'_C1 s).1 (hJ'_cont s)).integrableOn_compact hK_comp
        have hintD : IntegrableOn
            (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) K :=
          (continuousOn_dotProductR_env (hEadj'_C1 s).1
            (continuousOn_mat3R_mulVec_env hδε_prod (hE'_C1 τ hτ s).2.2.2.2)).integrableOn_compact
            hK_comp
        have hintAB : IntegrableOn
            (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ H' τ s y p.2) p.1 -
              E_adj' s p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (E' τ s p.1) p.2)) K := hintA.sub hintB
        have hintABC : IntegrableOn
            (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ H' τ s y p.2) p.1 -
              E_adj' s p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (E' τ s p.1) p.2) -
              E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) K := hintAB.sub hintC
        have hsplit : (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
              (curl3DR (fun y ↦ H' τ s y p.2) p.1 -
                (ε p.1 + τ • δε p.1) *ᵥ deriv (E' τ s p.1) p.2 - J' s p.1 p.2)) =
            (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ H' τ s y p.2) p.1) -
            (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (E' τ s p.1) p.2)) -
            (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) -
            τ * (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) := by
          have h1 : (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
                (curl3DR (fun y ↦ H' τ s y p.2) p.1 -
                  (ε p.1 + τ • δε p.1) *ᵥ deriv (E' τ s p.1) p.2 - J' s p.1 p.2)) =
              (∫ p in K, (E_adj' s p.1 p.2 ⬝ᵥ curl3DR (fun y ↦ H' τ s y p.2) p.1 -
                E_adj' s p.1 p.2 ⬝ᵥ (ε p.1 *ᵥ deriv (E' τ s p.1) p.2) -
                E_adj' s p.1 p.2 ⬝ᵥ J' s p.1 p.2) -
                τ * (E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2))) := by
            refine setIntegral_congr_fun hK_meas fun p _ ↦ ?_
            rw [Matrix.add_mulVec, Matrix.smul_mulVec]
            simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
            ring
          rw [h1, integral_sub hintABC (hintD.const_mul τ),
            integral_sub hintAB hintC, integral_sub hintA hintB, integral_const_mul]
        have hcurl_ibp := integral_box_time_curl3DR_dot_eq hab
          (hEadj'_C1 s).1 (hH'_C1 τ hτ s).1 (hEadj'_C1 s).2.1 (hH'_C1 τ hτ s).2.1
          (hEadj'_C1 s).2.2.1 (hH'_C1 τ hτ s).2.2.1 (hbdy_EH τ hτ s)
        have htime_ibp := integral_box_time_symm_mat_deriv_eq hT hε_cont hε_symm
          (hEadj'_C1 s).1 (hE'_C1 τ hτ s).1 (hEadj'_C1 s).2.2.2.1 (hE'_C1 τ hτ s).2.2.2.1
          (hEadj'_C1 s).2.2.2.2 (hE'_C1 τ hτ s).2.2.2.2
          (fun x hx ↦ by simp [hE'_init τ hτ s x hx])
          (fun x hx ↦ by simp [hEadj'_T s x hx])
        rw [hsplit, hcurl_ibp, htime_ibp]
        ring
      simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hmisfit_split :
        ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          (complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r)) +
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r)))) =
        ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r))) +
        ((1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r))) := by
      simp only [Finset.sum_add_distrib, mul_add]
    have hcombineE : ∀ s : Src,
        (∫ p in K, curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2) +
        (∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) -
        (∫ p in K, ker₁ s p ⬝ᵥ E' τ s p.1 p.2) =
        ∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2 := by
      intro s
      have hint1 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env (hHadj'_C1 s).2.2.1 (hE'_C1 τ hτ s).1).integrableOn_compact
          hK_comp
      have hint2 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env
          (continuousOn_mat3R_mulVec_env hε_prod (hEadj'_C1 s).2.2.2.2)
          (hE'_C1 τ hτ s).1).integrableOn_compact hK_comp
      have hint12 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2 +
            (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) K := hint1.add hint2
      have hint3 : IntegrableOn (fun p : Vec3R × ℝ ↦ ker₁ s p ⬝ᵥ E' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env (hker₁_cont s) (hE'_C1 τ hτ s).1).integrableOn_compact hK_comp
      have hsub : (∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2) =
          ∫ p in K, (curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2 +
            (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) -
            ker₁ s p ⬝ᵥ E' τ s p.1 p.2 :=
        setIntegral_congr_fun hK_meas fun p _ ↦ by simp [adjResE, add_dotProduct, sub_dotProduct]
      rw [hsub, integral_sub hint12 hint3, integral_add hint1 hint2]
    have hcombineH : ∀ s : Src,
        -(∫ p in K, (μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) ⬝ᵥ H' τ s p.1 p.2) +
        (∫ p in K, curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) -
        (∫ p in K, ker₂ s p ⬝ᵥ H' τ s p.1 p.2) =
        ∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2 := by
      intro s
      have hint1 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ (μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) ⬝ᵥ H' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env
          (continuousOn_mat3R_mulVec_env hμ_prod (hHadj'_C1 s).2.2.2.2)
          (hH'_C1 τ hτ s).1).integrableOn_compact hK_comp
      have hint2 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env (hEadj'_C1 s).2.2.1 (hH'_C1 τ hτ s).1).integrableOn_compact
          hK_comp
      have hint1_neg : IntegrableOn
          (fun p : Vec3R × ℝ ↦ -(μ p.1 *ᵥ deriv (H_adj' s p.1) p.2 ⬝ᵥ H' τ s p.1 p.2)) K :=
        hint1.neg
      have hint12 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ -(μ p.1 *ᵥ deriv (H_adj' s p.1) p.2 ⬝ᵥ H' τ s p.1 p.2) +
            curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) K := hint1_neg.add hint2
      have hint3 : IntegrableOn (fun p : Vec3R × ℝ ↦ ker₂ s p ⬝ᵥ H' τ s p.1 p.2) K :=
        (continuousOn_dotProductR_env (hker₂_cont s) (hH'_C1 τ hτ s).1).integrableOn_compact hK_comp
      have hsub : (∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2) =
          ∫ p in K, (-(μ p.1 *ᵥ deriv (H_adj' s p.1) p.2 ⬝ᵥ H' τ s p.1 p.2) +
            curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) -
            ker₂ s p ⬝ᵥ H' τ s p.1 p.2 :=
        setIntegral_congr_fun hK_meas fun p _ ↦ by
          simp [adjResH, add_dotProduct, sub_dotProduct, neg_dotProduct]
      rw [hsub, integral_sub hint12 hint3, integral_add hint1_neg hint2, integral_neg]
    rw [hmisfit_split, hdtft₁, hdtft₂, hpde₁, hpde₂]
    dsimp [C_src]
    have hsumE :
        (∑ s : Src, ∫ p in K, curl3DR (fun y ↦ H_adj' s y p.2) p.1 ⬝ᵥ E' τ s p.1 p.2) +
        (∑ s : Src, ∫ p in K, (ε p.1 *ᵥ deriv (E_adj' s p.1) p.2) ⬝ᵥ E' τ s p.1 p.2) -
        (∑ s : Src, ∫ p in K, ker₁ s p ⬝ᵥ E' τ s p.1 p.2) =
        ∑ s : Src, ∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hcombineE s
    have hsumH :
        -(∑ s : Src, ∫ p in K, (μ p.1 *ᵥ deriv (H_adj' s p.1) p.2) ⬝ᵥ H' τ s p.1 p.2) +
        (∑ s : Src, ∫ p in K, curl3DR (fun y ↦ E_adj' s y p.2) p.1 ⬝ᵥ H' τ s p.1 p.2) -
        (∑ s : Src, ∫ p in K, ker₂ s p ⬝ᵥ H' τ s p.1 p.2) =
        ∑ s : Src, ∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hcombineH s
    linarith [hsumE, hsumH]
  have hd_J₁ : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
      complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r)))
    (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
      hermitianDot (electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x)
        (δE 0 s k x))) 0 := by
    have hsk : ∀ s : Src, ∀ k : Fin N_ω,
        HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∑ r : Rec,
            complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r)))
          (-Complex.re (∫ x in Set.Icc a b,
            hermitianDot (electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x)
              (δE 0 s k x))) 0 := fun s k ↦
      hasDerivAt_sensorMisfitTerm_env χ hχ (W₁ k) (E_obs s k) hs_nhds
        (fun τ hτ ↦ hE_cont τ hτ s k) (hδE_cont s k) (hδE_bound s k) (hδE_deriv s k)
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∑ k : Fin N_ω, (1 / 2 : ℝ) * ∑ r : Rec,
          complexVecNormSq (W₁ k r *ᵥ (E_obs s k r - spatialSensorOp a b χ (E τ s k) r)))
        (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
          hermitianDot (electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x)
            (δE 0 s k x))) 0 := by
      convert HasDerivAt.sum fun s _ ↦ HasDerivAt.sum fun k _ ↦ hsk s k using 1
      ext τ; simp
    convert hsum using 1
    ext τ
    simp only [Finset.mul_sum]
  have hd_J₂ : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∑ s : Src, ∑ k : Fin N_ω, ∑ r : Rec,
      complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r)))
    (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
      hermitianDot (magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
        (δH 0 s k x))) 0 := by
    have hsk : ∀ s : Src, ∀ k : Fin N_ω,
        HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ∑ r : Rec,
            complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r)))
          (-Complex.re (∫ x in Set.Icc a b,
            hermitianDot (magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
              (δH 0 s k x))) 0 := fun s k ↦
      hasDerivAt_sensorMisfitTerm_env χ hχ (W₂ k) (H_obs s k) hs_nhds
        (fun τ hτ ↦ hH_cont τ hτ s k) (hδH_cont s k) (hδH_bound s k) (hδH_deriv s k)
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∑ k : Fin N_ω, (1 / 2 : ℝ) * ∑ r : Rec,
          complexVecNormSq (W₂ k r *ᵥ (H_obs s k r - spatialSensorOp a b χ (H τ s k) r)))
        (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
          hermitianDot (magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
            (δH 0 s k x))) 0 := by
      convert HasDerivAt.sum fun s _ ↦ HasDerivAt.sum fun k _ ↦ hsk s k using 1
      ext τ; simp
    convert hsum using 1
    ext τ
    simp only [Finset.mul_sum]
  have hd_lam₁ : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (E τ s k x)))
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (δE 0 s k x))) 0 := by
    have hs : ∀ s : Src, HasDerivAt
        (fun τ : ℝ ↦ ∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (E τ s k x)))
        (∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (δE 0 s k x))) 0 := by
      intro s
      have hk := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
        hasDerivAt_setIntegral_re_hermitianDot_env (μ := volume) isCompact_Icc measurableSet_Icc
          (hlam₁_cont s k) hs_nhds (fun τ hτ ↦ hE_cont τ hτ s k) (hδE_cont s k)
          (hδE_bound s k) (hδE_deriv s k)
      convert hk using 1
      ext τ; simp
    convert HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦ hs s using 1
    ext τ; simp
  have hd_lam₂ : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (H τ s k x)))
    (∑ s : Src, ∑ k : Fin N_ω,
      Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (δH 0 s k x))) 0 := by
    have hs : ∀ s : Src, HasDerivAt
        (fun τ : ℝ ↦ ∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (H τ s k x)))
        (∑ k : Fin N_ω,
          Complex.re (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (δH 0 s k x))) 0 := by
      intro s
      have hk := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
        hasDerivAt_setIntegral_re_hermitianDot_env (μ := volume) isCompact_Icc measurableSet_Icc
          (hlam₂_cont s k) hs_nhds (fun τ hτ ↦ hH_cont τ hτ s k) (hδH_cont s k)
          (hδH_bound s k) (hδH_deriv s k)
      convert hk using 1
      ext τ; simp
    convert HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦ hs s using 1
    ext τ; simp
  have hd_adjE : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2)
      0 0 := by
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∫ p in K, adjResE s p ⬝ᵥ E' τ s p.1 p.2)
        (∑ s : Src, ∫ p in K, adjResE s p ⬝ᵥ δE' 0 s p.1 p.2) 0 := by
      have hs := HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
        hasDerivAt_setIntegral_dotProductR_env (μ := volume) hK_comp hK_meas (hadjResE_cont s)
          hs_nhds (fun τ hτ ↦ (hE'_C1 τ hτ s).1) (hδE'_cont s) (hδE'_bound s) (hδE'_deriv s)
      convert hs using 1
      ext τ; simp
    convert hsum using 1
    symm
    refine Finset.sum_eq_zero fun s _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    have hres0 : adjResE s p = 0 := sub_eq_zero.mpr (hAdjTime s p.1 hp.1 p.2 hp.2).1
    simp [hres0]
  have hd_adjH : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2)
      0 0 := by
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ s : Src, ∫ p in K, adjResH s p ⬝ᵥ H' τ s p.1 p.2)
        (∑ s : Src, ∫ p in K, adjResH s p ⬝ᵥ δH' 0 s p.1 p.2) 0 := by
      have hs := HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
        hasDerivAt_setIntegral_dotProductR_env (μ := volume) hK_comp hK_meas (hadjResH_cont s)
          hs_nhds (fun τ hτ ↦ (hH'_C1 τ hτ s).1) (hδH'_cont s) (hδH'_bound s) (hδH'_deriv s)
      convert hs using 1
      ext τ; simp
    convert hsum using 1
    symm
    refine Finset.sum_eq_zero fun s _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    have hres0 : adjResH s p = 0 := sub_eq_zero.mpr (hAdjTime s p.1 hp.1 p.2 hp.2).2
    simp [hres0]
  have hd_eps : HasDerivAt (fun τ : ℝ ↦ -τ * ∑ s : Src, ∫ p in K,
      E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2))
    (-∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' 0 s p.1) p.2)) 0 := by
    have hcont_g : ContinuousAt (fun τ : ℝ ↦ ∑ s : Src,
        ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) 0 :=
      continuousAt_finset_sum_zero Finset.univ fun s _ ↦
        continuousAt_integral_eps_pert (dE' := fun τ x t ↦ deriv (E' τ s x) t)
          (hEadj'_C1 s).1 hδε_cont hs_nhds
          (fun τ hτ ↦ (hE'_C1 τ hτ s).2.2.2.2) (hdE'_tend s) (hdE'_bound s)
    have hmul := (hasDerivAt_mul_continuousAt_zero hcont_g).neg
    have hfn : (fun τ : ℝ ↦ -τ * ∑ s : Src, ∫ p in K,
        E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) =
        fun τ : ℝ ↦ -(τ * ∑ s : Src, ∫ p in K,
          E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' τ s p.1) p.2)) := by
      ext τ; ring
    rw [hfn]
    exact hmul
  have hall :=
    ((((((hd_J₁.fun_add hd_J₂).fun_add hd_lam₁).fun_add hd_lam₂).fun_add hd_adjE).fun_add
      hd_adjH).fun_add (hasDerivAt_const (0 : ℝ) C_src)).fun_add hd_eps
  rw [hΦ_def] at hall
  refine hall.congr_of_eventuallyEq hev_eq |>.congr_deriv ?_
  have hcancel₁ :
      (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
        hermitianDot (electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x)
          (δE 0 s k x))) +
      (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₁ s k x) (δE 0 s k x))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcongr : (∫ x in Set.Icc a b, hermitianDot (lambda₁ s k x) (δE 0 s k x)) =
        ∫ x in Set.Icc a b,
          hermitianDot (electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x)
            (δE 0 s k x) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by rw [(hAdjFreq s k x hx).1]
    rw [hcongr, neg_add_cancel]
  have hcancel₂ :
      (∑ s : Src, ∑ k : Fin N_ω, -Complex.re (∫ x in Set.Icc a b,
        hermitianDot (magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
          (δH 0 s k x))) +
      (∑ s : Src, ∑ k : Fin N_ω, Complex.re (∫ x in Set.Icc a b,
        hermitianDot (lambda₂ s k x) (δH 0 s k x))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcongr : (∫ x in Set.Icc a b, hermitianDot (lambda₂ s k x) (δH 0 s k x)) =
        ∫ x in Set.Icc a b,
          hermitianDot (magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
            (δH 0 s k x) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by rw [(hAdjFreq s k x hx).2]
    rw [hcongr, neg_add_cancel]
  linarith [hcancel₁, hcancel₂]

/-- **Repaired saddle-point envelope chain rule (`\label{eq:chainrule}`, lines 676–679)**:
substituting $\epsilon = \frac{1}{2\omega_0}\sigma$ (`fictitiousPermittivity ω₀ σ`) along a
differentiable family of forward state solutions for $\sigma + \tau\,w\,e_i e_j^{\mathrm{T}}$
gives
$$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} \phi(E(\tau), H(\tau)) =
-\frac{1}{2\omega_0}\sum_s \int_0^{T_{\max}} \mathrm{d}t' \int_X \mathrm{d}\mathbf{x}\,
w(\mathbf{x})\,\underline{E}'_i(\mathbf{x}, t'; \mathbf{x}_s)\,
\partial_t E'_j(0, \mathbf{x}, t'; \mathbf{x}_s).$$ -/
theorem hasDerivAt_timeDomainDataMisfit_sigmaEntry {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    {N_ω : ℕ} (a b : Vec3R) (hab : a ≤ b) (T_max ω₀ : ℝ) (hT : 0 ≤ T_max) (ω : Fin N_ω → ℝ)
    (σ μ : Vec3R → Mat3R)
    (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (hσ_symm : ∀ x ∈ Set.Icc a b, (σ x).IsSymm)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hμ_symm : ∀ x ∈ Set.Icc a b, (μ x).IsSymm)
    (w : Vec3R → ℝ) (hw_cont : ContinuousOn w (Set.Icc a b))
    (i j : Fin 3)
    (χ : Rec → Vec3R → ℝ) (hχ : ∀ r : Rec, ContinuousOn (χ r) (Set.Icc a b))
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (hJ'_cont : ∀ s : Src, ContinuousOn (fun p : Vec3R × ℝ ↦ J' s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (E H : ℝ → Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : ℝ → Src → Vec3R → ℝ → Vec3R)
    (δE δH : ℝ → Src → Fin N_ω → Vec3R → Vec3C)
    (δE' δH' : ℝ → Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s_nhds : Set ℝ) (hs_nhds : s_nhds ∈ 𝓝 (0 : ℝ))
    (hE_cont : ∀ τ ∈ s_nhds, ∀ s k, ContinuousOn (E τ s k) (Set.Icc a b))
    (hH_cont : ∀ τ ∈ s_nhds, ∀ s k, ContinuousOn (H τ s k) (Set.Icc a b))
    (hE'_C1 : ∀ τ ∈ s_nhds, ∀ s, IsBoxTimeC1 a b T_max (E' τ s))
    (hH'_C1 : ∀ τ ∈ s_nhds, ∀ s, IsBoxTimeC1 a b T_max (H' τ s))
    (hE'_init : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, E' τ s x 0 = 0)
    (hH'_init : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, H' τ s x 0 = 0)
    (hE_dtft : ∀ τ ∈ s_nhds, ∀ s k, ∀ x ∈ Set.Icc a b,
      E τ s k x = fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' τ s x t)))
    (hH_dtft : ∀ τ ∈ s_nhds, ∀ s k, ∀ x ∈ Set.Icc a b,
      H τ s k x = (mittetMagneticScale (ω k) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' τ s x t)))
    (hMaxwell : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' τ s y t) x + μ x *ᵥ deriv (H' τ s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' τ s y t) x -
        fictitiousPermittivity ω₀ (fun y ↦ σ y + τ • (w y • Matrix.single i j 1)) x *ᵥ
          deriv (E' τ s x) t = J' s x t)
    (hδE_cont : ∀ s k, ContinuousOn (δE 0 s k) (Set.Icc a b))
    (hδE_bound : ∀ s k, ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖δE τ s k x‖ ≤ C)
    (hδE_deriv : ∀ s k, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ E r s k x) (δE τ s k x) τ)
    (hδH_cont : ∀ s k, ContinuousOn (δH 0 s k) (Set.Icc a b))
    (hδH_bound : ∀ s k, ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds, ‖δH τ s k x‖ ≤ C)
    (hδH_deriv : ∀ s k, ∀ x ∈ Set.Icc a b, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ H r s k x) (δH τ s k x) τ)
    (hδE'_cont : ∀ s, ContinuousOn (fun p : Vec3R × ℝ ↦ δE' 0 s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hδE'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖δE' τ s p.1 p.2‖ ≤ C)
    (hδE'_deriv : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ E' r s p.1 p.2) (δE' τ s p.1 p.2) τ)
    (hδH'_cont : ∀ s, ContinuousOn (fun p : Vec3R × ℝ ↦ δH' 0 s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hδH'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖δH' τ s p.1 p.2‖ ≤ C)
    (hδH'_deriv : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, ∀ τ ∈ s_nhds,
      HasDerivAt (fun r ↦ H' r s p.1 p.2) (δH' τ s p.1 p.2) τ)
    (hdE'_tend : ∀ s, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      Tendsto (fun τ ↦ deriv (E' τ s p.1) p.2) (𝓝 0) (𝓝 (deriv (E' 0 s p.1) p.2)))
    (hdE'_bound : ∀ s, ∃ C : ℝ, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      ∀ τ ∈ s_nhds, ‖deriv (E' τ s p.1) p.2‖ ≤ C)
    (hlam₁_cont : ∀ s k, ContinuousOn (lambda₁ s k) (Set.Icc a b))
    (hlam₂_cont : ∀ s k, ContinuousOn (lambda₂ s k) (Set.Icc a b))
    (hEadj'_C1 : ∀ s, IsBoxTimeC1 a b T_max (E_adj' s))
    (hHadj'_C1 : ∀ s, IsBoxTimeC1 a b T_max (H_adj' s))
    (hEadj'_T : ∀ s, ∀ x ∈ Set.Icc a b, E_adj' s x T_max = 0)
    (hHadj'_T : ∀ s, ∀ x ∈ Set.Icc a b, H_adj' s x T_max = 0)
    (hbdy_HE : ∀ τ ∈ s_nhds, ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i' : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i' = a i' ∨ x i' = b i') → (H_adj' s x t ⨯₃ E' τ s x t) i' = 0)
    (hbdy_EH : ∀ τ ∈ s_nhds, ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i' : Fin 3, ∀ x ∈ Set.Icc a b,
      (x i' = a i' ∨ x i' = b i') → (E_adj' s x t ⨯₃ H' τ s x t) i' = 0)
    (hAdjFreq : ∀ s k, ∀ x ∈ Set.Icc a b,
      lambda₁ s k x = electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E 0 s k) x ∧
      lambda₂ s k x = magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H 0 s k) x)
    (hAdjTime : ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ H_adj' s y t) x + fictitiousPermittivity ω₀ σ x *ᵥ deriv (E_adj' s x) t =
        ∑ k : Fin N_ω, (fun i' : Fin 3 ↦ Complex.re (star (lambda₁ s k x i') *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))) ∧
      -(μ x *ᵥ deriv (H_adj' s x) t) + curl3DR (fun y ↦ E_adj' s y t) x =
        ∑ k : Fin N_ω, (fun i' : Fin 3 ↦ Complex.re (star (lambda₂ s k x i') *
          ((mittetMagneticScale (ω k) ω₀)⁻¹ *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))) :
    HasDerivAt (fun τ : ℝ ↦ timeDomainDataMisfit a b χ W₁ W₂ E_obs H_obs (E τ) (H τ))
      (-(2 * ω₀)⁻¹ * ∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 * (E_adj' s p.1 p.2 i * deriv (E' 0 s p.1) p.2 j)) 0 := by
  let δε : Vec3R → Mat3R := fun x ↦ ((2 * ω₀)⁻¹ * w x) • Matrix.single i j 1
  have hε_eq : fictitiousPermittivity ω₀ σ = fun x ↦ (2 * ω₀)⁻¹ • σ x :=
    funext fun x ↦ fictitiousPermittivity_def ω₀ σ x
  have hε_cont : ContinuousOn (fictitiousPermittivity ω₀ σ) (Set.Icc a b) := by
    rw [hε_eq]
    exact (continuousOn_const (c := (2 * ω₀)⁻¹)).smul hσ_cont
  have hε_symm : ∀ x ∈ Set.Icc a b, (fictitiousPermittivity ω₀ σ x).IsSymm := fun x hx ↦ by
    rw [fictitiousPermittivity_def]
    exact (hσ_symm x hx).smul (2 * ω₀)⁻¹
  have hδε_cont : ContinuousOn δε (Set.Icc a b) :=
    (continuousOn_const.mul hw_cont).smul continuousOn_const
  have hpert : ∀ τ : ℝ,
      fictitiousPermittivity ω₀ (fun x ↦ σ x + τ • (w x • Matrix.single i j 1)) =
        fun x ↦ fictitiousPermittivity ω₀ σ x + τ • δε x := by
    intro τ
    ext x r c
    simp only [fictitiousPermittivity_def, δε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hMaxwell' : ∀ τ ∈ s_nhds, ∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' τ s y t) x + μ x *ᵥ deriv (H' τ s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' τ s y t) x -
        (fictitiousPermittivity ω₀ σ x + τ • δε x) *ᵥ deriv (E' τ s x) t = J' s x t := by
    intro τ hτ s x hx t ht
    have hM := hMaxwell τ hτ s x hx t ht
    refine ⟨hM.1, ?_⟩
    have hp := congr_fun (hpert τ) x
    rw [← hp]
    exact hM.2
  have hd := hasDerivAt_timeDomainDataMisfit_eps a b hab T_max ω₀ hT ω
    (fictitiousPermittivity ω₀ σ) μ δε hε_cont hε_symm hμ_cont hμ_symm hδε_cont
    χ hχ W₁ W₂ E_obs H_obs J' M' hJ'_cont
    E H E' H' δE δH δE' δH' lambda₁ lambda₂ E_adj' H_adj'
    s_nhds hs_nhds hE_cont hH_cont hE'_C1 hH'_C1 hE'_init hH'_init hE_dtft hH_dtft hMaxwell'
    hδE_cont hδE_bound hδE_deriv hδH_cont hδH_bound hδH_deriv
    hδE'_cont hδE'_bound hδE'_deriv hδH'_cont hδH'_bound hδH'_deriv
    hdE'_tend hdE'_bound hlam₁_cont hlam₂_cont hEadj'_C1 hHadj'_C1 hEadj'_T hHadj'_T
    hbdy_HE hbdy_EH hAdjFreq hAdjTime
  have hval :
      (-∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' 0 s p.1) p.2)) =
      -(2 * ω₀)⁻¹ * ∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 * (E_adj' s p.1 p.2 i * deriv (E' 0 s p.1) p.2 j) := by
    have hs : ∀ s : Src,
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' 0 s p.1) p.2)) =
        (2 * ω₀)⁻¹ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          w p.1 * (E_adj' s p.1 p.2 i * deriv (E' 0 s p.1) p.2 j) := by
      intro s
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
      dsimp [δε]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, single_mulVec_dotProduct_env]
      ring
    simp_rw [hs, ← Finset.mul_sum]
    ring
  rwa [hval] at hd

end EnvelopeTheorems

end Papers.arxiv_2211_16665
