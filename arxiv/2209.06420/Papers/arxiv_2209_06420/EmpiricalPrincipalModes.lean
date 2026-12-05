module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya V. Rangan, Leslie Greengard,
   "Robust ab initio solution of the cryo-EM reconstruction problem at low resolution with small
   data sets", arXiv:2209.06420, https://arxiv.org/abs/2209.06420. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06420.PrincipalModeTheory

/-!
# Empirical Principal-Mode Fourier–Bessel Kernel Reduction

This module formalizes the empirical principal-mode cost functional and its exact Fourier–Bessel
kernel closed form (Appendix A.14, Eqs. 42–43) of Rangan and Greengard (`arXiv:2209.06420v2`) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06420.empiricalPrincipalCost`
* `Papers.arxiv_2209_06420.empiricalPrincipalKernel`
* `Papers.arxiv_2209_06420.empiricalPrincipalCost_eq_quadForm`

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`), Appendix A.14
  (`\label{eq_Ccost_empirical}`, Eqs. 42–43, lines 1648–1680):
  `empiricalPrincipalCost`, `empiricalPrincipalKernel`, `empiricalPrincipalCost_eq_quadForm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace Real ENNReal NNReal Matrix

/-- Empirical principal-mode cost functional averaging angular $L^2[0, 2\pi]$ principal-ring
differences over all micrograph pairs `(j, j')` and in-plane rotations `(γ, γ') ∈ [0, 2π]²`. -/
def empiricalPrincipalCost {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ) (u : Fin R → ℝ) : ℝ :=
  ((NA : ℝ) ^ 2)⁻¹ * ∑ j : Fin NA, ∑ j' : Fin NA,
    ∫ γ in (0 : ℝ)..(2 * π), ∫ γ' in (0 : ℝ)..(2 * π), ∫ ψ in (0 : ℝ)..(2 * π),
      ‖principalImageRing w kNodes u dpsi (rotateImage2D γ (fA j)) ψ -
        principalImageRing w kNodes u dpsi (rotateImage2D γ' (fA j')) ψ‖ ^ 2

/-- Unapplied function-level expansion of `empiricalPrincipalCost`. -/
theorem empiricalPrincipalCost_def {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ) :
    empiricalPrincipalCost w kNodes dpsi fA = fun u ↦
      ((NA : ℝ) ^ 2)⁻¹ * ∑ j : Fin NA, ∑ j' : Fin NA,
        ∫ γ in (0 : ℝ)..(2 * π), ∫ γ' in (0 : ℝ)..(2 * π), ∫ ψ in (0 : ℝ)..(2 * π),
          ‖principalImageRing w kNodes u dpsi (rotateImage2D γ (fA j)) ψ -
            principalImageRing w kNodes u dpsi (rotateImage2D γ' (fA j')) ψ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `empiricalPrincipalCost`. -/
@[simp, grind =]
theorem empiricalPrincipalCost_apply {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ) (u : Fin R → ℝ) :
    empiricalPrincipalCost w kNodes dpsi fA u =
      ((NA : ℝ) ^ 2)⁻¹ * ∑ j : Fin NA, ∑ j' : Fin NA,
        ∫ γ in (0 : ℝ)..(2 * π), ∫ γ' in (0 : ℝ)..(2 * π), ∫ ψ in (0 : ℝ)..(2 * π),
          ‖principalImageRing w kNodes u dpsi (rotateImage2D γ (fA j)) ψ -
            principalImageRing w kNodes u dpsi (rotateImage2D γ' (fA j')) ψ‖ ^ 2 := by rfl

/-- Closed-form Fourier–Bessel kernel matrix for `empiricalPrincipalCost`. -/
def empiricalPrincipalKernel {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun r r' ↦
    16 * π ^ 3 * dpsi * Real.sqrt (w r * w r') *
      ((NA : ℝ)⁻¹ * ∑ j : Fin NA, (∑' q : ℤ,
          star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r')).re -
        ((NA : ℝ) ^ 2)⁻¹ * (star (∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
          ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')).re)

/-- Entrywise evaluation of `empiricalPrincipalKernel`. -/
@[simp, grind =]
theorem empiricalPrincipalKernel_apply {NA R : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ) (r r' : Fin R) :
    empiricalPrincipalKernel w kNodes dpsi fA r r' =
      16 * π ^ 3 * dpsi * Real.sqrt (w r * w r') *
        ((NA : ℝ)⁻¹ * ∑ j : Fin NA, (∑' q : ℤ,
            star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r')).re -
          ((NA : ℝ) ^ 2)⁻¹ * (star (∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
            ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')).re) := by rfl

private lemma tsum_fbCoeff2D_star_mul_radii {f : EuclideanSpace ℝ (Fin 2) → ℂ} {k₁ k₂ : ℝ}
    (h₁ : Continuous fun ψ : ℝ ↦ f (polarVec2D k₁ ψ))
    (h₂ : Continuous fun ψ : ℝ ↦ f (polarVec2D k₂ ψ)) :
    ∫ ψ in (0 : ℝ)..(2 * π), star (f (polarVec2D k₁ ψ)) * f (polarVec2D k₂ ψ) =
      2 * (π : ℂ) * ∑' q : ℤ, star (fbCoeff2D f q k₁) * fbCoeff2D f q k₂ := by
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ f (k₁ • x)
  let F₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ f (k₂ • x)
  have hp₁ : ∀ ψ, F₁ (polarVec2D 1 ψ) = f (polarVec2D k₁ ψ) := fun ψ ↦ by
    simp [F₁, MeasureTheory.smul_polarVec2D]
  have hp₂ : ∀ ψ, F₂ (polarVec2D 1 ψ) = f (polarVec2D k₂ ψ) := fun ψ ↦ by
    simp [F₂, MeasureTheory.smul_polarVec2D]
  have hfb₁ : ∀ q, fbCoeff2D F₁ q 1 = fbCoeff2D f q k₁ := fun q ↦ by
    simp_rw [MeasureTheory.fbCoeff2D_def, hp₁]
  have hfb₂ : ∀ q, fbCoeff2D F₂ q 1 = fbCoeff2D f q k₂ := fun q ↦ by
    simp_rw [MeasureTheory.fbCoeff2D_def, hp₂]
  have hmk : ∀ {g : ℝ → ℂ}, Continuous g → MemLp g 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun hg ↦ by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hg.continuousOn
      exact MemLp.of_bound hg.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun ψ hψ ↦ hC ψ (Ioc_subset_Icc_self hψ)))
  have hm₁ : MemLp (fun ψ ↦ F₁ (polarVec2D 1 ψ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    simp_rw [hp₁]; exact hmk h₁
  have hm₂ : MemLp (fun ψ ↦ F₂ (polarVec2D 1 ψ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    simp_rw [hp₂]; exact hmk h₂
  have htsum := MeasureTheory.tsum_fbCoeff2D_star_mul hm₁ hm₂
  simp_rw [hfb₁, hfb₂, hp₁, hp₂] at htsum
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [htsum, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]

private lemma continuous_sum_fn {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x : X ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : M))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sub_polarVec2D_eq_fbCoeff2D_zero {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {k : ℝ} (ψ : ℝ) :
    ∫ γ in (0 : ℝ)..(2 * π), f (polarVec2D k (ψ - γ)) = 2 * (π : ℂ) * fbCoeff2D f 0 k := by
  have hper : Function.Periodic (fun θ : ℝ ↦ f (polarVec2D k θ)) (2 * π) := fun θ ↦ by
    change f (polarVec2D k (θ + 2 * π)) = f (polarVec2D k θ)
    rw [MeasureTheory.polarVec2D_add_two_pi]
  have hp_int := hper.intervalIntegral_add_eq (ψ - 2 * π) 0
  simp only [zero_add] at hp_int
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ f (polarVec2D k θ)) ψ,
    show ψ - 0 = (ψ - 2 * π) + 2 * π by ring, hp_int, MeasureTheory.fbCoeff2D_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]

private lemma exists_bound_of_continuous_periodic_two_pi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (hper : Function.Periodic f (2 * π)) :
    ∃ C : ℝ, ∀ θ : ℝ, ‖f θ‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun θ ↦ ?_⟩
  let n : ℤ := ⌊θ / (2 * π)⌋
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hmem : θ + (-n : ℤ) * (2 * π) ∈ Icc 0 (2 * π) := by
    have h1 := Int.floor_le (θ / (2 * π))
    have h2 := Int.lt_floor_add_one (θ / (2 * π))
    constructor
    · have := (le_div_iff₀ h2pi).mp h1; push_cast; linarith
    · have := (div_lt_iff₀ h2pi).mp h2; push_cast; linarith
  have hval : f (θ + (-n : ℤ) * (2 * π)) = f θ := by
    simpa [add_comm] using hper.int_mul (-n) θ
  rw [← hval]; exact hC _ hmem

private lemma integral_prod_uniformFin_angle {NA : ℕ} [NeZero NA]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : Fin NA × ℝ → E) (hg : ∀ j : Fin NA, Continuous fun γ : ℝ ↦ g (j, γ)) :
    ∫ p, g p ∂(((NA : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin NA)).prod
        ((ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π)))) =
      (NA : ℝ)⁻¹ • ∑ j : Fin NA, (2 * π)⁻¹ • ∫ γ in (0 : ℝ)..(2 * π), g (j, γ) := by
  let _ := isProbabilityMeasure_uniformFin NA
  let μ_fin : Measure (Fin NA) := (NA : ℝ≥0∞)⁻¹ • Measure.count
  let μ_ang : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))
  have hprob_ang : IsProbabilityMeasure μ_ang := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top⟩
  have hm : Measurable g := measurable_from_prod_countable_right fun j ↦ (hg j).measurable
  have hbg : ∃ B : ℝ, ∀ j γ, γ ∈ Ioc 0 (2 * π) → ‖g (j, γ)‖ ≤ B := by
    have h1 : ∀ j : Fin NA, ∃ Bj, ∀ γ ∈ Icc 0 (2 * π), ‖g (j, γ)‖ ≤ Bj := fun j ↦
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
        (hg j).continuousOn
    choose Bj hBj using h1
    exact ⟨Finset.univ.sup' Finset.univ_nonempty Bj, fun j γ hγ ↦
      (hBj j γ (Ioc_subset_Icc_self hγ)).trans (Finset.le_sup' Bj (Finset.mem_univ j))⟩
  obtain ⟨B, hB⟩ := hbg
  have hae : ∀ᵐ p : Fin NA × ℝ ∂(μ_fin.prod μ_ang), p.2 ∈ Ioc 0 (2 * π) :=
    (measurePreserving_snd (μ := μ_fin) (ν := μ_ang)).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _)
  have hg_int : Integrable g (μ_fin.prod μ_ang) :=
    (MemLp.of_bound hm.aestronglyMeasurable B (by
      filter_upwards [hae] with p hp; exact hB p.1 p.2 hp)).integrable one_le_two
  rw [integral_prod _ hg_int, integral_uniformFin]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity)]

/-- Exact Fourier–Bessel reduction theorem equating `empiricalPrincipalCost` with the quadratic
form of `empiricalPrincipalKernel`. -/
theorem empiricalPrincipalCost_eq_quadForm {NA R : ℕ} [NeZero NA]
    (w kNodes : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r) (dpsi : ℝ) (hdpsi : 0 ≤ dpsi)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hcont : ∀ j r, Continuous fun ψ : ℝ ↦ fA j (polarVec2D (kNodes r) ψ)) (u : Fin R → ℝ) :
    empiricalPrincipalCost w kNodes dpsi fA u =
      dotProduct u (empiricalPrincipalKernel w kNodes dpsi fA *ᵥ u) := by
  let _ := isProbabilityMeasure_uniformFin NA
  let μ_fin : Measure (Fin NA) := (NA : ℝ≥0∞)⁻¹ • Measure.count
  let μ_ang : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))
  have hprob_ang : IsProbabilityMeasure μ_ang := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top⟩
  let ν_emp : Measure (Fin NA × ℝ) := μ_fin.prod μ_ang
  let S_emp : Fin NA × ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ rotateImage2D p.2 (fA p.1)
  have hrot : ∀ j r γ ψ, S_emp (j, γ) (polarVec2D (kNodes r) ψ) =
      fA j (polarVec2D (kNodes r) (ψ - γ)) := fun j r γ ψ ↦ by
    dsimp [S_emp]
    rw [rotateImage2D_apply, MeasureTheory.toLinearIsometryEquiv_so2Rotation_inv_polarVec2D]
  have hbound : ∀ r : Fin R, ∃ C : ℝ, ∀ j θ, ‖fA j (polarVec2D (kNodes r) θ)‖ ≤ C := fun r ↦ by
    have hbj : ∀ j : Fin NA, ∃ Cj, ∀ θ, ‖fA j (polarVec2D (kNodes r) θ)‖ ≤ Cj := fun j ↦
      exists_bound_of_continuous_periodic_two_pi (hcont j r) fun t ↦
        congrArg (fA j) (MeasureTheory.polarVec2D_add_two_pi (kNodes r) t)
    choose Cj hCj using hbj
    exact ⟨Finset.univ.sup' Finset.univ_nonempty Cj, fun j θ ↦
      (hCj j θ).trans (Finset.le_sup' Cj (Finset.mem_univ j))⟩
  have hmeas_q : ∀ r : Fin R, Measurable fun q : (Fin NA × ℝ) × ℝ ↦
      S_emp q.1 (polarVec2D (kNodes r) q.2) := fun r ↦ by
    have hre : (fun q : (Fin NA × ℝ) × ℝ ↦ S_emp q.1 (polarVec2D (kNodes r) q.2)) =
        (fun z : Fin NA × (ℝ × ℝ) ↦ fA z.1 (polarVec2D (kNodes r) (z.2.2 - z.2.1))) ∘
          fun q : (Fin NA × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)) := by
      ext q; exact hrot q.1.1 r q.1.2 q.2
    rw [hre]
    exact (measurable_from_prod_countable_right fun j ↦
      ((hcont j r).comp (continuous_snd.sub continuous_fst)).measurable).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hL2 : ∀ r : Fin R, MemLp (fun q : (Fin NA × ℝ) × ℝ ↦ S_emp q.1 (polarVec2D (kNodes r) q.2))
      2 (ν_emp.prod (volume.restrict (Ioc 0 (2 * π)))) := fun r ↦ by
    obtain ⟨C, hC⟩ := hbound r
    exact MemLp.of_bound (hmeas_q r).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q ↦ by rw [hrot]; exact hC q.1.1 (q.2 - q.1.2))
  have hL2_ψ : ∀ r ψ, MemLp (fun p : Fin NA × ℝ ↦ S_emp p (polarVec2D (kNodes r) ψ)) 2 ν_emp :=
    fun r ψ ↦ by
      obtain ⟨C, hC⟩ := hbound r
      have hm_p : Measurable fun p : Fin NA × ℝ ↦ S_emp p (polarVec2D (kNodes r) ψ) :=
        (hmeas_q r).comp (measurable_id.prodMk measurable_const)
      exact MemLp.of_bound hm_p.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p ↦ by rw [hrot]; exact hC p.1 (ψ - p.2))
  have hcost_scale : empiricalPrincipalCost w kNodes dpsi fA u =
      (2 * π) ^ 2 * principalModeCost w kNodes dpsi ν_emp S_emp u := by
    let G : Fin NA → Fin NA → ℝ → ℝ → ℝ := fun j j' γ γ' ↦
      ∫ ψ in (0 : ℝ)..(2 * π), ‖principalImageRing w kNodes u dpsi (rotateImage2D γ (fA j)) ψ -
        principalImageRing w kNodes u dpsi (rotateImage2D γ' (fA j')) ψ‖ ^ 2
    have hG_cont : ∀ j j', Continuous fun x : ℝ × ℝ ↦ G j j' x.1 x.2 := fun j j' ↦ by
      have hc : Continuous fun y : (ℝ × ℝ) × ℝ ↦
          ‖principalImageRing w kNodes u dpsi (rotateImage2D y.1.1 (fA j)) y.2 -
            principalImageRing w kNodes u dpsi (rotateImage2D y.1.2 (fA j')) y.2‖ ^ 2 := by
        simp_rw [principalImageRing_apply, rotateImage2D_apply,
          MeasureTheory.toLinearIsometryEquiv_so2Rotation_inv_polarVec2D]
        exact (((continuous_sum_fn Finset.univ fun r _ ↦ continuous_const.mul
            ((hcont j r).comp (continuous_snd.sub continuous_fst.fst))).sub
          (continuous_sum_fn Finset.univ fun r _ ↦ continuous_const.mul
            ((hcont j' r).comp (continuous_snd.sub continuous_fst.snd)))).norm).pow 2
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : ℝ × ℝ) (ψ : ℝ) ↦
          ‖principalImageRing w kNodes u dpsi (rotateImage2D x.1 (fA j)) ψ -
            principalImageRing w kNodes u dpsi (rotateImage2D x.2 (fA j')) ψ‖ ^ 2) hc 0 (2 * π)
    have hint_ν : Integrable (fun q : (Fin NA × ℝ) × (Fin NA × ℝ) ↦ G q.1.1 q.2.1 q.1.2 q.2.2)
        (ν_emp.prod ν_emp) := by
      have hm : Measurable fun q : (Fin NA × ℝ) × (Fin NA × ℝ) ↦ G q.1.1 q.2.1 q.1.2 q.2.2 := by
        change Measurable ((fun z : (Fin NA × Fin NA) × (ℝ × ℝ) ↦ G z.1.1 z.1.2 z.2.1 z.2.2) ∘
          fun q : (Fin NA × ℝ) × (Fin NA × ℝ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        exact (measurable_from_prod_countable_right fun p : Fin NA × Fin NA ↦
          (hG_cont p.1 p.2).measurable).comp
          ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
            (measurable_fst.snd.prodMk measurable_snd.snd))
      have hb : ∃ B, ∀ q : (Fin NA × ℝ) × (Fin NA × ℝ), q.1.2 ∈ Ioc 0 (2 * π) →
          q.2.2 ∈ Ioc 0 (2 * π) → ‖G q.1.1 q.2.1 q.1.2 q.2.2‖ ≤ B := by
        have h1 : ∀ p : Fin NA × Fin NA,
            ∃ Bp, ∀ x ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
              ‖G p.1 p.2 x.1 x.2‖ ≤ Bp := fun p ↦
          ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
            (hG_cont p.1 p.2).continuousOn
        choose Bp hBp using h1
        exact ⟨Finset.univ.sup' Finset.univ_nonempty Bp, fun q h1 h2 ↦
          (hBp (q.1.1, q.2.1) (q.1.2, q.2.2)
            ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2⟩).trans
            (Finset.le_sup' Bp (Finset.mem_univ (q.1.1, q.2.1)))⟩
      obtain ⟨B, hB⟩ := hb
      have hae1 : ∀ᵐ p : Fin NA × ℝ ∂ν_emp, p.2 ∈ Ioc 0 (2 * π) :=
        (measurePreserving_snd (μ := μ_fin) (ν := μ_ang)).quasiMeasurePreserving.ae
          (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _)
      have hae : ∀ᵐ q : (Fin NA × ℝ) × (Fin NA × ℝ) ∂(ν_emp.prod ν_emp),
          q.1.2 ∈ Ioc 0 (2 * π) ∧ q.2.2 ∈ Ioc 0 (2 * π) :=
        ((measurePreserving_fst (μ := ν_emp) (ν := ν_emp)).quasiMeasurePreserving.ae hae1).and
          ((measurePreserving_snd (μ := ν_emp) (ν := ν_emp)).quasiMeasurePreserving.ae hae1)
      exact (MemLp.of_bound hm.aestronglyMeasurable B (by
        filter_upwards [hae] with q hq; exact hB q hq.1 hq.2)).integrable one_le_two
    rw [principalModeCost_apply, show (∫ p, _ ∂(ν_emp.prod ν_emp)) =
        ∫ q, G q.1.1 q.2.1 q.1.2 q.2.2 ∂(ν_emp.prod ν_emp) from rfl, integral_prod _ hint_ν]
    have hstep2 : ∀ p₁ : Fin NA × ℝ, ∫ p₂ : Fin NA × ℝ, G p₁.1 p₂.1 p₁.2 p₂.2 ∂ν_emp =
        (NA : ℝ)⁻¹ * (2 * π)⁻¹ * ∑ j' : Fin NA, ∫ γ' in (0 : ℝ)..(2 * π), G p₁.1 j' p₁.2 γ' :=
      fun p₁ ↦ by
        have hi := integral_prod_uniformFin_angle (NA := NA)
          (fun p₂ : Fin NA × ℝ ↦ G p₁.1 p₂.1 p₁.2 p₂.2)
          fun j' ↦ show Continuous fun γ : ℝ ↦ G p₁.1 j' p₁.2 γ from
            (hG_cont p₁.1 j').comp (continuous_const.prodMk continuous_id)
        change ∫ p₂, G p₁.1 p₂.1 p₁.2 p₂.2 ∂ν_emp = _ at hi
        rw [hi]; simp only [smul_eq_mul, ← Finset.mul_sum]; ring
    simp_rw [hstep2]
    have hi_out := integral_prod_uniformFin_angle (NA := NA)
      (fun p₁ : Fin NA × ℝ ↦ (NA : ℝ)⁻¹ * (2 * π)⁻¹ *
        ∑ j' : Fin NA, ∫ γ' in (0 : ℝ)..(2 * π), G p₁.1 j' p₁.2 γ') fun j ↦
      show Continuous fun γ : ℝ ↦ (NA : ℝ)⁻¹ * (2 * π)⁻¹ *
          ∑ j' : Fin NA, ∫ γ' in (0 : ℝ)..(2 * π), G j j' γ γ' from
        continuous_const.mul (continuous_sum_fn Finset.univ fun j' _ ↦
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun γ γ' ↦ G j j' γ γ') (hG_cont j j') 0 (2 * π))
    change ∫ p₁ : Fin NA × ℝ, ((NA : ℝ)⁻¹ * (2 * π)⁻¹ *
        ∑ j' : Fin NA, ∫ γ' in (0 : ℝ)..(2 * π), G p₁.1 j' p₁.2 γ') ∂ν_emp = _ at hi_out
    rw [hi_out]
    have hpull : ∀ j : Fin NA, ∫ γ in (0 : ℝ)..(2 * π), ((NA : ℝ)⁻¹ * (2 * π)⁻¹ *
        ∑ j' : Fin NA, ∫ γ' in (0 : ℝ)..(2 * π), G j j' γ γ') =
        (NA : ℝ)⁻¹ * (2 * π)⁻¹ * ∑ j' : Fin NA,
          ∫ γ in (0 : ℝ)..(2 * π), ∫ γ' in (0 : ℝ)..(2 * π), G j j' γ γ' := fun j ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j' _ ↦
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun γ γ' ↦ G j j' γ γ') (hG_cont j j') 0 (2 * π)).intervalIntegrable 0 (2 * π)]
    simp_rw [hpull, smul_eq_mul, ← Finset.mul_sum, empiricalPrincipalCost_apply]
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]; ring
  rw [hcost_scale, principalModeCost_eq_quadForm w kNodes dpsi ν_emp S_emp hL2 u]
  change ((2 * π) ^ 2 : ℝ) • (dotProduct u (principalModeKernel w kNodes dpsi ν_emp S_emp *ᵥ u)) = _
  rw [← dotProduct_smul, ← Matrix.smul_mulVec]
  congr 1; congr 1
  ext r r'
  rw [Matrix.smul_apply, smul_eq_mul,
    principalModeKernel_apply_eq_cov w kNodes dpsi ν_emp S_emp hL2 hL2_ψ r r',
    empiricalPrincipalKernel_apply]
  have hI1 : ∀ ψ : ℝ, ∫ p : Fin NA × ℝ,
      star (S_emp p (polarVec2D (kNodes r) ψ)) * S_emp p (polarVec2D (kNodes r') ψ) ∂ν_emp =
      (((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, ∑' q : ℤ,
        star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r') := fun ψ ↦ by
    have hi := integral_prod_uniformFin_angle (NA := NA)
      (fun p : Fin NA × ℝ ↦ star (S_emp p (polarVec2D (kNodes r) ψ)) *
        S_emp p (polarVec2D (kNodes r') ψ)) fun j ↦ by
      simp_rw [hrot]
      exact ((hcont j r).comp (continuous_const.sub continuous_id)).star.mul
        ((hcont j r').comp (continuous_const.sub continuous_id))
    change ∫ p : Fin NA × ℝ, star (S_emp p (polarVec2D (kNodes r) ψ)) *
        S_emp p (polarVec2D (kNodes r') ψ) ∂ν_emp = _ at hi
    rw [hi, Complex.real_smul]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hrot]
    have hper : Function.Periodic (fun θ ↦ star (fA j (polarVec2D (kNodes r) θ)) *
        fA j (polarVec2D (kNodes r') θ)) (2 * π) := fun θ ↦ by
      change star (fA j (polarVec2D (kNodes r) (θ + 2 * π))) *
          fA j (polarVec2D (kNodes r') (θ + 2 * π)) = _
      rw [MeasureTheory.polarVec2D_add_two_pi, MeasureTheory.polarVec2D_add_two_pi]
    have hp_int := hper.intervalIntegral_add_eq (ψ - 2 * π) 0
    simp only [zero_add] at hp_int
    rw [intervalIntegral.integral_comp_sub_left (fun θ ↦ star (fA j (polarVec2D (kNodes r) θ)) *
        fA j (polarVec2D (kNodes r') θ)) ψ,
      show ψ - 0 = (ψ - 2 * π) + 2 * π by ring, hp_int,
      tsum_fbCoeff2D_star_mul_radii (hcont j r) (hcont j r'), Complex.real_smul]
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
    rw [show (((2 * π)⁻¹ : ℝ) : ℂ) = (2 * (π : ℂ))⁻¹ by push_cast; ring, ← mul_assoc,
      inv_mul_cancel₀ h2pi, one_mul]
  have hI2 : ∀ r₀ ψ, ∫ p : Fin NA × ℝ, S_emp p (polarVec2D (kNodes r₀) ψ) ∂ν_emp =
      (((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r₀) := fun r₀ ψ ↦ by
    have hi := integral_prod_uniformFin_angle (NA := NA)
      (fun p : Fin NA × ℝ ↦ S_emp p (polarVec2D (kNodes r₀) ψ)) fun j ↦ by
      simp_rw [hrot]; exact (hcont j r₀).comp (continuous_const.sub continuous_id)
    change ∫ p : Fin NA × ℝ, S_emp p (polarVec2D (kNodes r₀) ψ) ∂ν_emp = _ at hi
    rw [hi, Complex.real_smul]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hrot, integral_sub_polarVec2D_eq_fbCoeff2D_zero, Complex.real_smul]
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_num [Real.pi_ne_zero]
    rw [show (((2 * π)⁻¹ : ℝ) : ℂ) = (2 * (π : ℂ))⁻¹ by push_cast; ring, ← mul_assoc,
      inv_mul_cancel₀ h2pi, one_mul]
  simp_rw [hI1, hI2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hre : (((((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, ∑' q : ℤ,
        star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r')) -
      star ((((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
        ((((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r'))).re =
      (NA : ℝ)⁻¹ * ∑ j : Fin NA, (∑' q : ℤ,
        star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r')).re -
      ((NA : ℝ) ^ 2)⁻¹ * (star (∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
        ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')).re := by
    have h2 : star ((((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
        ((((NA : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')) =
        ((((NA : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (star (∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
          ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')) := by
      have hc : star (((NA : ℝ)⁻¹ : ℝ) : ℂ) = (((NA : ℝ)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [star_mul', hc, show (((NA : ℝ) ^ 2)⁻¹ : ℝ) = (NA : ℝ)⁻¹ * (NA : ℝ)⁻¹ by ring,
        Complex.ofReal_mul]
      ring
    rw [Complex.sub_re, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre, Real.sqrt_mul (hw r), Real.sqrt_mul (hw r'), Real.sqrt_mul (hw r)]
  have hd : Real.sqrt dpsi * Real.sqrt dpsi = dpsi := Real.mul_self_sqrt hdpsi
  linear_combination (16 * π ^ 3 * Real.sqrt (w r) * Real.sqrt (w r') *
    ((NA : ℝ)⁻¹ * ∑ j : Fin NA, (∑' q : ℤ,
        star (fbCoeff2D (fA j) q (kNodes r)) * fbCoeff2D (fA j) q (kNodes r')).re -
      ((NA : ℝ) ^ 2)⁻¹ * (star (∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r)) *
        ∑ j : Fin NA, fbCoeff2D (fA j) 0 (kNodes r')).re)) * hd

end Papers.arxiv_2209_06420
