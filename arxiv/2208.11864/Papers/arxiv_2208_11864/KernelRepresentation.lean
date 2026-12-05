/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.KernelHelpers

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Kernel Derivative Representation and $I + II + III$ Decomposition

Formalizes the kernel derivative / Hardy-inequality $I + II + III$ representation from
Section 2 (lines 312–364) of Navas, Pineda, and Urbina (`arXiv:2208.11864`):

- `kernelTermI`, `kernelTermII`, `kernelTermIII`: the three nonnegative $(0, 1)$-integral terms
  arising after differentiating $\omega(s) = e^{-\|y - e^{-s} x\|^2 / (1 - e^{-2s})}
  (1 - e^{-2s})^{-d/2}$ and changing variables $u = 1 - e^{-2s}$.
- `integrableOn_kernelTerms_of_ne`, `kernelTerms_nonneg`: $(0, 1)$-integrability for $x \ne y$
  and nonnegativity of the three kernel terms.
- `abs_gaussianRieszKernel_le_terms`: Hardy-inequality upper bound
  $|N_{\beta/2}(x, y)| \le C (I + II + III)$ for $x \ne y$.

## Main declarations

- `Papers.«arxiv-2208.11864».kernelTermI`,
  `Papers.«arxiv-2208.11864».kernelTermII`,
  `Papers.«arxiv-2208.11864».kernelTermIII`.
- `Papers.«arxiv-2208.11864».integrableOn_kernelTerms_of_ne`,
  `Papers.«arxiv-2208.11864».kernelTerms_nonneg`,
  `Papers.«arxiv-2208.11864».abs_gaussianRieszKernel_le_terms`.

## Source correspondence

- `main.tex`:
  - Lines 312–364: `kernelTermI`, `kernelTermII`, `kernelTermIII`,
    `integrableOn_kernelTerms_of_ne`, `kernelTerms_nonneg`, `abs_gaussianRieszKernel_le_terms`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

section KernelDecomposition

/-- First integral term $I$ in the derivative decomposition of $|N_{\beta/2}(x, y)|$
(Section 2, line 355). -/
@[expose] noncomputable def kernelTermI (d : ℕ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
      (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u))

/-- Definitional unfolding of `kernelTermI`. -/
lemma kernelTermI_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelTermI d β x y =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u)) := rfl

/-- Second integral term $II$ in the derivative decomposition of $|N_{\beta/2}(x, y)|$
(Section 2, line 359). -/
@[expose] noncomputable def kernelTermII (d : ℕ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
      (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))

/-- Definitional unfolding of `kernelTermII`. -/
lemma kernelTermII_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelTermII d β x y =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) := rfl

/-- Third integral term $III$ in the derivative decomposition of $|N_{\beta/2}(x, y)|$
(Section 2, line 363). -/
@[expose] noncomputable def kernelTermIII (d : ℕ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u))

/-- Definitional unfolding of `kernelTermIII`. -/
lemma kernelTermIII_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelTermIII d β x y =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u)) := rfl

private noncomputable def kernelOmega (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  Real.exp (-‖y - Real.exp (-s) • x‖ ^ 2 / (1 - Real.exp (-2 * s))) /
    (1 - Real.exp (-2 * s)) ^ ((d : ℝ) / 2)

private noncomputable def kernelOmegaDeriv (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  kernelOmega d x y s *
    ((-2 * (1 - Real.exp (-2 * s)) * inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x) +
        2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s)) / (1 - Real.exp (-2 * s)) ^ 2 -
      (d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)))

private noncomputable def kernelOmegaBound (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  kernelOmega d x y s *
    (2 * ‖y - Real.exp (-s) • x‖ * Real.exp (-s) * ‖x‖ / (1 - Real.exp (-2 * s)) +
      2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)) ^ 2 +
      (d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)))

private lemma hasDerivAt_kernelOmega {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (kernelOmega d x y) (kernelOmegaDeriv d x y s) s := by
  have h1u : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hv : HasDerivAt (fun r : ℝ ↦ y - Real.exp (-r) • x) (Real.exp (-s) • x) s := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert (hasDerivAt_const s y).sub (he.smul_const x) using 1
    rw [neg_smul, sub_neg_eq_add, zero_add]
  have hnorm : HasDerivAt (fun r : ℝ ↦ -‖y - Real.exp (-r) • x‖ ^ 2)
      (-2 * inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x)) s := by
    convert hv.norm_sq.neg using 1; ring
  have hu : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-2 * r)) (2 * Real.exp (-2 * s)) s := by
    have hm : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    exact ((hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_exp _).comp s hm)).congr_deriv
      (by ring)
  have hnum := (Real.hasDerivAt_exp _).comp s (hnorm.div hu h1u.ne')
  have hden : HasDerivAt (fun r : ℝ ↦ (1 - Real.exp (-2 * r)) ^ ((d : ℝ) / 2))
      (((d : ℝ) / 2) * (1 - Real.exp (-2 * s)) ^ ((d : ℝ) / 2 - 1) *
        (2 * Real.exp (-2 * s))) s := by
    convert hu.rpow_const (Or.inl h1u.ne') using 1; ring
  have hden_ne : (1 - Real.exp (-2 * s)) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h1u _).ne'
  refine (hnum.div hden hden_ne).congr_deriv ?_
  dsimp only [kernelOmegaDeriv, kernelOmega, Function.comp_def, Pi.div_apply]
  rw [Real.rpow_sub h1u, Real.rpow_one]
  field_simp [hden_ne, h1u.ne']; ring

private lemma abs_kernelOmegaDeriv_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    {s : ℝ} (hs : 0 < s) :
    |kernelOmegaDeriv d x y s| ≤ kernelOmegaBound d x y s := by
  have h1u : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hom_nn : 0 ≤ kernelOmega d x y s :=
    div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1u.le _)
  dsimp [kernelOmegaDeriv, kernelOmegaBound]
  rw [abs_mul, abs_of_nonneg hom_nn]
  refine mul_le_mul_of_nonneg_left ?_ hom_nn
  have hcs : |inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x)| ≤
      ‖y - Real.exp (-s) • x‖ * (Real.exp (-s) * ‖x‖) :=
    (abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hterm1 : |-2 * (1 - Real.exp (-2 * s)) *
      inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x)| ≤
      2 * (1 - Real.exp (-2 * s)) * (‖y - Real.exp (-s) • x‖ * (Real.exp (-s) * ‖x‖)) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos h1u]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hterm2_nn : 0 ≤ 2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s) := by positivity
  have hterm3_nn : 0 ≤ (d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)) := by positivity
  calc _ ≤ |(-2 * (1 - Real.exp (-2 * s)) * inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x) +
          2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s)) / (1 - Real.exp (-2 * s)) ^ 2| +
        |(d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s))| := abs_sub _ _
    _ ≤ (|-2 * (1 - Real.exp (-2 * s)) * inner ℝ (y - Real.exp (-s) • x) (Real.exp (-s) • x)| +
          |2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s)|) / (1 - Real.exp (-2 * s)) ^ 2 +
        (d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos h1u), abs_of_nonneg hterm3_nn]
        gcongr; exact abs_add_le _ _
    _ ≤ (2 * (1 - Real.exp (-2 * s)) * (‖y - Real.exp (-s) • x‖ * (Real.exp (-s) * ‖x‖)) +
          2 * ‖y - Real.exp (-s) • x‖ ^ 2 * Real.exp (-2 * s)) / (1 - Real.exp (-2 * s)) ^ 2 +
        (d : ℝ) * Real.exp (-2 * s) / (1 - Real.exp (-2 * s)) := by
        rw [abs_of_nonneg hterm2_nn]; gcongr
    _ = _ := by field_simp [h1u.ne']

private lemma tendsto_kernelOmega_atTop {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (kernelOmega d x y) atTop (𝓝 (Real.exp (-‖y‖ ^ 2))) := by
  have hexp1 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hv : Tendsto (fun s : ℝ ↦ y - Real.exp (-s) • x) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.sub (hexp1.smul_const x)
  have h1u : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp2
  have hdiv : Tendsto (fun s : ℝ ↦ -‖y - Real.exp (-s) • x‖ ^ 2 / (1 - Real.exp (-2 * s)))
      atTop (𝓝 (-‖y‖ ^ 2)) := by
    have h0 := (hv.norm.pow 2).neg.div h1u one_ne_zero
    rw [div_one] at h0
    exact h0.congr (fun _ ↦ rfl)
  have hnum := Real.continuous_exp.continuousAt.tendsto.comp hdiv
  have hden : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) ^ ((d : ℝ) / 2)) atTop (𝓝 1) := by
    simpa using h1u.rpow_const (Or.inl one_ne_zero)
  have htot := hnum.div hden one_ne_zero
  rw [div_one] at htot
  exact htot

private lemma integrableOn_kernel_Ioo_split {f : ℝ → ℝ} {u₀ : ℝ} (C₁ C₂ : ℝ) (hu₀ : 0 < u₀)
    (hu₀_lt1 : u₀ < 1) {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf_cont : ContinuousOn f (Set.Ioo 0 1)) (hf_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f u)
    (h1 : ∀ u ∈ Set.Ioo (0 : ℝ) u₀, f u ≤ C₁)
    (h2 : ∀ u ∈ Set.Ico u₀ 1, f u ≤ C₂ * g u) :
    IntegrableOn f (Set.Ioo (0 : ℝ) 1) := by
  have hIco_sub : Set.Ico u₀ 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hu ↦ ⟨hu₀.trans_le hu.1, hu.2⟩
  rw [← Set.Ioo_union_Ico_eq_Ioo hu₀ hu₀_lt1.le]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C₁)).mono'
      ((hf_cont.mono (Set.Ioo_subset_Ioo le_rfl hu₀_lt1.le)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (hf_nn u ⟨hu.1, hu.2.trans hu₀_lt1⟩)]; exact h1 u hu
  · refine ((hg.mono_measure (Measure.restrict_mono hIco_sub le_rfl)).const_mul C₂).mono'
      ((hf_cont.mono hIco_sub).aestronglyMeasurable measurableSet_Ico) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_of_nonneg (hf_nn u (hIco_sub hu))]; exact h2 u hu

/-- Integrability of the three kernel decomposition integrands on $(0, 1)$ whenever $x \ne y$. -/
lemma integrableOn_kernelTerms_of_ne {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun u : ℝ ↦
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u))) (Set.Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun u : ℝ ↦
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))) (Set.Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun u : ℝ ↦
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u)))
      (Set.Ioo (0 : ℝ) 1) := by
  have hδ : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  let u₀ : ℝ := min (1 / 2) (‖y - x‖ / (2 * (‖x‖ + 1)))
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (by positivity)
  have hu₀_le_half : u₀ ≤ 1 / 2 := min_le_left _ _
  have hu₀_lt1 : u₀ < 1 := lt_of_le_of_lt hu₀_le_half (by norm_num)
  have hnorm_lo : ∀ u ∈ Set.Ioo (0 : ℝ) u₀, ‖y - x‖ / 2 ≤ ‖y - Real.sqrt (1 - u) • x‖ := by
    intro u hu
    have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one]; linarith [hu.1]
    have hcoeff_nn : 0 ≤ 1 - Real.sqrt (1 - u) := by linarith
    have hcoeff_le_u : 1 - Real.sqrt (1 - u) ≤ u := by
      have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith [hu.2])
      nlinarith [Real.sqrt_nonneg (1 - u)]
    have htri : ‖y - x‖ - (1 - Real.sqrt (1 - u)) * ‖x‖ ≤ ‖y - Real.sqrt (1 - u) • x‖ := by
      have h1 := norm_le_norm_add_norm_sub' (y - x) (y - Real.sqrt (1 - u) • x)
      have h2 : (y - x) - (y - Real.sqrt (1 - u) • x) = -(1 - Real.sqrt (1 - u)) • x := by
        rw [neg_smul, sub_smul, one_smul]; abel
      rw [h2, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hcoeff_nn] at h1; linarith
    have hu_le : u ≤ ‖y - x‖ / (2 * (‖x‖ + 1)) := hu.2.le.trans (min_le_right _ _)
    have h1 : u * ‖x‖ ≤ (‖y - x‖ / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
      mul_le_mul hu_le (by linarith [norm_nonneg x]) (norm_nonneg x) (by positivity)
    have h2 : (‖y - x‖ / (2 * (‖x‖ + 1))) * (‖x‖ + 1) = ‖y - x‖ / 2 := by
      field_simp [show (0 : ℝ) < ‖x‖ + 1 by positivity]
    nlinarith [norm_nonneg x]
  have hnorm_hi : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖y - Real.sqrt (1 - u) • x‖ ≤ ‖y‖ + ‖x‖ := fun u hu ↦ by
    have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one]; linarith [hu.1]
    have hsqrt_eq : ‖Real.sqrt (1 - u) • x‖ = Real.sqrt (1 - u) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖y - Real.sqrt (1 - u) • x‖ ≤ ‖y‖ + ‖Real.sqrt (1 - u) • x‖ := norm_sub_le _ _
      _ = ‖y‖ + Real.sqrt (1 - u) * ‖x‖ := by rw [hsqrt_eq]
      _ ≤ ‖y‖ + 1 * ‖x‖ := by gcongr
      _ = ‖y‖ + ‖x‖ := by ring
  let c₀ : ℝ := (‖y - x‖ / 2) ^ 2
  have hc₀ : 0 < c₀ := sq_pos_of_pos (half_pos hδ)
  obtain ⟨K₁, hK₁, hdec₁⟩ := exp_neg_div_mul_rpow_inv_le (k := (d : ℝ) / 2 + 1) hc₀ (by positivity)
  obtain ⟨K₂, _, hdec₂⟩ := exp_neg_div_mul_rpow_inv_le (k := (d : ℝ) / 2 + 2) hc₀ (by positivity)
  have hL_le1 : ∀ u ∈ Set.Ioo (0 : ℝ) u₀, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) ≤ 1 :=
    fun u hu ↦ Real.rpow_le_one (log_sqrt_one_sub_pos hu.1 (hu.2.trans hu₀_lt1)).le
      ((neg_log_sqrt_one_sub_le hu.1.le (hu.2.le.trans hu₀_le_half)).trans
        (by linarith [hu.2.trans hu₀_lt1])) (half_pos hβ).le
  have hexp_c₀ : ∀ u ∈ Set.Ioo (0 : ℝ) u₀,
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) ≤ Real.exp (-c₀ / u) := fun u hu ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (half_pos hδ).le (hnorm_lo u hu) 2)) hu.1.le)
  have hexp1 : ∀ u : ℝ, 0 < u → Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) ≤ 1 :=
    fun u hu ↦ Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith [sq_nonneg ‖y - Real.sqrt (1 - u) • x‖]) hu.le)
  have hv_cont : Continuous (fun u : ℝ ↦ y - Real.sqrt (1 - u) • x) :=
    continuous_const.sub (((continuous_const.sub continuous_id).sqrt).smul continuous_const)
  have hL_cont := continuousOn_neg_log_sqrt_rpow (β / 2)
  have hcont_exp : ContinuousOn (fun u : ℝ ↦ Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u))
      (Set.Ioo 0 1) :=
    Real.continuous_exp.comp_continuousOn ((hv_cont.norm.pow 2).neg.continuousOn.div
      continuous_id.continuousOn fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1.ne')
  have hcont_base : ContinuousOn (fun u : ℝ ↦
      ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u)) (Set.Ioo 0 1) :=
    (hL_cont.div (continuous_id.continuousOn.rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦
        Or.inl hu.1.ne')
      fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos hu.1 _).ne').mul hcont_exp
  have hint_half_one := integrable_neg_log_sqrt_div_sqrt_one_sub hβ
  have hint_gamma := integrable_gamma_neg_log_sqrt (γ := β / 2) (by linarith)
  have hIco_sub : ∀ u ∈ Set.Ico u₀ 1, u ∈ Set.Ioo (0 : ℝ) 1 := fun _ hu ↦
    ⟨hu₀_pos.trans_le hu.1, hu.2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine integrableOn_kernel_Ioo_split (K₁ * ((‖y‖ + ‖x‖) * ‖x‖ * Real.sqrt 2))
      ((1 / u₀ ^ ((d : ℝ) / 2 + 1)) * ((‖y‖ + ‖x‖) * ‖x‖)) hu₀_pos hu₀_lt1 hint_half_one
      (hcont_base.mul ((hv_cont.norm.mul continuous_const).continuousOn.div
        ((continuous_const.sub continuous_id).sqrt).continuousOn
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.sqrt_pos.mpr (by linarith [hu.2])).ne'))
      (fun u hu ↦ by have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hu₀_lt1⟩
      have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub (hu.2.le.trans hu₀_le_half)
      have h1 : (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) ≤ K₁ := by
        have hL := hL_le1 u hu; have he := hexp_c₀ u hu; have := hu.1
        calc _ ≤ (1 / u ^ ((d : ℝ) / 2 + 1)) * Real.exp (-c₀ / u) := by gcongr
          _ = Real.exp (-c₀ / u) / u ^ ((d : ℝ) / 2 + 1) := by ring
          _ ≤ K₁ := hdec₁ u hu.1
      have h2 : ‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u) ≤
          (‖y‖ + ‖x‖) * ‖x‖ * Real.sqrt 2 := by
        have hnh := hnorm_hi u hu1
        calc _ ≤ (‖y‖ + ‖x‖) * ‖x‖ / (1 / Real.sqrt 2) := by gcongr
          _ = _ := by rw [one_div, div_inv_eq_mul]
      exact mul_le_mul h1 h2 (by positivity) hK₁.le
    · have hu1 := hIco_sub u hu
      have hupow : u₀ ^ ((d : ℝ) / 2 + 1) ≤ u ^ ((d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow hu₀_pos.le hu.1 (by positivity)
      have he := hexp1 u hu1.1; have hL := (log_sqrt_one_sub_pos hu1.1 hu1.2).le
      have hnh := hnorm_hi u hu1
      calc _ ≤ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u₀ ^ ((d : ℝ) / 2 + 1)) * 1 *
            ((‖y‖ + ‖x‖) * ‖x‖ / Real.sqrt (1 - u)) := by gcongr
        _ = _ := by ring
  · refine integrableOn_kernel_Ioo_split (K₂ * ((‖y‖ + ‖x‖) ^ 2 / 2))
      ((1 / u₀ ^ ((d : ℝ) / 2 + 1)) * ((‖y‖ + ‖x‖) ^ 2 / (2 * u₀))) hu₀_pos hu₀_lt1 hint_gamma
      (hcont_base.mul ((hv_cont.norm.pow 2).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ by linarith [hu.1]))
      (fun u hu ↦ by have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hu₀_lt1⟩
      have hL := hL_le1 u hu; have he := hexp_c₀ u hu; have hnh := hnorm_hi u hu1
      have hu0 : 0 < u := hu.1
      have hupow : u ^ ((d : ℝ) / 2 + 2) = u ^ ((d : ℝ) / 2 + 1) * u := by
        convert Real.rpow_add_one hu.1.ne' ((d : ℝ) / 2 + 1) using 2; ring
      calc _ ≤ (1 / u ^ ((d : ℝ) / 2 + 1)) * Real.exp (-c₀ / u) *
            ((‖y‖ + ‖x‖) ^ 2 / (2 * u)) := by gcongr
        _ = (Real.exp (-c₀ / u) / u ^ ((d : ℝ) / 2 + 2)) * ((‖y‖ + ‖x‖) ^ 2 / 2) := by
            rw [hupow]; ring
        _ ≤ K₂ * ((‖y‖ + ‖x‖) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hdec₂ u hu.1) (by positivity)
    · have hu1 := hIco_sub u hu
      have hupow : u₀ ^ ((d : ℝ) / 2 + 1) ≤ u ^ ((d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow hu₀_pos.le hu.1 (by positivity)
      have he := hexp1 u hu1.1; have hL := (log_sqrt_one_sub_pos hu1.1 hu1.2).le
      have hsq_hi : ‖y - Real.sqrt (1 - u) • x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm_hi u hu1) 2
      have h2u : 2 * u₀ ≤ 2 * u := by linarith [hu.1]
      have hu0 : 0 < u := hu1.1
      calc _ ≤ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u₀ ^ ((d : ℝ) / 2 + 1)) *
            1 * ((‖y‖ + ‖x‖) ^ 2 / (2 * u₀)) := by gcongr
        _ = _ := by ring
  · refine integrableOn_kernel_Ioo_split (K₁ * ((d : ℝ) / 2))
      ((1 / u₀ ^ ((d : ℝ) / 2)) * ((d : ℝ) / (2 * u₀))) hu₀_pos hu₀_lt1 hint_gamma
      (((hL_cont.div (continuous_id.continuousOn.rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦
            Or.inl hu.1.ne')
          fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos hu.1 _).ne').mul
        hcont_exp).mul
        (continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
          fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ by linarith [hu.1]))
      (fun u hu ↦ by have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hL := hL_le1 u hu; have he := hexp_c₀ u hu; have hu0 : 0 < u := hu.1
      have hupow : u ^ ((d : ℝ) / 2 + 1) = u ^ ((d : ℝ) / 2) * u := Real.rpow_add_one hu.1.ne' _
      calc _ ≤ (1 / u ^ ((d : ℝ) / 2)) * Real.exp (-c₀ / u) * ((d : ℝ) / (2 * u)) := by gcongr
        _ = (Real.exp (-c₀ / u) / u ^ ((d : ℝ) / 2 + 1)) * ((d : ℝ) / 2) := by rw [hupow]; ring
        _ ≤ K₁ * ((d : ℝ) / 2) := mul_le_mul_of_nonneg_right (hdec₁ u hu.1) (by positivity)
    · have hu1 := hIco_sub u hu
      have hupow : u₀ ^ ((d : ℝ) / 2) ≤ u ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow hu₀_pos.le hu.1 (by positivity)
      have he := hexp1 u hu1.1; have hL := (log_sqrt_one_sub_pos hu1.1 hu1.2).le
      have h2u : 2 * u₀ ≤ 2 * u := by linarith [hu.1]
      have hu0 : 0 < u := hu1.1
      calc _ ≤ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u₀ ^ ((d : ℝ) / 2)) *
            1 * ((d : ℝ) / (2 * u₀)) := by gcongr
        _ = _ := by ring

private lemma change_var_kernelOmegaBound {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun s : ℝ ↦ s ^ (β / 2) * kernelOmegaBound d x y s) (Set.Ioi (0 : ℝ)) ∧
      ∫ s in Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s =
        kernelTermI d β x y + 2 * kernelTermII d β x y + kernelTermIII d β x y := by
  obtain ⟨hI, hII, hIII⟩ := integrableOn_kernelTerms_of_ne hβ hxy
  let f₁ : ℝ → ℝ := fun u ↦
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
      (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u))
  let f₂ : ℝ → ℝ := fun u ↦
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
      (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))
  let f₃ : ℝ → ℝ := fun u ↦
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u))
  let G : ℝ → ℝ := fun u ↦ f₁ u + 2 * f₂ u + f₃ u
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) 1) := (hI.add (hII.const_mul 2)).add hIII
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s =
      |(2 * Real.exp (-2 * s))| • G (expChangeVar s) := by
    intro s hs; rw [Set.mem_Ioi] at hs
    have h1u : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsqrt : Real.sqrt (1 - expChangeVar s) = Real.exp (-s) := by
      rw [show 1 - expChangeVar s = Real.exp (-2 * s) by rw [expChangeVar_def]; ring,
        Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hlog : -Real.log (Real.sqrt (1 - expChangeVar s)) = s := by
      rw [hsqrt, Real.log_exp]; ring
    rw [abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _)), smul_eq_mul]
    dsimp [G, f₁, f₂, f₃, kernelOmegaBound, kernelOmega]
    rw [hlog, hsqrt]
    have hpow1 : expChangeVar s ^ ((d : ℝ) / 2 + 1) = expChangeVar s ^ ((d : ℝ) / 2) *
        expChangeVar s := Real.rpow_add_one (by rw [expChangeVar_def]; exact h1u.ne') _
    have hexp2 : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1uc : expChangeVar s = 1 - Real.exp (-2 * s) := rfl
    have hexp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hpow1, hexp2, h1uc]
    field_simp [(Real.rpow_pos_of_pos h1u _).ne', h1u.ne', (Real.exp_pos (-s)).ne']
    rw [hexp_sq, show -(2 * s) = -2 * s by ring]; ring
  have himg_int := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_expChangeVar s) injOn_expChangeVar G
  rw [image_expChangeVar_Ioi] at himg_int
  refine ⟨(himg_int.mp hG_int).congr_fun (fun s hs ↦ (hpt s hs).symm) measurableSet_Ioi, ?_⟩
  have heq_img := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_expChangeVar s) injOn_expChangeVar G
  rw [image_expChangeVar_Ioi] at heq_img
  calc ∫ s in Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s
      = ∫ s in Set.Ioi (0 : ℝ), |(2 * Real.exp (-2 * s))| • G (expChangeVar s) :=
        setIntegral_congr_fun measurableSet_Ioi hpt
    _ = ∫ u in Set.Ioo (0 : ℝ) 1, G u := heq_img.symm
    _ = kernelTermI d β x y + 2 * kernelTermII d β x y + kernelTermIII d β x y := by
        have h12 : (∫ u in Set.Ioo (0 : ℝ) 1, f₁ u + 2 * f₂ u) =
            (∫ u in Set.Ioo (0 : ℝ) 1, f₁ u) + 2 * (∫ u in Set.Ioo (0 : ℝ) 1, f₂ u) := by
          rw [integral_add hI (hII.const_mul 2), integral_const_mul]
        have hsum : (∫ u in Set.Ioo (0 : ℝ) 1, (f₁ u + 2 * f₂ u) + f₃ u) =
            (∫ u in Set.Ioo (0 : ℝ) 1, f₁ u + 2 * f₂ u) + (∫ u in Set.Ioo (0 : ℝ) 1, f₃ u) :=
          integral_add (hI.add (hII.const_mul 2)) hIII
        change (∫ u in Set.Ioo (0 : ℝ) 1, f₁ u + 2 * f₂ u + f₃ u) = _
        rw [hsum, h12, kernelTermI_def, kernelTermII_def, kernelTermIII_def]

private lemma lintegral_Ioo_rpow_sub_one {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ (β / 2 - 1)) =
      ENNReal.ofReal ((2 / β) * s ^ (β / 2)) := by
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1)) (Set.Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := β / 2 - 1) (by linarith))
  have heq_int : ∫ t in Set.Ioo (0 : ℝ) s, t ^ (β / 2 - 1) = (2 / β) * s ^ (β / 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show β / 2 - 1 + 1 = β / 2 by ring]
    field_simp [hβ.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_ioc.mono_set Set.Ioo_subset_Ioc_self)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _), heq_int]

/-- Nonnegativity of `kernelTermI`, `kernelTermII`, and `kernelTermIII`. -/
lemma kernelTerms_nonneg {d : ℕ} {β : ℝ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelTermI d β x y ∧ 0 ≤ kernelTermII d β x y ∧ 0 ≤ kernelTermIII d β x y := by
  refine ⟨?_, ?_, ?_⟩ <;> refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  · have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity
  · have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity
  · have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le; have := hu.1; positivity

/-- **Kernel derivative / Hardy-inequality $I + II + III$ bound** (Section 2, lines 312–364):
for $d \in \mathbb{N}$, $\beta > 0$, and $x \ne y$ in $\mathbb{R}^d$,
$|N_{\beta/2}(x, y)| \le C (I + II + III)$ with
$C = 2 (\pi^{d/2}\Gamma(\beta/2))^{-1} (2 / \beta)$. -/
theorem abs_gaussianRieszKernel_le_terms (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      |gaussianRieszKernel d β x y| ≤
        C * (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y) := by
  let c₀ : ℝ := (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))⁻¹
  have hc₀_pos : 0 < c₀ := by
    have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have hgam : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
    positivity
  refine ⟨2 * (c₀ * (2 / β)), by positivity, fun x y hxy ↦ ?_⟩
  obtain ⟨hint_s, heq_s⟩ := change_var_kernelOmegaBound hβ hxy
  have h1u_ne : ∀ s ∈ Set.Ioi (0 : ℝ), 1 - Real.exp (-2 * s) ≠ 0 := fun s hs ↦
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hs]))).ne'
  have h1u_cont : Continuous (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hv_cont : Continuous (fun s : ℝ ↦ y - Real.exp (-s) • x) :=
    continuous_const.sub ((Real.continuous_exp.comp continuous_neg).smul continuous_const)
  have hom_cont : ContinuousOn (kernelOmega d x y) (Set.Ioi 0) :=
    ContinuousOn.div (Real.continuous_exp.comp_continuousOn (ContinuousOn.div
        (hv_cont.norm.pow 2).neg.continuousOn h1u_cont.continuousOn h1u_ne))
      (h1u_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (h1u_ne s hs))
      fun s hs ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by linarith [Set.mem_Ioi.mp hs]))) _).ne'
  have hcont_bound : ContinuousOn (kernelOmegaBound d x y) (Set.Ioi 0) :=
    hom_cont.mul ((ContinuousOn.add
      (ContinuousOn.div (((continuous_const.mul hv_cont.norm).mul
        (Real.continuous_exp.comp continuous_neg)).mul continuous_const).continuousOn
        h1u_cont.continuousOn h1u_ne)
      (ContinuousOn.div ((continuous_const.mul (hv_cont.norm.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
        (h1u_cont.pow 2).continuousOn (fun s hs ↦ pow_ne_zero 2 (h1u_ne s hs)))).add
      (ContinuousOn.div (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn h1u_cont.continuousOn h1u_ne))
  have hcont_deriv : ContinuousOn (kernelOmegaDeriv d x y) (Set.Ioi 0) :=
    hom_cont.mul (ContinuousOn.sub (ContinuousOn.div
      (((continuous_const.mul h1u_cont).mul (hv_cont.inner
        ((Real.continuous_exp.comp continuous_neg).smul continuous_const))).add
        ((continuous_const.mul (hv_cont.norm.pow 2)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
      (h1u_cont.pow 2).continuousOn (fun s hs ↦ pow_ne_zero 2 (h1u_ne s hs)))
      (ContinuousOn.div (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn h1u_cont.continuousOn h1u_ne))
  have hbound_nn : ∀ s : ℝ, 0 < s → 0 ≤ kernelOmegaBound d x y s := fun s hs ↦ by
    have h1u : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    dsimp [kernelOmegaBound, kernelOmega]; positivity
  have hint_tail : ∀ t : ℝ, 0 < t → IntegrableOn (kernelOmegaBound d x y) (Set.Ioi t) := by
    intro t ht
    refine (hint_s.mono_set (Set.Ioi_subset_Ioi ht.le)).const_mul (t ^ (-(β / 2))) |>.mono'
      ((hcont_bound.mono (Set.Ioi_subset_Ioi ht.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (hbound_nn s (ht.trans hs))]
    have hts : t ^ (β / 2) ≤ s ^ (β / 2) := Real.rpow_le_rpow ht.le hs.le (by positivity)
    calc kernelOmegaBound d x y s
        = t ^ (-(β / 2)) * (t ^ (β / 2) * kernelOmegaBound d x y s) := by
          rw [← mul_assoc, Real.rpow_neg ht.le,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul]
      _ ≤ t ^ (-(β / 2)) * (s ^ (β / 2) * kernelOmegaBound d x y s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hts (hbound_nn s (ht.trans hs)))
            (Real.rpow_nonneg ht.le _)
  have hftc : ∀ t : ℝ, 0 < t → |kernelOmega d x y t - Real.exp (-‖y‖ ^ 2)| ≤
      ∫ s in Set.Ioi t, kernelOmegaBound d x y s := by
    intro t ht; have hint_t := hint_tail t ht
    have hint_deriv : IntegrableOn (kernelOmegaDeriv d x y) (Set.Ioi t) := by
      refine hint_t.mono'
        ((hcont_deriv.mono (Set.Ioi_subset_Ioi ht.le)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs]; exact abs_kernelOmegaDeriv_le (ht.trans hs)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s hs ↦ hasDerivAt_kernelOmega (ht.trans_le hs)) hint_deriv
      (tendsto_kernelOmega_atTop x y)
    rw [show kernelOmega d x y t - Real.exp (-‖y‖ ^ 2) =
      -∫ s in Set.Ioi t, kernelOmegaDeriv d x y s by linarith, abs_neg]
    calc |∫ s in Set.Ioi t, kernelOmegaDeriv d x y s|
        ≤ ∫ s in Set.Ioi t, |kernelOmegaDeriv d x y s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioi t, kernelOmegaBound d x y s := setIntegral_mono_on hint_deriv.abs
          hint_t measurableSet_Ioi fun s hs ↦ abs_kernelOmegaDeriv_le (ht.trans hs)
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ({q : ℝ × ℝ | q.1 < q.2}.indicator
    (fun q ↦ ENNReal.ofReal (q.1 ^ (β / 2 - 1) * kernelOmegaBound d x y q.2)) p)
  have hF_meas : AEMeasurable F (μ₀.prod μ₀) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_fst.measurable.pow_const _).aemeasurable.mul
        ((hcont_bound.aestronglyMeasurable measurableSet_Ioi).comp_snd).aemeasurable)).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have htonelli := lintegral_lintegral_swap (f := fun t s ↦ F (t, s)) hF_meas
  have hrhs_tonelli : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F (t, s)) =
      ENNReal.ofReal
        ((2 / β) * ∫ s in Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s) := by
    have hinner_s : ∀ s ∈ Set.Ioi (0 : ℝ), (∫⁻ t in Set.Ioi (0 : ℝ), F (t, s)) =
        ENNReal.ofReal ((2 / β) * (s ^ (β / 2) * kernelOmegaBound d x y s)) := by
      intro s hs; rw [Set.mem_Ioi] at hs
      have hrew : (∫⁻ t in Set.Ioi (0 : ℝ), F (t, s)) =
          ENNReal.ofReal (kernelOmegaBound d x y s) *
            ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ (β / 2 - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        conv_rhs =>
          rw [show Set.Ioo (0 : ℝ) s = Set.Ioi 0 ∩ Set.Iio s from rfl,
            Set.inter_comm, ← setLIntegral_indicator measurableSet_Iio]
        refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
        by_cases hts : t < s
        · simp [F, hts, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_comm]
        · simp [F, hts]
      rw [hrew, lintegral_Ioo_rpow_sub_one hβ hs, ← ENNReal.ofReal_mul (hbound_nn s hs)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s,
      ← ofReal_integral_eq_lintegral_ofReal (hint_s.const_mul (2 / β))
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hs).le _)
            (hbound_nn s hs))), integral_const_mul]
  have hlhs_tonelli : (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (β / 2 - 1) * ∫ s in Set.Ioi t, kernelOmegaBound d x y s)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), F (t, s) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; rw [Set.mem_Ioi] at ht
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ofReal_integral_eq_lintegral_ofReal (hint_tail t ht)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hbound_nn s (ht.trans hs)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs =>
      rw [show Set.Ioi t = Set.Ioi 0 ∩ Set.Ioi t from
          (Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ht.le)).symm,
        Set.inter_comm, ← setLIntegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_)
    by_cases hts : t < s
    · simp [F, hts, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    · simp [F, hts]
  let G_maj : ℝ → ℝ := fun t ↦ t ^ (β / 2 - 1) * ∫ s in Set.Ioi t, kernelOmegaBound d x y s
  have hG_maj_meas : AEStronglyMeasurable G_maj μ₀ := by
    have hprod_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        {r : ℝ × ℝ | r.1 < r.2}.indicator (fun r ↦ kernelOmegaBound d x y r.2) q) (μ₀.prod μ₀) :=
      ((hcont_bound.aestronglyMeasurable measurableSet_Ioi).comp_snd).indicator
        (isOpen_lt continuous_fst continuous_snd).measurableSet
    refine (((continuous_id.measurable.pow_const (β / 2 - 1)).aestronglyMeasurable).mul
      hprod_meas.integral_prod_right').congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    dsimp only [Pi.mul_apply, id_eq, G_maj]; congr 1
    have hrew : (fun s : ℝ ↦
        {r : ℝ × ℝ | r.1 < r.2}.indicator (fun r ↦ kernelOmegaBound d x y r.2) (t, s)) =
        (Set.Ioi t).indicator (kernelOmegaBound d x y) := by
      ext s
      by_cases hts : t < s
      · rw [Set.indicator_of_mem (show (t, s) ∈ {r : ℝ × ℝ | r.1 < r.2} from hts),
          Set.indicator_of_mem hts]
      · rw [Set.indicator_of_notMem (show (t, s) ∉ {r : ℝ × ℝ | r.1 < r.2} from hts),
          Set.indicator_of_notMem hts]
    rw [hrew, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le)]
  have hG_maj_nn : ∀ᵐ t ∂μ₀, 0 ≤ G_maj t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hbound_nn s (ht.trans hs))
  have hG_maj_lint_eq : (∫⁻ t, ENNReal.ofReal (G_maj t) ∂μ₀) = ENNReal.ofReal
      ((2 / β) * ∫ s in Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s) :=
    hlhs_tonelli.trans (htonelli.trans hrhs_tonelli)
  have hG_maj_int : Integrable G_maj μ₀ := ⟨hG_maj_meas, by
    rw [HasFiniteIntegral, lt_top_iff_ne_top,
      lintegral_congr_ae (hG_maj_nn.mono fun t ht ↦ Real.eNorm_eq_ofReal ht), hG_maj_lint_eq]
    exact ENNReal.ofReal_ne_top⟩
  have hG_maj_eq : (∫ t, G_maj t ∂μ₀) =
      (2 / β) * ∫ s in Set.Ioi (0 : ℝ), s ^ (β / 2) * kernelOmegaBound d x y s := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hG_maj_int hG_maj_nn
    rw [hG_maj_lint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hG_maj_nn)
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (hbound_nn s hs)))).mp h1
  let K_int : ℝ → ℝ := fun t ↦ t ^ (β / 2 - 1) * (kernelOmega d x y t - Real.exp (-‖y‖ ^ 2))
  have hK_int : Integrable K_int μ₀ := by
    refine hG_maj_int.mono' (((continuous_id.measurable.pow_const _).aestronglyMeasurable).mul
      ((hom_cont.aestronglyMeasurable measurableSet_Ioi).sub aestronglyMeasurable_const))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_mul_of_nonneg_left (hftc t ht) (Real.rpow_nonneg ht.le _)
  have hterms_nn := kernelTerms_nonneg (d := d) (β := β) x y
  rw [gaussianRieszKernel_def, abs_mul, abs_of_pos hc₀_pos]
  have hint_le : |∫ t in Set.Ioi (0 : ℝ), K_int t| ≤
      2 * (2 / β) * (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y) := by
    calc |∫ t in Set.Ioi (0 : ℝ), K_int t|
        ≤ ∫ t in Set.Ioi (0 : ℝ), |K_int t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), G_maj t := by
          refine integral_mono_ae hK_int.abs hG_maj_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
          dsimp only [K_int, G_maj]
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
          exact mul_le_mul_of_nonneg_left (hftc t ht) (Real.rpow_nonneg ht.le _)
      _ = (2 / β) * (kernelTermI d β x y + 2 * kernelTermII d β x y + kernelTermIII d β x y) := by
          rw [hG_maj_eq, heq_s]
      _ ≤ (2 / β) * (2 * (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hterms_nn.1, hterms_nn.2.1, hterms_nn.2.2]) (by positivity)
      _ = _ := by ring
  calc c₀ * |∫ t in Set.Ioi (0 : ℝ), K_int t|
      ≤ c₀ * (2 * (2 / β) *
          (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y)) :=
        mul_le_mul_of_nonneg_left hint_le hc₀_pos.le
    _ = 2 * (c₀ * (2 / β)) *
          (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y) := by ring

end KernelDecomposition

end Papers.arxiv_2208_11864
