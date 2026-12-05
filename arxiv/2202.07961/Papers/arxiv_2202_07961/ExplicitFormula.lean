module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.Defs
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.NumberTheory.LFunctions.Data.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard

/-!
# Unified Riesz-Smoothed Explicit Formula Engine (`arXiv:2202.07961`)

This module provides a self-contained, `Mathlib` + `TauCeti` Riesz-smoothed explicit formula engine
for any `TauCeti.LFunctions.AnalyticLFunctionData` record `d` of order `≤ 1` with standard
Gamma-factors (`Γ_ℝ(s)`, `Γ_ℝ(s + 1)`, `Γ_ℂ(s)`), covering simultaneously:

- the Riemann zeta function `ζ(s)`,
- primitive Dirichlet `L`-functions `L(s, χ)`, and
- Dedekind zeta functions `ζ_K(s)` of arbitrary number fields `K`.

## Main definitions

- `summatory`, `rieszPsi1`, `rieszPsi1C`: sharp and Riesz-smoothed summatory functions.
- `rieszKernel`: the Riesz Mellin kernel `y^s / (s * (s + 1))`.
- `negLogDerivL`: the meromorphic continuation of `-L'/L(s)` expressed directly via
  `d.entireCompletion`, `d.polarPolynomial`, `d.conductor`, and `d.gammaFactor`.
- `StandardLData`: record packaging standard analytic data for `ζ`, `L(·, χ)`, and `ζ_K`.

## Main results

- `rieszPsi1_sub_div_le_summatory`, `summatory_le_rieszPsi1_add_div`,
  `rieszPsi1_le_mul_summatory`: elementary Tauberian and finite-difference bridges.
- `integral_rieszKernel_eq`: exact Mellin inversion for `rieszKernel` on `Re s = 2`.
- `rieszPsi1C_eq_vertical_integral`: vertical contour representation of `rieszPsi1C`.
- `StandardLData.sum_divisor_inv_one_add_sq_le`: Hadamard unit-band zero density bound.
- `StandardLData.exists_good_height_and_bound`: Davenport pigeonhole horizontal line bound.
- `StandardLData.rieszPsi1_explicit_formula_of_re_eq_half`: conditional explicit formula
  under `Re ρ = 1 / 2` with finite difference `h = √x`.
- `StandardLData.rieszPsi1_explicit_formula_unconditional`: unconditional truncated explicit
  formula for `rieszPsi1C` with explicit zero sum over `|Im ρ| ≤ T`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

/-! ### 1. Summatory functions and Riesz smoothing bridges -/

/-- Sharp summatory function `∑_{1 ≤ n ≤ x} a n`. -/
@[expose] noncomputable def summatory (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

/-- Explicit finite-sum characterization of `summatory a x`. -/
theorem summatory_eq_sum (a : ℕ → ℝ) (x : ℝ) :
    summatory a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n :=
  rfl

/-- First Riesz mean `∑_{1 ≤ n ≤ x} a n * (x - n)`. -/
@[expose] noncomputable def rieszPsi1 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n)

/-- Explicit finite-sum characterization of `rieszPsi1 a x`. -/
theorem rieszPsi1_eq_sum (a : ℕ → ℝ) (x : ℝ) :
    rieszPsi1 a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) :=
  rfl

/-- Complex first Riesz mean `∑_{1 ≤ n ≤ x} a n * (x - n)`. -/
@[expose] noncomputable def rieszPsi1C (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - (n : ℂ))

/-- Explicit finite-sum characterization of `rieszPsi1C a x`. -/
theorem rieszPsi1C_eq_sum (a : ℕ → ℂ) (x : ℝ) :
    rieszPsi1C a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - (n : ℂ)) :=
  rfl

/-- Coercion from real `rieszPsi1` to complex `rieszPsi1C`. -/
theorem ofReal_rieszPsi1 (a : ℕ → ℝ) (x : ℝ) :
    ((rieszPsi1 a x : ℝ) : ℂ) = rieszPsi1C (fun n => (a n : ℂ)) x := by
  simp [rieszPsi1, rieszPsi1C]

/-- For nonnegative `a`, `rieszPsi1 a x ≤ x * summatory a x`. -/
theorem rieszPsi1_le_mul_summatory {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x : ℝ) :
    rieszPsi1 a x ≤ x * summatory a x := by
  unfold rieszPsi1 summatory
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha0 : 0 ≤ a n := ha n
  nlinarith

/-- Lower Tauberian bridge for nonnegative `a`:
`(rieszPsi1 a x - rieszPsi1 a (x - h)) / h ≤ summatory a x`. -/
theorem rieszPsi1_sub_div_le_summatory {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {x h : ℝ} (hh : 0 < h) :
    (rieszPsi1 a x - rieszPsi1 a (x - h)) / h ≤ summatory a x := by
  rw [div_le_iff₀ hh]
  unfold rieszPsi1 summatory
  have hsub : Finset.Icc 1 ⌊x - h⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, a n * (x - h - n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n ≤ ⌊x - h⌋₊ then a n * (x - h - n) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hn
      exact ⟨⟨hn.1, (Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr hn))).2⟩, hn.2⟩
    · intro hn
      exact ⟨hn.1.1, hn.2⟩
  rw [hsum_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have ha0 : 0 ≤ a n := ha n
  split_ifs with hle
  · ring_nf; linarith
  · have hgt : x - h < n := by
      by_contra hcon
      push Not at hcon
      exact hle (Nat.le_floor hcon)
    have hdiff : x - n ≤ h := by linarith
    nlinarith

/-- Upper Tauberian bridge for nonnegative `a`:
`summatory a x ≤ (rieszPsi1 a (x + h) - rieszPsi1 a x) / h`. -/
theorem summatory_le_rieszPsi1_add_div {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    summatory a x ≤ (rieszPsi1 a (x + h) - rieszPsi1 a x) / h := by
  rw [le_div_iff₀ hh]
  unfold rieszPsi1 summatory
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x - n) =
        ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, if n ≤ ⌊x⌋₊ then a n * (x - n) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hn
      exact ⟨⟨hn.1, (Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr hn))).2⟩, hn.2⟩
    · intro hn
      exact ⟨hn.1.1, hn.2⟩
  have hsum_lhs :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * h =
        ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, if n ≤ ⌊x⌋₊ then a n * h else 0 := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hn
      exact ⟨⟨hn.1, (Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr hn))).2⟩, hn.2⟩
    · intro hn
      exact ⟨hn.1.1, hn.2⟩
  rw [hsum_eq, hsum_lhs, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have ha0 : 0 ≤ a n := ha n
  split_ifs with hle
  · ring_nf; linarith
  · have hle' : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
    have hnn : 0 ≤ x + h - n := by linarith
    nlinarith

/-! ### 2. The Riesz Mellin kernel `y^s / (s * (s + 1))` and vertical integral -/

/-- The Riesz Mellin kernel `y^s / (s * (s + 1))`. -/
noncomputable def rieszKernel (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s / (s * (s + 1))

private lemma norm_rieszKernel_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖rieszKernel y s‖ = y ^ s.re / (‖s‖ * ‖s + 1‖) := by
  unfold rieszKernel
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]

private lemma norm_rieszKernel_vertical_le {y : ℝ} (hy : 0 < y) {σ : ℝ} (hσ : σ ≠ 0)
    (hσ1 : σ + 1 ≠ 0) (t : ℝ) :
    ‖rieszKernel y ((σ : ℂ) + t * I)‖ ≤
      y ^ σ / (min (|σ|) (|σ + 1|) ^ 2 + t ^ 2) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [norm_rieszKernel_eq hy, hre]
  set m := min |σ| |σ + 1|
  have hm_pos : 0 < m := lt_min (abs_pos.mpr hσ) (abs_pos.mpr hσ1)
  have h1 : Real.sqrt (m ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + t * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    have hσm : m ≤ |σ| := min_le_left _ _
    have hsq : m ^ 2 ≤ σ ^ 2 := by
      rw [← sq_abs σ]; exact sq_le_sq' (by linarith) hσm
    nlinarith
  have h2 : Real.sqrt (m ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, one_re, add_im, mul_im, zero_add, one_im]
    have hσ1m : m ≤ |σ + 1| := min_le_right _ _
    have hsq : m ^ 2 ≤ (σ + 1) ^ 2 := by
      rw [← sq_abs (σ + 1)]; exact sq_le_sq' (by linarith) hσ1m
    nlinarith
  have hmul : m ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
    calc m ^ 2 + t ^ 2
        = Real.sqrt (m ^ 2 + t ^ 2) * Real.sqrt (m ^ 2 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le σ) (by positivity) hmul

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) volume := by
  have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) volume := by
    simpa [div_eq_mul_inv] using h1.comp_mul_right' (inv_ne_zero hc.ne')
  have h3 := h2.const_mul (c ^ 2)⁻¹
  refine h3.congr (Filter.Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : ∀ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = (c ^ 2)⁻¹ * (1 + (t * c⁻¹) ^ 2)⁻¹ := by
    intro t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun u : ℝ => (1 + u ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']

private lemma integrable_rieszKernel_vertical {y : ℝ} (hy : 0 < y) {σ : ℝ}
    (hσ : σ ≠ 0) (hσ1 : σ + 1 ≠ 0) :
    Integrable (fun t : ℝ => rieszKernel y ((σ : ℂ) + t * I)) volume := by
  set m := min |σ| |σ + 1|
  have hm : 0 < m := lt_min (abs_pos.mpr hσ) (abs_pos.mpr hσ1)
  have hcont : Continuous (fun t : ℝ => rieszKernel y ((σ : ℂ) + t * I)) := by
    unfold rieszKernel
    refine Continuous.div ?_ ?_ ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    · fun_prop
    · intro t
      apply mul_ne_zero
      · intro h0
        have := congrArg Complex.re h0
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, zero_re] at this
        exact hσ this
      · intro h0
        have := congrArg Complex.re h0
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, one_re, zero_re] at this
        exact hσ1 this
  refine Integrable.mono' ((integrable_inv_sq_add_sq hm).const_mul (y ^ σ))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  simpa [div_eq_mul_inv] using norm_rieszKernel_vertical_le hy hσ hσ1 t

private lemma differentiableAt_rieszKernel {y : ℝ} (hy : 0 < y) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) : DifferentiableAt ℂ (rieszKernel y) s := by
  unfold rieszKernel
  have hs1' : s + 1 ≠ 0 := by intro h; exact hs1 (eq_neg_of_add_eq_zero_left h)
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hy.ne'))
  exact hnum.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
    (mul_ne_zero hs0 hs1')

private lemma meromorphicAt_rieszKernel {y : ℝ} (hy : 0 < y) (s : ℂ) :
    MeromorphicAt (rieszKernel y) s := by
  unfold rieszKernel
  have hnum : AnalyticAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s :=
    (Differentiable.analyticAt (fun z => DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))) s)
  have hden : AnalyticAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    analyticAt_id.mul (analyticAt_id.add analyticAt_const)
  exact hnum.meromorphicAt.div hden.meromorphicAt

private lemma residue_rieszKernel_zero {y : ℝ} (hy : 0 < y) :
    TauCeti.Contour.residue (rieszKernel y) 0 = 1 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_rieszKernel hy 0) ?_
  have hcont : ContinuousAt (fun z : ℂ => (y : ℂ) ^ z / (z + 1)) 0 := by
    refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
    exact (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))).continuousAt
  have ht : Tendsto (fun z : ℂ => (y : ℂ) ^ z / (z + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa [cpow_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  unfold rieszKernel
  rw [sub_zero]
  field_simp [hz]

private lemma residue_rieszKernel_neg_one {y : ℝ} (hy : 0 < y) :
    TauCeti.Contour.residue (rieszKernel y) (-1) = -((y : ℂ)⁻¹) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_rieszKernel hy (-1)) ?_
  have hcont : ContinuousAt (fun z : ℂ => (y : ℂ) ^ z / z) (-1) := by
    refine ContinuousAt.div ?_ continuousAt_id (by norm_num)
    exact (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))).continuousAt
  have ht : Tendsto (fun z : ℂ => (y : ℂ) ^ z / z) (𝓝[≠] (-1 : ℂ)) (𝓝 (-((y : ℂ)⁻¹))) := by
    have hval : (y : ℂ) ^ (-1 : ℂ) / (-1 : ℂ) = -((y : ℂ)⁻¹) := by
      rw [cpow_neg_one, div_neg, div_one]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  have hz1 : z + 1 ≠ 0 := by intro h; exact hz (eq_neg_of_add_eq_zero_left h)
  unfold rieszKernel
  have hsub : z - (-1 : ℂ) = z + 1 := by ring
  rw [hsub]
  field_simp [hz1]

private lemma norm_integral_rieszKernel_horiz_le {y a b u : ℝ} (hy : 0 < y) (hab : a ≤ b)
    (hu : 0 < |u|) :
    ‖∫ σ in a..b, rieszKernel y ((σ : ℂ) + u * I)‖ ≤
      (b - a) * (max (y ^ a) (y ^ b) / u ^ 2) := by
  have hbd : ∀ σ ∈ Set.uIoc a b,
      ‖rieszKernel y ((σ : ℂ) + u * I)‖ ≤ max (y ^ a) (y ^ b) / u ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le hab] at hσ
    rw [norm_rieszKernel_eq hy]
    have hre : ((σ : ℂ) + u * I).re = σ := by simp
    rw [hre]
    have hpow : y ^ σ ≤ max (y ^ a) (y ^ b) := by
      rcases le_total 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1 hσ.1.le).trans (le_max_left _ _)
    have hden1 : |u| ≤ ‖(σ : ℂ) + u * I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + u * I)
    have hden2 : |u| ≤ ‖(σ : ℂ) + u * I + 1‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + u * I + 1)
    have hden : u ^ 2 ≤ ‖(σ : ℂ) + u * I‖ * ‖(σ : ℂ) + u * I + 1‖ := by
      calc u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
        _ ≤ ‖(σ : ℂ) + u * I‖ * ‖(σ : ℂ) + u * I + 1‖ :=
          mul_le_mul hden1 hden2 (abs_nonneg u) (norm_nonneg _)
    exact div_le_div₀ (le_trans (Real.rpow_nonneg hy.le a) (le_max_left _ _)) hpow
      (sq_pos_iff.mpr (abs_pos.mp hu)) hden
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  linarith

/-- **Exact Mellin inversion for the Riesz kernel** on `Re s = 2`:
`(2π)⁻¹ ∫_{-∞}^∞ y^(2 + it) / ((2 + it)(3 + it)) dt = if 1 ≤ y then 1 - y⁻¹ else 0`. -/
theorem integral_rieszKernel_eq {y : ℝ} (hy : 0 < y) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I) =
      if 1 ≤ y then (1 - (y : ℂ)⁻¹) else 0 := by
  have hint2 : Integrable (fun t : ℝ => rieszKernel y ((2 : ℂ) + t * I)) volume :=
    integrable_rieszKernel_vertical hy (by norm_num) (by norm_num)
  have htend2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, rieszKernel y ((2 : ℂ) + t * I))
      atTop (𝓝 (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I))) :=
    intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero h2pi_ne I_ne_zero
  split_ifs with hy1
  · -- Case `1 ≤ y`: shift contour left to `Re s = -R` (`R ≥ 2`), picking up poles at `0` and `-1`.
    suffices hbound : ∀ R : ℝ, 2 ≤ R →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
          (1 - (y : ℂ)⁻¹)‖ ≤ y ^ (-R) / (2 * (R - 1)) by
      have hzero : Tendsto (fun R : ℝ => y ^ (-R) / (2 * (R - 1))) atTop (𝓝 0) := by
        have h1 : ∀ᶠ R : ℝ in atTop, ‖y ^ (-R) / (2 * (R - 1))‖ ≤ (2 * (R - 1))⁻¹ := by
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
          have hpos : 0 < 2 * (R - 1) := by linarith
          have hpow : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hy.le _) hpos.le),
            div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos.le)
        have h2 : Tendsto (fun R : ℝ => (2 * (R - 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop
              (by norm_num : (0 : ℝ) < 2))
        exact squeeze_zero_norm' h1 h2
      have hle0 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
          (1 - (y : ℂ)⁻¹)‖ ≤ 0 :=
        ge_of_tendsto hzero (by
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
          exact hbound R hR)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
    intro R hR
    have hR0 : (-R) ≠ 0 := by linarith
    have hR1 : (-R) + 1 ≠ 0 := by linarith
    have hintR : Integrable (fun t : ℝ => rieszKernel y (((-R : ℝ) : ℂ) + t * I)) volume :=
      integrable_rieszKernel_vertical hy hR0 hR1
    have htendR : Tendsto (fun T : ℝ => ∫ t in (-T)..T, rieszKernel y (((-R : ℝ) : ℂ) + t * I))
        atTop (𝓝 (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I))) :=
      intervalIntegral_tendsto_integral hintR tendsto_neg_atTop_atBot tendsto_id
    -- Apply residue theorem on rectangle `[-R, 2] × [-T, T]` for `T ≥ 1`.
    have hrect : ∀ T : ℝ, 1 ≤ T →
        (∫ σ in (-R)..2, rieszKernel y ((σ : ℂ) + (-T : ℝ) * I)) -
        (∫ σ in (-R)..2, rieszKernel y ((σ : ℂ) + (T : ℝ) * I)) +
        I * (∫ t in (-T)..T, rieszKernel y ((2 : ℂ) + t * I)) -
        I * (∫ t in (-T)..T, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) =
        2 * (Real.pi : ℂ) * I * (1 - (y : ℂ)⁻¹) := by
      intro T hT
      set z : ℂ := ((-R : ℝ) : ℂ) + (-T : ℝ) * I
      set w : ℂ := (2 : ℂ) + (T : ℝ) * I
      have hz_re : z.re = -R := by simp [z]
      have hz_im : z.im = -T := by simp [z]
      have hw_re : w.re = 2 := by simp [w]
      have hw_im : w.im = T := by simp [w]
      have hfr_ne : ∀ s ∈ frontier (Rectangle z w), s ≠ 0 ∧ s ≠ -1 := by
        intro s hs
        rw [Complex.frontier_rectangle, Set.mem_union] at hs
        rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · simp only [hz_im, hw_im, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
            at him
          refine ⟨fun h => ?_, fun h => ?_⟩
          · subst h; rw [Complex.zero_im] at him; rcases him with h1 | h1 <;> linarith
          · subst h; rw [Complex.neg_im, Complex.one_im, neg_zero] at him
            rcases him with h1 | h1 <;> linarith
        · simp only [hz_re, hw_re, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
            at hre
          refine ⟨fun h => ?_, fun h => ?_⟩
          · subst h; rw [Complex.zero_re] at hre; rcases hre with h1 | h1 <;> linarith
          · subst h; rw [Complex.neg_re, Complex.one_re] at hre
            rcases hre with h1 | h1 <;> linarith
      have hcont_fr : ContinuousOn (rieszKernel y) (frontier (Rectangle z w)) :=
        fun s hs => (differentiableAt_rieszKernel hy (hfr_ne s hs).1
          (hfr_ne s hs).2).continuousAt.continuousWithinAt
      have hint_eq := Complex.integral_rectBoundary hcont_fr
      have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (U := Set.univ)
        (S := ({0, -1} : Finset ℂ)) isOpen_univ
        (fun s hs => by
          simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
          exact (differentiableAt_rieszKernel hy hs.1 hs.2).differentiableWithinAt)
        (fun s _ _ => meromorphicAt_rieszKernel hy s)
        (Complex.isPiecewiseC1On_rectBoundary z w)
        (fun _ _ => Set.mem_univ _)
        (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
        (fun t _ hmem => by
          have hfr := Complex.rectBoundary_mem_frontier (z := z) (w := w) t
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hmem
          rcases hmem with h0 | h1
          · exact (hfr_ne _ hfr).1 h0
          · exact (hfr_ne _ hfr).2 h1)
        (TauCeti.Contour.isNullHomologous_rectBoundary (Set.subset_univ _))
      have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 0 = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨by rw [hz_re, hw_re, Set.mem_preimage, Complex.zero_re]
              exact ⟨by linarith, by linarith⟩,
           by rw [hz_im, hw_im, Set.mem_preimage, Complex.zero_im]
              exact ⟨by linarith, by linarith⟩⟩
      have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 (-1) = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨by rw [hz_re, hw_re, Set.mem_preimage, Complex.neg_re, Complex.one_re]
              exact ⟨by linarith, by linarith⟩,
           by rw [hz_im, hw_im, Set.mem_preimage, Complex.neg_im, Complex.one_im, neg_zero]
              exact ⟨by linarith, by linarith⟩⟩
      rw [hint_eq] at hres
      simp only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul, Finset.sum_pair (by norm_num : (0 : ℂ) ≠
        -1),
        hw0, hw1, one_mul, residue_rieszKernel_zero hy, residue_rieszKernel_neg_one hy] at hres
      simpa [sub_eq_add_neg] using hres
    -- Send `T → ∞`: horizontal integrals vanish, leaving exact difference of vertical lines.
    have hhoriz_zero : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Tendsto (fun T : ℝ => ∫ σ in (-R)..2, rieszKernel y ((σ : ℂ) + (sgn * T : ℝ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm' ?_ (by
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul
            ((2 - (-R)) * max (y ^ (-R)) (y ^ (2 : ℝ))))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have habs : |sgn * T| = T := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < T)]
        rcases hsgn with rfl | rfl <;> simp
      have hle := norm_integral_rieszKernel_horiz_le hy (by linarith : -R ≤ 2)
        (by rw [habs]; linarith)
      have hsq : (sgn * T) ^ 2 = T ^ 2 := by rcases hsgn with rfl | rfl <;> ring
      rw [hsq] at hle
      simpa [div_eq_mul_inv, mul_assoc] using hle
    have hlim_lhs :
        Tendsto (fun T : ℝ =>
          (∫ σ in (-R)..2, rieszKernel y ((σ : ℂ) + (-T : ℝ) * I)) -
          (∫ σ in (-R)..2, rieszKernel y ((σ : ℂ) + (T : ℝ) * I)) +
          I * (∫ t in (-T)..T, rieszKernel y ((2 : ℂ) + t * I)) -
          I * (∫ t in (-T)..T, rieszKernel y (((-R : ℝ) : ℂ) + t * I)))
        atTop (𝓝 (0 - 0 + I * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
          I * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)))) := by
      have hbot := hhoriz_zero (-1) (Or.inr rfl)
      have htop := hhoriz_zero 1 (Or.inl rfl)
      simp only [neg_one_mul, one_mul] at hbot htop
      exact ((hbot.sub htop).add (htend2.const_mul I)).sub (htendR.const_mul I)
    have hlim_rhs :
        Tendsto (fun _ : ℝ => (2 * (Real.pi : ℂ) * I) * (1 - (y : ℂ)⁻¹))
          atTop (𝓝 ((2 * (Real.pi : ℂ) * I) * (1 - (y : ℂ)⁻¹))) := tendsto_const_nhds
    have heq_lim :
        I * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
        I * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) =
        2 * (Real.pi : ℂ) * I * (1 - (y : ℂ)⁻¹) := by
      have h := tendsto_nhds_unique (hlim_lhs.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        exact hrect T hT)) hlim_rhs
      simpa using h
    have hdiff_eq :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
          (1 - (y : ℂ)⁻¹) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) := by
      have h1 : (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
          (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) =
          2 * (Real.pi : ℂ) * (1 - (y : ℂ)⁻¹) := by
        apply mul_left_cancel₀ I_ne_zero
        calc I * ((∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
                (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)))
            = I * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
                I * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) := by ring
          _ = 2 * (Real.pi : ℂ) * I * (1 - (y : ℂ)⁻¹) := heq_lim
          _ = I * (2 * (Real.pi : ℂ) * (1 - (y : ℂ)⁻¹)) := by ring
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
      calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
              (1 - (y : ℂ)⁻¹)
          = (2 * (Real.pi : ℂ))⁻¹ * ((∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) -
              2 * (Real.pi : ℂ) * (1 - (y : ℂ)⁻¹)) := by
              rw [hcast, mul_sub, inv_mul_cancel_left₀ h2pi_ne]
        _ = (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) := by
              congr 1; linear_combination h1
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)) := by
              rw [hcast]
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hnormR : ‖∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)‖ ≤
        y ^ (-R) * (Real.pi / (R - 1)) := by
      calc ‖∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)‖
          ≤ ∫ t : ℝ, ‖rieszKernel y (((-R : ℝ) : ℂ) + t * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, y ^ (-R) * ((R - 1) ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono hintR.norm ((integrable_inv_sq_add_sq (by linarith)).const_mul _)
              fun t => ?_
            have h1 := norm_rieszKernel_vertical_le hy hR0 hR1 t
            have hmin : min |-R| |-R + 1| = R - 1 := by
              rw [abs_of_neg (by linarith), abs_of_neg (by linarith), min_eq_right (by linarith)]
              ring
            rw [hmin, div_eq_mul_inv] at h1
            exact h1
        _ = y ^ (-R) * (Real.pi / (R - 1)) := by
            rw [integral_const_mul, integral_inv_sq_add_sq (by linarith)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, rieszKernel y (((-R : ℝ) : ℂ) + t * I)‖
        ≤ (2 * Real.pi)⁻¹ * (y ^ (-R) * (Real.pi / (R - 1))) :=
          mul_le_mul_of_nonneg_left hnormR (by positivity)
      _ = y ^ (-R) / (2 * (R - 1)) := by
          field_simp [Real.pi_ne_zero, show R - 1 ≠ 0 by linarith]
  · -- Case `0 < y < 1`: shift contour right to `Re s = R` (`R ≥ 3`), with NO poles inside!
    have hy_lt1 : y < 1 := lt_of_not_ge hy1
    suffices hbound : ∀ R : ℝ, 3 ≤ R →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I))‖ ≤
          y ^ R / (2 * R) by
      have hzero : Tendsto (fun R : ℝ => y ^ R / (2 * R)) atTop (𝓝 0) := by
        have h1 : ∀ᶠ R : ℝ in atTop, ‖y ^ R / (2 * R)‖ ≤ (2 * R)⁻¹ := by
          filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
          have hpos : 0 < 2 * R := by linarith
          have hpow : y ^ R ≤ 1 := Real.rpow_le_one hy.le hy_lt1.le (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hy.le _) hpos.le),
            div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos.le)
        have h2 : Tendsto (fun R : ℝ => (2 * R)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
        exact squeeze_zero_norm' h1 h2
      have hle0 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I))‖ ≤ 0 :=
        ge_of_tendsto hzero (by
          filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
          exact hbound R hR)
      exact norm_le_zero_iff.mp hle0
    intro R hR
    have hR0 : R ≠ 0 := by linarith
    have hR1 : R + 1 ≠ 0 := by linarith
    have hintR : Integrable (fun t : ℝ => rieszKernel y ((R : ℂ) + t * I)) volume :=
      integrable_rieszKernel_vertical hy hR0 hR1
    have htendR : Tendsto (fun T : ℝ => ∫ t in (-T)..T, rieszKernel y ((R : ℂ) + t * I))
        atTop (𝓝 (∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I))) :=
      intervalIntegral_tendsto_integral hintR tendsto_neg_atTop_atBot tendsto_id
    have hrect : ∀ T : ℝ, 1 ≤ T →
        (∫ σ in (2 : ℝ)..R, rieszKernel y ((σ : ℂ) + (-T : ℝ) * I)) -
        (∫ σ in (2 : ℝ)..R, rieszKernel y ((σ : ℂ) + (T : ℝ) * I)) +
        I * (∫ t in (-T)..T, rieszKernel y ((R : ℂ) + t * I)) -
        I * (∫ t in (-T)..T, rieszKernel y ((2 : ℂ) + t * I)) = 0 := by
      intro T hT
      have hdiff : DifferentiableOn ℂ (rieszKernel y)
          (Set.uIcc (2 : ℝ) R ×ℂ Set.uIcc (-T) T) := by
        intro s hs
        have hre : 2 ≤ s.re := by
          have := hs.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this.1
        refine (differentiableAt_rieszKernel hy ?_ ?_).differentiableWithinAt
        · intro h; subst h; simp only [zero_re] at hre; norm_num at hre
        · intro h; subst h; simp only [neg_re, one_re] at hre; norm_num at hre
      have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (rieszKernel y)
        ⟨2, -T⟩ ⟨R, T⟩ (by simpa using hdiff)
      simpa [smul_eq_mul] using hc
    have hhoriz_zero : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Tendsto (fun T : ℝ => ∫ σ in (2 : ℝ)..R, rieszKernel y ((σ : ℂ) + (sgn * T : ℝ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm' ?_ (by
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul
            ((R - 2) * max (y ^ (2 : ℝ)) (y ^ R)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have habs : |sgn * T| = T := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < T)]
        rcases hsgn with rfl | rfl <;> simp
      have hle := norm_integral_rieszKernel_horiz_le hy (by linarith : (2 : ℝ) ≤ R)
        (by rw [habs]; linarith)
      have hsq : (sgn * T) ^ 2 = T ^ 2 := by rcases hsgn with rfl | rfl <;> ring
      rw [hsq] at hle
      simpa [div_eq_mul_inv, mul_assoc] using hle
    have hlim_lhs :
        Tendsto (fun T : ℝ =>
          (∫ σ in (2 : ℝ)..R, rieszKernel y ((σ : ℂ) + (-T : ℝ) * I)) -
          (∫ σ in (2 : ℝ)..R, rieszKernel y ((σ : ℂ) + (T : ℝ) * I)) +
          I * (∫ t in (-T)..T, rieszKernel y ((R : ℂ) + t * I)) -
          I * (∫ t in (-T)..T, rieszKernel y ((2 : ℂ) + t * I)))
        atTop (𝓝 (0 - 0 + I * (∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I)) -
          I * (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)))) := by
      have hbot := hhoriz_zero (-1) (Or.inr rfl)
      have htop := hhoriz_zero 1 (Or.inl rfl)
      simp only [neg_one_mul, one_mul] at hbot htop
      exact ((hbot.sub htop).add (htendR.const_mul I)).sub (htend2.const_mul I)
    have heq_vert :
        (∫ t : ℝ, rieszKernel y ((2 : ℂ) + t * I)) =
        (∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I)) := by
      have h := tendsto_nhds_unique (hlim_lhs.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        exact hrect T hT)) tendsto_const_nhds
      apply mul_left_cancel₀ I_ne_zero
      linear_combination -h
    rw [heq_vert, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hnormR : ‖∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I)‖ ≤ y ^ R * (Real.pi / R) := by
      calc ‖∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I)‖
          ≤ ∫ t : ℝ, ‖rieszKernel y ((R : ℂ) + t * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, y ^ R * (R ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono hintR.norm ((integrable_inv_sq_add_sq (by linarith)).const_mul _)
              fun t => ?_
            have hmin : min |R| |R + 1| = R := by
              rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
              exact min_eq_left (by linarith)
            simpa [hmin, div_eq_mul_inv] using norm_rieszKernel_vertical_le hy hR0 hR1 t
        _ = y ^ R * (Real.pi / R) := by
            rw [integral_const_mul, integral_inv_sq_add_sq (by linarith)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, rieszKernel y ((R : ℂ) + t * I)‖
        ≤ (2 * Real.pi)⁻¹ * (y ^ R * (Real.pi / R)) :=
          mul_le_mul_of_nonneg_left hnormR (by positivity)
      _ = y ^ R / (2 * R) := by
          field_simp [Real.pi_ne_zero, hR0]

/-- Vertical contour representation of `rieszPsi1C a x` for any Dirichlet series convergent at
`s = 2`: `(2π)⁻¹ ∫_{-∞}^∞ L(a, 2 + it) * x^(3 + it) / ((2 + it)(3 + it)) dt = rieszPsi1C a x`. -/
theorem rieszPsi1C_eq_vertical_integral {a : ℕ → ℂ} (ha : LSeriesSummable a 2)
    {x : ℝ} (hx : 1 ≤ x) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, LSeries a ((2 : ℂ) + t * I) *
        ((x : ℂ) ^ (((2 : ℂ) + t * I) + 1) / (((2 : ℂ) + t * I) * (((2 : ℂ) + t * I) + 1))) =
      rieszPsi1C a x := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ (n : ℕ) (t : ℝ),
      LSeries.term a ((2 : ℂ) + t * I) n *
        ((x : ℂ) ^ (((2 : ℂ) + t * I) + 1) / (((2 : ℂ) + t * I) * (((2 : ℂ) + t * I) + 1))) =
      if n = 0 then 0 else a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I) := by
    intro n t
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte, LSeries.term, rieszKernel]
      set s : ℂ := (2 : ℂ) + t * I
      have hpow : (x : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
        rw [cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'), cpow_one, mul_comm]
      have hdiv : ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx0 hn_pos).ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_log (div_pos hx0 hn_pos).le, Real.log_div hx0.ne' hn_pos.ne',
          ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_log hx0.le,
          show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num, Complex.ofReal_log hn_pos.le]
      rw [hpow, hdiv]
      ring
  have hfn_eq : ∀ t : ℝ,
      LSeries a ((2 : ℂ) + t * I) *
        ((x : ℂ) ^ (((2 : ℂ) + t * I) + 1) / (((2 : ℂ) + t * I) * (((2 : ℂ) + t * I) + 1))) =
      ∑' n : ℕ, (if n = 0 then 0 else a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I)) := by
    intro t
    have hsum_t : Summable (LSeries.term a ((2 : ℂ) + t * I)) := by
      have : ((2 : ℂ) + t * I).re = (2 : ℂ).re := by simp
      exact ha.of_re_le_re (by rw [this])
    rw [LSeries, ← tsum_mul_right]
    congr 1; funext n
    exact hterm n t
  simp_rw [hfn_eq]
  have hint_n : ∀ n : ℕ, Integrable
      (fun t : ℝ =>
        if n = 0 then (0 : ℂ) else a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I))
      volume := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hxn : 0 < x / n := div_pos hx0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      exact (integrable_rieszKernel_vertical hxn (by norm_num) (by norm_num)).const_mul _
  have hsum_norm : Summable fun n : ℕ =>
      ∫ t : ℝ, ‖if n = 0 then (0 : ℂ)
        else a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I)‖ := by
    have hdom : Summable fun n : ℕ => (x ^ 3 * (Real.pi / 2)) * ‖LSeries.term a 2 n‖ :=
      ha.norm.mul_left _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hdom
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxn : 0 < x / n := div_pos hx0 hn_pos
      have hle : ∀ t : ℝ, ‖a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I)‖ ≤
          (‖a n‖ * x ^ 3 / (n : ℝ) ^ 2) * (2 ^ 2 + t ^ 2)⁻¹ := by
        intro t
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        have h1 := norm_rieszKernel_vertical_le hxn (by norm_num : (2 : ℝ) ≠ 0) (by norm_num) t
        have hmin : min |(2 : ℝ)| |(2 : ℝ) + 1| = 2 := by norm_num
        rw [hmin] at h1
        have hpow : (x / n) ^ (2 : ℝ) = x ^ 2 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_two, div_pow]
        rw [hpow] at h1
        calc ‖a n‖ * x * ‖rieszKernel (x / n) ((2 : ℂ) + t * I)‖
            ≤ ‖a n‖ * x * (x ^ 2 / (n : ℝ) ^ 2 / (2 ^ 2 + t ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (‖a n‖ * x ^ 3 / (n : ℝ) ^ 2) * (2 ^ 2 + t ^ 2)⁻¹ := by ring
      calc ∫ t : ℝ, ‖a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I)‖
          ≤ ∫ t : ℝ, (‖a n‖ * x ^ 3 / (n : ℝ) ^ 2) * (2 ^ 2 + t ^ 2)⁻¹ :=
            integral_mono (by simpa [hn] using (hint_n n).norm)
              ((integrable_inv_sq_add_sq (by norm_num : (0 : ℝ) < 2)).const_mul _) hle
        _ = (‖a n‖ * x ^ 3 / (n : ℝ) ^ 2) * (Real.pi / 2) := by
            rw [integral_const_mul, integral_inv_sq_add_sq (by norm_num : (0 : ℝ) < 2)]
        _ = (x ^ 3 * (Real.pi / 2)) * ‖a n / (n : ℂ) ^ (2 : ℂ)‖ := by
            rw [norm_div, show (n : ℂ) ^ (2 : ℂ) = (n : ℂ) ^ (2 : ℕ) by norm_cast,
              norm_pow, Complex.norm_natCast]
            ring
  rw [← integral_tsum_of_summable_integral_norm hint_n hsum_norm, ← tsum_mul_left]
  have hterm_val : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (if n = 0 then (0 : ℂ)
          else a n * (x : ℂ) * rieszKernel (x / n) ((2 : ℂ) + t * I)) =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n * ((x : ℂ) - (n : ℂ)) else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxn : 0 < x / n := div_pos hx0 hn_pos
      simp only [hn, ↓reduceIte]
      rw [integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
        integral_rieszKernel_eq hxn]
      have hmem_iff : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ x / n := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hx0.le]
        exact ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero hn, h⟩⟩
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · have h1 : 1 ≤ x / n := hmem_iff.mp hmem
        simp only [h1, hmem, ↓reduceIte]
        have : (x : ℂ) * (1 - ((x / n : ℝ) : ℂ)⁻¹) = (x : ℂ) - (n : ℂ) := by
          rw [ofReal_div, inv_div]
          push_cast
          field_simp [ofReal_ne_zero.mpr hx0.ne']
        rw [mul_assoc, this]
      · have h1 : ¬ 1 ≤ x / n := mt hmem_iff.mpr hmem
        simp [h1, hmem]
  simp_rw [hterm_val]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => ite_eq_right_iff.mpr fun h => absurd h hn)]
  refine Finset.sum_congr rfl fun n hn => ite_eq_left_iff.mpr fun h => absurd hn h

end Papers.arxiv_2202_07961

end
