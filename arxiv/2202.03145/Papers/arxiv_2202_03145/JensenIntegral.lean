module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamilet Quintana, José M. Rodríguez, José
   M. Sigarreta Almira, "Jensen-type inequalities for convex and $m$-convex functions via
   fractional calculus", arXiv:2202.03145, https://arxiv.org/abs/2202.03145. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03145.FractionalOperators
public import Papers.arxiv_2202_03145.MConvexDiscrete

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Integral and Fractional Jensen–Mercer Inequalities for Convex and $m$-Convex Functions

Formalizes the continuous probability-measure and generalized fractional integral inequalities of
Section 4 of Quintana, Rodríguez, and Sigarreta Almira, *Jensen-type inequalities for convex and
$m$-convex functions via fractional calculus* (`arXiv:2202.03145v2`), under standard Lean axioms.

## Main declarations

- Classical and $m$-convex integral Jensen inequalities:
  `jensen_integral_Ioo_ae`, `jensen_integral_Ioo`, `MConvexOn.map_mul_integral_le_ae`,
  `MConvexOn.map_mul_integral_le`, `continuousOn_mConvexOn_map_mul_integral_le_ae`,
  `continuousOn_mConvexOn_map_mul_integral_le`, `mConvexOn_map_mul_integral_le_Icc_ae`,
  `mConvexOn_map_mul_integral_le_Icc`.
- Integral Jensen–Mercer inequalities for continuous $m$-convex functions on $[a, b]$:
  `mConvexOn_jensen_mercer_integral_Icc_ae`, `mConvexOn_jensen_mercer_integral_Icc`,
  `mConvexOn_one_jensen_mercer_integral_Icc_ae`, `mConvexOn_one_jensen_mercer_integral_Icc`.
- Integral Jensen–Mercer and two-sided sandwich inequalities for convex functions on $[a, b]$
  without endpoint continuity:
  `convexOn_jensen_mercer_integral_Icc_ae`, `convexOn_jensen_mercer_integral_Icc`,
  `convexOn_jensen_and_mercer_integral_Icc_ae`, `convexOn_jensen_and_mercer_integral_Icc`.
- Fractional Jensen–Mercer inequalities for generalized Riemann–Liouville, classical
  Riemann–Liouville, and Hadamard fractional integrals:
  `convexOn_jensen_mercer_genKernel_ae`, `convexOn_jensen_mercer_genKernel`,
  `convexOn_jensen_mercer_genFractionalIntegralLeft`,
  `convexOn_jensen_mercer_isGenFractionalKernelOrder`,
  `convexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G`,
  `convexOn_jensen_mercer_isGenFractionalKernel`,
  `convexOn_jensen_mercer_rlIntegralLeft`, `convexOn_jensen_mercer_hadamardIntegralLeft`,
  `mConvexOn_jensen_mercer_genKernel_ae`, `mConvexOn_jensen_mercer_genKernel`,
  `mConvexOn_jensen_mercer_genFractionalIntegralLeft`,
  `mConvexOn_jensen_mercer_isGenFractionalKernelOrder`,
  `mConvexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G`,
  `mConvexOn_jensen_mercer_isGenFractionalKernel`,
  `mConvexOn_jensen_mercer_rlIntegralLeft`, `mConvexOn_jensen_mercer_hadamardIntegralLeft`.
- Intended-domain non-vacuity benchmarks:
  `discontinuousTwoEndpointPhi`, `convexOn_jensen_mercer_discontinuous_Icc_benchmark`,
  `mConvexOn_jensen_mercer_fractional_half_benchmark`.

## Source correspondence

* `main.tex` (`arXiv:2202.03145v2`, Section 4):
  - Classical integral Jensen inequality on $(a, b)$ (lines 461–464):
    `jensen_integral_Ioo_ae`, `jensen_integral_Ioo`.
  - Theorem 8 (Eq. (13), lines 518–526):
    `MConvexOn.map_mul_integral_le_ae`, `MConvexOn.map_mul_integral_le`,
    `continuousOn_mConvexOn_map_mul_integral_le_ae`,
    `continuousOn_mConvexOn_map_mul_integral_le`,
    `mConvexOn_map_mul_integral_le_Icc_ae`, `mConvexOn_map_mul_integral_le_Icc`.
  - Theorem 14 and Eq. (17) (lines 738–881), including the $m = 1$ clause
    without $0 \in [a, b]$ (line 746):
    `mConvexOn_jensen_mercer_integral_Icc_ae`, `mConvexOn_jensen_mercer_integral_Icc`,
    `mConvexOn_one_jensen_mercer_integral_Icc_ae`, `mConvexOn_one_jensen_mercer_integral_Icc`.
  - Theorem 15 (lines 888–989):
    `convexOn_jensen_mercer_integral_Icc_ae`, `convexOn_jensen_mercer_integral_Icc`.
  - Proposition 17 (lines 1010–1020):
    `convexOn_jensen_and_mercer_integral_Icc_ae`, `convexOn_jensen_and_mercer_integral_Icc`.
  - Proposition 18 (lines 1041–1056):
    `convexOn_jensen_mercer_genKernel_ae`, `convexOn_jensen_mercer_genKernel`,
    `convexOn_jensen_mercer_genFractionalIntegralLeft`,
    `convexOn_jensen_mercer_isGenFractionalKernelOrder`,
    `convexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G`,
    `convexOn_jensen_mercer_isGenFractionalKernel`,
    `convexOn_jensen_mercer_rlIntegralLeft`, `convexOn_jensen_mercer_hadamardIntegralLeft`.
  - Proposition 19 (lines 1059–1075):
    `mConvexOn_jensen_mercer_genKernel_ae`, `mConvexOn_jensen_mercer_genKernel`,
    `mConvexOn_jensen_mercer_genFractionalIntegralLeft`,
    `mConvexOn_jensen_mercer_isGenFractionalKernelOrder`,
    `mConvexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G`,
    `mConvexOn_jensen_mercer_isGenFractionalKernel`,
    `mConvexOn_jensen_mercer_rlIntegralLeft`, `mConvexOn_jensen_mercer_hadamardIntegralLeft`.

## Formalization Notes

- On open/general intervals where $\varphi \circ f$ is not automatically bounded, Bochner
  integrability `Integrable (φ ∘ f) μ` is stated explicitly (`jensen_integral_Ioo_ae`,
  `jensen_integral_Ioo`, `MConvexOn.map_mul_integral_le_ae`, `MConvexOn.map_mul_integral_le`,
  `continuousOn_mConvexOn_map_mul_integral_le_ae`, `continuousOn_mConvexOn_map_mul_integral_le`),
  and is automatically discharged on compact $[a, b]$ in `mConvexOn_map_mul_integral_le_Icc_ae`,
  `mConvexOn_map_mul_integral_le_Icc`, and all subsequent theorems.
- Real-valued Hadamard specializations (`convexOn_jensen_mercer_hadamardIntegralLeft`,
  `mConvexOn_jensen_mercer_hadamardIntegralLeft`) assume $0 < c$ for the interval lower bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2202_03145

/-! ### 1. Classical Integral Jensen on `(a, b)` and Integral Jensen for $m$-Convex Functions -/

private lemma integral_const_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _, c ∂μ = c := by
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_affine_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Integrable g μ) (a b c : ℝ) :
    ∫ x, (a + b * (g x - c)) ∂μ = a + b * ((∫ x, g x ∂μ) - c) := by
  have hsub : Integrable (fun x ↦ g x - c) μ := hg.sub (integrable_const c)
  have hmul : Integrable (fun x ↦ b * (g x - c)) μ := hsub.const_mul b
  rw [integral_add (integrable_const a) hmul, integral_const_prob, integral_const_mul,
    integral_sub hg (integrable_const c), integral_const_prob]

/-- **Classical Integral Jensen Inequality on $(a, b)$** (`a.e.` form): for a probability measure
$\mu$ on $X$, an integrable $f : X \to \mathbb{R}$ with $f(x) \in (a, b)$ $\mu$-a.e., and convex
$\varphi$ on $(a, b)$ with $\varphi \circ f$ $\mu$-integrable, $\int_X f\,\mathrm{d}\mu \in (a, b)$
and $\varphi(\int_X f\,\mathrm{d}\mu) \le \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem jensen_integral_Ioo_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : X → ℝ} {φ : ℝ → ℝ}
    (hf_mem : ∀ᵐ x ∂μ, f x ∈ Ioo a b) (hf_int : Integrable f μ)
    (hφ : ConvexOn ℝ (Ioo a b) φ) (hφf_int : Integrable (φ ∘ f) μ) :
    (∫ x, f x ∂μ) ∈ Ioo a b ∧ φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ :=
  ⟨PaperLib.Convex.integral_mem_real (convex_Ioo a b) hf_mem hf_int,
    PaperLib.ConvexOn.map_integral_le_real hφ hf_mem hf_int hφf_int⟩

/-- **Classical Integral Jensen Inequality on $(a, b)$**: if $\mu$ is a probability measure on $X$,
$f : X \to (a, b)$ is $\mu$-integrable, and $\varphi$ is convex on $(a, b)$ with $\varphi \circ f$
$\mu$-integrable, then $\int_X f\,\mathrm{d}\mu \in (a, b)$ and
$\varphi(\int_X f\,\mathrm{d}\mu) \le \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem jensen_integral_Ioo {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : X → ℝ} {φ : ℝ → ℝ}
    (hf_mem : ∀ x, f x ∈ Ioo a b) (hf_int : Integrable f μ)
    (hφ : ConvexOn ℝ (Ioo a b) φ) (hφf_int : Integrable (φ ∘ f) μ) :
    (∫ x, f x ∂μ) ∈ Ioo a b ∧ φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ :=
  jensen_integral_Ioo_ae (Eventually.of_forall hf_mem) hf_int hφ hφf_int

private lemma ae_eq_const_of_ae_le_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf_int : Integrable f μ)
    (h_le : ∀ᵐ x ∂μ, (∫ y, f y ∂μ) ≤ f x) :
    f =ᵐ[μ] Function.const X (∫ y, f y ∂μ) := by
  set c := ∫ y, f y ∂μ
  have h_nn : 0 ≤ᵐ[μ] fun x ↦ f x - c := h_le.mono fun _ hx ↦ sub_nonneg.mpr hx
  have h_sub_int : Integrable (fun x ↦ f x - c) μ := hf_int.sub (integrable_const c)
  have h_zero : ∫ x, (f x - c) ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const c), integral_const_prob, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae h_nn h_sub_int).mp h_zero).mono
    fun _ hx ↦ sub_eq_zero.mp hx

private lemma ae_eq_const_of_le_ae_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf_int : Integrable f μ)
    (h_ge : ∀ᵐ x ∂μ, f x ≤ ∫ y, f y ∂μ) :
    f =ᵐ[μ] Function.const X (∫ y, f y ∂μ) := by
  have h_le : ∀ᵐ x ∂μ, (∫ y, (-f y) ∂μ) ≤ -f x := by
    filter_upwards [h_ge] with x hx
    rw [integral_neg]
    exact neg_le_neg hx
  have h_neg := ae_eq_const_of_ae_le_integral hf_int.neg h_le
  filter_upwards [h_neg] with x hx
  change -f x = ∫ y, (-f y) ∂μ at hx
  rw [integral_neg] at hx
  exact neg_injective hx

private lemma convex_endpoint_trichotomy {I : Set ℝ} (hI : Convex ℝ I) (x : ℝ) :
    x ∈ interior I ∨ (∀ y ∈ I, x ≤ y) ∨ (∀ y ∈ I, y ≤ x) := by
  by_cases hx_int : x ∈ interior I
  · exact Or.inl hx_int
  by_cases h_left : ∃ a ∈ I, a < x
  · by_cases h_right : ∃ b ∈ I, x < b
    · rcases h_left with ⟨a, ha, hax⟩
      rcases h_right with ⟨b, hb, hxb⟩
      have hmem : x ∈ interior I :=
        mem_interior.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans (hI.ordConnected.out ha hb),
          isOpen_Ioo, ⟨hax, hxb⟩⟩
      exact absurd hmem hx_int
    · push Not at h_right
      exact Or.inr (Or.inr h_right)
  · push Not at h_left
    exact Or.inr (Or.inl h_left)

private lemma mConvexOn_leftSlope_le_rightSlope {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) {x₀ z w : ℝ} (hz : z ∈ I) (hw : w ∈ I)
    (hzx₀ : z < x₀) (hx₀w : x₀ < w) :
    (φ (m * x₀) - m * φ z) / (x₀ - z) ≤ (m * φ w - φ (m * x₀)) / (w - x₀) := by
  have hwz_pos : 0 < w - z := sub_pos.mpr (hzx₀.trans hx₀w)
  have hwx₀_pos : 0 < w - x₀ := sub_pos.mpr hx₀w
  have hx₀z_pos : 0 < x₀ - z := sub_pos.mpr hzx₀
  let t : ℝ := (w - x₀) / (w - z)
  have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hwx₀_pos.le hwz_pos.le, (div_le_one hwz_pos).mpr (by linarith)⟩
  have hid : m * x₀ = t * (m * z) + m * (1 - t) * w := by
    dsimp only [t]; field_simp [hwz_pos.ne']; ring
  have hcomb := hφ.map_combo_le (hφ.mul_mem hz) hw ht_mem
  rw [← hid] at hcomb
  have hmz : t * φ (m * z) ≤ t * (m * φ z) :=
    mul_le_mul_of_nonneg_left (hφ.map_mul_le hz) ht_mem.1
  have hstep : φ (m * x₀) ≤ t * (m * φ z) + m * (1 - t) * φ w := by linarith
  have hmul : (w - z) * φ (m * x₀) ≤ (w - x₀) * (m * φ z) + (x₀ - z) * (m * φ w) := by
    have h := mul_le_mul_of_nonneg_left hstep hwz_pos.le
    have hrhs : (w - z) * (t * (m * φ z) + m * (1 - t) * φ w) =
        (w - x₀) * (m * φ z) + (x₀ - z) * (m * φ w) := by
      dsimp only [t]; field_simp [hwz_pos.ne']; ring
    rwa [hrhs] at h
  rw [div_le_div_iff₀ hx₀z_pos hwx₀_pos]
  nlinarith

private lemma mConvexOn_exists_affine_le_mul_of_mem_interior {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) :
    ∃ slope : ℝ, ∀ y ∈ I, φ (m * x₀) + slope * (y - x₀) ≤ m * φ y := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have h_left : x₀ - r ∈ I := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ - r - x₀ = -r by ring, abs_neg, abs_of_pos hr]
    dsimp only [r]; linarith))
  have h_right : x₀ + r ∈ I := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ + r - x₀ = r by ring, abs_of_pos hr]
    dsimp only [r]; linarith))
  let S : Set ℝ := { s : ℝ | ∃ z ∈ I, z < x₀ ∧ s = (φ (m * x₀) - m * φ z) / (x₀ - z) }
  have hS_ne : S.Nonempty :=
    ⟨(φ (m * x₀) - m * φ (x₀ - r)) / (x₀ - (x₀ - r)), x₀ - r, h_left, by linarith, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(m * φ (x₀ + r) - φ (m * x₀)) / ((x₀ + r) - x₀), ?_⟩
    rintro s ⟨z, hz, hzx₀, rfl⟩
    exact mConvexOn_leftSlope_le_rightSlope hφ hz h_right hzx₀ (by linarith)
  refine ⟨sSup S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hyx₀ | rfl | hx₀y
  · have hle : (φ (m * x₀) - m * φ y) / (x₀ - y) ≤ sSup S :=
      le_csSup hS_bdd ⟨y, hy, hyx₀, rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr hyx₀)] at hle
    linarith
  · simpa using hφ.map_mul_le (interior_subset hx₀)
  · have hle : sSup S ≤ (m * φ y - φ (m * x₀)) / (y - x₀) := by
      refine csSup_le hS_ne ?_
      rintro s ⟨z, hz, hzx₀, rfl⟩
      exact mConvexOn_leftSlope_le_rightSlope hφ hz hy hzx₀ hx₀y
    rw [le_div_iff₀ (sub_pos.mpr hx₀y)] at hle
    linarith

/-- **Integral Jensen Inequality for $m$-Convex Functions** (`a.e.` form without continuity): for a
probability measure $\mu$, a convex set $I \subseteq \mathbb{R}$, integrable $f$ with $f(x) \in I$
$\mu$-a.e., and $m$-convex $\varphi$ on $I$ with $\varphi \circ f$ $\mu$-integrable,
$m \int_X f\,\mathrm{d}\mu \in I$ and
$\varphi(m \int_X f\,\mathrm{d}\mu) \le m \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem MConvexOn.map_mul_integral_le_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : Convex ℝ I) (hφ : MConvexOn m I φ) {f : X → ℝ}
    (hf_mem : ∀ᵐ x ∂μ, f x ∈ I) (hf_int : Integrable f μ) (hφf_int : Integrable (φ ∘ f) μ) :
    m * (∫ x, f x ∂μ) ∈ I ∧ φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ := by
  set x₀ := ∫ x, f x ∂μ
  have hx₀ : x₀ ∈ I := PaperLib.Convex.integral_mem_real hI hf_mem hf_int
  refine ⟨hφ.mul_mem hx₀, ?_⟩
  rcases convex_endpoint_trichotomy hI x₀ with hx₀_int | h_lower | h_upper
  · obtain ⟨slope, h_aff⟩ := mConvexOn_exists_affine_le_mul_of_mem_interior hφ hx₀_int
    have h_ae : ∀ᵐ x ∂μ, φ (m * x₀) + slope * (f x - x₀) ≤ m * φ (f x) :=
      hf_mem.mono fun _ hx ↦ h_aff _ hx
    have h_lhs_int : Integrable (fun x ↦ φ (m * x₀) + slope * (f x - x₀)) μ :=
      (integrable_const _).add ((hf_int.sub (integrable_const x₀)).const_mul slope)
    have h_rhs_int : Integrable (fun x ↦ m * φ (f x)) μ := hφf_int.const_mul m
    have h_mono := integral_mono_ae h_lhs_int h_rhs_int h_ae
    rw [integral_affine_prob hf_int (φ (m * x₀)) slope x₀, sub_self, mul_zero, add_zero,
      integral_const_mul] at h_mono
    exact h_mono
  · have h_const := ae_eq_const_of_ae_le_integral hf_int (hf_mem.mono fun _ hx ↦ h_lower _ hx)
    have h_comp : (fun x ↦ φ (f x)) =ᵐ[μ] fun _ ↦ φ x₀ :=
      h_const.mono fun _ hx ↦ congrArg φ hx
    rw [integral_congr_ae h_comp, integral_const_prob]
    exact hφ.map_mul_le hx₀
  · have h_const := ae_eq_const_of_le_ae_integral hf_int (hf_mem.mono fun _ hx ↦ h_upper _ hx)
    have h_comp : (fun x ↦ φ (f x)) =ᵐ[μ] fun _ ↦ φ x₀ :=
      h_const.mono fun _ hx ↦ congrArg φ hx
    rw [integral_congr_ae h_comp, integral_const_prob]
    exact hφ.map_mul_le hx₀

/-- **Integral Jensen Inequality for $m$-Convex Functions** (pointwise form without continuity). -/
theorem MConvexOn.map_mul_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : Convex ℝ I) (hφ : MConvexOn m I φ) {f : X → ℝ}
    (hf_mem : ∀ x, f x ∈ I) (hf_int : Integrable f μ) (hφf_int : Integrable (φ ∘ f) μ) :
    m * (∫ x, f x ∂μ) ∈ I ∧ φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ :=
  hφ.map_mul_integral_le_ae hI (Eventually.of_forall hf_mem) hf_int hφf_int

/-- **Integral Jensen Inequality for Continuous $m$-Convex Functions** (`a.e.` form): for a
probability measure $\mu$ on $X$, an interval $I \subseteq \mathbb{R}$ containing $0$,
$m \in (0, 1]$, integrable $f$ with $f(x) \in I$ $\mu$-a.e., and continuous $m$-convex $\varphi$ on
$I$ with $\varphi \circ f$ $\mu$-integrable, $m \int_X f\,\mathrm{d}\mu \in I$ and
$\varphi(m \int_X f\,\mathrm{d}\mu) \le m \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem continuousOn_mConvexOn_map_mul_integral_le_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) {f : X → ℝ} (hf_mem : ∀ᵐ x ∂μ, f x ∈ I)
    (hf_int : Integrable f μ) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ I) (hφ : MConvexOn m I φ)
    (hφf_int : Integrable (φ ∘ f) μ) :
    m * (∫ x, f x ∂μ) ∈ I ∧ φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ := by
  set x₀ := ∫ x, f x ∂μ
  have hx₀ : x₀ ∈ I := PaperLib.Convex.integral_mem_real hI hf_mem hf_int
  have hm_cc : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2⟩
  have hmx₀ : m * x₀ ∈ I := by
    have h := combo_mem_of_convex_zero_mem hI h0 hm_cc h0 hx₀ ⟨le_rfl, zero_le_one⟩
    simpa using h
  refine ⟨hmx₀, ?_⟩
  rcases (interior I).eq_empty_or_nonempty with hint_empty | ⟨y₀, hy₀⟩
  · have hsub : ∀ z ∈ I, z = 0 := by
      intro z hz
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : z / 2 ∈ interior I := mem_interior.mpr
          ⟨Ioo z 0, Ioo_subset_Icc_self.trans (hI.ordConnected.out hz h0),
            isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
        exact hint_empty.subset hmid
      · have hmid : z / 2 ∈ interior I := mem_interior.mpr
          ⟨Ioo 0 z, Ioo_subset_Icc_self.trans (hI.ordConnected.out h0 hz),
            isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
        exact hint_empty.subset hmid
    have hx₀_zero : x₀ = 0 := hsub x₀ hx₀
    have hf_zero : (fun x ↦ φ (f x)) =ᵐ[μ] fun _ ↦ φ 0 :=
      hf_mem.mono fun _ hx ↦ congrArg φ (hsub _ hx)
    rw [hx₀_zero, mul_zero, integral_congr_ae hf_zero, integral_const_prob]
    have h0_le := hφ.map_mul_le h0
    rwa [mul_zero] at h0_le
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy₀)
    let τ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let xn : ℕ → ℝ := fun n ↦ (1 - τ n) * x₀ + m * τ n * y₀
    have hτ_mem : ∀ n, τ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      dsimp only [τ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hxn_int : ∀ n, xn n ∈ interior I := by
      intro n
      have hτn := hτ_mem n
      have hmt_pos : 0 < m * τ n := mul_pos hm.1 hτn.1
      refine mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨m * τ n * r, by positivity, ?_⟩)
      intro z hz
      let y : ℝ := y₀ + (z - xn n) / (m * τ n)
      have hy_ball : y ∈ Metric.ball y₀ r := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have hdiff : y - y₀ = (z - xn n) / (m * τ n) := by dsimp only [y]; ring
        rw [hdiff, abs_div, abs_of_pos hmt_pos, div_lt_iff₀ hmt_pos]
        linarith
      have hyI : y ∈ I := interior_subset (hball hy_ball)
      have h1τ : 1 - τ n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hτn.2.le, sub_le_self 1 hτn.1.le⟩
      have hcomb := combo_mem_of_convex_zero_mem hI h0 hm_cc hx₀ hyI h1τ
      have hid : (1 - τ n) * x₀ + m * (1 - (1 - τ n)) * y = z := by
        dsimp only [y, xn]
        field_simp [hm.1.ne', hτn.1.ne']
        ring
      rwa [hid] at hcomb
    have hφf_fun : Integrable (fun x ↦ φ (f x)) μ := hφf_int
    have hxn_bound : ∀ n, φ (m * xn n) ≤
        m * ((1 - τ n) * (∫ x, φ (f x) ∂μ) + m * τ n * φ y₀) := by
      intro n
      have hτn := hτ_mem n
      have h1τ : 1 - τ n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hτn.2.le, sub_le_self 1 hτn.1.le⟩
      obtain ⟨slope, h_aff⟩ := mConvexOn_exists_affine_le_mul_of_mem_interior hφ (hxn_int n)
      let fn : X → ℝ := fun x ↦ (1 - τ n) * f x + m * τ n * y₀
      have h_ae : ∀ᵐ x ∂μ,
          φ (m * xn n) + slope * (fn x - xn n) ≤
            m * ((1 - τ n) * φ (f x) + m * τ n * φ y₀) := by
        filter_upwards [hf_mem] with x hx
        have hfn_eq : fn x = (1 - τ n) * f x + m * (1 - (1 - τ n)) * y₀ := by
          dsimp only [fn]; ring
        have hfn_mem : fn x ∈ I := by
          rw [hfn_eq]
          exact combo_mem_of_convex_zero_mem hI h0 hm_cc hx (interior_subset hy₀) h1τ
        have h1 := h_aff (fn x) hfn_mem
        have h2 : φ (fn x) ≤ (1 - τ n) * φ (f x) + m * τ n * φ y₀ := by
          rw [hfn_eq]
          have hc := hφ.map_combo_le hx (interior_subset hy₀) h1τ
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hm.1.le
        linarith
      have hfn_int : Integrable fn μ :=
        (hf_int.const_mul (1 - τ n)).add (integrable_const (m * τ n * y₀))
      have hlhs_int : Integrable (fun x ↦ φ (m * xn n) + slope * (fn x - xn n)) μ :=
        (integrable_const _).add ((hfn_int.sub (integrable_const (xn n))).const_mul slope)
      have hinner_int : Integrable (fun x ↦ (1 - τ n) * φ (f x) + m * τ n * φ y₀) μ :=
        (hφf_fun.const_mul (1 - τ n)).add (integrable_const (m * τ n * φ y₀))
      have hrhs_int : Integrable (fun x ↦ m * ((1 - τ n) * φ (f x) + m * τ n * φ y₀)) μ :=
        hinner_int.const_mul m
      have h_mono := integral_mono_ae hlhs_int hrhs_int h_ae
      have hfn_integral : ∫ x, fn x ∂μ = xn n := by
        dsimp only [fn, xn]
        rw [integral_add (hf_int.const_mul (1 - τ n)) (integrable_const _), integral_const_mul,
          integral_const_prob]
      have hlhs_eq : ∫ x, (φ (m * xn n) + slope * (fn x - xn n)) ∂μ = φ (m * xn n) := by
        rw [integral_affine_prob hfn_int (φ (m * xn n)) slope (xn n), hfn_integral, sub_self,
          mul_zero, add_zero]
      have hrhs_eq : ∫ x, m * ((1 - τ n) * φ (f x) + m * τ n * φ y₀) ∂μ =
          m * ((1 - τ n) * (∫ x, φ (f x) ∂μ) + m * τ n * φ y₀) := by
        rw [integral_const_mul,
          integral_add (hφf_fun.const_mul (1 - τ n)) (integrable_const (m * τ n * φ y₀)),
          integral_const_mul, integral_const_prob]
      rwa [hlhs_eq, hrhs_eq] at h_mono
    have hτ_tendsto : Tendsto τ atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [τ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hshift
    have hxn_tendsto : Tendsto (fun n ↦ m * xn n) atTop (𝓝 (m * x₀)) := by
      have h1 : Tendsto xn atTop (𝓝 ((1 - 0) * x₀ + m * 0 * y₀)) :=
        ((tendsto_const_nhds.sub hτ_tendsto).mul_const x₀).add
          ((hτ_tendsto.const_mul m).mul_const y₀)
      rw [sub_zero, one_mul, mul_zero, zero_mul, add_zero] at h1
      exact h1.const_mul m
    have hmxn_nhds : Tendsto (fun n ↦ m * xn n) atTop (𝓝[I] (m * x₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tendsto
        (Eventually.of_forall fun n ↦ hφ.mul_mem (interior_subset (hxn_int n)))
    have hlhs_tendsto : Tendsto (fun n ↦ φ (m * xn n)) atTop (𝓝 (φ (m * x₀))) :=
      (hφ_cont (m * x₀) hmx₀).tendsto.comp hmxn_nhds
    have hrhs_tendsto :
        Tendsto (fun n ↦ m * ((1 - τ n) * (∫ x, φ (f x) ∂μ) + m * τ n * φ y₀)) atTop
          (𝓝 (m * ∫ x, φ (f x) ∂μ)) := by
      have h1 :
          Tendsto (fun n ↦ m * ((1 - τ n) * (∫ x, φ (f x) ∂μ) + m * τ n * φ y₀)) atTop
            (𝓝 (m * ((1 - 0) * (∫ x, φ (f x) ∂μ) + m * 0 * φ y₀))) :=
        (((tendsto_const_nhds.sub hτ_tendsto).mul_const _).add
          ((hτ_tendsto.const_mul m).mul_const (φ y₀))).const_mul m
      simpa using h1
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hxn_bound)

/-- **Integral Jensen Inequality for Continuous $m$-Convex Functions**: let $\mu$ be a probability
measure on $X$, $I \subseteq \mathbb{R}$ an interval containing $0$, $m \in (0, 1]$,
$f : X \to I$ a $\mu$-integrable function, and $\varphi$ a continuous $m$-convex function on $I$
with $\varphi \circ f$ $\mu$-integrable. Then $m \int_X f\,\mathrm{d}\mu \in I$ and
$\varphi(m \int_X f\,\mathrm{d}\mu) \le m \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem continuousOn_mConvexOn_map_mul_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) 1) {f : X → ℝ} (hf_mem : ∀ x, f x ∈ I)
    (hf_int : Integrable f μ) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ I) (hφ : MConvexOn m I φ)
    (hφf_int : Integrable (φ ∘ f) μ) :
    m * (∫ x, f x ∂μ) ∈ I ∧ φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ :=
  continuousOn_mConvexOn_map_mul_integral_le_ae hI h0 hm (Eventually.of_forall hf_mem) hf_int
    hφ_cont hφ hφf_int

private lemma integrable_comp_of_continuousOn_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} {g : X → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_mem : ∀ᵐ x ∂μ, g x ∈ Icc a b) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) :
    Integrable (fun x ↦ φ (g x)) μ := by
  classical
  let ψ : ℝ → ℝ := (Icc a b).piecewise φ 0
  have hψ_meas : Measurable ψ :=
    hφ_cont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hψg_meas : AEStronglyMeasurable (fun x ↦ ψ (g x)) μ :=
    (hψ_meas.comp_aemeasurable hg_meas.aemeasurable).aestronglyMeasurable
  have hφg_meas : AEStronglyMeasurable (fun x ↦ φ (g x)) μ :=
    hψg_meas.congr (hg_mem.mono fun _ hx ↦ piecewise_eq_of_mem (Icc a b) φ 0 hx)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  exact (integrable_const K).mono' hφg_meas (hg_mem.mono fun _ hx ↦ hK _ hx)

/-- **Compact-Interval Integral Jensen Inequality for Continuous $m$-Convex Functions** (`a.e.`
form): on $[a, b]$ ($a \le 0 \le b$, $m \in (0, 1]$), strong measurability of $f$ and continuity of
$\varphi$ automatically yield $\mu$-integrability of $f$ and $\varphi \circ f$. -/
theorem mConvexOn_map_mul_integral_le_Icc_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧ m * (∫ x, f x ∂μ) ∈ Icc a b ∧
      φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ := by
  have hf_int : Integrable f μ :=
    (integrable_const (max |a| |b|)).mono' hf_meas
      (hf_mem.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ abs_le_max_abs_abs hx.1 hx.2)
  have hφf_int : Integrable (φ ∘ f) μ :=
    integrable_comp_of_continuousOn_Icc hf_meas hf_mem hφ_cont
  obtain ⟨hmem, hle⟩ :=
    continuousOn_mConvexOn_map_mul_integral_le_ae (convex_Icc a b) ⟨ha, hb⟩ hm hf_mem hf_int
      hφ_cont hφ hφf_int
  exact ⟨hf_int, hφf_int, hmem, hle⟩

/-- **Compact-Interval Integral Jensen Inequality for Continuous $m$-Convex Functions**: on
$[a, b]$ ($a \le 0 \le b$, $m \in (0, 1]$), measurability of $f : X \to [a, b]$ and continuity of
$\varphi$ automatically yield $\mu$-integrability of $f$ and $\varphi \circ f$. -/
theorem mConvexOn_map_mul_integral_le_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧ m * (∫ x, f x ∂μ) ∈ Icc a b ∧
      φ (m * ∫ x, f x ∂μ) ≤ m * ∫ x, φ (f x) ∂μ :=
  mConvexOn_map_mul_integral_le_Icc_ae ha hb hm hf_meas.aestronglyMeasurable
    (Eventually.of_forall hf_mem) hφ_cont hφ

/-! ### 2. Integral Jensen–Mercer Inequality for Continuous $m$-Convex Functions -/

private lemma mConvexOn_jensen_mercer_integral_le_Icc_of_integrable {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {a b m : ℝ}
    (hab : a ≤ b) (hm : m ∈ Icc (0 : ℝ) 1) {f : X → ℝ}
    (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b) (hf_int : Integrable f μ) {φ : ℝ → ℝ}
    (hφ : MConvexOn m (Icc a b) φ) (hφmf_int : Integrable (fun x ↦ φ (m * f x)) μ) :
    m * a + m ^ 2 * b - m ^ 2 * (∫ x, f x ∂μ) ∈ Icc a b ∧
      φ (m * a + m ^ 2 * b - m ^ 2 * ∫ x, f x ∂μ) ≤
        m * φ a + m ^ 2 * φ b - m * ∫ x, φ (m * f x) ∂μ := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hma_mem : m * a ∈ Icc a b := hφ.mul_mem ha_mem
  have hφ_ma : φ (m * a) ≤ m * φ a := hφ.map_mul_le ha_mem
  set Fbar := ∫ x, f x ∂μ
  have hFbar : Fbar ∈ Icc a b :=
    PaperLib.Convex.integral_mem_real (convex_Icc a b) hf_mem hf_int
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hf_eq : f =ᵐ[μ] fun _ ↦ a := hf_mem.mono fun _ hx ↦ le_antisymm hx.2 hx.1
    have hFbar_eq : Fbar = a := by
      change ∫ x, f x ∂μ = a
      rw [integral_congr_ae hf_eq, integral_const_prob]
    have hφmf_eq : (fun x ↦ φ (m * f x)) =ᵐ[μ] fun _ ↦ φ (m * a) :=
      hf_eq.mono fun _ hx ↦ congrArg (fun z ↦ φ (m * z)) hx
    rw [hFbar_eq, integral_congr_ae hφmf_eq, integral_const_prob,
      show m * a + m ^ 2 * a - m ^ 2 * a = m * a by ring]
    refine ⟨hma_mem, ?_⟩
    have hgap : 0 ≤ (1 + m) * (m * φ a - φ (m * a)) :=
      mul_nonneg (by linarith [hm.1]) (sub_nonneg.mpr hφ_ma)
    linarith
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hba_ne : b - a ≠ 0 := hba_pos.ne'
    let u : ℝ := (b - Fbar) / (b - a)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hFbar.2) hba_pos.le,
        (div_le_one hba_pos).mpr (by linarith [hFbar.1])⟩
    let t : ℝ := 1 - m * u
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (mul_nonneg hm.1 hu.1)⟩
      calc m * u ≤ 1 * 1 := mul_le_mul hm.2 hu.2 hu.1 zero_le_one
        _ = 1 := one_mul 1
    have harg_id : m * a + m ^ 2 * b - m ^ 2 * Fbar = t * (m * a) + m * (1 - t) * b := by
      dsimp only [t, u]; field_simp [hba_ne]; ring
    have harg_mem : m * a + m ^ 2 * b - m ^ 2 * Fbar ∈ Icc a b :=
      harg_id ▸ hφ.combo_mem hma_mem hb_mem ht
    have hbound1 : φ (m * a + m ^ 2 * b - m ^ 2 * Fbar) ≤
        (1 - m * u) * φ (m * a) + m ^ 2 * u * φ b := by
      rw [harg_id]
      have hc := hφ.map_combo_le hma_mem hb_mem ht
      dsimp only [t] at hc
      linarith
    let ux : X → ℝ := fun x ↦ (b - f x) / (b - a)
    have h_ae : ∀ᵐ x ∂μ, φ (m * f x) ≤ ux x * φ (m * a) + m * (1 - ux x) * φ b := by
      filter_upwards [hf_mem] with x hx
      have hux : ux x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le,
          (div_le_one hba_pos).mpr (by linarith [hx.1])⟩
      have hmfx : m * f x = ux x * (m * a) + m * (1 - ux x) * b := by
        dsimp only [ux]; field_simp [hba_ne]; ring
      have hc := hφ.map_combo_le hma_mem hb_mem hux
      rwa [← hmfx] at hc
    have hux_int : Integrable ux μ := ((integrable_const b).sub hf_int).div_const (b - a)
    have h1_int : Integrable (fun x ↦ ux x * φ (m * a)) μ := hux_int.mul_const (φ (m * a))
    have hsub_int : Integrable (fun x ↦ 1 - ux x) μ := (integrable_const 1).sub hux_int
    have h2_int : Integrable (fun x ↦ m * (1 - ux x) * φ b) μ :=
      (hsub_int.const_mul m).mul_const (φ b)
    have hint_ux : ∫ x, ux x ∂μ = u := by
      dsimp only [ux, u, Fbar]
      rw [integral_div, integral_sub (integrable_const b) hf_int, integral_const_prob]
    have hrhs_int : Integrable (fun x ↦ ux x * φ (m * a) + m * (1 - ux x) * φ b) μ :=
      h1_int.add h2_int
    have hint_le := integral_mono_ae hφmf_int hrhs_int h_ae
    have hrhs_eq : ∫ x, (ux x * φ (m * a) + m * (1 - ux x) * φ b) ∂μ =
        u * φ (m * a) + m * (1 - u) * φ b := by
      rw [integral_add h1_int h2_int, integral_mul_const, integral_mul_const, integral_const_mul,
        integral_sub (integrable_const 1) hux_int, hint_ux, integral_const_prob]
    rw [hrhs_eq] at hint_le
    have hbound2 : m * (∫ x, φ (m * f x) ∂μ) ≤
        m * u * φ (m * a) + m ^ 2 * (1 - u) * φ b := by
      have h := mul_le_mul_of_nonneg_left hint_le hm.1
      linarith
    exact ⟨harg_mem, by linarith⟩

/-- **Integral Jensen–Mercer Inequality for Continuous $m$-Convex Functions on $[a, b]$** (`a.e.`
form): for a probability measure $\mu$ on $X$, $a \le 0 \le b$, $m \in (0, 1]$, strongly measurable
$f$ with $f(x) \in [a, b]$ $\mu$-a.e., and continuous $m$-convex $\varphi$ on $[a, b]$, both $f$
and $x \mapsto \varphi(m f(x))$ are $\mu$-integrable and
$\varphi(m a + m^2 b - m^2 \int_X f\,\mathrm{d}\mu) \le
m \varphi(a) + m^2 \varphi(b) - m \int_X \varphi(m f(x))\,\mathrm{d}\mu$. -/
theorem mConvexOn_jensen_mercer_integral_Icc_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    Integrable f μ ∧ Integrable (fun x ↦ φ (m * f x)) μ ∧
      φ (m * a + m ^ 2 * b - m ^ 2 * ∫ x, f x ∂μ) ≤
        m * φ a + m ^ 2 * φ b - m * ∫ x, φ (m * f x) ∂μ := by
  have hab : a ≤ b := ha.trans hb
  have hm_cc : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1.le, hm.2⟩
  have hf_int : Integrable f μ :=
    (integrable_const (max |a| |b|)).mono' hf_meas
      (hf_mem.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ abs_le_max_abs_abs hx.1 hx.2)
  have hmf_mem : ∀ᵐ x ∂μ, m * f x ∈ Icc a b :=
    hf_mem.mono fun _ hx ↦ by
      have h := combo_mem_of_convex_zero_mem (convex_Icc a b) ⟨ha, hb⟩ hm_cc ⟨ha, hb⟩ hx
        ⟨le_rfl, zero_le_one⟩
      simpa using h
  have hφmf_int : Integrable (fun x ↦ φ (m * f x)) μ :=
    integrable_comp_of_continuousOn_Icc (hf_meas.const_mul m) hmf_mem hφ_cont
  exact ⟨hf_int, hφmf_int,
    (mConvexOn_jensen_mercer_integral_le_Icc_of_integrable hab hm_cc hf_mem hf_int hφ hφmf_int).2⟩

/-- **Integral Jensen–Mercer Inequality for Continuous $m$-Convex Functions on $[a, b]$**: let
$\mu$ be a probability measure on $X$ and $a \le 0 \le b$. If $f : X \to [a, b]$ is measurable and
$\varphi$ is a continuous $m$-convex function on $[a, b]$ with $m \in (0, 1]$, then $f$ and
$x \mapsto \varphi(m f(x))$ are $\mu$-integrable and
$\varphi(m a + m^2 b - m^2 \int_X f\,\mathrm{d}\mu) \le
m \varphi(a) + m^2 \varphi(b) - m \int_X \varphi(m f(x))\,\mathrm{d}\mu$. -/
theorem mConvexOn_jensen_mercer_integral_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    Integrable f μ ∧ Integrable (fun x ↦ φ (m * f x)) μ ∧
      φ (m * a + m ^ 2 * b - m ^ 2 * ∫ x, f x ∂μ) ≤
        m * φ a + m ^ 2 * φ b - m * ∫ x, φ (m * f x) ∂μ :=
  mConvexOn_jensen_mercer_integral_Icc_ae ha hb hm hf_meas.aestronglyMeasurable
    (Eventually.of_forall hf_mem) hφ_cont hφ

/-- **$m = 1$ Integral Jensen–Mercer Inequality Without $0 \in [a, b]$** (`a.e.` form). -/
theorem mConvexOn_one_jensen_mercer_integral_Icc_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn 1 (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ := by
  have hf_int : Integrable f μ :=
    (integrable_const (max |a| |b|)).mono' hf_meas
      (hf_mem.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ abs_le_max_abs_abs hx.1 hx.2)
  have hφf_int : Integrable (φ ∘ f) μ :=
    integrable_comp_of_continuousOn_Icc hf_meas hf_mem hφ_cont
  have hφ1_int : Integrable (fun x ↦ φ (1 * f x)) μ := by
    simpa only [Function.comp_def, one_mul] using hφf_int
  have hle := (mConvexOn_jensen_mercer_integral_le_Icc_of_integrable hab ⟨zero_le_one, le_rfl⟩
    hf_mem hf_int hφ hφ1_int).2
  simpa only [one_mul, one_pow] using And.intro hf_int (And.intro hφf_int hle)

/-- **$m = 1$ Integral Jensen–Mercer Inequality Without $0 \in [a, b]$**: for any $a \le b$
(without requiring $0 \in [a, b]$), measurable $f : X \to [a, b]$, and continuous $1$-convex
$\varphi$ on $[a, b]$, $f$ and $\varphi \circ f$ are $\mu$-integrable and
$\varphi(a + b - \int_X f\,\mathrm{d}\mu) \le
\varphi(a) + \varphi(b) - \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem mConvexOn_one_jensen_mercer_integral_Icc {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn 1 (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ :=
  mConvexOn_one_jensen_mercer_integral_Icc_ae hab hf_meas.aestronglyMeasurable
    (Eventually.of_forall hf_mem) hφ_cont hφ

/-! ### 3. Integral Jensen–Mercer and Sandwich Inequalities Without Continuity -/

private lemma exists_measurable_eqOn_Icc_of_convexOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc a b) φ) :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ EqOn ψ φ (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ ↦ φ a, measurable_const, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1]
  · classical
    let g : ℝ → ℝ := fun t ↦ if t ≤ a then φ a else φ b
    let ψ : ℝ → ℝ := (Ioo a b).piecewise φ g
    have hcont_Ioo : ContinuousOn φ (Ioo a b) := by
      have h := hφ.continuousOn_interior
      rwa [interior_Icc] at h
    have hcont_compl : ContinuousOn g (Ioo a b)ᶜ := by
      intro t₀ ht₀
      rcases le_or_gt t₀ a with ht₀_le | ht₀_gt
      · have hev : g =ᶠ[𝓝[(Ioo a b)ᶜ] t₀] fun _ ↦ φ a := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (ht₀_le.trans_lt hlt)),
            self_mem_nhdsWithin] with t ht_lt ht_compl
          have hle : t ≤ a := by
            by_contra hgt
            exact ht_compl ⟨not_le.mp hgt, ht_lt⟩
          exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
        exact continuousWithinAt_const.congr_of_eventuallyEq hev
          (ite_eq_left_iff.mpr fun h ↦ absurd ht₀_le h)
      · have hev : g =ᶠ[𝓝 t₀] fun _ ↦ φ b := by
          filter_upwards [Ioi_mem_nhds ht₀_gt] with t ht
          exact ite_eq_right_iff.mpr fun hle ↦ absurd ht (not_lt.mpr hle)
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
    refine ⟨ψ, hcont_Ioo.measurable_piecewise hcont_compl measurableSet_Ioo, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with hta_eq | hta
    · have hnot : a ∉ Ioo a b := fun h ↦ h.1.false
      rw [← hta_eq]
      change (Ioo a b).piecewise φ g a = φ a
      rw [piecewise_eq_of_notMem (Ioo a b) φ g hnot]
      exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
      · have hnot : b ∉ Ioo a b := fun h ↦ h.2.false
        rw [htb_eq]
        change (Ioo a b).piecewise φ g b = φ b
        rw [piecewise_eq_of_notMem (Ioo a b) φ g hnot]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
      · exact piecewise_eq_of_mem (Ioo a b) φ g ⟨hta, htb⟩

private lemma exists_norm_le_Icc_of_convexOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc a b) φ) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ‖φ t‖ ≤ K := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨‖φ a‖, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1]
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let mid : ℝ := (a + b) / 2
    have hmid_int : mid ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    obtain ⟨slope, h_aff⟩ :=
      PaperLib.ConvexOn.exists_affine_le_of_mem_interior hφ hmid_int
    let L : ℝ := φ mid - |slope| * (b - a)
    let U : ℝ := max (φ a) (φ b)
    refine ⟨max |L| |U|, fun t ht ↦ ?_⟩
    have hlower : L ≤ φ t := by
      have h1 := h_aff t ht
      have habs_t : |t - mid| ≤ b - a := by
        rw [abs_le]; dsimp only [mid]
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have hle : |slope * (t - mid)| ≤ |slope| * (b - a) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left habs_t (abs_nonneg slope)
      have hneg := (neg_le_abs (slope * (t - mid))).trans hle
      dsimp only [L]
      linarith
    have hupper : φ t ≤ U := by
      let u : ℝ := (b - t) / (b - a)
      have hu : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.2) hba_pos.le,
          (div_le_one hba_pos).mpr (by linarith [ht.1])⟩
      have htid : u • a + (1 - u) • b = t := by
        simp only [smul_eq_mul]; dsimp only [u]; field_simp [hba_pos.ne']; ring
      have hconv := hφ.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hu.1 (sub_nonneg.mpr hu.2)
        (add_sub_cancel u 1)
      rw [htid] at hconv
      simp only [smul_eq_mul] at hconv
      have h1 : u * φ a ≤ u * U := mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1
      have h2 : (1 - u) * φ b ≤ (1 - u) * U :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hu.2)
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs hlower hupper

/-- **Integral Jensen–Mercer Inequality for Convex Functions on $[a, b]$ Without Continuity**
(`a.e.` form): for a probability measure $\mu$ on $X$, $a \le b$, $\mu$-a.e. measurable $f$ with
$f(x) \in [a, b]$ $\mu$-a.e., and convex $\varphi$ on $[a, b]$ (without continuity assumptions),
both $f$ and $\varphi \circ f$ are $\mu$-integrable and
$\varphi(a + b - \int_X f\,\mathrm{d}\mu) \le
\varphi(a) + \varphi(b) - \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem convexOn_jensen_mercer_integral_Icc_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : AEMeasurable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ := by
  have hf_int : Integrable f μ :=
    (integrable_const (max |a| |b|)).mono' hf_meas.aestronglyMeasurable
      (hf_mem.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ abs_le_max_abs_abs hx.1 hx.2)
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ := exists_measurable_eqOn_Icc_of_convexOn hab hφ
  obtain ⟨K, hK⟩ := exists_norm_le_Icc_of_convexOn hab hφ
  have hφf_meas : AEStronglyMeasurable (φ ∘ f) μ :=
    (hψ_meas.comp_aemeasurable hf_meas).aestronglyMeasurable.congr
      (hf_mem.mono fun _ hx ↦ hψ_eq hx)
  have hφf_int : Integrable (φ ∘ f) μ :=
    (integrable_const K).mono' hφf_meas (hf_mem.mono fun _ hx ↦ hK _ hx)
  have hφ1_int : Integrable (fun x ↦ φ (1 * f x)) μ := by
    simpa only [Function.comp_def, one_mul] using hφf_int
  have hm1 : MConvexOn 1 (Icc a b) φ := mConvexOn_one_iff_convexOn.mpr hφ
  have hle := (mConvexOn_jensen_mercer_integral_le_Icc_of_integrable hab ⟨zero_le_one, le_rfl⟩
    hf_mem hf_int hm1 hφ1_int).2
  simpa only [one_mul, one_pow] using And.intro hf_int (And.intro hφf_int hle)

/-- **Integral Jensen–Mercer Inequality for Convex Functions on $[a, b]$ Without Continuity**: let
$\mu$ be a probability measure on $X$ and $a \le b$. If $f : X \to [a, b]$ is measurable and
$\varphi$ is convex on $[a, b]$, then $f$ and $\varphi \circ f$ are $\mu$-integrable and
$\varphi(a + b - \int_X f\,\mathrm{d}\mu) \le
\varphi(a) + \varphi(b) - \int_X \varphi(f(x))\,\mathrm{d}\mu$. -/
theorem convexOn_jensen_mercer_integral_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ :=
  convexOn_jensen_mercer_integral_Icc_ae hab hf_meas.aemeasurable (Eventually.of_forall hf_mem) hφ

/-- **Two-Sided Jensen and Jensen–Mercer Sandwich Inequality** (`a.e.` form). -/
theorem convexOn_jensen_and_mercer_integral_Icc_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : AEMeasurable f μ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ ∧
      ∫ x, φ (f x) ∂μ ≤ φ a + φ b - φ (a + b - ∫ x, f x ∂μ) := by
  obtain ⟨hf_int, hφf_int, hmercer⟩ := convexOn_jensen_mercer_integral_Icc_ae hab hf_meas hf_mem hφ
  exact ⟨hf_int, hφf_int,
    PaperLib.ConvexOn.map_integral_le_real hφ hf_mem hf_int hφf_int, by linarith⟩

/-- **Two-Sided Jensen and Jensen–Mercer Sandwich Inequality**: let $\mu$ be a probability measure
on $X$ and $a \le b$. If $f : X \to [a, b]$ is measurable and $\varphi$ is convex on $[a, b]$,
then $f$ and $\varphi \circ f$ are $\mu$-integrable and
$\varphi(\int_X f\,\mathrm{d}\mu) \le \int_X \varphi(f(x))\,\mathrm{d}\mu \le
\varphi(a) + \varphi(b) - \varphi(a + b - \int_X f\,\mathrm{d}\mu)$. -/
theorem convexOn_jensen_and_mercer_integral_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ ∧
      ∫ x, φ (f x) ∂μ ≤ φ a + φ b - φ (a + b - ∫ x, f x ∂μ) :=
  convexOn_jensen_and_mercer_integral_Icc_ae hab hf_meas.aemeasurable
    (Eventually.of_forall hf_mem) hφ

/-! ### 4. Fractional Jensen–Mercer Inequalities of Generalized Riemann–Liouville Type -/

private lemma genKernelProbMeasure_absolutelyContinuous_restrict_Icc
    (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    Measure.AbsolutelyContinuous (genKernelProbMeasure T c d α) (volume.restrict (Icc c d)) := by
  rw [genKernelProbMeasure_def]
  exact (withDensity_absolutelyContinuous (volume.restrict (Ioo c d)) _).trans
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

/-- **Fractional Jensen–Mercer Inequality for Convex Functions** (general positive-kernel `a.e.`
form): for $c < d$, $a \le b$, $T(d, s, \alpha) > 0$ on $(c, d)$, and
$1 / T(d, s, \alpha) \in L^1(c, d)$, a.e. measurability of $f$ into $[a, b]$ on $[c, d]$ and
convexity of $\varphi$ on $[a, b]$ yield $f / T(d, \cdot, \alpha), (\varphi \circ f) /
T(d, \cdot, \alpha) \in L^1[c, d]$ and the fractional Jensen–Mercer inequality. -/
theorem convexOn_jensen_mercer_genKernel_ae {T : ℝ → ℝ → ℝ → ℝ} {c d a b α : ℝ}
    (hcd : c < d) (hab : a ≤ b)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f (volume.restrict (Icc c d)))
    (hf_mem : ∀ᵐ s ∂volume.restrict (Icc c d), f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    IntegrableOn (fun s ↦ f s / T d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (f s) / T d s α) (Icc c d) ∧
      φ (a + b - (1 / genKernelNorm T c d α) * ∫ s in Icc c d, f s / T d s α) ≤
        φ a + φ b - (1 / genKernelNorm T c d α) * ∫ s in Icc c d, φ (f s) / T d s α := by
  let μ := genKernelProbMeasure T c d α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genKernelProbMeasure_of_pos hcd hT_pos hint
  have hac := genKernelProbMeasure_absolutelyContinuous_restrict_Icc T c d α
  have hf_meas_μ : AEMeasurable f μ := ⟨hf_meas.mk f, hf_meas.measurable_mk, hac hf_meas.ae_eq_mk⟩
  obtain ⟨hf_int, hφf_int, hle⟩ :=
    convexOn_jensen_mercer_integral_Icc_ae (μ := μ) hab hf_meas_μ (hac hf_mem) hφ
  rw [integral_genKernelProbMeasure hcd hT_pos hint f,
    integral_genKernelProbMeasure hcd hT_pos hint (fun s ↦ φ (f s)), ← one_div] at hle
  exact ⟨(integrable_genKernelProbMeasure_iff hcd hT_pos hint).mp hf_int,
    (integrable_genKernelProbMeasure_iff hcd hT_pos hint).mp hφf_int, hle⟩

/-- **Fractional Jensen–Mercer Inequality for Convex Functions** (general positive-kernel form). -/
theorem convexOn_jensen_mercer_genKernel {T : ℝ → ℝ → ℝ → ℝ} {c d a b α : ℝ}
    (hcd : c < d) (hab : a ≤ b)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    IntegrableOn (fun s ↦ f s / T d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (f s) / T d s α) (Icc c d) ∧
      φ (a + b - (1 / genKernelNorm T c d α) * ∫ s in Icc c d, f s / T d s α) ≤
        φ a + φ b - (1 / genKernelNorm T c d α) * ∫ s in Icc c d, φ (f s) / T d s α :=
  convexOn_jensen_mercer_genKernel_ae hcd hab hT_pos hint hf_meas.aemeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hf_mem) hφ

/-- **Fractional Jensen–Mercer Inequality for Convex Functions** (`intervalIntegral` and
`genFractionalIntegralLeft` operator forms). -/
theorem convexOn_jensen_mercer_genFractionalIntegralLeft {T : ℝ → ℝ → ℝ → ℝ} {c d a b α : ℝ}
    (hcd : c < d) (hab : a ≤ b)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ (a + b - (1 / genKernelNorm T c d α) * (∫ s in c..d, f s / T d s α)) ≤
        φ a + φ b - (1 / genKernelNorm T c d α) * (∫ s in c..d, φ (f s) / T d s α) ∧
      φ (a + b - (1 / genKernelNorm T c d α) * genFractionalIntegralLeft T α c f d) ≤
        φ a + φ b - (1 / genKernelNorm T c d α) * genFractionalIntegralLeft T α c (φ ∘ f) d := by
  have hle := (convexOn_jensen_mercer_genKernel hcd hab hT_pos hint hf_meas hf_mem hφ).2.2
  rw [← genFractionalIntegralLeft_eq_integral_Icc T α c f d,
    ← genFractionalIntegralLeft_eq_integral_Icc T α c (fun s ↦ φ (f s)) d] at hle
  refine ⟨?_, hle⟩
  rwa [genFractionalIntegralLeft_eq_intervalIntegral hcd.le,
    genFractionalIntegralLeft_eq_intervalIntegral hcd.le] at hle

/-- **Fractional Jensen–Mercer Inequality for Convex Functions and $(g, G)$ Kernels**: proves both
the Jacobian normalization equality $\mathbb{T}(\alpha) = \int_0^{g(d) - g(c)}
\frac{\mathrm{d}x}{G(x, \alpha)}$ and the $L^1[c, d]$ integrability and fractional Jensen–Mercer
inequality. -/
theorem convexOn_jensen_mercer_isGenFractionalKernelOrder {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {c d a b α : ℝ} (hk : IsGenFractionalKernelOrder g G α c d) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (f s) / genKernel g G d s α) (Icc c d) ∧
      φ (a + b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        φ a + φ b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (f s) / genKernel g G d s α := by
  have hjac := genKernelNorm_eq_integral_one_div_G (G := G) (α := α) hk.lt hk.continuousOn_g
    hk.differentiableAt_g hk.deriv_g_pos
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel g G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo hk.continuousOn_g hk.deriv_g_pos hk.G_pos hs).1
  obtain ⟨hf_L1, hφf_L1, hle⟩ :=
    convexOn_jensen_mercer_genKernel hk.lt hab hT_pos hint hf_meas hf_mem hφ
  exact ⟨hjac, hf_L1, hφf_L1, hle⟩

/-- **Fractional Jensen–Mercer Inequality for Convex Functions Under Transformed Kernel
Integrability**: variant assuming $1 / G(x, \alpha) \in L^1(0, g(d) - g(c))$. -/
theorem convexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G {g : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {c d a b α : ℝ} (hk : IsGenFractionalKernelOrder g G α c d) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    (hintG : IntegrableOn (fun x ↦ 1 / G x α) (Ioo 0 (g d - g c))) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (f s) / genKernel g G d s α) (Icc c d) ∧
      φ (a + b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        φ a + φ b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (f s) / genKernel g G d s α :=
  convexOn_jensen_mercer_isGenFractionalKernelOrder hk hab hf_meas hf_mem hφ
    ((integrableOn_one_div_genKernel_iff hk.lt hk.continuousOn_g hk.differentiableAt_g
      hk.deriv_g_pos).mpr hintG)

/-- **Fractional Jensen–Mercer Inequality for Convex Functions Under All-Order Kernel
Regularity**. -/
theorem convexOn_jensen_mercer_isGenFractionalKernel {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {c d a b α : ℝ} (hk : IsGenFractionalKernel g G c d) (hα : 0 < α) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (f s) / genKernel g G d s α) (Icc c d) ∧
      φ (a + b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        φ a + φ b - (1 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (f s) / genKernel g G d s α :=
  convexOn_jensen_mercer_isGenFractionalKernelOrder (hk.toOrder hα) hab hf_meas hf_mem hφ hint

/-- **Riemann–Liouville Fractional Jensen–Mercer Inequality for Convex Functions**: for $c < d$,
$a \le b$, $\alpha > 0$, measurable $f$ mapping $[c, d]$ into $[a, b]$, and convex $\varphi$ on
$[a, b]$,
$\varphi(a + b - \frac{\Gamma(\alpha + 1)}{(d - c)^\alpha}\, {}^{RL}J_{c^+}^\alpha f(d)) \le
\varphi(a) + \varphi(b) -
\frac{\Gamma(\alpha + 1)}{(d - c)^\alpha}\, {}^{RL}J_{c^+}^\alpha (\varphi \circ f)(d)$. -/
theorem convexOn_jensen_mercer_rlIntegralLeft {c d a b α : ℝ}
    (hcd : c < d) (hab : a ≤ b) (hα : 0 < α)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ (a + b - (Real.Gamma (α + 1) / (d - c) ^ α) * rlIntegralLeft α c f d) ≤
      φ a + φ b - (Real.Gamma (α + 1) / (d - c) ^ α) * rlIntegralLeft α c (φ ∘ f) d := by
  let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
  have hderiv_pos : ∀ s ∈ Ioo c d, 0 < deriv (id : ℝ → ℝ) s := fun _ _ ↦ by simp
  obtain ⟨hint, hnorm⟩ := integrableOn_and_genKernelNorm_rlPower hcd hα continuousOn_id
    (fun _ _ ↦ differentiableAt_id) hderiv_pos
  have hG_pos : ∀ x ∈ Ioc 0 (id d - id c), 0 < G x α := fun x hx ↦
    mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 (1 - α))
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel id G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo continuousOn_id hderiv_pos hG_pos hs).1
  have hle :=
    (convexOn_jensen_mercer_genFractionalIntegralLeft hcd hab hT_pos hint hf_meas hf_mem hφ).2
  rwa [hnorm, id_eq, id_eq, one_div_div, genFractionalIntegralLeft_id_eq_rlIntegralLeft,
    genFractionalIntegralLeft_id_eq_rlIntegralLeft] at hle

/-- **Hadamard Fractional Jensen–Mercer Inequality for Convex Functions**: for $0 < c < d$,
$a \le b$, $\alpha > 0$, measurable $f$ mapping $[c, d]$ into $[a, b]$, and convex $\varphi$ on
$[a, b]$,
$\varphi(a + b - \frac{\Gamma(\alpha + 1)}{(\log(d / c))^\alpha}\, H_{c^+}^\alpha f(d)) \le
\varphi(a) + \varphi(b) -
\frac{\Gamma(\alpha + 1)}{(\log(d / c))^\alpha}\, H_{c^+}^\alpha (\varphi \circ f)(d)$. -/
theorem convexOn_jensen_mercer_hadamardIntegralLeft {c d a b α : ℝ}
    (hc : 0 < c) (hcd : c < d) (hab : a ≤ b) (hα : 0 < α)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ (a + b - (Real.Gamma (α + 1) / (Real.log (d / c)) ^ α) * hadamardIntegralLeft α c f d) ≤
      φ a + φ b -
        (Real.Gamma (α + 1) / (Real.log (d / c)) ^ α) * hadamardIntegralLeft α c (φ ∘ f) d := by
  let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
  have hd : 0 < d := hc.trans hcd
  have hg_cont : ContinuousOn Real.log (Icc c d) :=
    Real.continuousOn_log.mono fun _ ht ↦ (lt_of_lt_of_le hc ht.1).ne'
  have hg_diff : ∀ s ∈ Ioo c d, DifferentiableAt ℝ Real.log s := fun _ hs ↦
    Real.differentiableAt_log (hc.trans hs.1).ne'
  have hg_pos : ∀ s ∈ Ioo c d, 0 < deriv Real.log s := fun s hs ↦ by
    rw [Real.deriv_log]; exact inv_pos.mpr (hc.trans hs.1)
  obtain ⟨hint, hnorm⟩ := integrableOn_and_genKernelNorm_rlPower hcd hα hg_cont hg_diff hg_pos
  have hG_pos : ∀ x ∈ Ioc 0 (Real.log d - Real.log c), 0 < G x α := fun x hx ↦
    mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 (1 - α))
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel Real.log G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo hg_cont hg_pos hG_pos hs).1
  have hle :=
    (convexOn_jensen_mercer_genFractionalIntegralLeft hcd hab hT_pos hint hf_meas hf_mem hφ).2
  rwa [hnorm, ← Real.log_div hd.ne' hc.ne', one_div_div,
    genFractionalIntegralLeft_log_eq_hadamardIntegralLeft hc.le,
    genFractionalIntegralLeft_log_eq_hadamardIntegralLeft hc.le] at hle

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions** (general
positive-kernel `a.e.` form): for $c < d$, $a \le 0 \le b$, $m \in (0, 1]$, $T(d, s, \alpha) > 0$
on $(c, d)$, and $1 / T(d, s, \alpha) \in L^1(c, d)$, strong measurability of $f$ into $[a, b]$
and continuity and $m$-convexity of $\varphi$ on $[a, b]$ yield $L^1[c, d]$ integrability of
$f / T(d, \cdot, \alpha)$ and $\varphi(m f(\cdot)) / T(d, \cdot, \alpha)$ together with the
$m$-convex fractional Jensen–Mercer inequality. -/
theorem mConvexOn_jensen_mercer_genKernel_ae {T : ℝ → ℝ → ℝ → ℝ} {c d a b m α : ℝ}
    (hcd : c < d) (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc c d)))
    (hf_mem : ∀ᵐ s ∂volume.restrict (Icc c d), f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    IntegrableOn (fun s ↦ f s / T d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / T d s α) (Icc c d) ∧
      φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm T c d α) * ∫ s in Icc c d, f s / T d s α) ≤
        m * φ a + m ^ 2 * φ b -
          (m / genKernelNorm T c d α) * ∫ s in Icc c d, φ (m * f s) / T d s α := by
  let μ := genKernelProbMeasure T c d α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genKernelProbMeasure_of_pos hcd hT_pos hint
  have hac := genKernelProbMeasure_absolutelyContinuous_restrict_Icc T c d α
  have hf_am : AEMeasurable f μ :=
    ⟨hf_meas.aemeasurable.mk f, hf_meas.aemeasurable.measurable_mk,
      hac hf_meas.aemeasurable.ae_eq_mk⟩
  obtain ⟨hf_int, hφmf_int, hle⟩ :=
    mConvexOn_jensen_mercer_integral_Icc_ae (μ := μ) ha hb hm hf_am.aestronglyMeasurable
      (hac hf_mem) hφ_cont hφ
  rw [integral_genKernelProbMeasure hcd hT_pos hint f,
    integral_genKernelProbMeasure hcd hT_pos hint (fun s ↦ φ (m * f s)),
    show m ^ 2 * ((genKernelNorm T c d α)⁻¹ * ∫ s in Icc c d, f s / T d s α) =
      (m ^ 2 / genKernelNorm T c d α) * ∫ s in Icc c d, f s / T d s α by ring,
    show m * ((genKernelNorm T c d α)⁻¹ * ∫ s in Icc c d, φ (m * f s) / T d s α) =
      (m / genKernelNorm T c d α) * ∫ s in Icc c d, φ (m * f s) / T d s α by ring] at hle
  exact ⟨(integrable_genKernelProbMeasure_iff hcd hT_pos hint).mp hf_int,
    (integrable_genKernelProbMeasure_iff hcd hT_pos hint).mp hφmf_int, hle⟩

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions** (general
positive-kernel form). -/
theorem mConvexOn_jensen_mercer_genKernel {T : ℝ → ℝ → ℝ → ℝ} {c d a b m α : ℝ}
    (hcd : c < d) (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    IntegrableOn (fun s ↦ f s / T d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / T d s α) (Icc c d) ∧
      φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm T c d α) * ∫ s in Icc c d, f s / T d s α) ≤
        m * φ a + m ^ 2 * φ b -
          (m / genKernelNorm T c d α) * ∫ s in Icc c d, φ (m * f s) / T d s α :=
  mConvexOn_jensen_mercer_genKernel_ae hcd ha hb hm hT_pos hint hf_meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hf_mem) hφ_cont hφ

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions**
(`intervalIntegral` and `genFractionalIntegralLeft` operator forms). -/
theorem mConvexOn_jensen_mercer_genFractionalIntegralLeft {T : ℝ → ℝ → ℝ → ℝ} {c d a b m α : ℝ}
    (hcd : c < d) (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm T c d α) * (∫ s in c..d, f s / T d s α)) ≤
        m * φ a + m ^ 2 * φ b -
          (m / genKernelNorm T c d α) * (∫ s in c..d, φ (m * f s) / T d s α) ∧
      φ (m * a + m ^ 2 * b -
          (m ^ 2 / genKernelNorm T c d α) * genFractionalIntegralLeft T α c f d) ≤
        m * φ a + m ^ 2 * φ b -
          (m / genKernelNorm T c d α) *
            genFractionalIntegralLeft T α c (fun s ↦ φ (m * f s)) d := by
  have hle :=
    (mConvexOn_jensen_mercer_genKernel hcd ha hb hm hT_pos hint hf_meas hf_mem hφ_cont hφ).2.2
  rw [← genFractionalIntegralLeft_eq_integral_Icc T α c f d,
    ← genFractionalIntegralLeft_eq_integral_Icc T α c (fun s ↦ φ (m * f s)) d] at hle
  refine ⟨?_, hle⟩
  rwa [genFractionalIntegralLeft_eq_intervalIntegral hcd.le,
    genFractionalIntegralLeft_eq_intervalIntegral hcd.le] at hle

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions and $(g, G)$
Kernels**: proves both the Jacobian normalization equality $\mathbb{T}(\alpha) =
\int_0^{g(d) - g(c)} \frac{\mathrm{d}x}{G(x, \alpha)}$ and the $L^1[c, d]$ integrability and
$m$-convex fractional Jensen–Mercer inequality. -/
theorem mConvexOn_jensen_mercer_isGenFractionalKernelOrder {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {c d a b m α : ℝ} (hk : IsGenFractionalKernelOrder g G α c d)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / genKernel g G d s α) (Icc c d) ∧
      φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        m * φ a + m ^ 2 * φ b - (m / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (m * f s) / genKernel g G d s α := by
  have hjac := genKernelNorm_eq_integral_one_div_G (G := G) (α := α) hk.lt hk.continuousOn_g
    hk.differentiableAt_g hk.deriv_g_pos
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel g G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo hk.continuousOn_g hk.deriv_g_pos hk.G_pos hs).1
  obtain ⟨hf_L1, hφmf_L1, hle⟩ :=
    mConvexOn_jensen_mercer_genKernel hk.lt ha hb hm hT_pos hint hf_meas hf_mem hφ_cont hφ
  exact ⟨hjac, hf_L1, hφmf_L1, hle⟩

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions Under Transformed
Kernel Integrability**: variant assuming $1 / G(x, \alpha) \in L^1(0, g(d) - g(c))$. -/
theorem mConvexOn_jensen_mercer_isGenFractionalKernelOrder_of_integrableOn_G {g : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {c d a b m α : ℝ} (hk : IsGenFractionalKernelOrder g G α c d)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ)
    (hintG : IntegrableOn (fun x ↦ 1 / G x α) (Ioo 0 (g d - g c))) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / genKernel g G d s α) (Icc c d) ∧
      φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        m * φ a + m ^ 2 * φ b - (m / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (m * f s) / genKernel g G d s α :=
  mConvexOn_jensen_mercer_isGenFractionalKernelOrder hk ha hb hm hf_meas hf_mem hφ_cont hφ
    ((integrableOn_one_div_genKernel_iff hk.lt hk.continuousOn_g hk.differentiableAt_g
      hk.deriv_g_pos).mpr hintG)

/-- **Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions Under All-Order
Kernel Regularity**. -/
theorem mConvexOn_jensen_mercer_isGenFractionalKernel {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {c d a b m α : ℝ} (hk : IsGenFractionalKernel g G c d) (hα : 0 < α)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    genKernelNorm (genKernel g G) c d α = (∫ x in Ioo 0 (g d - g c), 1 / G x α) ∧
      IntegrableOn (fun s ↦ f s / genKernel g G d s α) (Icc c d) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / genKernel g G d s α) (Icc c d) ∧
      φ (m * a + m ^ 2 * b - (m ^ 2 / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, f s / genKernel g G d s α) ≤
        m * φ a + m ^ 2 * φ b - (m / genKernelNorm (genKernel g G) c d α) *
          ∫ s in Icc c d, φ (m * f s) / genKernel g G d s α :=
  mConvexOn_jensen_mercer_isGenFractionalKernelOrder (hk.toOrder hα) ha hb hm hf_meas hf_mem
    hφ_cont hφ hint

/-- **Riemann–Liouville Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions**:
for $c < d$, $a \le 0 \le b$, $m \in (0, 1]$, $\alpha > 0$, measurable $f$ mapping $[c, d]$ into
$[a, b]$, and continuous $m$-convex $\varphi$ on $[a, b]$,
$\varphi(m a + m^2 b - \frac{m^2 \Gamma(\alpha + 1)}{(d - c)^\alpha}\, {}^{RL}J_{c^+}^\alpha f(d))
\le m \varphi(a) + m^2 \varphi(b) - \frac{m \Gamma(\alpha + 1)}{(d - c)^\alpha}\,
{}^{RL}J_{c^+}^\alpha (s \mapsto \varphi(m f(s)))(d)$. -/
theorem mConvexOn_jensen_mercer_rlIntegralLeft {c d a b m α : ℝ}
    (hcd : c < d) (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1) (hα : 0 < α)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    φ (m * a + m ^ 2 * b -
        (m ^ 2 * Real.Gamma (α + 1) / (d - c) ^ α) * rlIntegralLeft α c f d) ≤
      m * φ a + m ^ 2 * φ b -
        (m * Real.Gamma (α + 1) / (d - c) ^ α) *
          rlIntegralLeft α c (fun s ↦ φ (m * f s)) d := by
  let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
  have hderiv_pos : ∀ s ∈ Ioo c d, 0 < deriv (id : ℝ → ℝ) s := fun _ _ ↦ by simp
  obtain ⟨hint, hnorm⟩ := integrableOn_and_genKernelNorm_rlPower hcd hα continuousOn_id
    (fun _ _ ↦ differentiableAt_id) hderiv_pos
  have hG_pos : ∀ x ∈ Ioc 0 (id d - id c), 0 < G x α := fun x hx ↦
    mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 (1 - α))
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel id G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo continuousOn_id hderiv_pos hG_pos hs).1
  have hle :=
    (mConvexOn_jensen_mercer_genFractionalIntegralLeft hcd ha hb hm hT_pos hint hf_meas hf_mem
      hφ_cont hφ).2
  rwa [hnorm, id_eq, id_eq, div_div_eq_mul_div, div_div_eq_mul_div,
    genFractionalIntegralLeft_id_eq_rlIntegralLeft,
    genFractionalIntegralLeft_id_eq_rlIntegralLeft] at hle

/-- **Hadamard Fractional Jensen–Mercer Inequality for Continuous $m$-Convex Functions**: for
$0 < c < d$, $a \le 0 \le b$, $m \in (0, 1]$, $\alpha > 0$, measurable $f$ mapping $[c, d]$ into
$[a, b]$, and continuous $m$-convex $\varphi$ on $[a, b]$,
$\varphi(m a + m^2 b - \frac{m^2 \Gamma(\alpha + 1)}{(\log(d / c))^\alpha}\, H_{c^+}^\alpha f(d))
\le m \varphi(a) + m^2 \varphi(b) - \frac{m \Gamma(\alpha + 1)}{(\log(d / c))^\alpha}\,
H_{c^+}^\alpha (s \mapsto \varphi(m f(s)))(d)$. -/
theorem mConvexOn_jensen_mercer_hadamardIntegralLeft {c d a b m α : ℝ}
    (hc : 0 < c) (hcd : c < d) (ha : a ≤ 0) (hb : 0 ≤ b) (hm : m ∈ Ioc (0 : ℝ) 1) (hα : 0 < α)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ s ∈ Icc c d, f s ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b)) (hφ : MConvexOn m (Icc a b) φ) :
    φ (m * a + m ^ 2 * b -
        (m ^ 2 * Real.Gamma (α + 1) / (Real.log (d / c)) ^ α) * hadamardIntegralLeft α c f d) ≤
      m * φ a + m ^ 2 * φ b -
        (m * Real.Gamma (α + 1) / (Real.log (d / c)) ^ α) *
          hadamardIntegralLeft α c (fun s ↦ φ (m * f s)) d := by
  let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
  have hd : 0 < d := hc.trans hcd
  have hg_cont : ContinuousOn Real.log (Icc c d) :=
    Real.continuousOn_log.mono fun _ ht ↦ (lt_of_lt_of_le hc ht.1).ne'
  have hg_diff : ∀ s ∈ Ioo c d, DifferentiableAt ℝ Real.log s := fun _ hs ↦
    Real.differentiableAt_log (hc.trans hs.1).ne'
  have hg_pos : ∀ s ∈ Ioo c d, 0 < deriv Real.log s := fun s hs ↦ by
    rw [Real.deriv_log]; exact inv_pos.mpr (hc.trans hs.1)
  obtain ⟨hint, hnorm⟩ := integrableOn_and_genKernelNorm_rlPower hcd hα hg_cont hg_diff hg_pos
  have hG_pos : ∀ x ∈ Ioc 0 (Real.log d - Real.log c), 0 < G x α := fun x hx ↦
    mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 (1 - α))
  have hT_pos : ∀ s ∈ Ioo c d, 0 < genKernel Real.log G d s α := fun _ hs ↦
    (genKernel_pos_of_mem_Ioo hg_cont hg_pos hG_pos hs).1
  have hle :=
    (mConvexOn_jensen_mercer_genFractionalIntegralLeft hcd ha hb hm hT_pos hint hf_meas hf_mem
      hφ_cont hφ).2
  rwa [hnorm, ← Real.log_div hd.ne' hc.ne', div_div_eq_mul_div, div_div_eq_mul_div,
    genFractionalIntegralLeft_log_eq_hadamardIntegralLeft hc.le,
    genFractionalIntegralLeft_log_eq_hadamardIntegralLeft hc.le] at hle

/-! ### 5. Intended-Domain Non-Vacuity Benchmarks -/

/-- Explicit convex function on $[0, 1]$ discontinuous at **both** endpoints:
$\varphi(t) = 1$ at $t = 0$, $\varphi(t) = 2$ at $t = 1$, and $\varphi(t) = t^2$ otherwise. -/
noncomputable def discontinuousTwoEndpointPhi (t : ℝ) : ℝ :=
  if t = 0 then 1 else if t = 1 then 2 else t ^ 2

/-- Definitional unfolding of `discontinuousTwoEndpointPhi`. -/
lemma discontinuousTwoEndpointPhi_def (t : ℝ) :
    discontinuousTwoEndpointPhi t = if t = 0 then 1 else if t = 1 then 2 else t ^ 2 := by
  rw [discontinuousTwoEndpointPhi]

private lemma convexOn_discontinuousTwoEndpointPhi :
    ConvexOn ℝ (Icc (0 : ℝ) 1) discontinuousTwoEndpointPhi := by
  refine ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, discontinuousTwoEndpointPhi_def]
  by_cases hz0 : u * x + v * y = 0
  · have hux : u * x = 0 := by nlinarith [hx.1, hy.1]
    have hvy : v * y = 0 := by nlinarith [hx.1, hy.1]
    have hux_val : u * (if x = 0 then (1 : ℝ) else if x = 1 then 2 else x ^ 2) = u := by
      rcases mul_eq_zero.mp hux with rfl | rfl <;> simp
    have hvy_val : v * (if y = 0 then (1 : ℝ) else if y = 1 then 2 else y ^ 2) = v := by
      rcases mul_eq_zero.mp hvy with rfl | rfl <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz0 h, hux_val, hvy_val, huv]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    by_cases hz1 : u * x + v * y = 1
    · have hux1 : u * (1 - x) = 0 := by nlinarith [hx.2, hy.2, huv]
      have hvy1 : v * (1 - y) = 0 := by nlinarith [hx.2, hy.2, huv]
      have hux_val : u * (if x = 0 then (1 : ℝ) else if x = 1 then 2 else x ^ 2) = 2 * u := by
        rcases mul_eq_zero.mp hux1 with rfl | hx1
        · simp
        · have hx_eq : x = 1 := by linarith
          simp [hx_eq, mul_comm]
      have hvy_val : v * (if y = 0 then (1 : ℝ) else if y = 1 then 2 else y ^ 2) = 2 * v := by
        rcases mul_eq_zero.mp hvy1 with rfl | hy1
        · simp
        · have hy_eq : y = 1 := by linarith
          simp [hy_eq, mul_comm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hz1 h, hux_val, hvy_val]
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz1]
      have hsq : (u * x + v * y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2 := by
        have hdiff : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 = u * v * (x - y) ^ 2 := by
          rw [show v = 1 - u by linarith]; ring
        nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x - y))]
      have hx_le : x ^ 2 ≤ if x = 0 then (1 : ℝ) else if x = 1 then 2 else x ^ 2 := by
        split_ifs with hx0 hx1
        · subst hx0; norm_num
        · subst hx1; norm_num
        · exact le_rfl
      have hy_le : y ^ 2 ≤ if y = 0 then (1 : ℝ) else if y = 1 then 2 else y ^ 2 := by
        split_ifs with hy0 hy1
        · subst hy0; norm_num
        · subst hy1; norm_num
        · exact le_rfl
      exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hx_le hu)
        (mul_le_mul_of_nonneg_left hy_le hv))

private lemma not_continuousWithinAt_discontinuousTwoEndpointPhi_zero :
    ¬ ContinuousWithinAt discontinuousTwoEndpointPhi (Icc (0 : ℝ) 1) 0 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le.trans (by norm_num)⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hval := hball ht_mem ht_dist
  have hφt : discontinuousTwoEndpointPhi t = t ^ 2 := by
    rw [discontinuousTwoEndpointPhi_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
  have hφ0 : discontinuousTwoEndpointPhi 0 = 1 := by simp [discontinuousTwoEndpointPhi_def]
  rw [Real.dist_eq, hφt, hφ0, abs_lt] at hval
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith
  linarith

private lemma not_continuousWithinAt_discontinuousTwoEndpointPhi_one :
    ¬ ContinuousWithinAt discontinuousTwoEndpointPhi (Icc (0 : ℝ) 1) 1 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  let t : ℝ := max (1 - δ / 2) (1 / 2)
  have ht_ge : 1 / 2 ≤ t := le_max_right _ _
  have ht_lt : t < 1 := max_lt (by linarith) (by norm_num)
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht_lt.le⟩
  have ht_dist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
    have h1 : 1 - δ / 2 ≤ t := le_max_left _ _
    linarith
  have hval := hball ht_mem ht_dist
  have hφt : discontinuousTwoEndpointPhi t = t ^ 2 := by
    rw [discontinuousTwoEndpointPhi_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h ht_lt.ne]
  have hφ1 : discontinuousTwoEndpointPhi 1 = 2 := by simp [discontinuousTwoEndpointPhi_def]
  rw [Real.dist_eq, hφt, hφ1, abs_lt] at hval
  have hsq : t ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Joint Discontinuous-Endpoint Non-Vacuity Benchmark**: on $[0, 1]$ equipped with Lebesgue
probability measure `volume.restrict (Icc 0 1)` and $f(x) = \max(0, \min(1, x))$ (equal to
$\mathrm{id}$ on $[0, 1]$), `discontinuousTwoEndpointPhi` is convex on $[0, 1]$ yet discontinuous
at **both** endpoints $0$ and $1$, and satisfies all hypotheses and conclusions of
`convexOn_jensen_mercer_integral_Icc` and `convexOn_jensen_mercer_integral_Icc_ae`. -/
theorem convexOn_jensen_mercer_discontinuous_Icc_benchmark :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    let φ := discontinuousTwoEndpointPhi
    IsProbabilityMeasure μ ∧
      Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ᵐ x ∂μ, id x ∈ Icc (0 : ℝ) 1) ∧
      ConvexOn ℝ (Icc (0 : ℝ) 1) φ ∧
      ¬ ContinuousWithinAt φ (Icc (0 : ℝ) 1) 0 ∧
      ¬ ContinuousWithinAt φ (Icc (0 : ℝ) 1) 1 ∧
      Integrable f μ ∧ Integrable (φ ∘ f) μ ∧ Integrable (φ ∘ id) μ ∧
      φ (0 + 1 - ∫ x, id x ∂μ) ≤ φ 0 + φ 1 - ∫ x, φ (id x) ∂μ ∧
      φ (0 + 1 - ∫ x, f x ∂μ) ≤ φ 0 + φ 1 - ∫ x, φ (f x) ∂μ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let f : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hf_meas : Measurable f :=
    measurable_const.max (measurable_const.min measurable_id)
  have hf_mem : ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 (min 1 x), max_le zero_le_one (min_le_left 1 x)⟩
  have hid_mem : ∀ᵐ x ∂μ, id x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hconv := convexOn_discontinuousTwoEndpointPhi
  obtain ⟨hf_int, hφf_int, hle_f⟩ :=
    convexOn_jensen_mercer_integral_Icc (μ := μ) zero_le_one hf_meas hf_mem hconv
  obtain ⟨_, hφid_int, hle_id⟩ :=
    convexOn_jensen_mercer_integral_Icc_ae (μ := μ) zero_le_one measurable_id.aemeasurable
      hid_mem hconv
  exact ⟨hprob, hf_meas, hf_mem, hid_mem, hconv,
    not_continuousWithinAt_discontinuousTwoEndpointPhi_zero,
    not_continuousWithinAt_discontinuousTwoEndpointPhi_one,
    hf_int, hφf_int, hφid_int, hle_id, hle_f⟩

/-- **Joint Fractional Weakly-Singular Non-Vacuity Benchmark at Order $\alpha = 1 / 2$**: on
$[c, d] = [0, 1]$ and $[a, b] = [-1, 2]$ at fractional order $\alpha = 1 / 2$ (weakly singular
kernel $(1 - s)^{-1 / 2}$) and $m = 1 / 2$, with $f(s) = 3 s - 1$ and $\varphi(z) = z^2 - z$,
all kernel regularity, Jacobian normalization, $L^1[0, 1]$ weighted integrability, continuity, and
$m$-convexity hypotheses and conclusions hold jointly. -/
theorem mConvexOn_jensen_mercer_fractional_half_benchmark :
    let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
    let T := genKernel id G
    let α : ℝ := 1 / 2
    let m : ℝ := 1 / 2
    let f : ℝ → ℝ := fun s ↦ 3 * s - 1
    let φ : ℝ → ℝ := fun z ↦ z ^ 2 - z
    IsGenFractionalKernelOrder id G α 0 1 ∧
      IntegrableOn (fun s ↦ 1 / T 1 s α) (Ioo 0 1) ∧
      genKernelNorm T 0 1 α = (∫ x in Ioo 0 (id 1 - id 0), 1 / G x α) ∧
      genKernelNorm T 0 1 α = 1 / Real.Gamma (3 / 2) ∧
      Measurable f ∧ (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (-1 : ℝ) 2) ∧
      ContinuousOn φ (Icc (-1 : ℝ) 2) ∧ MConvexOn m (Icc (-1 : ℝ) 2) φ ∧
      IntegrableOn (fun s ↦ f s / T 1 s α) (Icc 0 1) ∧
      IntegrableOn (fun s ↦ φ (m * f s) / T 1 s α) (Icc 0 1) ∧
      φ (m * (-1) + m ^ 2 * 2 -
          (m ^ 2 / genKernelNorm T 0 1 α) * ∫ s in Icc 0 1, f s / T 1 s α) ≤
        m * φ (-1) + m ^ 2 * φ 2 -
          (m / genKernelNorm T 0 1 α) * ∫ s in Icc 0 1, φ (m * f s) / T 1 s α ∧
      φ (m * (-1) + m ^ 2 * 2 -
          (m ^ 2 * Real.Gamma (α + 1) / (1 - 0) ^ α) * rlIntegralLeft α 0 f 1) ≤
        m * φ (-1) + m ^ 2 * φ 2 -
          (m * Real.Gamma (α + 1) / (1 - 0) ^ α) *
            rlIntegralLeft α 0 (fun s ↦ φ (m * f s)) 1 := by
  let G : ℝ → ℝ → ℝ := fun x β ↦ Real.Gamma β * x ^ (1 - β)
  let α : ℝ := 1 / 2
  let m : ℝ := 1 / 2
  let f : ℝ → ℝ := fun s ↦ 3 * s - 1
  let φ : ℝ → ℝ := fun z ↦ z ^ 2 - z
  have hk : IsGenFractionalKernelOrder id G α 0 1 :=
    isGenFractionalKernelOrder_id le_rfl zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨hint, hnorm_val⟩ :=
    integrableOn_and_genKernelNorm_rlPower zero_lt_one (by norm_num : (0 : ℝ) < α)
      continuousOn_id (fun _ _ ↦ differentiableAt_id) (fun _ _ ↦ by simp)
  have hnorm_gamma : genKernelNorm (genKernel id G) 0 1 α = 1 / Real.Gamma (3 / 2) := by
    rw [hnorm_val]; norm_num [α]
  have hf_meas : Measurable f := by fun_prop
  have hf_mem : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (-1 : ℝ) 2 := fun s hs ↦
    ⟨by dsimp only [f]; linarith [hs.1], by dsimp only [f]; linarith [hs.2]⟩
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 2) :=
    (by fun_prop : Continuous φ).continuousOn
  have hconv_φ : ConvexOn ℝ (Icc (-1 : ℝ) 2) φ := by
    refine ⟨convex_Icc (-1) 2, fun x _ y _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul, φ]
    have hdiff : u * (x ^ 2 - x) + v * (y ^ 2 - y) -
        ((u * x + v * y) ^ 2 - (u * x + v * y)) = u * v * (x - y) ^ 2 := by
      rw [show v = 1 - u by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x - y))]
  have hmConvex : MConvexOn m (Icc (-1 : ℝ) 2) φ :=
    mConvexOn_of_convexOn_map_zero_nonpos hconv_φ ⟨by norm_num, by norm_num⟩
      (by norm_num [φ]) ⟨by norm_num [m], by norm_num [m]⟩
  have ha : (-1 : ℝ) ≤ 0 := by norm_num
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hm : m ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [m], by norm_num [m]⟩
  obtain ⟨hjac, hf_L1, hφmf_L1, hle_gen⟩ :=
    mConvexOn_jensen_mercer_isGenFractionalKernelOrder hk ha hb hm hf_meas hf_mem hφ_cont
      hmConvex hint
  have hle_rl :=
    mConvexOn_jensen_mercer_rlIntegralLeft zero_lt_one ha hb hm (by norm_num : (0 : ℝ) < α)
      hf_meas hf_mem hφ_cont hmConvex
  exact ⟨hk, hint, hjac, hnorm_gamma, hf_meas, hf_mem, hφ_cont, hmConvex, hf_L1, hφmf_L1,
    hle_gen, hle_rl⟩

end Papers.arxiv_2202_03145
