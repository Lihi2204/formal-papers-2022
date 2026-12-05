/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2212_05809.Defs
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bogovskii Operators and Integration by Parts on Reference Domains

Formalizes Lemma 2.1 and the `θ`-derivative commutation property
`\eqref{eq: divV'=rur'}` from `arXiv:2212.05809` by instantiating
`TauCeti.PDE.exists_bogovskii_starShaped` on the fixed star-shaped reference domains
`(0, 1) × (0, 1)` and `(0, 1) × (0, 2π) × (0, 1)`, together with integration by parts for
`W^{1,2}_0` and `H^1_0` vector fields against `C^1` functions.

## Main declarations

* `Papers.arxiv_2212_05809.unitSquareOpen`, `Papers.arxiv_2212_05809.unitBox3DOpen`:
  bounded star-shaped open reference boxes `(0, 1) × (0, 1)` and `(0, 1) × (0, 2π) × (0, 1)`.
* `Papers.arxiv_2212_05809.exists_bogovskii_unitSquare`,
  `Papers.arxiv_2212_05809.exists_bogovskii_unitBox3D`:
  continuous linear Bogovskii divergence right-inverses on `unitSquareOpen` and `unitBox3DOpen`
  (Lemma 2.1).
* `Papers.arxiv_2212_05809.integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul`,
  `Papers.arxiv_2212_05809.integral_mul_sobolevDivH10L_unitSquare`,
  `Papers.arxiv_2212_05809.integral_mul_sobolevDivH10L_unitBox3D`:
  integration by parts for `W^{1,2}_0` and `H^1_0` fields against `C^1` functions.
* `Papers.arxiv_2212_05809.hasDerivAt_bogovskii_unitSquare`,
  `Papers.arxiv_2212_05809.bogovskii_deriv_div_and_bound_unitSquare`:
  commutation of the 2D Bogovskii operator with `θ`-differentiation (`\eqref{eq: divV'=rur'}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809):
* Lemma 2.1: `exists_bogovskii_unitSquare`,
  `exists_bogovskii_unitBox3D`.
* Section 3.1 (`\eqref{eq: divV'=rur'}`): `hasDerivAt_bogovskii_unitSquare`,
  `bogovskii_deriv_div_and_bound_unitSquare`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section ReferenceDomains

private lemma convex_mem_Ioo {a b y z t : ℝ} (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * y + t * z ∈ Ioo a b := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hy
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    exact ⟨by nlinarith [hy.1, hz.1, ht.2], by nlinarith [hy.2, hz.2, ht.2]⟩

/-- Open unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareOpen : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}
  is_open' :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

@[simp]
lemma mem_unitSquareOpen (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpen ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 :=
  Iff.rfl

lemma mem_unitSquareOpen_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 :=
  Iff.rfl

/-- `unitSquareOpen` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
lemma bornology_isBounded_unitSquareOpen :
    Bornology.IsBounded (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
  intro x hx
  rw [mem_unitSquareOpen_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

/-- `unitSquareOpen` is star-shaped with respect to the open ball of radius `1 / 4` centered at
`(1 / 2, 1 / 2)`. -/
lemma isStarShapedWrtBall_unitSquareOpen :
    TauCeti.PDE.IsStarShapedWrtBall (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![1 / 2, 1 / 2]) (1 / 4) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hball : ball x₀ (1 / 4) ⊆ (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 : |z 0 - 1 / 2| < 1 / 4 := by
      simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) 0).trans_lt hz
    have h1 : |z 1 - 1 / 2| < 1 / 4 := by
      simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) 1).trans_lt hz
    rw [abs_sub_lt_iff] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [TauCeti.PDE.isStarShapedWrtBall_iff]
  refine ⟨by norm_num, hball, fun y hy z hz t ht ↦ ?_⟩
  have hz' := hball hz
  exact ⟨convex_mem_Ioo hy.1 hz'.1 ht, convex_mem_Ioo hy.2 hz'.2 ht⟩

/-- Open cylindrical parameter box `(0, 1) × (0, 2π) × (0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def unitBox3DOpen : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 (2 * Real.pi) ∧ x 2 ∈ Ioo 0 1}
  is_open' :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))

@[simp]
lemma mem_unitBox3DOpen (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitBox3DOpen ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 (2 * Real.pi) ∧ x 2 ∈ Ioo 0 1 :=
  Iff.rfl

lemma mem_unitBox3DOpen_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))) ↔
      x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 (2 * Real.pi) ∧ x 2 ∈ Ioo 0 1 :=
  Iff.rfl

/-- `unitBox3DOpen` is bounded in `EuclideanSpace ℝ (Fin 3)`. -/
lemma bornology_isBounded_unitBox3DOpen :
    Bornology.IsBounded (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 10)).subset ?_
  intro x hx
  rw [mem_unitBox3DOpen_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  nlinarith [hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2.1, hx.2.2.2]

/-- `unitBox3DOpen` is star-shaped with respect to the open ball of radius `1 / 4` centered at
`(1 / 2, π, 1 / 2)`. -/
lemma isStarShapedWrtBall_unitBox3DOpen :
    TauCeti.PDE.IsStarShapedWrtBall (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![1 / 2, Real.pi, 1 / 2]) (1 / 4) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, Real.pi, 1 / 2]
  have hball : ball x₀ (1 / 4) ⊆ (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 : |z 0 - 1 / 2| < 1 / 4 := by
      simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) 0).trans_lt hz
    have h1 : |z 1 - Real.pi| < 1 / 4 := by
      simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) 1).trans_lt hz
    have h2 : |z 2 - 1 / 2| < 1 / 4 := by
      simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x₀) 2).trans_lt hz
    rw [abs_sub_lt_iff] at h0 h1 h2
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [TauCeti.PDE.isStarShapedWrtBall_iff]
  refine ⟨by norm_num, hball, fun y hy z hz t ht ↦ ?_⟩
  have hz' := hball hz
  exact ⟨convex_mem_Ioo hy.1 hz'.1 ht, convex_mem_Ioo hy.2.1 hz'.2.1 ht,
    convex_mem_Ioo hy.2.2 hz'.2.2 ht⟩

end ReferenceDomains

section BogovskiiAndIBP

/-- **Lemma 2.1(i)**: continuous linear Bogovskii divergence
right-inverse `B₀ : L²((0, 1)²) →L[ℝ] H¹₀((0, 1)²; ℝ²)` with operator norm independent of `R`
and `θ`. -/
theorem exists_bogovskii_unitSquare :
    ∃ B0 : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
        TauCeti.PDE.SobolevH10Vec unitSquareOpen,
      ∀ g : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))),
        ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
          (g : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 →
        TauCeti.PDE.sobolevDivH10L (B0 g) = g := by
  obtain ⟨B0, _, hdiv, _⟩ := TauCeti.PDE.exists_bogovskii_starShaped (by decide : 0 < 2)
    bornology_isBounded_unitSquareOpen isStarShapedWrtBall_unitSquareOpen
  exact ⟨B0, hdiv⟩

/-- **Lemma 2.1(ii)**: continuous linear Bogovskii divergence
right-inverse `B₀ : L²((0, 1) × (0, 2π) × (0, 1)) →L[ℝ] H¹₀((0, 1) × (0, 2π) × (0, 1); ℝ³)`
with operator norm independent of `R`. -/
theorem exists_bogovskii_unitBox3D :
    ∃ B0 : Lp ℝ 2 (volume.restrict (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ]
        TauCeti.PDE.SobolevH10Vec unitBox3DOpen,
      ∀ g : Lp ℝ 2 (volume.restrict (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3)))),
        ∫ x in (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))),
          (g : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 →
        TauCeti.PDE.sobolevDivH10L (B0 g) = g := by
  obtain ⟨B0, _, hdiv, _⟩ := TauCeti.PDE.exists_bogovskii_starShaped (by decide : 0 < 3)
    bornology_isBounded_unitBox3DOpen isStarShapedWrtBall_unitBox3DOpen
  exact ⟨B0, hdiv⟩

/-- Every continuous function on a bounded open set `U ⊆ ℝ^d` belongs to `L²(U)`. -/
lemma memLp_two_of_continuous_of_isBounded {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.mono_exponent (q := ⊤)
    (memLp_top_of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' U.isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))) le_top

/-- Integration by parts for a scalar `w ∈ W^{1,2}_0(U)` against a `C^1` function `g` on a
bounded open domain `U ⊆ ℝ^d`. -/
theorem integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (i : Fin d) (w : TauCeti.W1p0 volume U 2) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        g x * TauCeti.PDE.w1pPartialDerivL i (w : TauCeti.W1p volume U 2) x =
      -∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ g x (EuclideanSpace.single i 1) *
          TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hdg_cont : Continuous (fun x ↦ fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_mem := memLp_two_of_continuous_of_isBounded hbdd hg.continuous
  have hdg_mem := memLp_two_of_continuous_of_isBounded hbdd hdg_cont
  let gLp := hg_mem.toLp g
  let dgLp := hdg_mem.toLp (fun x ↦ fderiv ℝ g x v)
  let S : Set (TauCeti.W1p volume U 2) :=
    {u | ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
            g x * TauCeti.PDE.w1pPartialDerivL i u x =
          -∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
            fderiv ℝ g x v * TauCeti.W1p.value u x}
  have hL_eq (u : TauCeti.W1p volume U 2) :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        g x * TauCeti.PDE.w1pPartialDerivL i u x) = ⟪gLp, TauCeti.PDE.w1pPartialDerivL i u⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]; simp [RCLike.inner_apply, mul_comm]
  have hR_eq (u : TauCeti.W1p volume U 2) :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ g x v * TauCeti.W1p.value u x) = ⟪dgLp, TauCeti.W1p.valueL u⟫_ℝ := by
    rw [L2.inner_def, TauCeti.W1p.valueL_apply]
    refine integral_congr_ae ?_
    filter_upwards [hdg_mem.coeFn_toLp] with x hx
    rw [hx]; simp [RCLike.inner_apply, mul_comm]
  have hS_closed : IsClosed S := by
    have h1 : Continuous (fun u : TauCeti.W1p volume U 2 ↦
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.PDE.w1pPartialDerivL i u x) := by
      simp_rw [hL_eq]
      exact (innerSL ℝ gLp).continuous.comp (TauCeti.PDE.w1pPartialDerivL i).continuous
    have h2 : Continuous (fun u : TauCeti.W1p volume U 2 ↦
        -∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), fderiv ℝ g x v * TauCeti.W1p.value u x) := by
      simp_rw [hR_eq]
      exact ((innerSL ℝ dgLp).continuous.comp TauCeti.W1p.valueL.continuous).neg
    exact isClosed_eq h1 h2
  refine TauCeti.w1p0Submodule_subset_of_isClosed hS_closed (fun φ ↦ ?_) w.2
  change ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        g x * TauCeti.PDE.w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x =
      -∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ g x v * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x
  have hL_ae :
      (fun x ↦ g x * TauCeti.PDE.w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x)
        =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v • g x := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ),
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ] with x hx hgφ
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ] at hx
    rw [hx, hgφ]
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      (φ.contDiff.differentiable (by simp)) x
    rw [hdiff.lineDeriv_eq_fderiv, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      real_inner_comm]
    simp only [smul_eq_mul, mul_comm]
  have hR_ae :
      (fun x ↦ fderiv ℝ g x v * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x)
        =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • fderiv ℝ g x v := by
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φ]
      with x hx
    rw [hx]; simp only [smul_eq_mul, mul_comm]
  rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae,
    TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v,
    TauCeti.setIntegral_smul_eq_integral_smul φ]
  have hweak : TauCeti.HasWeakFDerivOn volume U g (fderiv ℝ g) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hg.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
      fun x _ ↦ (hg.differentiable one_ne_zero) x
  exact (TauCeti.hasWeakFDerivOn_iff.1 hweak v).integral_lineDeriv_smul_eq_neg_integral_smul φ

private theorem integral_mul_sobolevDivH10L_of_isBounded {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (V : TauCeti.PDE.SobolevH10Vec U) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        g x * (TauCeti.PDE.sobolevDivH10L V : EuclideanSpace ℝ (Fin d) → ℝ) x =
      -∑ i : Fin d, ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        fderiv ℝ g x (EuclideanSpace.single i 1) *
          TauCeti.W1p.value (V i : TauCeti.W1p volume U 2) x := by
  have hg_mem := memLp_two_of_continuous_of_isBounded hbdd hg.continuous
  let gLp := hg_mem.toLp g
  have hinner (f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), g x * f x) = ⟪gLp, f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]; simp [RCLike.inner_apply, mul_comm]
  rw [hinner, TauCeti.PDE.sobolevDivH10L_apply, TauCeti.PDE.sobolevDivL_apply, inner_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hinner, TauCeti.PDE.sobolevH10VecInclL_apply]
  exact integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul hbdd hg i (V i)

/-- Integration by parts for the weak divergence of `V ∈ H¹₀(unitSquareOpen; ℝ²)` against a `C^1`
function `g` on `ℝ²`. -/
theorem integral_mul_sobolevDivH10L_unitSquare
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 1 g)
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) :
    ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
        g x * (TauCeti.PDE.sobolevDivH10L V : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      -∑ i : Fin 2, ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ g x (EuclideanSpace.single i 1) *
          TauCeti.W1p.value (V i : TauCeti.W1p volume unitSquareOpen 2) x :=
  integral_mul_sobolevDivH10L_of_isBounded bornology_isBounded_unitSquareOpen hg V

/-- Integration by parts for the weak divergence of `V ∈ H¹₀(unitBox3DOpen; ℝ³)` against a `C^1`
function `g` on `ℝ³`. -/
theorem integral_mul_sobolevDivH10L_unitBox3D
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g)
    (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen) :
    ∫ x in (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))),
        g x * (TauCeti.PDE.sobolevDivH10L V : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      -∑ i : Fin 3, ∫ x in (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))),
        fderiv ℝ g x (EuclideanSpace.single i 1) *
          TauCeti.W1p.value (V i : TauCeti.W1p volume unitBox3DOpen 2) x :=
  integral_mul_sobolevDivH10L_of_isBounded bornology_isBounded_unitBox3DOpen hg V

/-- **Commutation of the 2D Bogovskii operator with `θ`-differentiation**: if
`γ : ℝ → L²(unitSquareOpen)` is differentiable at `θ` with derivative `γ'`, then
`φ ↦ B₀ (γ φ)` is differentiable at `θ` with derivative `B₀ γ'`. -/
theorem hasDerivAt_bogovskii_unitSquare
    (B0 : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    {γ : ℝ → Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))}
    {γ' : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))}
    {θ : ℝ} (hγ : HasDerivAt γ γ' θ) :
    HasDerivAt (fun φ ↦ B0 (γ φ)) (B0 γ') θ :=
  B0.hasFDerivAt.comp_hasDerivAt θ hγ

/-- **Derivative divergence and gradient bound (`\eqref{eq: divV'=rur'}`)**: if `γ(φ)` has zero
mean on `unitSquareOpen` for all `φ` and `HasDerivAt γ γ' θ`, then `γ'` also has zero mean,
`div (B₀ γ') = γ'`, and `‖B₀ γ'‖ ≤ ‖B₀‖ * ‖γ'‖`. -/
theorem bogovskii_deriv_div_and_bound_unitSquare
    {B0 : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      TauCeti.PDE.SobolevH10Vec unitSquareOpen}
    (hB0 : ∀ g : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))),
      ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
        (g : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 →
      TauCeti.PDE.sobolevDivH10L (B0 g) = g)
    {γ : ℝ → Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))}
    {γ' : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))}
    {θ : ℝ} (hγ : HasDerivAt γ γ' θ)
    (hmean : ∀ φ : ℝ, ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
      (γ φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) :
    (∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
        (γ' : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) ∧
      TauCeti.PDE.sobolevDivH10L (B0 γ') = γ' ∧
      ‖B0 γ'‖ ≤ ‖B0‖ * ‖γ'‖ := by
  have : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using bornology_isBounded_unitSquareOpen.measure_lt_top⟩
  let oneLp :=
    Lp.const 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
  have hinner (g : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))) :
      (∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
        (g : EuclideanSpace ℝ (Fin 2) → ℝ) x) = ⟪oneLp, g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x hx
    rw [hx]; simp [RCLike.inner_apply]
  have hd : HasDerivAt (fun φ ↦ ⟪oneLp, γ φ⟫_ℝ) ⟪oneLp, γ'⟫_ℝ θ :=
    (innerSL ℝ oneLp).hasFDerivAt.comp_hasDerivAt θ hγ
  have hconst : (fun φ ↦ ⟪oneLp, γ φ⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
    funext φ; rw [← hinner, hmean φ]
  rw [hconst] at hd
  have hmean' : ∫ x in (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))),
      (γ' : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
    rw [hinner]
    exact hd.unique (hasDerivAt_const θ (0 : ℝ))
  exact ⟨hmean', hB0 γ' hmean', B0.le_opNorm γ'⟩

end BogovskiiAndIBP

end Papers.arxiv_2212_05809
