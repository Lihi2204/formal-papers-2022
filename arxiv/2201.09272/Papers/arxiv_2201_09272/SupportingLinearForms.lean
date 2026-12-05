

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Antonio J. Ureña, "An
   antimaximum principle for periodic solutions of a forced oscillator", arXiv:2201.09272,
   https://arxiv.org/abs/2201.09272, DOI: https://doi.org/10.1142/S0219199722500419. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convexity and Supporting Linear Forms

This module develops supporting and strictly supporting linear forms for positively homogeneous
convex functions on finite-dimensional real normed spaces, proving that a nonlinear positively
homogeneous convex function differentiable away from the origin admits a strictly supporting
linear form.

## Main declarations

* `Convex.isPositivelyHomogeneous_iff_pos`: equivalence of `Convex.IsPositivelyHomogeneous` with
  positive scaling on strictly positive scalars.
* `Convex.isPositivelyHomogeneous_convexOn_iff_subadditive`: characterization of global convexity
  as subadditivity for positively homogeneous functions.
* `Convex.IsSupportingLinearForm`, `Convex.isSupportingLinearForm_iff`,
  `Convex.isSupportingLinearForm_comp_linearEquiv_iff`: supporting linear forms and linear
  equivalence transfer.
* `Convex.IsStrictlySupportingLinearForm`, `Convex.isStrictlySupportingLinearForm_iff`,
  `Convex.IsStrictlySupportingLinearForm.isSupportingLinearForm`,
  `Convex.isStrictlySupportingLinearForm_comp_linearEquiv_iff`,
  `Convex.IsStrictlySupportingLinearForm.add_neg_pos`: strictly supporting linear forms and the
  necessary strict positivity condition `0 < ρ z + ρ (-z)`.
* `Convex.isConstant_of_convexOn_tendsto_div_norm_zero`: any globally convex function on a real
  normed space with sublinear growth `f h / ‖h‖ → 0` at infinity is constant.
* `Convex.add_neg_pos_of_differentiableAt`: strict positivity `0 < ρ z + ρ (-z)` at every
  nonzero point of differentiability for a nonlinear positively homogeneous convex function on a
  finite-dimensional real normed space.
* `Convex.exists_isStrictlySupportingLinearForm_of_add_neg_pos`: existence of a strictly
  supporting linear form from the strict positivity condition `0 < ρ z + ρ (-z)` on a
  finite-dimensional real normed space.
* `Convex.exists_isStrictlySupportingLinearForm`: existence of a strictly supporting linear form
  for a nonlinear positively homogeneous convex function differentiable away from the origin on a
  finite-dimensional real normed space.
* `Convex.norm_strictlySupporting_witness_euclidean_fin_two`: concrete witness on
  `EuclideanSpace ℝ (Fin 2)` showing the Euclidean norm satisfies all hypotheses of
  `Convex.exists_isStrictlySupportingLinearForm` with `0` strictly supporting.

## Source correspondence

Corresponds to Section 2 (`Convexity and supporting linear forms`) of
`main.tex` (Albouy–Ureña, arXiv:2201.09272):
* Supporting and strictly supporting linear forms (`\label{euu1}`):
  `Convex.IsSupportingLinearForm`, `Convex.IsStrictlySupportingLinearForm`.
* Subadditivity characterization: `Convex.isPositivelyHomogeneous_convexOn_iff_subadditive`.
* Necessary strict positivity condition (`\label{eq6}`):
  `Convex.IsStrictlySupportingLinearForm.add_neg_pos`.
* `\label{lem2}`: `Convex.add_neg_pos_of_differentiableAt`.
* `\label{lem3}`: `Convex.exists_isStrictlySupportingLinearForm_of_add_neg_pos`.
* `\label{prop1}`: `Convex.exists_isStrictlySupportingLinearForm`.

## Formalization notes

In the proof of Lemma 2.3 in `main.tex`, the case `z_2 = -z_1`
states `\rho(z_2, 1) > \rho(-z_2, -1)` with a missing minus sign; the inequality required by
`\rho(z) + \rho(-z) > 0` is `\rho(z_2, 1) + \rho(-z_2, -1) > 0`, i.e.,
`\rho(z_2, 1) > -\rho(-z_2, -1)`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09272

open _root_.Convex

namespace Convex

/-! ### 1. Positive Homogeneity, Subadditivity, and Supporting Linear Forms -/

section BasicAPI

variable {E E' : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `ρ : E → ℝ` is positively homogeneous if and only if it scales homogeneously by
strictly positive real scalars (taking `t = 2` at `0` forces `ρ 0 = 0`). -/
theorem isPositivelyHomogeneous_iff_pos {ρ : E → ℝ} :
    IsPositivelyHomogeneous ρ ↔ ∀ (z : E) {t : ℝ}, 0 < t → ρ (t • z) = t * ρ z := by
  rw [isPositivelyHomogeneous_iff]
  refine ⟨fun h z _ ht ↦ h z ht.le, fun h z t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h2 := h 0 (by norm_num : (0 : ℝ) < 2)
    rw [smul_zero] at h2
    have h0 : ρ 0 = 0 := by linarith
    rw [zero_smul, zero_mul, h0]
  · exact h z ht_pos

/-- A positively homogeneous function `ρ : E → ℝ` is convex on `Set.univ` if and only if it is
subadditive: `ρ (z₁ + z₂) ≤ ρ z₁ + ρ z₂` for all `z₁, z₂ : E`. -/
theorem isPositivelyHomogeneous_convexOn_iff_subadditive {ρ : E → ℝ}
    (hρ : IsPositivelyHomogeneous ρ) :
    ConvexOn ℝ Set.univ ρ ↔ ∀ z₁ z₂ : E, ρ (z₁ + z₂) ≤ ρ z₁ + ρ z₂ := by
  refine ⟨fun hconv z₁ z₂ ↦ ?_, fun hsub ↦ ?_⟩
  · have hmid := hconv.2 (Set.mem_univ z₁) (Set.mem_univ z₂)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have h2 := isPositivelyHomogeneous_iff.mp hρ ((2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂)
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num,
      one_smul, one_smul] at h2
    simp only [smul_eq_mul] at hmid
    linarith
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    calc
      ρ (a • x + b • y) ≤ ρ (a • x) + ρ (b • y) := hsub (a • x) (b • y)
      _ = a • ρ x + b • ρ y := by
        rw [isPositivelyHomogeneous_iff.mp hρ x ha, isPositivelyHomogeneous_iff.mp hρ y hb,
          smul_eq_mul, smul_eq_mul]

/-- A linear functional `e : E →ₗ[ℝ] ℝ` is a supporting linear form for `ρ : E → ℝ` if
`e z ≤ ρ z` for every `z : E`. -/
def IsSupportingLinearForm (ρ : E → ℝ) (e : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : E, e z ≤ ρ z

@[simp, grind =] theorem isSupportingLinearForm_iff {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ} :
    IsSupportingLinearForm ρ e ↔ ∀ z : E, e z ≤ ρ z := Iff.rfl

/-- Invariance of `IsSupportingLinearForm` under a linear equivalence. -/
theorem isSupportingLinearForm_comp_linearEquiv_iff [AddCommMonoid E'] [Module ℝ E']
    {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ} (φ : E' ≃ₗ[ℝ] E) :
    IsSupportingLinearForm (ρ ∘ φ) (e.comp φ.toLinearMap) ↔ IsSupportingLinearForm ρ e := by
  refine ⟨fun h z ↦ ?_, fun h z ↦ h (φ z)⟩
  simpa [Function.comp_apply] using h (φ.symm z)

/-- A linear functional `e : E →ₗ[ℝ] ℝ` is a strictly supporting linear form for `ρ : E → ℝ` if
`e z < ρ z` for every nonzero `z : E`. -/
def IsStrictlySupportingLinearForm (ρ : E → ℝ) (e : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ z : E, z ≠ 0 → e z < ρ z

@[simp, grind =] theorem isStrictlySupportingLinearForm_iff {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ} :
    IsStrictlySupportingLinearForm ρ e ↔ ∀ z : E, z ≠ 0 → e z < ρ z := Iff.rfl

/-- Every strictly supporting linear form for a positively homogeneous function is a supporting
linear form. -/
theorem IsStrictlySupportingLinearForm.isSupportingLinearForm {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ}
    (he : IsStrictlySupportingLinearForm ρ e) (hρ : IsPositivelyHomogeneous ρ) :
    IsSupportingLinearForm ρ e := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero, hρ.map_zero]
  · exact (he z hz).le

/-- Invariance of `IsStrictlySupportingLinearForm` under a linear equivalence. -/
theorem isStrictlySupportingLinearForm_comp_linearEquiv_iff [AddCommMonoid E'] [Module ℝ E']
    {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ} (φ : E' ≃ₗ[ℝ] E) :
    IsStrictlySupportingLinearForm (ρ ∘ φ) (e.comp φ.toLinearMap) ↔
      IsStrictlySupportingLinearForm ρ e := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h' := h (φ.symm z) (fun h0 ↦ hz (by simpa using congrArg φ h0))
    simpa [Function.comp_apply] using h'
  · exact h (φ z) (fun h0 ↦ hz (φ.map_eq_zero_iff.mp h0))

end BasicAPI

section AddGroupAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `ρ : E → ℝ` admits a strictly supporting linear form, then `0 < ρ z + ρ (-z)` for every
nonzero `z : E`. -/
theorem IsStrictlySupportingLinearForm.add_neg_pos {ρ : E → ℝ} {e : E →ₗ[ℝ] ℝ}
    (he : IsStrictlySupportingLinearForm ρ e) {z : E} (hz : z ≠ 0) : 0 < ρ z + ρ (-z) := by
  have h1 := he z hz
  have h2 := he (-z) (neg_ne_zero.mpr hz)
  rw [map_neg] at h2
  linarith

end AddGroupAPI

/-! ### 2. Sublinear Convex Functions Are Constant -/

section SublinearConvex

/-- A globally convex function `f : E → ℝ` on a real normed space whose quotient `f h / ‖h‖`
tends to `0` along `Bornology.cobounded E` is constant. -/
theorem isConstant_of_convexOn_tendsto_div_norm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hlim : Filter.Tendsto (fun h ↦ f h / ‖h‖) (Bornology.cobounded E) (nhds 0)) :
    ∀ h : E, f h = f 0 := by
  have hle : ∀ v : E, f v ≤ f 0 := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · exact le_rfl
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hray : Filter.Tendsto (fun t : ℝ ↦ t • v) Filter.atTop (Bornology.cobounded E) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have hnorm : (fun t : ℝ ↦ ‖t • v‖) = fun t : ℝ ↦ |t| * ‖v‖ := by
          ext t; rw [norm_smul, Real.norm_eq_abs]
        rw [hnorm]
        exact Filter.Tendsto.atTop_mul_const hnv Filter.tendsto_abs_atTop_atTop
      have h1 : Filter.Tendsto (fun t : ℝ ↦ f (t • v) / ‖t • v‖ * ‖v‖) Filter.atTop (nhds 0) := by
        simpa using (hlim.comp hray).mul_const ‖v‖
      have h2 : Filter.Tendsto (fun t : ℝ ↦ f 0 / t) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hrhs : Filter.Tendsto
          (fun t : ℝ ↦ f 0 + f (t • v) / ‖t • v‖ * ‖v‖ - f 0 / t)
          Filter.atTop (nhds (f 0)) := by
        simpa using (tendsto_const_nhds.add h1).sub h2
      have hev : ∀ᶠ t : ℝ in Filter.atTop,
          f v ≤ f 0 + f (t • v) / ‖t • v‖ * ‖v‖ - f 0 / t := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        have h1t : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
        have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
        have hsum : (1 - t⁻¹) + t⁻¹ = 1 := sub_add_cancel 1 t⁻¹
        have hcomb := hf.2 (Set.mem_univ (0 : E)) (Set.mem_univ (t • v)) h1t htinv hsum
        rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hcomb
        simp only [smul_eq_mul] at hcomb
        have hntv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hdiv : f (t • v) / ‖t • v‖ * ‖v‖ = t⁻¹ * f (t • v) := by
          rw [hntv, div_mul_eq_div_div, div_mul_cancel₀ _ hnv.ne', div_eq_inv_mul]
        rw [hdiv, div_eq_inv_mul]
        linarith
      exact ge_of_tendsto hrhs hev
  intro h
  have hmid := hf.2 (Set.mem_univ h) (Set.mem_univ (-h))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have h0 : (2⁻¹ : ℝ) • h + (2⁻¹ : ℝ) • (-h) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [h0] at hmid
  simp only [smul_eq_mul] at hmid
  linarith [hle h, hle (-h)]

end SublinearConvex

/-! ### 3. Strict Positivity at Points of Differentiability -/

section DifferentiableStrictPositivity

private lemma add_smul_eq_of_eq_linearMap_on_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : E → ℝ} (hρ_hom : IsPositivelyHomogeneous ρ)
    (hρ_conv : ConvexOn ℝ Set.univ ρ) {H : Submodule ℝ E} {eH : H →ₗ[ℝ] ℝ}
    (heH : ∀ h : H, ρ h = eH h) (v : E) :
    ∀ (h : H) {t : ℝ}, 0 ≤ t → ρ ((h : E) + t • v) = eH h + t * ρ v := by
  have hsub := (isPositivelyHomogeneous_convexOn_iff_subadditive hρ_hom).mp hρ_conv
  let ρ₁ : H → ℝ := fun h ↦ ρ (v + (h : E)) - eH h
  have hρ₁_conv : ConvexOn ℝ Set.univ ρ₁ := by
    refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
    have hvec : v + ((a • h₁ + b • h₂ : H) : E) = a • (v + (h₁ : E)) + b • (v + (h₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
      calc
        v + (a • (h₁ : E) + b • (h₂ : E)) = (a • v + b • v) + (a • (h₁ : E) + b • (h₂ : E)) := by
          rw [hv]
        _ = (a • v + a • (h₁ : E)) + (b • v + b • (h₂ : E)) := by abel
    have hle := hρ_conv.2 (Set.mem_univ (v + (h₁ : E))) (Set.mem_univ (v + (h₂ : E))) ha hb hab
    rw [← hvec] at hle
    simp only [ρ₁, map_add, map_smul, smul_eq_mul] at hle ⊢
    linarith
  have hρ₁_bdd : ∃ M : ℝ, ∀ h : H, |ρ₁ h| ≤ M := by
    refine ⟨max |ρ v| |ρ (-v)|, fun h ↦ ?_⟩
    have hupper : ρ₁ h ≤ ρ v := by
      have h1 := hsub v (h : E)
      dsimp only [ρ₁]
      linarith [heH h]
    have hlower : -ρ (-v) ≤ ρ₁ h := by
      have h2 := hsub (v + (h : E)) (-v)
      have hadd : (v + (h : E)) + (-v) = (h : E) := by abel
      rw [hadd] at h2
      dsimp only [ρ₁]
      linarith [heH h]
    exact abs_le.mpr ⟨by linarith [le_abs_self (ρ (-v)), le_max_right |ρ v| |ρ (-v)|],
      by linarith [le_abs_self (ρ v), le_max_left |ρ v| |ρ (-v)|]⟩
  have hρ₁_lim :
      Filter.Tendsto (fun h : H ↦ ρ₁ h / ‖h‖) (Bornology.cobounded H) (nhds 0) := by
    obtain ⟨M, hM⟩ := hρ₁_bdd
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun h : H ↦ M / ‖h‖) (fun h ↦ ?_)
      (tendsto_const_nhds.div_atTop
        (tendsto_norm_atTop_iff_cobounded.mpr Filter.tendsto_id))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg h)]
    exact div_le_div_of_nonneg_right (hM h) (norm_nonneg h)
  have hρ₁_const : ∀ h : H, ρ₁ h = ρ v := by
    intro h
    have h0 := isConstant_of_convexOn_tendsto_div_norm_zero hρ₁_conv hρ₁_lim h
    simpa [ρ₁] using h0
  intro h t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [heH h]
  · have hvec : (h : E) + t • v = t • (v + ((t⁻¹ • h : H) : E)) := by
      simp only [Submodule.coe_smul_of_tower, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne',
        one_smul, add_comm]
    rw [hvec, isPositivelyHomogeneous_iff.mp hρ_hom _ ht_pos.le]
    have hEq := hρ₁_const (t⁻¹ • h)
    dsimp only [ρ₁] at hEq
    rw [map_smul, smul_eq_mul] at hEq
    have hval : ρ (v + ((t⁻¹ • h : H) : E)) = t⁻¹ * eH h + ρ v := by linarith
    rw [hval, mul_add, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]

private lemma exists_linearMap_eq_of_add_neg_eq_zero :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ {ρ : E → ℝ}, IsPositivelyHomogeneous ρ → ConvexOn ℝ Set.univ ρ →
      ∀ {z : E}, z ≠ 0 → DifferentiableAt ℝ ρ z → ρ z + ρ (-z) = 0 →
      ∃ L : E →ₗ[ℝ] ℝ, ∀ x, ρ x = L x
  | 0, E, _, _, _, hn, _, _, _, z, hz, _, _ => by
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact absurd (Subsingleton.elim z 0) hz
  | 1, E, _, _, _, hn, ρ, hρ_hom, _, z, hz, _, hzero => by
    let f : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E z
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hsub : (a - b) • z = 0 := by
        simpa [f, sub_smul, sub_eq_zero] using hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hz)
    have hf_bij : Function.Bijective f := by
      refine ⟨hf_inj, ?_⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self, hn])).mp hf_inj
    let e : ℝ ≃ₗ[ℝ] E := LinearEquiv.ofBijective f hf_bij
    refine ⟨(ρ z) • e.symm.toLinearMap, fun x ↦ ?_⟩
    set t : ℝ := e.symm x
    have hx : x = t • z := by
      have hsymm : e t = x := e.apply_symm_apply x
      simpa [e, f] using hsymm.symm
    have hL : ((ρ z) • e.symm.toLinearMap) x = t * ρ z := by
      simp [t, mul_comm]
    rw [hL, hx]
    rcases le_total 0 t with ht | ht
    · exact isPositivelyHomogeneous_iff.mp hρ_hom z ht
    · have hneg : t • z = (-t) • (-z) := by simp [smul_neg, neg_smul]
      rw [hneg, isPositivelyHomogeneous_iff.mp hρ_hom (-z) (neg_nonneg.mpr ht)]
      have hρneg : ρ (-z) = -ρ z := by linarith
      rw [hρneg]; ring
  | n + 2, E, _, _, _, hn, ρ, hρ_hom, hρ_conv, z, hz, hdiff, hzero => by
    let S : Submodule ℝ E := Submodule.span ℝ ({z} : Set E)
    obtain ⟨K, hSK⟩ := Submodule.exists_isCompl S
    have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton hz
    have hfinK : Module.finrank ℝ K = n + 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hSK
      omega
    let bK := Module.finBasisOfFinrankEq ℝ K hfinK
    let z₁ : E := (bK 0 : E)
    let φ : E →ₗ[ℝ] ℝ :=
      (bK.coord 0).comp
        ((LinearMap.snd ℝ S K).comp (Submodule.prodEquivOfIsCompl S K hSK).symm.toLinearMap)
    have hφz : φ z = 0 := by
      have hzS : z ∈ S := Submodule.subset_span (Set.mem_singleton z)
      have hpair : (Submodule.prodEquivOfIsCompl S K hSK).symm z = (⟨z, hzS⟩, 0) :=
        (Submodule.prodEquivOfIsCompl S K hSK).symm_apply_eq.mpr (by simp)
      change bK.coord 0 (LinearMap.snd ℝ S K ((Submodule.prodEquivOfIsCompl S K hSK).symm z)) = 0
      rw [hpair]
      simp
    have hφz₁ : φ z₁ = 1 := by
      have hpair : (Submodule.prodEquivOfIsCompl S K hSK).symm z₁ = (0, bK 0) :=
        (Submodule.prodEquivOfIsCompl S K hSK).symm_apply_eq.mpr (by simp [z₁])
      change bK.coord 0 (LinearMap.snd ℝ S K ((Submodule.prodEquivOfIsCompl S K hSK).symm z₁)) = 1
      rw [hpair]
      simp
    let H : Submodule ℝ E := LinearMap.ker φ
    have hzH : z ∈ H := hφz
    have hfinH : Module.finrank ℝ H = n + 1 := by
      have hrange : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        exact ⟨r • z₁, by simp [map_smul, hφz₁]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, finrank_top, Module.finrank_self, hn] at hrn
      dsimp only [H]
      omega
    let ρH : H → ℝ := ρ ∘ H.subtype
    have hρH_hom : IsPositivelyHomogeneous ρH := hρ_hom.comp_linearMap H.subtype
    have hρH_conv : ConvexOn ℝ Set.univ ρH := hρ_conv.comp_linearMap H.subtype
    have hzH_ne : (⟨z, hzH⟩ : H) ≠ 0 := fun h0 ↦ hz (congrArg Subtype.val h0)
    have hρH_diff : DifferentiableAt ℝ ρH ⟨z, hzH⟩ :=
      hdiff.comp (⟨z, hzH⟩ : H) H.subtypeL.differentiableAt
    have hρH_zero : ρH ⟨z, hzH⟩ + ρH (-⟨z, hzH⟩) = 0 := by simpa [ρH] using hzero
    obtain ⟨eH, heH⟩ := exists_linearMap_eq_of_add_neg_eq_zero (n + 1) hfinH
      hρH_hom hρH_conv hzH_ne hρH_diff hρH_zero
    have hpos_dir := add_smul_eq_of_eq_linearMap_on_submodule hρ_hom hρ_conv heH z₁
    have hneg_dir := add_smul_eq_of_eq_linearMap_on_submodule hρ_hom hρ_conv heH (-z₁)
    let g : ℝ → ℝ := fun t ↦ ρ (z + t • z₁)
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hγ : DifferentiableAt ℝ (fun t : ℝ ↦ z + t • z₁) 0 :=
        (differentiableAt_id.smul_const z₁).const_add z
      have hdiff0 : DifferentiableAt ℝ ρ (z + (0 : ℝ) • z₁) := by simpa using hdiff
      exact hdiff0.comp 0 hγ
    have hg_right : HasDerivWithinAt g (ρ z₁) (Set.Ici 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ eH ⟨z, hzH⟩ + t * ρ z₁) (ρ z₁) (Set.Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ρ z₁)).const_add (eH ⟨z, hzH⟩)
          |>.hasDerivWithinAt
      refine hlin.congr (fun t ht ↦ hpos_dir ⟨z, hzH⟩ ht) ?_
      simpa [g] using hpos_dir ⟨z, hzH⟩ le_rfl
    have hg_left : HasDerivWithinAt g (-ρ (-z₁)) (Set.Iic 0) 0 := by
      have hlin :
          HasDerivWithinAt (fun t : ℝ ↦ eH ⟨z, hzH⟩ + t * (-ρ (-z₁))) (-ρ (-z₁)) (Set.Iic 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-ρ (-z₁))).const_add (eH ⟨z, hzH⟩)
          |>.hasDerivWithinAt
      refine hlin.congr (fun t ht ↦ ?_) ?_
      · have hneg : z + t • z₁ = (⟨z, hzH⟩ : H) + (-t) • (-z₁) := by
          simp [smul_neg, neg_smul]
        rw [show g t = ρ (z + t • z₁) from rfl, hneg, hneg_dir ⟨z, hzH⟩ (neg_nonneg.mpr ht)]
        ring
      · simpa [g] using hpos_dir ⟨z, hzH⟩ le_rfl
    have hcd : ρ z₁ = -ρ (-z₁) := by
      have h1 : derivWithin g (Set.Ici 0) 0 = ρ z₁ :=
        hg_right.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h2 : derivWithin g (Set.Iic 0) 0 = -ρ (-z₁) :=
        hg_left.derivWithin (uniqueDiffWithinAt_Iic 0)
      have h3 : derivWithin g (Set.Ici 0) 0 = deriv g 0 :=
        hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h4 : derivWithin g (Set.Iic 0) 0 = deriv g 0 :=
        hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
      linarith
    have hall : ∀ (h : H) (t : ℝ), ρ ((h : E) + t • z₁) = eH h + t * ρ z₁ := by
      intro h t
      rcases le_total 0 t with ht | ht
      · exact hpos_dir h ht
      · have hneg : (h : E) + t • z₁ = (h : E) + (-t) • (-z₁) := by
          simp [smul_neg, neg_smul]
        rw [hneg, hneg_dir h (neg_nonneg.mpr ht), hcd]
        ring
    let projH : E →ₗ[ℝ] H :=
      LinearMap.codRestrict H (LinearMap.id - φ.smulRight z₁) fun x ↦ by
        simp [H, map_sub, map_smul, hφz₁]
    refine ⟨eH.comp projH + (ρ z₁) • φ, fun x ↦ ?_⟩
    have hx : x = (projH x : E) + φ x • z₁ := by
      change x = (x - φ x • z₁) + φ x • z₁
      abel
    conv_lhs => rw [hx]
    rw [hall (projH x) (φ x)]
    simp [mul_comm]

/-- If `ρ : E → ℝ` is positively homogeneous, convex on `Set.univ`, and not linear on a
finite-dimensional real normed space `E`, then `0 < ρ z + ρ (-z)` at every nonzero point `z` where
`ρ` is differentiable. -/
theorem add_neg_pos_of_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ : E → ℝ} (hhom : IsPositivelyHomogeneous ρ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hnonlin : ¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ z, ρ z = L z)
    {z : E} (hz : z ≠ 0) (hdiff : DifferentiableAt ℝ ρ z) : 0 < ρ z + ρ (-z) := by
  have hsub := (isPositivelyHomogeneous_convexOn_iff_subadditive hhom).mp hconv
  have hnonneg : 0 ≤ ρ z + ρ (-z) := by
    have h0 := hsub z (-z)
    rw [add_neg_cancel, hhom.map_zero] at h0
    exact h0
  refine lt_of_le_of_ne hnonneg fun heq ↦ hnonlin ?_
  exact exists_linearMap_eq_of_add_neg_eq_zero (Module.finrank ℝ E) rfl
    hhom hconv hz hdiff heq.symm

end DifferentiableStrictPositivity

/-! ### 4. Existence of Strictly Supporting Linear Forms -/

section StrictlySupportingExistence

private def finSuccEquiv (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons p.2 p.1
  invFun v := (Fin.tail v, v 0)
  map_add' p q := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  left_inv p := by ext <;> simp
  right_inv v := Fin.cons_self_tail v

private lemma exists_sep_scalar_prod {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {ρ : H × ℝ → ℝ}
    (hρ_hom : IsPositivelyHomogeneous ρ) (hρ_conv : ConvexOn ℝ Set.univ ρ)
    (hpos : ∀ p : H × ℝ, p ≠ 0 → 0 < ρ p + ρ (-p))
    {e₀ : H →ₗ[ℝ] ℝ} (he₀ : IsStrictlySupportingLinearForm (fun z ↦ ρ (z, 0)) e₀) :
    ∃ α : ℝ, ∀ z : H, e₀ z - ρ (z, -1) < α ∧ α < ρ (z, 1) - e₀ z := by
  have hsub := (isPositivelyHomogeneous_convexOn_iff_subadditive hρ_hom).mp hρ_conv
  let ρ₁ : H → ℝ := fun z ↦ e₀ z - ρ (z, -1)
  let ρ₂ : H → ℝ := fun z ↦ ρ (z, 1) - e₀ z
  have hsep : ∀ z₁ z₂ : H, ρ₁ z₁ < ρ₂ z₂ := by
    intro z₁ z₂
    rcases eq_or_ne (z₁ + z₂) 0 with hsum | hsum
    · have hz₁ : z₁ = -z₂ := eq_neg_of_add_eq_zero_left hsum
      have hp_ne : (z₂, (1 : ℝ)) ≠ 0 := fun h0 ↦ by
        have := congrArg Prod.snd h0; norm_num at this
      have hp := hpos (z₂, 1) hp_ne
      have hneg : (-(z₂, (1 : ℝ))) = (z₁, -1) := by ext <;> simp [hz₁]
      rw [hneg] at hp
      have he0 : e₀ z₁ + e₀ z₂ = 0 := by rw [← map_add, hsum, map_zero]
      dsimp only [ρ₁, ρ₂]; linarith
    · have hadd : ((z₂, (1 : ℝ)) + (z₁, -1)) = (z₁ + z₂, 0) := by
        ext
        · simp [add_comm]
        · simp
      have hle := hsub (z₂, 1) (z₁, -1)
      rw [hadd] at hle
      have hlt := he₀ (z₁ + z₂) hsum
      rw [map_add] at hlt
      dsimp only [ρ₁, ρ₂]; linarith
  rcases subsingleton_or_nontrivial H with _ | hnt
  · refine ⟨(ρ₁ 0 + ρ₂ 0) / 2, fun z ↦ ?_⟩
    rw [Subsingleton.elim z 0]
    have hlt := hsep 0 0
    constructor <;> linarith
  · have hρ_cont : Continuous ρ := hρ_conv.locallyLipschitz.continuous
    have he₀_cont : Continuous e₀ := e₀.continuous_of_finiteDimensional
    have hρ₁_cont : Continuous ρ₁ :=
      he₀_cont.sub (hρ_cont.comp (continuous_id.prodMk continuous_const))
    have hρ₂_cont : Continuous ρ₂ :=
      (hρ_cont.comp (continuous_id.prodMk continuous_const)).sub he₀_cont
    let g : H → ℝ := fun z ↦ ρ (z, 0) - e₀ z
    have hg_cont : Continuous g :=
      (hρ_cont.comp (continuous_id.prodMk continuous_const)).sub he₀_cont
    have hS_ne : (Metric.sphere (0 : H) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : H) 1).exists_isMinOn hS_ne hg_cont.continuousOn
    set δ : ℝ := g u₀
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀S
    have hδ : 0 < δ := sub_pos.mpr (he₀ u₀ hu₀_ne)
    have hg_bound : ∀ z : H, δ * ‖z‖ ≤ ρ (z, 0) - e₀ z := by
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · have h0 : ρ ((0 : H), (0 : ℝ)) = 0 := hρ_hom.map_zero
        simp [h0]
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let u : H := ‖z‖⁻¹ • z
        have huS : u ∈ Metric.sphere (0 : H) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnz.ne']
        have hmul := mul_le_mul_of_nonneg_right (hu₀_min huS) hnz.le
        have hsmul : ‖z‖ • (u, (0 : ℝ)) = (z, 0) := by
          ext
          · simp [u, smul_smul, mul_inv_cancel₀ hnz.ne']
          · simp
        have hρz : ‖z‖ * ρ (u, 0) = ρ (z, 0) := by
          rw [← isPositivelyHomogeneous_iff.mp hρ_hom (u, 0) hnz.le, hsmul]
        have hez : ‖z‖ * e₀ u = e₀ z := by
          rw [← smul_eq_mul, ← map_smul, show ‖z‖ • u = z by
            simp [u, smul_smul, mul_inv_cancel₀ hnz.ne']]
        dsimp only [g] at hmul; linarith
    have hρ₁_upper : ∀ z : H, ρ₁ z ≤ -δ * ‖z‖ + ρ (0, 1) := fun z ↦ by
      have hadd : (z, (0 : ℝ)) = (z, -1) + (0, 1) := by ext <;> simp
      have hle := hsub (z, -1) (0, 1)
      rw [← hadd] at hle
      dsimp only [ρ₁]; linarith [hg_bound z]
    have hρ₂_lower : ∀ z : H, δ * ‖z‖ - ρ (0, -1) ≤ ρ₂ z := fun z ↦ by
      have hadd : (z, (0 : ℝ)) = (z, 1) + (0, -1) := by ext <;> simp
      have hle := hsub (z, 1) (0, -1)
      rw [← hadd] at hle
      dsimp only [ρ₂]; linarith [hg_bound z]
    set R₁ : ℝ := max 0 ((ρ (0, 1) - ρ₁ 0) / δ)
    obtain ⟨z₁, _, hz₁_max⟩ := (isCompact_closedBall (0 : H) R₁).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (le_max_left _ _)⟩ hρ₁_cont.continuousOn
    have hz₁_global : ∀ z : H, ρ₁ z ≤ ρ₁ z₁ := fun z ↦ by
      rcases le_or_gt ‖z‖ R₁ with hzR | hzR
      · exact hz₁_max (by simpa [Metric.mem_closedBall, dist_zero_right] using hzR)
      · have hmul : ρ (0, 1) - ρ₁ 0 < δ * ‖z‖ := by
          have := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hzR); linarith
        have h0_le : ρ₁ 0 ≤ ρ₁ z₁ := hz₁_max (Metric.mem_closedBall_self (le_max_left _ _))
        linarith [hρ₁_upper z]
    set R₂ : ℝ := max 0 ((ρ₂ 0 + ρ (0, -1)) / δ)
    obtain ⟨z₂, _, hz₂_min⟩ := (isCompact_closedBall (0 : H) R₂).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (le_max_left _ _)⟩ hρ₂_cont.continuousOn
    have hz₂_global : ∀ z : H, ρ₂ z₂ ≤ ρ₂ z := fun z ↦ by
      rcases le_or_gt ‖z‖ R₂ with hzR | hzR
      · exact hz₂_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hzR)
      · have hmul : ρ₂ 0 + ρ (0, -1) < δ * ‖z‖ := by
          have := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hzR); linarith
        have h0_ge : ρ₂ z₂ ≤ ρ₂ 0 := hz₂_min (Metric.mem_closedBall_self (le_max_left _ _))
        linarith [hρ₂_lower z]
    refine ⟨(ρ₁ z₁ + ρ₂ z₂) / 2, fun z ↦ ?_⟩
    have hlt := hsep z₁ z₂
    exact ⟨by linarith [hz₁_global z], by linarith [hz₂_global z]⟩

private lemma exists_isStrictlySupportingLinearForm_prod {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {ρ : H × ℝ → ℝ}
    (hρ_hom : IsPositivelyHomogeneous ρ) (hρ_conv : ConvexOn ℝ Set.univ ρ)
    (hpos : ∀ p : H × ℝ, p ≠ 0 → 0 < ρ p + ρ (-p))
    {e₀ : H →ₗ[ℝ] ℝ} (he₀ : IsStrictlySupportingLinearForm (fun z ↦ ρ (z, 0)) e₀) :
    ∃ e : H × ℝ →ₗ[ℝ] ℝ, IsStrictlySupportingLinearForm ρ e := by
  obtain ⟨α, hα⟩ := exists_sep_scalar_prod hρ_hom hρ_conv hpos he₀
  let e : H × ℝ →ₗ[ℝ] ℝ := e₀.comp (LinearMap.fst ℝ H ℝ) + α • LinearMap.snd ℝ H ℝ
  refine ⟨e, fun ⟨z, t⟩ hzt ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · set u : ℝ := -t
    have hu : 0 < u := neg_pos.mpr ht
    let w : H := u⁻¹ • z
    have hvec : (z, t) = u • (w, (-1 : ℝ)) := by
      ext
      · simp [w, smul_smul, mul_inv_cancel₀ hu.ne']
      · simp [u]
    have hlt : e (w, -1) < ρ (w, -1) := by
      have hw := (hα w).1
      dsimp only [e]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
      linarith
    rw [hvec, map_smul, smul_eq_mul, isPositivelyHomogeneous_iff.mp hρ_hom _ hu.le]
    exact mul_lt_mul_of_pos_left hlt hu
  · have hz : z ≠ 0 := fun h0 ↦ hzt (by simp [h0])
    simpa [e] using he₀ z hz
  · let w : H := t⁻¹ • z
    have hvec : (z, t) = t • (w, (1 : ℝ)) := by
      ext
      · simp [w, smul_smul, mul_inv_cancel₀ ht.ne']
      · simp
    have hlt : e (w, 1) < ρ (w, 1) := by
      have hw := (hα w).2
      dsimp only [e]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
      linarith
    rw [hvec, map_smul, smul_eq_mul, isPositivelyHomogeneous_iff.mp hρ_hom _ ht.le]
    exact mul_lt_mul_of_pos_left hlt ht

private lemma exists_isStrictlySupportingLinearForm_fin :
    ∀ (n : ℕ) {ρ : (Fin n → ℝ) → ℝ},
      IsPositivelyHomogeneous ρ → ConvexOn ℝ Set.univ ρ →
      (∀ z : Fin n → ℝ, z ≠ 0 → 0 < ρ z + ρ (-z)) →
      ∃ e : (Fin n → ℝ) →ₗ[ℝ] ℝ, IsStrictlySupportingLinearForm ρ e
  | 0, _, _, _, _ => ⟨0, fun z hz ↦ absurd (Subsingleton.elim z 0) hz⟩
  | n + 1, ρ, hρ_hom, hρ_conv, hpos => by
    let φ := finSuccEquiv n
    let ρ' : (Fin n → ℝ) × ℝ → ℝ := ρ ∘ φ
    have hρ'_hom : IsPositivelyHomogeneous ρ' := hρ_hom.comp_linearMap φ.toLinearMap
    have hρ'_conv : ConvexOn ℝ Set.univ ρ' := hρ_conv.comp_linearMap φ.toLinearMap
    have hρ'_pos : ∀ p : (Fin n → ℝ) × ℝ, p ≠ 0 → 0 < ρ' p + ρ' (-p) := by
      intro p hp
      have hφp : φ p ≠ 0 := fun h0 ↦ hp (φ.map_eq_zero_iff.mp h0)
      simpa [ρ', map_neg] using hpos (φ p) hφp
    let inl := LinearMap.inl ℝ (Fin n → ℝ) ℝ
    have hρ₀_hom : IsPositivelyHomogeneous (ρ' ∘ inl) := hρ'_hom.comp_linearMap inl
    have hρ₀_conv : ConvexOn ℝ Set.univ (ρ' ∘ inl) := hρ'_conv.comp_linearMap inl
    have hρ₀_pos : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < (ρ' ∘ inl) z + (ρ' ∘ inl) (-z) := by
      intro z hz
      have hne : (z, (0 : ℝ)) ≠ 0 := fun h0 ↦ hz (congrArg Prod.fst h0)
      simpa [inl] using hρ'_pos (z, 0) hne
    obtain ⟨e₀, he₀⟩ := exists_isStrictlySupportingLinearForm_fin n hρ₀_hom hρ₀_conv hρ₀_pos
    obtain ⟨e', he'⟩ :=
      exists_isStrictlySupportingLinearForm_prod hρ'_hom hρ'_conv hρ'_pos he₀
    refine ⟨e'.comp φ.symm.toLinearMap, ?_⟩
    rw [← isStrictlySupportingLinearForm_comp_linearEquiv_iff φ]
    simpa [ρ', LinearMap.comp_assoc] using he'

/-- Every positively homogeneous convex function `ρ : E → ℝ` on a finite-dimensional real normed
space satisfying `0 < ρ z + ρ (-z)` for all nonzero `z : E` admits a strictly supporting linear
form. -/
theorem exists_isStrictlySupportingLinearForm_of_add_neg_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ρ : E → ℝ} (hhom : IsPositivelyHomogeneous ρ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hpos : ∀ z : E, z ≠ 0 → 0 < ρ z + ρ (-z)) :
    ∃ e : E →ₗ[ℝ] ℝ, IsStrictlySupportingLinearForm ρ e := by
  let ψ : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E := (Module.finBasis ℝ E).equivFun.symm
  have hhom' : IsPositivelyHomogeneous (ρ ∘ ψ) := hhom.comp_linearMap ψ.toLinearMap
  have hconv' : ConvexOn ℝ Set.univ (ρ ∘ ψ) := hconv.comp_linearMap ψ.toLinearMap
  have hpos' : ∀ z : Fin (Module.finrank ℝ E) → ℝ, z ≠ 0 → 0 < (ρ ∘ ψ) z + (ρ ∘ ψ) (-z) := by
    intro z hz
    have hψz : ψ z ≠ 0 := fun h0 ↦ hz (ψ.map_eq_zero_iff.mp h0)
    simpa [Function.comp_apply, map_neg] using hpos (ψ z) hψz
  obtain ⟨e', he'⟩ := exists_isStrictlySupportingLinearForm_fin (Module.finrank ℝ E)
    hhom' hconv' hpos'
  refine ⟨e'.comp ψ.symm.toLinearMap, ?_⟩
  rw [← isStrictlySupportingLinearForm_comp_linearEquiv_iff ψ]
  simpa [LinearMap.comp_assoc] using he'

/-- Every nonlinear positively homogeneous convex function `ρ : E → ℝ` on a finite-dimensional real
normed space that is differentiable at every nonzero point admits a strictly supporting linear
form. -/
theorem exists_isStrictlySupportingLinearForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ : E → ℝ} (hhom : IsPositivelyHomogeneous ρ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : ∀ z : E, z ≠ 0 → DifferentiableAt ℝ ρ z)
    (hnonlin : ¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ z, ρ z = L z) :
    ∃ e : E →ₗ[ℝ] ℝ, IsStrictlySupportingLinearForm ρ e :=
  exists_isStrictlySupportingLinearForm_of_add_neg_pos hhom hconv
    fun z hz ↦ add_neg_pos_of_differentiableAt hhom hconv hnonlin hz (hdiff z hz)

end StrictlySupportingExistence

/-! ### 5. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the Euclidean norm satisfies all hypotheses of
`Convex.exists_isStrictlySupportingLinearForm`, and `0` is a strictly supporting linear form for
it. -/
theorem norm_strictlySupporting_witness_euclidean_fin_two :
    IsPositivelyHomogeneous (norm : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    ConvexOn ℝ Set.univ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
      DifferentiableAt ℝ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) z) ∧
    (¬ ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, ∀ z, ‖z‖ = L z) ∧
    IsStrictlySupportingLinearForm (norm : EuclideanSpace ℝ (Fin 2) → ℝ) 0 := by
  refine ⟨norm_isStrictGauge.isGauge.posHom, convexOn_univ_norm,
    fun z hz ↦ differentiableAt_id.norm ℝ hz, ?_, fun z hz ↦ ?_⟩
  · rintro ⟨L, hL⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h1 : ‖e₀‖ = 1 := by simp [e₀]
    have h2 : ‖-e₀‖ = 1 := by simp [e₀]
    have hpos := hL e₀
    have hneg := hL (-e₀)
    rw [map_neg] at hneg
    linarith
  · simpa using norm_pos_iff.mpr hz

end Witness

end Convex

end Papers.arxiv_2201_09272
