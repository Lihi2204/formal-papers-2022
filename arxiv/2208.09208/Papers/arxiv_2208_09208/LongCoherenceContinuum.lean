/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BoxMomentLimits
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2208_09208.Defs
public import Papers.arxiv_2208_09208.LongCoherenceLimit
public import Papers.arxiv_2208_09208.SokhotskiRegularization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Long Coherence Continuum Limit: Second Magnetic, Electric, and Lorentz-Force Wigner Equation

This module formalizes the remaining long-coherence-length (`L → ∞`) discrete-to-continuous
momentum limits in Section III.B.2–3 and Appendix E (`\label{AAE}`,
`\eqref{CLEE}`, `\eqref{lform}`) of *Gauge-Invariant Semi-Discrete Wigner Theory*
(`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213 (2022)) on canonical `Mathlib`,
`PaperLib.Analysis.Fourier.BoxMomentLimits`, and
`Papers.arxiv_2208_09208.LongCoherenceLimit` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.tendsto_boxMoment_one_prod_sum`: mixed two-axis first-moment
  product limit `∑' m : Mode2, boxMoment (L 0) 1 (m 0) * boxMoment (L 1) 1 (m 1) * φ (P - m ΔP)`
  converging to `-(c₀ * c₁) ∂_{P₀} ∂_{P₁} φ(P)`.
* `Papers.arxiv_2208_09208.discreteSecondMagneticTerm2D`,
  `Papers.arxiv_2208_09208.tendsto_discreteSecondMagneticTerm2D`:
  second-magnetic-term `L → ∞` continuum limit recovering
  `(B₁ ℏ² e / (12 m)) (∂_{P_y}² ∂_x f_w - ∂_{P_x} ∂_{P_y} ∂_y f_w)`.
* `Papers.arxiv_2208_09208.discreteElectricTerm2D`,
  `Papers.arxiv_2208_09208.tendsto_discreteElectricTerm2D`:
  electric-field-term `L → ∞` continuum limit recovering
  `-e E_x x ∂_{P_x} f_w - e E_y y ∂_{P_y} f_w`.
* `Papers.arxiv_2208_09208.quantumMagneticOp`,
  `Papers.arxiv_2208_09208.continuousLinearEMEq`,
  `Papers.arxiv_2208_09208.wignerLiouvilleOp`,
  `Papers.arxiv_2208_09208.lorentzForceWignerEq`,
  `Papers.arxiv_2208_09208.linearLorentzForce2D_eq_electric_add_cross`,
  `Papers.arxiv_2208_09208.continuousLinearEMEq_iff_lorentzForceWignerEq`,
  `Papers.arxiv_2208_09208.lorentzForceWignerEq_homogeneousMagneticField_iff`,
  `Papers.arxiv_2208_09208.exists_nontrivial_longCoherenceLimit_witness`:
  the continuous linear-electromagnetic Wigner evolution equation (`\eqref{CLEE}`), equivalence
  with the classical Lorentz-force Liouville operator (`\eqref{lform}`), reduction to the
  collisionless Boltzmann equation when `B₁ = 0`, and a smooth compactly supported 2D phase-space
  witness.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section III.B.2–3: `tendsto_boxMoment_one_prod_sum`,
  `discreteSecondMagneticTerm2D`, `tendsto_discreteSecondMagneticTerm2D`,
  `discreteElectricTerm2D`, `tendsto_discreteElectricTerm2D`, `quantumMagneticOp`,
  `wignerLiouvilleOp`, `lorentzForceWignerEq`, `lorentzForceWignerEq_homogeneousMagneticField_iff`.
* Appendix E (`\label{AAE}`, `\eqref{CLEE}`): `continuousLinearEMEq`,
  `linearLorentzForce2D_eq_electric_add_cross`, `continuousLinearEMEq_iff_lorentzForceWignerEq`,
  `exists_nontrivial_longCoherenceLimit_witness`.

## Formalization Notes

None for the second-magnetic, electric, `\eqref{CLEE}`, and `\eqref{lform}` equations in this
module; see `LongCoherenceLimit.lean` and `README.md#formalization-notes` for
`\eqref{firstmagnetic1_org}` and `\eqref{IbyParts}`.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

section MixedMomentAndSecondMagnetic

private lemma hasDerivAt_const_add_mul (P x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ P + τ * x) x t := by
  simpa using ((hasDerivAt_id t).mul_const x).const_add P

private lemma exists_radius_vanish_vec2 {F : Type*} [Zero F] {ψ : Vec2 → F}
    (hsupp : HasCompactSupport ψ) : ∃ R : ℝ, 0 < R ∧ ∀ q : Vec2, R ≤ ‖q‖ → ψ q = 0 := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun q hq ↦ ?_⟩
  by_contra hψq
  have hmem := hr (subset_tsupport ψ hψq)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left r 0]

private lemma neg_one_zpow_add_one (k : ℕ) : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ (k + 1) := by
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma neg_one_zpow_neg_add_one (k : ℕ) :
    (-1 : ℂ) ^ (-((k : ℤ) + 1)) = (-1 : ℂ) ^ (k + 1) := by
  rw [zpow_neg, neg_one_zpow_add_one]
  exact inv_eq_of_mul_eq_one_left (by
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow])

private lemma tsum_int_split_even_odd {f : ℤ → ℂ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + ∑' k : ℕ, (f (k + 1) + f (-(k + 1))) := by
  have hnat : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
  have hnat1 : Summable fun k : ℕ ↦ f (k + 1) := hnat.comp_injective fun a b hab ↦ by omega
  have hneg : Summable fun k : ℕ ↦ f (-(k + 1 : ℤ)) := hf.comp_injective fun a b hab ↦ by omega
  rw [← tsum_nat_add_neg_add_one hf, hnat.tsum_add hneg, hnat.tsum_eq_zero_add, add_assoc]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  rw [← hnat1.tsum_add hneg]

private lemma tsum_split_odd_even_sum2D (g : ℤ → ℤ → ℂ) (N : ℤ)
    (hvan : ∀ m₀ m₁ : ℤ,
      (m₀, m₁) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N → g m₀ m₁ = 0)
    (h0_left : ∀ m₁ : ℤ, g 0 m₁ = 0) (h0_right : ∀ m₀ : ℤ, g m₀ 0 = 0) :
    (∑' m₀ : ℤ, ∑' m₁ : ℤ, g m₀ m₁) =
      ∑' k₀ : ℕ, ∑' k₁ : ℕ,
        (g (k₀ + 1) (k₁ + 1) + g (-(k₀ + 1)) (k₁ + 1) +
          (g (k₀ + 1) (-(k₁ + 1)) + g (-(k₀ + 1)) (-(k₁ + 1)))) := by
  have hrow_sum : ∀ m₀ : ℤ, Summable fun m₁ : ℤ ↦ g m₀ m₁ := fun m₀ ↦
    summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun m₁ hm₁ ↦
      hvan m₀ m₁ fun hmem ↦ hm₁ (Finset.mem_product.1 hmem).2
  have hsplit_inner : ∀ m₀ : ℤ, (∑' m₁ : ℤ, g m₀ m₁) =
      ∑' k₁ : ℕ, (g m₀ (k₁ + 1) + g m₀ (-(k₁ + 1))) := fun m₀ ↦ by
    rw [tsum_int_split_even_odd (hrow_sum m₀), h0_right m₀, zero_add]
  simp_rw [hsplit_inner]
  let A (m₀ : ℤ) : ℂ := ∑' k₁ : ℕ, (g m₀ (k₁ + 1) + g m₀ (-(k₁ + 1)))
  have hA_van : ∀ m₀ : ℤ, m₀ ∉ Finset.Icc (-N) N → A m₀ = 0 := fun m₀ hm₀ ↦ by
    dsimp [A]
    have hz : (fun k₁ : ℕ ↦ g m₀ (k₁ + 1) + g m₀ (-(k₁ + 1))) = fun _ ↦ 0 := funext fun k₁ ↦ by
      rw [hvan m₀ _ fun hmem ↦ hm₀ (Finset.mem_product.1 hmem).1,
        hvan m₀ _ fun hmem ↦ hm₀ (Finset.mem_product.1 hmem).1, add_zero]
    rw [hz, tsum_zero]
  have hA_sum : Summable A := summable_of_ne_finset_zero hA_van
  rw [tsum_int_split_even_odd hA_sum]
  have hA0 : A 0 = 0 := by dsimp [A]; simp [h0_left]
  rw [hA0, zero_add]
  refine tsum_congr fun k₀ ↦ ?_
  have hs1 : Summable fun k₁ : ℕ ↦ g (k₀ + 1) (k₁ + 1) + g (k₀ + 1) (-(k₁ + 1)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (N.toNat + 2)) fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range, not_lt] at hk₁
    have hk1_out : (k₁ : ℤ) + 1 ∉ Finset.Icc (-N) N := by rw [Finset.mem_Icc]; omega
    have hkn_out : -((k₁ : ℤ) + 1) ∉ Finset.Icc (-N) N := by rw [Finset.mem_Icc]; omega
    rw [hvan _ _ fun hmem ↦ hk1_out (Finset.mem_product.1 hmem).2,
      hvan _ _ fun hmem ↦ hkn_out (Finset.mem_product.1 hmem).2, add_zero]
  have hs2 : Summable fun k₁ : ℕ ↦ g (-(k₀ + 1)) (k₁ + 1) + g (-(k₀ + 1)) (-(k₁ + 1)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (N.toNat + 2)) fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range, not_lt] at hk₁
    have hk1_out : (k₁ : ℤ) + 1 ∉ Finset.Icc (-N) N := by rw [Finset.mem_Icc]; omega
    have hkn_out : -((k₁ : ℤ) + 1) ∉ Finset.Icc (-N) N := by rw [Finset.mem_Icc]; omega
    rw [hvan _ _ fun hmem ↦ hk1_out (Finset.mem_product.1 hmem).2,
      hvan _ _ fun hmem ↦ hkn_out (Finset.mem_product.1 hmem).2, add_zero]
  dsimp only [A]
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun k₁ ↦ by ring

/-- Two-dimensional mixed first-moment continuum limit:
`∑' m : Mode2, boxMoment (L 0) 1 (m 0) * boxMoment (L 1) 1 (m 1) * φ (P - m ⊙ ΔP)` converges as
`L → ∞` in `Vec2` (`ΔP_i = 2π c_i / L_i`) to `-(c₀ * c₁) * ∂_{P₀} ∂_{P₁} φ(P)`. -/
theorem tendsto_boxMoment_one_prod_sum {φ : Vec2 → ℂ} (hφ : ContDiff ℝ 4 φ)
    (hsupp : HasCompactSupport φ) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (P : Vec2) :
    Tendsto (fun L : Vec2 ↦
      ∑' m : Mode2, Fourier.boxMoment (L 0) 1 (m 0) * Fourier.boxMoment (L 1) 1 (m 1) *
        φ ![P 0 - (m 0 : ℝ) * (2 * Real.pi * c₀ / L 0),
          P 1 - (m 1 : ℝ) * (2 * Real.pi * c₁ / L 1)])
      atTop
      (𝓝 (-((c₀ * c₁ : ℝ) : ℂ) *
        fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ φ q (Pi.single 0 1)) P (Pi.single 1 1))) := by
  let D₀ : Vec2 → ℂ := fun q ↦ fderiv ℝ φ q (Pi.single 0 1)
  let D₀₁ : Vec2 → ℂ := fun q ↦ fderiv ℝ D₀ q (Pi.single 1 1)
  have hD₀_cd : ContDiff ℝ 3 D₀ :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single 0 1)).contDiff.comp (hφ.fderiv_right (by norm_num))
  have hD₀₁_cd : ContDiff ℝ 2 D₀₁ :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single 1 1)).contDiff.comp
      (hD₀_cd.fderiv_right (by norm_num))
  let g₁ : ℝ × ℝ → ℂ := fun p ↦
    ∫ t₀ in (-1 : ℝ)..1, ∫ t₁ in (-1 : ℝ)..1, D₀₁ ![P 0 + t₀ * p.1, P 1 + t₁ * p.2]
  have hg₁_cd : ContDiff ℝ 2 g₁ := by
    let F_in : (ℝ × ℝ) × ℝ → ℂ := fun q ↦
      ∫ t₁ in (-1 : ℝ)..1, D₀₁ ![P 0 + q.2 * q.1.1, P 1 + t₁ * q.1.2]
    have hF_cd : ContDiff ℝ 2 F_in := by
      have hsub : ContDiff ℝ 2 (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
          D₀₁ ![P 0 + q.1.2 * q.1.1.1, P 1 + q.2 * q.1.1.2]) := by
        refine hD₀₁_cd.comp (contDiff_pi.2 fun i ↦ ?_)
        fin_cases i
        · exact contDiff_const.add ((contDiff_snd.comp contDiff_fst).mul
            (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
        · exact contDiff_const.add (contDiff_snd.mul
            (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))
      exact hsub.parametric_intervalIntegral
    simpa [g₁, F_in] using hF_cd.parametric_intervalIntegral
  have hg₁_zero : g₁ (0, 0) = 4 * D₀₁ P := by
    have hP : (![P 0, P 1] : Vec2) = P := by ext i; fin_cases i <;> rfl
    simp [g₁, mul_zero, add_zero, hP, Complex.real_smul]
    ring
  have hg₁_ne : ∀ {x₀ x₁ : ℝ}, x₀ ≠ 0 → x₁ ≠ 0 →
      g₁ (x₀, x₁) = (φ ![P 0 + x₀, P 1 + x₁] - φ ![P 0 - x₀, P 1 + x₁] -
        (φ ![P 0 + x₀, P 1 - x₁] - φ ![P 0 - x₀, P 1 - x₁])) / ((x₀ : ℂ) * (x₁ : ℂ)) := by
    intro x₀ x₁ hx₀ hx₁
    have hD₀_diff : Differentiable ℝ D₀ := hD₀_cd.differentiable (by norm_num)
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hinner (t₀ : ℝ) : (x₁ : ℂ) *
        (∫ t₁ in (-1 : ℝ)..1, D₀₁ ![P 0 + t₀ * x₀, P 1 + t₁ * x₁]) =
        D₀ ![P 0 + t₀ * x₀, P 1 + x₁] - D₀ ![P 0 + t₀ * x₀, P 1 - x₁] := by
      have hd : ∀ t₁ ∈ [[(-1 : ℝ), 1]],
          HasDerivAt (fun u ↦ D₀ ![P 0 + t₀ * x₀, P 1 + u * x₁])
            ((x₁ : ℂ) * D₀₁ ![P 0 + t₀ * x₀, P 1 + t₁ * x₁]) t₁ := fun t₁ _ ↦ by
        have hpath : HasDerivAt (fun u : ℝ ↦ (![P 0 + t₀ * x₀, P 1 + u * x₁] : Vec2))
            (x₁ • Pi.single 1 1) t₁ := by
          rw [hasDerivAt_iff_hasFDerivAt]
          have hpi : HasFDerivAt (fun u : ℝ ↦ (![P 0 + t₀ * x₀, P 1 + u * x₁] : Vec2))
              (ContinuousLinearMap.pi fun i : Fin 2 ↦
                ContinuousLinearMap.toSpanSingleton ℝ (if i = 1 then x₁ else 0)) t₁ :=
            hasFDerivAt_pi.2 fun i ↦ by
              fin_cases i
              · simpa using (hasDerivAt_const t₁ (P 0 + t₀ * x₀)).hasFDerivAt
              · simpa using (hasDerivAt_const_add_mul (P 1) x₁ t₁).hasFDerivAt
          convert hpi using 1
          ext v; simp [Pi.single_apply]
        have hc :=
          (hD₀_diff ![P 0 + t₀ * x₀, P 1 + t₁ * x₁]).hasFDerivAt.comp_hasDerivAt t₁ hpath
        change HasDerivAt (fun u ↦ D₀ ![P 0 + t₀ * x₀, P 1 + u * x₁]) _ t₁ at hc
        convert hc using 1
        simp [D₀₁, Complex.real_smul, mul_comm]
      have hint : IntervalIntegrable
          (fun t₁ ↦ (x₁ : ℂ) * D₀₁ ![P 0 + t₀ * x₀, P 1 + t₁ * x₁]) volume (-1) 1 :=
        ((hD₀₁_cd.continuous.comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_const.add (continuous_id.mul continuous_const))).const_mul
          (x₁ : ℂ)).intervalIntegrable (-1) 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [intervalIntegral.integral_const_mul] at hftc
      simpa [one_mul, neg_one_mul, ← sub_eq_add_neg] using hftc
    have houter (u₁ : ℝ) : (x₀ : ℂ) *
        (∫ t₀ in (-1 : ℝ)..1, D₀ ![P 0 + t₀ * x₀, u₁]) =
        φ ![P 0 + x₀, u₁] - φ ![P 0 - x₀, u₁] := by
      have hd : ∀ t₀ ∈ [[(-1 : ℝ), 1]],
          HasDerivAt (fun u ↦ φ ![P 0 + u * x₀, u₁])
            ((x₀ : ℂ) * D₀ ![P 0 + t₀ * x₀, u₁]) t₀ := fun t₀ _ ↦ by
        have hpath : HasDerivAt (fun u : ℝ ↦ (![P 0 + u * x₀, u₁] : Vec2))
            (x₀ • Pi.single 0 1) t₀ := by
          rw [hasDerivAt_iff_hasFDerivAt]
          have hpi : HasFDerivAt (fun u : ℝ ↦ (![P 0 + u * x₀, u₁] : Vec2))
              (ContinuousLinearMap.pi fun i : Fin 2 ↦
                ContinuousLinearMap.toSpanSingleton ℝ (if i = 0 then x₀ else 0)) t₀ :=
            hasFDerivAt_pi.2 fun i ↦ by
              fin_cases i
              · simpa using (hasDerivAt_const_add_mul (P 0) x₀ t₀).hasFDerivAt
              · simpa using (hasDerivAt_const t₀ u₁).hasFDerivAt
          convert hpi using 1
          ext v; simp [Pi.single_apply]
        have hc := (hφ_diff ![P 0 + t₀ * x₀, u₁]).hasFDerivAt.comp_hasDerivAt t₀ hpath
        change HasDerivAt (fun u ↦ φ ![P 0 + u * x₀, u₁]) _ t₀ at hc
        convert hc using 1
        simp [D₀, Complex.real_smul, mul_comm]
      have hint : IntervalIntegrable
          (fun t₀ ↦ (x₀ : ℂ) * D₀ ![P 0 + t₀ * x₀, u₁]) volume (-1) 1 :=
        ((hD₀_cd.continuous.comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const.add (continuous_id.mul continuous_const)
          · exact continuous_const)).const_mul (x₀ : ℂ)).intervalIntegrable (-1) 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [intervalIntegral.integral_const_mul] at hftc
      simpa [one_mul, neg_one_mul, ← sub_eq_add_neg] using hftc
    have hx₀C : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₀
    have hx₁C : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁
    have hmul : ((x₀ : ℂ) * (x₁ : ℂ)) * g₁ (x₀, x₁) =
        φ ![P 0 + x₀, P 1 + x₁] - φ ![P 0 - x₀, P 1 + x₁] -
          (φ ![P 0 + x₀, P 1 - x₁] - φ ![P 0 - x₀, P 1 - x₁]) := by
      calc ((x₀ : ℂ) * (x₁ : ℂ)) * g₁ (x₀, x₁)
          = (x₀ : ℂ) * ∫ t₀ in (-1 : ℝ)..1,
              (x₁ : ℂ) * ∫ t₁ in (-1 : ℝ)..1, D₀₁ ![P 0 + t₀ * x₀, P 1 + t₁ * x₁] := by
            dsimp only [g₁]
            rw [mul_assoc]
            congr 1
            rw [← intervalIntegral.integral_const_mul (x₁ : ℂ)]
        _ = (x₀ : ℂ) * ∫ t₀ in (-1 : ℝ)..1,
              (D₀ ![P 0 + t₀ * x₀, P 1 + x₁] - D₀ ![P 0 + t₀ * x₀, P 1 - x₁]) := by
            congr 1; exact intervalIntegral.integral_congr fun t₀ _ ↦ hinner t₀
        _ = (x₀ : ℂ) * ((∫ t₀ in (-1 : ℝ)..1, D₀ ![P 0 + t₀ * x₀, P 1 + x₁]) -
              ∫ t₀ in (-1 : ℝ)..1, D₀ ![P 0 + t₀ * x₀, P 1 - x₁]) := by
            have hc1 : IntervalIntegrable
                (fun t₀ ↦ D₀ ![P 0 + t₀ * x₀, P 1 + x₁]) volume (-1) 1 :=
              (hD₀_cd.continuous.comp (continuous_pi fun i ↦ by
                fin_cases i
                · exact continuous_const.add (continuous_id.mul continuous_const)
                · exact continuous_const)).intervalIntegrable (-1) 1
            have hc2 : IntervalIntegrable
                (fun t₀ ↦ D₀ ![P 0 + t₀ * x₀, P 1 - x₁]) volume (-1) 1 :=
              (hD₀_cd.continuous.comp (continuous_pi fun i ↦ by
                fin_cases i
                · exact continuous_const.add (continuous_id.mul continuous_const)
                · exact continuous_const)).intervalIntegrable (-1) 1
            rw [intervalIntegral.integral_sub hc1 hc2]
        _ = ((x₀ : ℂ) * ∫ t₀ in (-1 : ℝ)..1, D₀ ![P 0 + t₀ * x₀, P 1 + x₁]) -
              ((x₀ : ℂ) * ∫ t₀ in (-1 : ℝ)..1, D₀ ![P 0 + t₀ * x₀, P 1 - x₁]) := by ring
        _ = φ ![P 0 + x₀, P 1 + x₁] - φ ![P 0 - x₀, P 1 + x₁] -
              (φ ![P 0 + x₀, P 1 - x₁] - φ ![P 0 - x₀, P 1 - x₁]) := by
            rw [houter (P 1 + x₁), houter (P 1 - x₁)]
    exact (eq_div_iff (mul_ne_zero hx₀C hx₁C)).2 (by rw [mul_comm (g₁ _)]; exact hmul)
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_vec2 hsupp
  let R₀ : ℝ := max (R + |P 0| + |P 1| + 1) 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  have hvan : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 < u₁ → (R₀ ≤ u₀ ∨ R₀ ≤ u₁) → g₁ (u₀, u₁) = 0 := by
    intro u₀ u₁ hu₀ hu₁ hor
    have hnorm_bd (s₀ s₁ : ℝ) (hs : R + |P 0| + |P 1| ≤ |s₀| ∨ R + |P 0| + |P 1| ≤ |s₁|) :
        φ ![P 0 + s₀, P 1 + s₁] = 0 := by
      rcases hs with hs0 | hs1
      · refine hR _ (le_trans ?_ (norm_le_pi_norm ![P 0 + s₀, P 1 + s₁] 0))
        have h1 := abs_sub_abs_le_abs_sub s₀ (-P 0)
        rw [abs_neg, show s₀ - -P 0 = P 0 + s₀ by ring] at h1
        have hn : ‖![P 0 + s₀, P 1 + s₁] 0‖ = |P 0 + s₀| := by simp [Real.norm_eq_abs]
        rw [hn]; linarith [abs_nonneg (P 1)]
      · refine hR _ (le_trans ?_ (norm_le_pi_norm ![P 0 + s₀, P 1 + s₁] 1))
        have h1 := abs_sub_abs_le_abs_sub s₁ (-P 1)
        rw [abs_neg, show s₁ - -P 1 = P 1 + s₁ by ring] at h1
        have hn : ‖![P 0 + s₀, P 1 + s₁] 1‖ = |P 1 + s₁| := by simp [Real.norm_eq_abs]
        rw [hn]; linarith [abs_nonneg (P 0)]
    have hg_zero_of_pos : ∀ v₀ v₁ : ℝ, 0 < v₀ → 0 < v₁ → (R₀ ≤ v₀ ∨ R₀ ≤ v₁) →
        g₁ (v₀, v₁) = 0 := fun v₀ v₁ hv₀ hv₁ hvor ↦ by
      rw [hg₁_ne hv₀.ne' hv₁.ne']
      have hor' : R + |P 0| + |P 1| ≤ v₀ ∨ R + |P 0| + |P 1| ≤ v₁ := by
        rcases hvor with h0 | h1
        · exact Or.inl (by linarith [le_max_left (R + |P 0| + |P 1| + 1) 1])
        · exact Or.inr (by linarith [le_max_left (R + |P 0| + |P 1| + 1) 1])
      rcases hor' with h0 | h1
      · have h0' : R + |P 0| + |P 1| ≤ |v₀| := by rwa [abs_of_pos hv₀]
        have h0n : R + |P 0| + |P 1| ≤ |-v₀| := by rwa [abs_neg, abs_of_pos hv₀]
        simp only [sub_eq_add_neg]
        rw [hnorm_bd v₀ v₁ (Or.inl h0'), hnorm_bd (-v₀) v₁ (Or.inl h0n),
          hnorm_bd v₀ (-v₁) (Or.inl h0'), hnorm_bd (-v₀) (-v₁) (Or.inl h0n)]
        simp
      · have h1' : R + |P 0| + |P 1| ≤ |v₁| := by rwa [abs_of_pos hv₁]
        have h1n : R + |P 0| + |P 1| ≤ |-v₁| := by rwa [abs_neg, abs_of_pos hv₁]
        simp only [sub_eq_add_neg]
        rw [hnorm_bd v₀ v₁ (Or.inr h1'), hnorm_bd (-v₀) v₁ (Or.inr h1'),
          hnorm_bd v₀ (-v₁) (Or.inr h1n), hnorm_bd (-v₀) (-v₁) (Or.inr h1n)]
        simp
    by_cases hu₀0 : u₀ = 0
    · subst hu₀0
      rcases hor with h0 | h1
      · linarith
      · have hseq : Tendsto (fun n : ℕ ↦ g₁ (1 / ((n : ℝ) + 1), u₁)) atTop (𝓝 (g₁ (0, u₁))) :=
          ((hg₁_cd.continuous.comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hz : (fun n : ℕ ↦ g₁ (1 / ((n : ℝ) + 1), u₁)) = fun _ ↦ 0 := funext fun n ↦
          hg_zero_of_pos _ u₁ (by positivity) hu₁ (Or.inr h1)
        rw [hz] at hseq
        exact tendsto_nhds_unique hseq tendsto_const_nhds
    · exact hg_zero_of_pos u₀ u₁ (lt_of_le_of_ne hu₀ (Ne.symm hu₀0)) hu₁ hor
  let G : ℝ × ℝ → ℂ := fun p ↦ g₁ (c₀ * p.1, c₁ * p.2)
  have hG_cd : ContDiff ℝ 2 G :=
    hg₁_cd.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  let R₁ : ℝ := max (R₀ / min c₀ c₁ + 1) 1
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hvanG : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 < u₁ → (R₁ ≤ u₀ ∨ R₁ ≤ u₁) → G (u₀, u₁) = 0 := by
    intro u₀ u₁ hu₀ hu₁ hor
    have hmin_pos : 0 < min c₀ c₁ := lt_min hc₀ hc₁
    have hR₀_le : R₀ / min c₀ c₁ ≤ R₁ := by linarith [le_max_left (R₀ / min c₀ c₁ + 1) 1]
    have hmul0 : R₁ ≤ u₀ → R₀ ≤ c₀ * u₀ := fun h ↦ by
      have h1 : R₀ ≤ min c₀ c₁ * u₀ := (div_le_iff₀' hmin_pos).1 (hR₀_le.trans h)
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) hu₀)
    have hmul1 : R₁ ≤ u₁ → R₀ ≤ c₁ * u₁ := fun h ↦ by
      have h1 : R₀ ≤ min c₀ c₁ * u₁ := (div_le_iff₀' hmin_pos).1 (hR₀_le.trans h)
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) hu₁.le)
    exact hvan (c₀ * u₀) (c₁ * u₁) (mul_nonneg hc₀.le hu₀) (mul_pos hc₁ hu₁) (hor.imp hmul0 hmul1)
  have hG_lim := (tendsto_double_alt_sample_sum hG_cd hR₁ hvanG).const_mul (-((c₀ * c₁ : ℝ) : ℂ))
  have hG00 : G (0, 0) = 4 * D₀₁ P := by simp [G, hg₁_zero]
  have htarget : -((c₀ * c₁ : ℝ) : ℂ) * ((1 / 4 : ℂ) * G (0, 0)) =
      -((c₀ * c₁ : ℝ) : ℂ) * D₀₁ P := by
    rw [hG00]; ring
  rw [htarget] at hG_lim
  refine hG_lim.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨fun _ ↦ (1 : ℝ), fun _ hL ↦ hL⟩] with L hL
  have hL₀ : 0 < L 0 := lt_of_lt_of_le zero_lt_one (hL 0)
  have hL₁ : 0 < L 1 := lt_of_lt_of_le zero_lt_one (hL 1)
  let h₀ : ℝ := 2 * Real.pi * c₀ / L 0
  let h₁ : ℝ := 2 * Real.pi * c₁ / L 1
  have hh₀ : 0 < h₀ := div_pos (by positivity) hL₀
  have hh₁ : 0 < h₁ := div_pos (by positivity) hL₁
  let N : ℤ := max (Nat.ceil ((R + |P 0|) / h₀)) (Nat.ceil ((R + |P 1|) / h₁)) + 1
  let term : Mode2 → ℂ := fun m ↦
    Fourier.boxMoment (L 0) 1 (m 0) * Fourier.boxMoment (L 1) 1 (m 1) *
      φ ![P 0 - (m 0 : ℝ) * h₀, P 1 - (m 1 : ℝ) * h₁]
  have hvan_term : ∀ m : Mode2,
      (m 0, m 1) ∉ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N → term m = 0 := fun m hm ↦ by
    suffices hφ0 : φ ![P 0 - (m 0 : ℝ) * h₀, P 1 - (m 1 : ℝ) * h₁] = 0 by
      simp [term, hφ0]
    refine hR _ ?_
    rw [Finset.mem_product, not_and_or] at hm
    rcases hm with h0 | h1
    · simp only [Finset.mem_Icc, not_and, not_le] at h0
      have hm_abs : (Nat.ceil ((R + |P 0|) / h₀) : ℝ) ≤ |(m 0 : ℝ)| := by
        exact_mod_cast (show (Nat.ceil ((R + |P 0|) / h₀) : ℤ) ≤ |m 0| by
          have hN : (Nat.ceil ((R + |P 0|) / h₀) : ℤ) + 1 ≤ N := by dsimp [N]; omega
          by_cases hc : -N ≤ m 0
          · exact le_trans (by omega) (le_abs_self _)
          · push Not at hc; exact le_trans (by omega) (neg_le_abs _))
      have hmR : R + |P 0| ≤ |(m 0 : ℝ) * h₀| := by
        rw [abs_mul, abs_of_pos hh₀]; exact (div_le_iff₀ hh₀).1 ((Nat.le_ceil _).trans hm_abs)
      have habs := abs_sub_abs_le_abs_sub ((m 0 : ℝ) * h₀) (P 0)
      rw [abs_sub_comm ((m 0 : ℝ) * h₀) (P 0)] at habs
      exact (show R ≤ |P 0 - (m 0 : ℝ) * h₀| by linarith).trans
        (norm_le_pi_norm ![P 0 - (m 0 : ℝ) * h₀, P 1 - (m 1 : ℝ) * h₁] 0)
    · simp only [Finset.mem_Icc, not_and, not_le] at h1
      have hm_abs : (Nat.ceil ((R + |P 1|) / h₁) : ℝ) ≤ |(m 1 : ℝ)| := by
        exact_mod_cast (show (Nat.ceil ((R + |P 1|) / h₁) : ℤ) ≤ |m 1| by
          have hN : (Nat.ceil ((R + |P 1|) / h₁) : ℤ) + 1 ≤ N := by dsimp [N]; omega
          by_cases hc : -N ≤ m 1
          · exact le_trans (by omega) (le_abs_self _)
          · push Not at hc; exact le_trans (by omega) (neg_le_abs _))
      have hmR : R + |P 1| ≤ |(m 1 : ℝ) * h₁| := by
        rw [abs_mul, abs_of_pos hh₁]; exact (div_le_iff₀ hh₁).1 ((Nat.le_ceil _).trans hm_abs)
      have habs := abs_sub_abs_le_abs_sub ((m 1 : ℝ) * h₁) (P 1)
      rw [abs_sub_comm ((m 1 : ℝ) * h₁) (P 1)] at habs
      exact (show R ≤ |P 1 - (m 1 : ℝ) * h₁| by linarith).trans
        (norm_le_pi_norm ![P 0 - (m 0 : ℝ) * h₀, P 1 - (m 1 : ℝ) * h₁] 1)
  have hprod_eq := tsum_mode2_eq_prod (g := term) hvan_term
  let g2 (m₀ m₁ : ℤ) : ℂ := term ![m₀, m₁]
  have hsplit := tsum_split_odd_even_sum2D g2 N
    (fun m₀ m₁ hm ↦ hvan_term ![m₀, m₁] hm)
    (fun m₁ ↦ by simp [g2, term, Fourier.boxMoment_one hL₀ 0])
    (fun m₀ ↦ by simp [g2, term, Fourier.boxMoment_one hL₁ 0])
  have hquad (k₀ k₁ : ℕ) :
      g2 (k₀ + 1) (k₁ + 1) + g2 (-(k₀ + 1)) (k₁ + 1) +
          (g2 (k₀ + 1) (-(k₁ + 1)) + g2 (-(k₀ + 1)) (-(k₁ + 1))) =
        -((c₀ * c₁ : ℝ) : ℂ) * ((-1 : ℂ) ^ (k₀ + 1) * (-1 : ℂ) ^ (k₁ + 1) *
          G (((k₀ + 1 : ℝ) * (2 * Real.pi / L 0)), ((k₁ + 1 : ℝ) * (2 * Real.pi / L 1)))) := by
    have hx₀_pos : 0 < (k₀ + 1 : ℝ) * h₀ := by positivity
    have hx₁_pos : 0 < (k₁ + 1 : ℝ) * h₁ := by positivity
    have hL₀C : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL₀.ne'
    have hL₁C : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL₁.ne'
    have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc₀.ne'
    have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc₁.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hk₀C : ((k₀ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k₀
    have hk₁C : ((k₁ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k₁
    have hG_arg : G (((k₀ + 1 : ℝ) * (2 * Real.pi / L 0)),
          ((k₁ + 1 : ℝ) * (2 * Real.pi / L 1))) =
        g₁ (((k₀ + 1 : ℝ) * h₀), ((k₁ + 1 : ℝ) * h₁)) := by
      dsimp only [G, h₀, h₁]; congr 1; ext <;> ring
    rw [hG_arg, hg₁_ne hx₀_pos.ne' hx₁_pos.ne']
    dsimp only [g2, term]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Fourier.boxMoment_one hL₀ (k₀ + 1), Fourier.boxMoment_one hL₀ (-(k₀ + 1)),
      Fourier.boxMoment_one hL₁ (k₁ + 1), Fourier.boxMoment_one hL₁ (-(k₁ + 1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      neg_one_zpow_add_one, neg_one_zpow_neg_add_one,
      neg_one_zpow_add_one, neg_one_zpow_neg_add_one]
    have hneg_add0 : P 0 - (-((k₀ : ℝ) + 1)) * h₀ = P 0 + (k₀ + 1 : ℝ) * h₀ := by ring
    have hneg_add1 : P 1 - (-((k₁ : ℝ) + 1)) * h₁ = P 1 + (k₁ + 1 : ℝ) * h₁ := by ring
    push_cast
    simp only [hneg_add0, hneg_add1]
    have hbm_coeff :
        (Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * ((k₀ : ℂ) + 1))) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * ((k₁ : ℂ) + 1))) =
        -((c₀ : ℂ) * (c₁ : ℂ)) * ((-1 : ℂ) ^ (k₀ + 1) * (-1 : ℂ) ^ (k₁ + 1)) /
          ((((k₀ : ℂ) + 1) * ((2 : ℂ) * Real.pi * (c₀ : ℂ) / (L 0 : ℂ))) *
            (((k₁ : ℂ) + 1) * ((2 : ℂ) * Real.pi * (c₁ : ℂ) / (L 1 : ℂ)))) := by
      field_simp [hL₀C, hL₁C, hc₀C, hc₁C, hpiC, hk₀C, hk₁C]
      rw [Complex.I_sq]
    have hc1 :
        Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * ((k₀ : ℂ) + 1)) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * ((k₁ : ℂ) + 1))) *
          φ ![P 0 - (k₀ + 1 : ℝ) * h₀, P 1 - (k₁ + 1 : ℝ) * h₁] +
        Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * -((k₀ : ℂ) + 1)) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * ((k₁ : ℂ) + 1))) *
          φ ![P 0 + (k₀ + 1 : ℝ) * h₀, P 1 - (k₁ + 1 : ℝ) * h₁] +
        (Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * ((k₀ : ℂ) + 1)) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * -((k₁ : ℂ) + 1))) *
          φ ![P 0 - (k₀ + 1 : ℝ) * h₀, P 1 + (k₁ + 1 : ℝ) * h₁] +
        Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * -((k₀ : ℂ) + 1)) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * -((k₁ : ℂ) + 1))) *
          φ ![P 0 + (k₀ + 1 : ℝ) * h₀, P 1 + (k₁ + 1 : ℝ) * h₁]) =
        (Complex.I * (-1 : ℂ) ^ (k₀ + 1) * (L 0 : ℂ) / (2 * Real.pi * ((k₀ : ℂ) + 1))) *
          (Complex.I * (-1 : ℂ) ^ (k₁ + 1) * (L 1 : ℂ) / (2 * Real.pi * ((k₁ : ℂ) + 1))) *
          (φ ![P 0 + (k₀ + 1 : ℝ) * h₀, P 1 + (k₁ + 1 : ℝ) * h₁] -
            φ ![P 0 - (k₀ + 1 : ℝ) * h₀, P 1 + (k₁ + 1 : ℝ) * h₁] -
            (φ ![P 0 + (k₀ + 1 : ℝ) * h₀, P 1 - (k₁ + 1 : ℝ) * h₁] -
              φ ![P 0 - (k₀ + 1 : ℝ) * h₀, P 1 - (k₁ + 1 : ℝ) * h₁])) := by
      field_simp [hL₀C, hL₁C, hpiC, hk₀C, hk₁C]
      ring
    rw [hc1, hbm_coeff]
    dsimp only [h₀, h₁]; push_cast; ring
  change (-((c₀ * c₁ : ℝ) : ℂ) * ∑' k₀ : ℕ, ∑' k₁ : ℕ,
      (-1 : ℂ) ^ (k₀ + 1) * (-1 : ℂ) ^ (k₁ + 1) *
        G (((k₀ + 1 : ℝ) * (2 * Real.pi / L 0)), ((k₁ + 1 : ℝ) * (2 * Real.pi / L 1)))) =
    ∑' m : Mode2, Fourier.boxMoment (L 0) 1 (m 0) * Fourier.boxMoment (L 1) 1 (m 1) *
      φ ![P 0 - (m 0 : ℝ) * (2 * Real.pi * c₀ / L 0),
        P 1 - (m 1 : ℝ) * (2 * Real.pi * c₁ / L 1)]
  change _ = ∑' m : Mode2, term m
  rw [hprod_eq]
  change _ = ∑' m₀ : ℤ, ∑' m₁ : ℤ, g2 m₀ m₁
  rw [hsplit]
  simp_rw [hquad, tsum_mul_left]

/-- Discrete second magnetic operator (`main.tex:835-851`) in 2D:
`- (B₁ e / (12 m)) L⁻¹ ∫_{Q_L} ∑_n e^{-i n·ΔP·s / ℏ} (s_y² ∂_x - s_y s_x ∂_y) f_w(P_{M-n}, x)`.
Here `dx_fw P x = ∂_x f_w(P, x)` and `dy_fw P x = ∂_y f_w(P, x)`. -/
def discreteSecondMagneticTerm2D (B₁ ℏ e m : ℝ) (L P x : Vec2)
    (dx_fw dy_fw : Vec2 → Vec2 → ℂ) : ℂ :=
  -((B₁ * e / (12 * m) : ℝ) : ℂ) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2,
            (sy : ℂ) ^ 2 *
              Complex.exp (-Complex.I *
                ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                  (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
              dx_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) +
    ((B₁ * e / (12 * m) : ℝ) : ℂ) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2,
            ((sy : ℂ) * (sx : ℂ)) *
              Complex.exp (-Complex.I *
                ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                  (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
              dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x)

/-- Defining formula for `discreteSecondMagneticTerm2D`. -/
theorem discreteSecondMagneticTerm2D_def (B₁ ℏ e m : ℝ) (L P x : Vec2)
    (dx_fw dy_fw : Vec2 → Vec2 → ℂ) :
    discreteSecondMagneticTerm2D B₁ ℏ e m L P x dx_fw dy_fw =
      -((B₁ * e / (12 * m) : ℝ) : ℂ) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
          (∫ sx in (-(L 0 / 2))..(L 0 / 2),
            ∫ sy in (-(L 1 / 2))..(L 1 / 2),
              ∑' n : Mode2,
                (sy : ℂ) ^ 2 *
                  Complex.exp (-Complex.I *
                    ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                      (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
                  dx_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) +
        ((B₁ * e / (12 * m) : ℝ) : ℂ) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
          (∫ sx in (-(L 0 / 2))..(L 0 / 2),
            ∫ sy in (-(L 1 / 2))..(L 1 / 2),
              ∑' n : Mode2,
                ((sy : ℂ) * (sx : ℂ)) *
                  Complex.exp (-Complex.I *
                    ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                      (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
                  dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
  rw [discreteSecondMagneticTerm2D]

/-- Long-coherence-length limit (`L → ∞` in `Vec2`) of `discreteSecondMagneticTerm2D`, recovering
the third-order quantum-magnetic operator
`(B₁ ℏ² e / (12 m)) (∂_{P_y}² ∂_x f_w - ∂_{P_x} ∂_{P_y} ∂_y f_w)`. -/
theorem tendsto_discreteSecondMagneticTerm2D {ℏ : ℝ} (hℏ : 0 < ℏ) (B₁ e : ℝ) {m : ℝ}
    (_hm : m ≠ 0) (P x : Vec2) {dx_fw dy_fw : Vec2 → Vec2 → ℂ}
    (hdx : ContDiff ℝ 3 (fun p : Vec2 ↦ dx_fw p x))
    (hdx_supp : HasCompactSupport (fun p : Vec2 ↦ dx_fw p x))
    (hdy : ContDiff ℝ 4 (fun p : Vec2 ↦ dy_fw p x))
    (hdy_supp : HasCompactSupport (fun p : Vec2 ↦ dy_fw p x)) :
    Tendsto (fun L : Vec2 ↦ discreteSecondMagneticTerm2D B₁ ℏ e m L P x dx_fw dy_fw)
      atTop
      (𝓝 (((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
        (deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ dx_fw ![P 0, u] x) v) (P 1) -
          fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r ↦ dy_fw r x) q (Pi.single 0 1)) P
            (Pi.single 1 1)))) := by
  let gx : ℝ → ℂ := fun u ↦ dx_fw ![P 0, u] x
  have hgx_cd : ContDiff ℝ 3 gx := contDiff_slice_one hdx (P 0)
  have hgx_supp : HasCompactSupport gx := hasCompactSupport_slice_one hdx_supp (P 0)
  have hlim1 := ((Fourier.tendsto_boxMoment_two_sum hgx_cd hgx_supp hℏ (P 1)).comp
    (tendsto_coord_atTop 1)).const_mul (-((B₁ * e / (12 * m) : ℝ) : ℂ))
  have hlim2 := (tendsto_boxMoment_one_prod_sum hdy hdy_supp hℏ hℏ P).const_mul
    ((B₁ * e / (12 * m) : ℝ) : ℂ)
  have hcomb := hlim1.add hlim2
  have hiter2 : iteratedDeriv 2 gx (P 1) =
      deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ dx_fw ![P 0, u] x) v) (P 1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have htarget : -((B₁ * e / (12 * m) : ℝ) : ℂ) * (-((ℏ : ℂ) ^ 2) * iteratedDeriv 2 gx (P 1)) +
      ((B₁ * e / (12 * m) : ℝ) : ℂ) *
        (-((ℏ * ℏ : ℝ) : ℂ) *
          fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r ↦ dy_fw r x) q (Pi.single 0 1)) P
            (Pi.single 1 1)) =
      ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
        (deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ dx_fw ![P 0, u] x) v) (P 1) -
          fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r ↦ dy_fw r x) q (Pi.single 0 1)) P
            (Pi.single 1 1)) := by
    rw [hiter2]; push_cast; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨fun _ ↦ (1 : ℝ), fun _ hL ↦ hL⟩] with L hL
  have hLpos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le zero_lt_one (hL i)
  obtain ⟨Nx, hvanNx⟩ := exists_finset_mode2_vanish hdx_supp hℏ hLpos P
  have hbm02 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hdx_supp hℏ hLpos 0 2 P
  have hbm11 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hdy_supp hℏ hLpos 1 1 P
  simp only [pow_zero, pow_one, one_mul] at hbm02 hbm11
  change -((B₁ * e / (12 * m) : ℝ) : ℂ) * (∑' m₁ : ℤ, Fourier.boxMoment (L 1) 2 m₁ *
      dx_fw ![P 0, P 1 - (m₁ : ℝ) * (2 * Real.pi * ℏ / L 1)] x) +
    ((B₁ * e / (12 * m) : ℝ) : ℂ) * (∑' m₀ : Mode2,
      Fourier.boxMoment (L 0) 1 (m₀ 0) * Fourier.boxMoment (L 1) 1 (m₀ 1) *
        dy_fw ![P 0 - (m₀ 0 : ℝ) * (2 * Real.pi * ℏ / L 0),
          P 1 - (m₀ 1 : ℝ) * (2 * Real.pi * ℏ / L 1)] x) =
    discreteSecondMagneticTerm2D B₁ ℏ e m L P x dx_fw dy_fw
  rw [discreteSecondMagneticTerm2D_def, mul_assoc (-((B₁ * e / (12 * m) : ℝ) : ℂ)),
    mul_assoc ((B₁ * e / (12 * m) : ℝ) : ℂ)]
  have hterm1 : (∑' m₁ : ℤ, Fourier.boxMoment (L 1) 2 m₁ *
        dx_fw ![P 0, P 1 - (m₁ : ℝ) * (2 * Real.pi * ℏ / L 1)] x) =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) ^ 2 *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            dx_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
    rw [hbm02, tsum_mode2_zero_first (hLpos 0) (Fourier.boxMoment (L 1) 2) hvanNx]
    refine tsum_congr fun n₁ ↦ congrArg (Fourier.boxMoment (L 1) 2 n₁ * ·) ?_
    congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]
  have hterm2 : (∑' m₀ : Mode2,
        Fourier.boxMoment (L 0) 1 (m₀ 0) * Fourier.boxMoment (L 1) 1 (m₀ 1) *
          dy_fw ![P 0 - (m₀ 0 : ℝ) * (2 * Real.pi * ℏ / L 0),
            P 1 - (m₀ 1 : ℝ) * (2 * Real.pi * ℏ / L 1)] x) =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, ((sy : ℂ) * (sx : ℂ)) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
    have hswap :
        (∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, ((sy : ℂ) * (sx : ℂ)) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) =
        (∫ sx in (-(L 0 / 2))..(L 0 / 2), ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, ((sx : ℂ) * (sy : ℂ)) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
      refine intervalIntegral.integral_congr fun sx _ ↦
        intervalIntegral.integral_congr fun sy _ ↦ tsum_congr fun n ↦ ?_
      ring
    rw [hswap, hbm11]
    refine tsum_congr fun n ↦ ?_
    have hm_arg : dy_fw ![P 0 - (n 0 : ℝ) * (2 * Real.pi * ℏ / L 0),
        P 1 - (n 1 : ℝ) * (2 * Real.pi * ℏ / L 1)] x =
        dy_fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x := by
      congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]
    rw [hm_arg]
  rw [← hterm1, ← hterm2]

/-- Discrete electric-field operator (`main.tex:868-885`) in 2D:
`-(e E_x x / (i ℏ)) L⁻¹ ∫ ∑_n e^{-i n·ΔP·s / ℏ} s_x f_w -`
`(e E_y y / (i ℏ)) L⁻¹ ∫ ∑_n e^{-i n·ΔP·s / ℏ} s_y f_w`. -/
def discreteElectricTerm2D (ℏ e Ex Ey : ℝ) (L P x : Vec2) (fw : Vec2 → Vec2 → ℂ) : ℂ :=
  -((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sx : ℂ) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) -
    ((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x)

/-- Defining formula for `discreteElectricTerm2D`. -/
theorem discreteElectricTerm2D_def (ℏ e Ex Ey : ℝ) (L P x : Vec2) (fw : Vec2 → Vec2 → ℂ) :
    discreteElectricTerm2D ℏ e Ex Ey L P x fw =
      -((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
          (∫ sx in (-(L 0 / 2))..(L 0 / 2),
            ∫ sy in (-(L 1 / 2))..(L 1 / 2),
              ∑' n : Mode2, (sx : ℂ) *
                Complex.exp (-Complex.I *
                  ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                    (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
                fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) -
        ((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
          (∫ sx in (-(L 0 / 2))..(L 0 / 2),
            ∫ sy in (-(L 1 / 2))..(L 1 / 2),
              ∑' n : Mode2, (sy : ℂ) *
                Complex.exp (-Complex.I *
                  ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                    (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
                fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
  rw [discreteElectricTerm2D]

/-- Long-coherence-length limit (`L → ∞` in `Vec2`) of `discreteElectricTerm2D`, recovering
`-e E_x x ∂_{P_x} f_w(P, x) - e E_y y ∂_{P_y} f_w(P, x)`. -/
theorem tendsto_discreteElectricTerm2D {ℏ : ℝ} (hℏ : 0 < ℏ) (e Ex Ey : ℝ) (P x : Vec2)
    {fw : Vec2 → Vec2 → ℂ} (hfw : ContDiff ℝ 2 (fun p : Vec2 ↦ fw p x))
    (hsupp : HasCompactSupport (fun p : Vec2 ↦ fw p x)) :
    Tendsto (fun L : Vec2 ↦ discreteElectricTerm2D ℏ e Ex Ey L P x fw)
      atTop
      (𝓝 (-((e * Ex * x 0 : ℝ) : ℂ) * fderiv ℝ (fun p : Vec2 ↦ fw p x) P (Pi.single 0 1) -
        ((e * Ey * x 1 : ℝ) : ℂ) * fderiv ℝ (fun p : Vec2 ↦ fw p x) P (Pi.single 1 1))) := by
  have hlim_x := ((Fourier.tendsto_boxMoment_one_sum (contDiff_slice_zero hfw (P 1))
    (hasCompactSupport_slice_zero hsupp (P 1)) hℏ (P 0)).comp
    (tendsto_coord_atTop 0)).const_mul
    (-((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)))
  have hlim_y := ((Fourier.tendsto_boxMoment_one_sum (contDiff_slice_one hfw (P 0))
    (hasCompactSupport_slice_one hsupp (P 0)) hℏ (P 1)).comp
    (tendsto_coord_atTop 1)).const_mul
    (((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)))
  have hcomb := hlim_x.add (hlim_y.neg)
  have hfw_diff : DifferentiableAt ℝ (fun p : Vec2 ↦ fw p x) P :=
    (hfw.differentiable (by norm_num)) P
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ.ne'
  have htarget : -((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) *
        (Complex.I * (ℏ : ℂ) * deriv (fun u ↦ fw ![u, P 1] x) (P 0)) +
      -(((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) *
        (Complex.I * (ℏ : ℂ) * deriv (fun u ↦ fw ![P 0, u] x) (P 1))) =
      -((e * Ex * x 0 : ℝ) : ℂ) * fderiv ℝ (fun p : Vec2 ↦ fw p x) P (Pi.single 0 1) -
        ((e * Ey * x 1 : ℝ) : ℂ) * fderiv ℝ (fun p : Vec2 ↦ fw p x) P (Pi.single 1 1) := by
    rw [deriv_slice_zero hfw_diff, deriv_slice_one hfw_diff]
    field_simp [hℏC, Complex.I_ne_zero]; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨fun _ ↦ (1 : ℝ), fun _ hL ↦ hL⟩] with L hL
  have hLpos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le zero_lt_one (hL i)
  obtain ⟨N, hvanN⟩ := exists_finset_mode2_vanish hsupp hℏ hLpos P
  have hbm10 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hsupp hℏ hLpos 1 0 P
  have hbm01 := doubleIntervalIntegral_tsum_eq_boxMoment_prod_tsum hsupp hℏ hLpos 0 1 P
  simp only [pow_zero, pow_one, mul_one, one_mul] at hbm10 hbm01
  change -((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) *
      (∑' m₀ : ℤ, Fourier.boxMoment (L 0) 1 m₀ *
        fw ![P 0 - (m₀ : ℝ) * (2 * Real.pi * ℏ / L 0), P 1] x) +
    -(((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)) *
      (∑' m₁ : ℤ, Fourier.boxMoment (L 1) 1 m₁ *
        fw ![P 0, P 1 - (m₁ : ℝ) * (2 * Real.pi * ℏ / L 1)] x)) =
    discreteElectricTerm2D ℏ e Ex Ey L P x fw
  rw [discreteElectricTerm2D_def, sub_eq_add_neg,
    mul_assoc (-((e * Ex * x 0 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ))),
    mul_assoc (((e * Ey * x 1 : ℝ) : ℂ) / (Complex.I * (ℏ : ℂ)))]
  have htx : (∑' m₀ : ℤ, Fourier.boxMoment (L 0) 1 m₀ *
        fw ![P 0 - (m₀ : ℝ) * (2 * Real.pi * ℏ / L 0), P 1] x) =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sx : ℂ) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
    rw [hbm10, tsum_mode2_zero_second (hLpos 1) (Fourier.boxMoment (L 0) 1) hvanN]
    refine tsum_congr fun n₀ ↦ congrArg (Fourier.boxMoment (L 0) 1 n₀ * ·) ?_
    congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]
  have hty : (∑' m₁ : ℤ, Fourier.boxMoment (L 1) 1 m₁ *
        fw ![P 0, P 1 - (m₁ : ℝ) * (2 * Real.pi * ℏ / L 1)] x) =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * (∫ sx in (-(L 0 / 2))..(L 0 / 2),
        ∫ sy in (-(L 1 / 2))..(L 1 / 2),
          ∑' n : Mode2, (sy : ℂ) *
            Complex.exp (-Complex.I *
              ((((n 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * sx +
                (n 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * sy) / ℏ : ℝ) : ℂ)) *
            fw (fun i ↦ P i - (n i : ℝ) * discreteMomentumStep2D ℏ L i) x) := by
    rw [hbm01, tsum_mode2_zero_first (hLpos 0) (Fourier.boxMoment (L 1) 1) hvanN]
    refine tsum_congr fun n₁ ↦ congrArg (Fourier.boxMoment (L 1) 1 n₁ * ·) ?_
    congr 1; ext i; fin_cases i <;> simp [discreteMomentumStep2D_def]
  rw [← htx, ← hty]

end MixedMomentAndSecondMagnetic

section ContinuousWignerAndLorentzForm

/-- Third-order quantum-magnetic operator appearing on the right-hand side of `\eqref{CLEE}` and
`\eqref{lform}`: `(B₁ ℏ² e / (12 m)) (∂_{P_y}² ∂_x f_w - ∂_{P_x} ∂_{P_y} ∂_y f_w)(t, P, x)`. -/
def quantumMagneticOp (B₁ ℏ e m : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ) (t : ℝ) (P x : Vec2) : ℂ :=
  ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
    (fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
        fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single 0 1)) q (Pi.single 1 1)) P
      (Pi.single 1 1) -
     fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
        fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single 1 1)) q (Pi.single 0 1)) P
      (Pi.single 1 1))

theorem quantumMagneticOp_def (B₁ ℏ e m : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ) (t : ℝ) (P x : Vec2) :
    quantumMagneticOp B₁ ℏ e m fw t P x =
      ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
        (fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
            fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single 0 1)) q (Pi.single 1 1)) P
          (Pi.single 1 1) -
         fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
            fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single 1 1)) q (Pi.single 0 1)) P
          (Pi.single 1 1)) := by
  rw [quantumMagneticOp]

/-- Continuous linear-electromagnetic Wigner evolution equation `\eqref{CLEE}` (Appendix E). -/
def continuousLinearEMEq (ℏ e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) : Prop :=
  deriv (fun u ↦ fw u P x) t +
      ∑ i : Fin 2, ((P i / m : ℝ) : ℂ) * fderiv ℝ (fun y ↦ fw t P y) x (Pi.single i 1) =
    ((linearMagneticScalar B₀ B₁ (x 1) * e / m : ℝ) : ℂ) *
        ((P 0 : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 1 1) -
          (P 1 : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 0 1)) +
      quantumMagneticOp B₁ ℏ e m fw t P x -
      ((e * Ex * x 0 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 0 1) -
      ((e * Ey * x 1 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 1 1)

theorem continuousLinearEMEq_iff (ℏ e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) :
    continuousLinearEMEq ℏ e m Ex Ey B₀ B₁ fw t P x ↔
      deriv (fun u ↦ fw u P x) t +
          ∑ i : Fin 2, ((P i / m : ℝ) : ℂ) * fderiv ℝ (fun y ↦ fw t P y) x (Pi.single i 1) =
        ((linearMagneticScalar B₀ B₁ (x 1) * e / m : ℝ) : ℂ) *
            ((P 0 : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 1 1) -
              (P 1 : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 0 1)) +
          quantumMagneticOp B₁ ℏ e m fw t P x -
          ((e * Ex * x 0 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 0 1) -
          ((e * Ey * x 1 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw t p x) P (Pi.single 1 1) := by
  rw [continuousLinearEMEq]

/-- Classical Wigner--Liouville operator on the left-hand side of `\eqref{lform}`:
`∂_t f_w + (P / m) · ∇_x f_w + F(P, x) · ∇_P f_w`. -/
def wignerLiouvilleOp (e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) : ℂ :=
  deriv (fun u ↦ fw u P x) t +
    ∑ i : Fin 2, ((P i / m : ℝ) : ℂ) * fderiv ℝ (fun y ↦ fw t P y) x (Pi.single i 1) +
    ∑ i : Fin 2, ((linearLorentzForce2D e m Ex Ey B₀ B₁ P x i : ℝ) : ℂ) *
      fderiv ℝ (fun p ↦ fw t p x) P (Pi.single i 1)

theorem wignerLiouvilleOp_def (e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) :
    wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t P x =
      deriv (fun u ↦ fw u P x) t +
        ∑ i : Fin 2, ((P i / m : ℝ) : ℂ) * fderiv ℝ (fun y ↦ fw t P y) x (Pi.single i 1) +
        ∑ i : Fin 2, ((linearLorentzForce2D e m Ex Ey B₀ B₁ P x i : ℝ) : ℂ) *
          fderiv ℝ (fun p ↦ fw t p x) P (Pi.single i 1) := by
  rw [wignerLiouvilleOp]

/-- Lorentz-force Wigner equation `\eqref{lform}` (Section III.B.3). -/
def lorentzForceWignerEq (ℏ e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) : Prop :=
  wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t P x = quantumMagneticOp B₁ ℏ e m fw t P x

theorem lorentzForceWignerEq_iff (ℏ e m Ex Ey B₀ B₁ : ℝ) (fw : ℝ → Vec2 → Vec2 → ℂ)
    (t : ℝ) (P x : Vec2) :
    lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw t P x ↔
      wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t P x = quantumMagneticOp B₁ ℏ e m fw t P x := by
  rw [lorentzForceWignerEq]

/-- Vector cross-product identification of the planar linear Lorentz force (`\eqref{lform}`):
`F(P, x) = e (E(x) + (P × B(y)) / m)` in 3D embedded form. -/
theorem linearLorentzForce2D_eq_electric_add_cross (e m Ex Ey B₀ B₁ : ℝ) (P x : Vec2)
    (i : Fin 2) :
    linearLorentzForce2D e m Ex Ey B₀ B₁ P x i =
      e * (linearElectricField2D Ex Ey x i +
        (![P 0, P 1, (0 : ℝ)] ⨯₃ linearMagneticField3D B₀ B₁ ![x 0, x 1, 0]) i.castSucc / m) := by
  fin_cases i <;>
    · simp only [linearLorentzForce2D_apply, linearElectricField2D_apply,
        linearMagneticField3D_apply, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.isValue]
      dsimp
      ring

/-- Exact equivalence `\eqref{CLEE} ↔ \eqref{lform}` (Appendix E). -/
theorem continuousLinearEMEq_iff_lorentzForceWignerEq (ℏ e m Ex Ey B₀ B₁ : ℝ)
    (fw : ℝ → Vec2 → Vec2 → ℂ) (t : ℝ) (P x : Vec2) :
    continuousLinearEMEq ℏ e m Ex Ey B₀ B₁ fw t P x ↔
      lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw t P x := by
  rw [continuousLinearEMEq_iff, lorentzForceWignerEq_iff, wignerLiouvilleOp_def]
  simp_rw [Fin.sum_univ_two]
  simp only [Fin.isValue, linearLorentzForce2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linear_combination h

/-- When the magnetic field is homogeneous (`B₁ = 0`), the quantum-magnetic operator vanishes and
`\eqref{lform}` reduces identically to the collisionless Boltzmann equation
`wignerLiouvilleOp = 0`. -/
theorem lorentzForceWignerEq_homogeneousMagneticField_iff (ℏ e m Ex Ey B₀ : ℝ)
    (fw : ℝ → Vec2 → Vec2 → ℂ) (t : ℝ) (P x : Vec2) :
    lorentzForceWignerEq ℏ e m Ex Ey B₀ 0 fw t P x ↔
      wignerLiouvilleOp e m Ex Ey B₀ 0 fw t P x = 0 := by
  simp [lorentzForceWignerEq_iff, quantumMagneticOp_def]

/-- Intended-domain non-vacuity witness for Section III.B.2–3 and Appendix E: a smooth compactly
supported 2D phase-space state built from `ContDiffBump` and quadratic momentum factor
`fw t P x = b(P₀) b(P₁) P₁² x₀ b(x₀) b(x₁)` (`rIn = 1/2`, `rOut = 1`), where `quantumMagneticOp`
is nonzero at `(P, x) = (0, 0)`, both `discreteSecondMagneticTerm2D` and `discreteElectricTerm2D`
converge to their continuum limits, and `\eqref{CLEE} ↔ \eqref{lform}` holds. -/
theorem exists_nontrivial_longCoherenceLimit_witness {ℏ e m Ex Ey B₀ B₁ : ℝ}
    (hℏ : 0 < ℏ) (he : e ≠ 0) (hm : m ≠ 0) (hB₁ : B₁ ≠ 0) :
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let bf : ℝ → ℝ := ↑b
    let fw : ℝ → Vec2 → Vec2 → ℂ := fun _t P x ↦
      ((bf (P 0) * bf (P 1) * (P 1 ^ 2) * x 0 * bf (x 0) * bf (x 1) : ℝ) : ℂ)
    ∃ P x : Vec2,
      Tendsto (fun L : Vec2 ↦ discreteSecondMagneticTerm2D B₁ ℏ e m L P x
        (fun p y ↦ fderiv ℝ (fun z ↦ fw 0 p z) y (Pi.single 0 1))
        (fun p y ↦ fderiv ℝ (fun z ↦ fw 0 p z) y (Pi.single 1 1))) atTop
        (𝓝 (quantumMagneticOp B₁ ℏ e m fw 0 P x)) ∧
      Tendsto (fun L : Vec2 ↦ discreteElectricTerm2D ℏ e Ex Ey L P x (fw 0)) atTop
        (𝓝 (-((e * Ex * x 0 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw 0 p x) P (Pi.single 0 1) -
          ((e * Ey * x 1 : ℝ) : ℂ) * fderiv ℝ (fun p ↦ fw 0 p x) P (Pi.single 1 1))) ∧
      (continuousLinearEMEq ℏ e m Ex Ey B₀ B₁ fw 0 P x ↔
        lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw 0 P x) ∧
      quantumMagneticOp B₁ ℏ e m fw 0 P x ≠ 0 := by
  intro b bf fw
  let P : Vec2 := 0
  let x : Vec2 := 0
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) bf := b.contDiff (n := (⊤ : ℕ∞))
  have hcomp_p0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec2 ↦ bf (p 0)) :=
    hb_cd.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
  have hcomp_p1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec2 ↦ bf (p 1)) :=
    hb_cd.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hcomp_p1sq : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec2 ↦ p 1 ^ 2) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2
  have hcomp_x0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec2 ↦ y 0 * bf (y 0)) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
      (hb_cd.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))
  have hcomp_x1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec2 ↦ bf (y 1)) :=
    hb_cd.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  let px : Vec2 → ℝ := fun p ↦ bf (p 0) * bf (p 1) * (p 1 ^ 2)
  let xy : Vec2 → ℝ := fun y ↦ y 0 * bf (y 0) * bf (y 1)
  have hpx_cd : ContDiff ℝ (⊤ : ℕ∞) px := (hcomp_p0.mul hcomp_p1).mul hcomp_p1sq
  have hxy_cd : ContDiff ℝ (⊤ : ℕ∞) xy := hcomp_x0.mul hcomp_x1
  have hfw_eq : ∀ t p y, fw t p y = ((px p * xy y : ℝ) : ℂ) := fun _ p y ↦ by
    dsimp only [fw, px, xy]; push_cast; ring
  have hpx_supp : HasCompactSupport px :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun p hp ↦ by
        rw [Function.mem_support] at hp
        rw [Set.mem_pi]; intro i _
        fin_cases i
        · by_contra hnot
          have hb0 : bf (p 0) = 0 := by
            by_contra hnz
            have hm := b.support_eq ▸ Function.mem_support.2 hnz
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hm
            exact hnot ⟨hm.1.le, hm.2.le⟩
          exact hp (by simp [px, hb0])
        · by_contra hnot
          have hb0 : bf (p 1) = 0 := by
            by_contra hnz
            have hm := b.support_eq ▸ Function.mem_support.2 hnz
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hm
            exact hnot ⟨hm.1.le, hm.2.le⟩
          exact hp (by simp [px, hb0])
  have hfw_x0 : ContDiff ℝ 4 (fun p : Vec2 ↦ fw 0 p x) := by
    have heq : (fun p : Vec2 ↦ fw 0 p x) = fun p ↦ ((px p * xy x : ℝ) : ℂ) :=
      funext fun p ↦ hfw_eq 0 p x
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp ((hpx_cd.of_le (by simp)).mul contDiff_const)
  have hfw_supp : HasCompactSupport (fun p : Vec2 ↦ fw 0 p x) := by
    have heq : (fun p : Vec2 ↦ fw 0 p x) = fun p ↦ ((px p * xy x : ℝ) : ℂ) :=
      funext fun p ↦ hfw_eq 0 p x
    rw [heq]
    exact hpx_supp.comp_left (g := fun r : ℝ ↦ ((r * xy x : ℝ) : ℂ)) (by simp)
  have hderiv_y_near : (fun y : Vec2 ↦ xy y) =ᶠ[𝓝 x] fun y : Vec2 ↦ y 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h0 : bf (y 0) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (norm_le_pi_norm y 0).trans hy.le)
    have h1 : bf (y 1) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (norm_le_pi_norm y 1).trans hy.le)
    simp [xy, h0, h1]
  have hpx_near : (fun p : Vec2 ↦ px p) =ᶠ[𝓝 P] fun p : Vec2 ↦ p 1 ^ 2 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds P (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    have h0 : bf (p 0) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (norm_le_pi_norm p 0).trans hp.le)
    have h1 : bf (p 1) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (norm_le_pi_norm p 1).trans hp.le)
    simp [px, h0, h1]
  have hderiv_xy (i : Fin 2) :
      fderiv ℝ xy x (Pi.single i 1) = if i = 0 then (1 : ℝ) else 0 := by
    have hloc : xy =ᶠ[𝓝 x] fun y : Vec2 ↦ y 0 := hderiv_y_near
    rw [hloc.fderiv_eq]
    have hfd : HasFDerivAt (fun y : Vec2 ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    rw [hfd.fderiv]
    fin_cases i <;> simp
  have hderiv_fw_y (p : Vec2) (i : Fin 2) :
      fderiv ℝ (fun z ↦ fw 0 p z) x (Pi.single i 1) =
        ((px p * (if i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    have hfd : HasFDerivAt (fun z ↦ fw 0 p z)
        ((px p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ xy x))) x := by
      have heq : (fun z ↦ fw 0 p z) = fun z ↦ (px p : ℂ) * (xy z : ℂ) :=
        funext fun z ↦ by rw [hfw_eq 0 p z]; push_cast; rfl
      rw [heq]
      have hdiff_xy : DifferentiableAt ℝ xy x :=
        (hxy_cd.differentiable (by simp)) x
      exact (Complex.ofRealCLM.hasFDerivAt.comp x hdiff_xy.hasFDerivAt).const_mul (px p : ℂ)
    rw [hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rw [hderiv_xy i]
    push_cast; simp
  let dx_fw : Vec2 → Vec2 → ℂ := fun p y ↦ fderiv ℝ (fun z ↦ fw 0 p z) y (Pi.single 0 1)
  let dy_fw : Vec2 → Vec2 → ℂ := fun p y ↦ fderiv ℝ (fun z ↦ fw 0 p z) y (Pi.single 1 1)
  have hdx_x : (fun p : Vec2 ↦ dx_fw p x) = fun p ↦ (px p : ℂ) := by
    ext p; dsimp only [dx_fw]; rw [hderiv_fw_y p 0]; simp
  have hdy_x : (fun p : Vec2 ↦ dy_fw p x) = 0 := by
    ext p; dsimp only [dy_fw]; rw [hderiv_fw_y p 1]; simp
  have hdx_cd : ContDiff ℝ 3 (fun p : Vec2 ↦ dx_fw p x) := by
    rw [hdx_x]; exact Complex.ofRealCLM.contDiff.comp (hpx_cd.of_le (by simp))
  have hdx_supp : HasCompactSupport (fun p : Vec2 ↦ dx_fw p x) := by
    rw [hdx_x]; exact hpx_supp.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)
  have hdy_cd : ContDiff ℝ 4 (fun p : Vec2 ↦ dy_fw p x) := by
    rw [hdy_x]; exact contDiff_const
  have hdy_supp : HasCompactSupport (fun p : Vec2 ↦ dy_fw p x) := by
    rw [hdy_x]; exact HasCompactSupport.zero
  have hsec_eq :
      deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ dx_fw ![P 0, u] x) v) (P 1) = (2 : ℂ) := by
    have hfn : (fun u : ℝ ↦ dx_fw ![P 0, u] x) = fun u ↦ (px ![P 0, u] : ℂ) := by
      funext u; exact congrFun hdx_x ![P 0, u]
    rw [hfn]
    have hloc1 : (fun u : ℝ ↦ (px ![P 0, u] : ℂ)) =ᶠ[𝓝 (P 1)] fun u : ℝ ↦ (u ^ 2 : ℂ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (P 1) (by norm_num : (0 : ℝ) < 1 / 2))
        fun u hu ↦ ?_
      simp only [P, Metric.mem_ball, Real.dist_eq, Pi.zero_apply, sub_zero] at hu
      have hb0 : bf (P 0) = 1 := b.one_of_mem_closedBall (by simp [P, b])
      have hb1 : bf u = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu.le)
      simp [px, hb0, hb1]
    have hloc2 : (fun v : ℝ ↦ deriv (fun u : ℝ ↦ (px ![P 0, u] : ℂ)) v) =ᶠ[𝓝 (P 1)]
        fun v : ℝ ↦ (2 * v : ℂ) := by
      refine hloc1.deriv.mono fun v hv ↦ ?_
      have hderiv_u : deriv (fun u : ℝ ↦ ((u : ℂ) ^ 2)) v = 2 * (v : ℂ) := by
        have hd' : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ 2)) (2 * (v : ℂ)) v := by
          convert (Complex.ofRealCLM.hasDerivAt (x := v)).pow 2 using 1
          · funext u; simp [Complex.ofRealCLM_apply]
          · simp [Complex.ofRealCLM_apply]
        exact hd'.deriv
      dsimp only; rw [hv, hderiv_u]
    have hd2 : HasDerivAt (fun v : ℝ ↦ (2 * v : ℂ)) 2 (P 1) := by
      convert (Complex.ofRealCLM.hasDerivAt (x := P 1)).const_mul 2 using 1
      · ext v; simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    rw [hloc2.deriv_eq, hd2.deriv]
  have hqm_val : quantumMagneticOp B₁ ℏ e m fw 0 P x = ((B₁ * ℏ ^ 2 * e / (6 * m) : ℝ) : ℂ) := by
    rw [quantumMagneticOp_def]
    have hdx_fd :
        fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦ dx_fw r x) q (Pi.single 1 1)) P
          (Pi.single 1 1) = 2 := by
      have hsub1 : (fun r : Vec2 ↦ dx_fw r x) =ᶠ[𝓝 P] fun r : Vec2 ↦ ((r 1 : ℂ) ^ 2) := by
        rw [hdx_x]
        refine hpx_near.mono fun r hr ↦ ?_
        dsimp only at hr ⊢; rw [hr]; push_cast; ring
      have hsub2 : (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦ dx_fw r x) q (Pi.single 1 1)) =ᶠ[𝓝 P]
          fun q : Vec2 ↦ 2 * (q 1 : ℂ) := by
        have hev : ∀ᶠ q in 𝓝 P,
            (fun r : Vec2 ↦ dx_fw r x) =ᶠ[𝓝 q] fun r : Vec2 ↦ ((r 1 : ℂ) ^ 2) :=
          eventually_eventually_nhds.2 hsub1
        refine hev.mono fun q hq ↦ ?_
        dsimp only; rw [hq.fderiv_eq]
        have hpr : HasFDerivAt (fun r : Vec2 ↦ (r 1 : ℂ))
            (Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) q :=
          Complex.ofRealCLM.hasFDerivAt.comp q
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        have hsq := hpr.pow 2
        rw [hsq.fderiv]
        simp
      rw [hsub2.fderiv_eq]
      have hpr : HasFDerivAt (fun q : Vec2 ↦ 2 * (q 1 : ℂ))
          ((2 : ℂ) • (Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))) P :=
        (Complex.ofRealCLM.hasFDerivAt.comp P
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).const_mul 2
      rw [hpr.fderiv]
      simp [smul_apply]
    have hdy_fd :
        fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦ dy_fw r x) q (Pi.single 0 1)) P
          (Pi.single 1 1) = 0 := by
      rw [hdy_x]
      simp
    change ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
        (fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦ dx_fw r x) q (Pi.single 1 1)) P
          (Pi.single 1 1) -
         fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦ dy_fw r x) q (Pi.single 0 1)) P
          (Pi.single 1 1)) = _
    rw [hdx_fd, hdy_fd, sub_zero]
    push_cast; ring
  refine ⟨P, x, ?_, ?_,
    continuousLinearEMEq_iff_lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw 0 P x, ?_⟩
  · have hlim2 := tendsto_discreteSecondMagneticTerm2D hℏ B₁ e hm P x
      hdx_cd hdx_supp hdy_cd hdy_supp
    have hzero : fderiv ℝ (fun q : Vec2 ↦ fderiv ℝ (fun r ↦ dy_fw r x) q (Pi.single 0 1)) P
        (Pi.single 1 1) = 0 := by
      rw [hdy_x]; simp
    rw [hsec_eq, hzero, sub_zero] at hlim2
    rwa [hqm_val, show ((B₁ * ℏ ^ 2 * e / (6 * m) : ℝ) : ℂ) =
      ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) * 2 by push_cast; ring]
  · exact tendsto_discreteElectricTerm2D hℏ e Ex Ey P x (hfw_x0.of_le (by norm_num)) hfw_supp
  · rw [hqm_val]
    exact Complex.ofReal_ne_zero.2 (div_ne_zero
      (mul_ne_zero (mul_ne_zero hB₁ (pow_ne_zero 2 hℏ.ne')) he) (mul_ne_zero (by norm_num) hm))

end ContinuousWignerAndLorentzForm

end Papers.arxiv_2208_09208
