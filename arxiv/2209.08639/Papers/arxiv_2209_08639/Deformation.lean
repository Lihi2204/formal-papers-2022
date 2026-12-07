module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Pinson, "Distributionally Robust
   Trading Strategies for Renewable Energy Producers", arXiv:2209.08639 (v3),
   https://arxiv.org/abs/2209.08639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Distortion
public import TauCeti.Probability.Distributions.Dirac

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Cumulative Distribution Deformation Operators and the Double-Power Family

This module formalizes the cumulative distribution deformation operators, limiting Heaviside
distributions, and the double-power deformation family for FSD-ambiguity sets:

1. **Heaviside step functions at support endpoints**: `heaviside`, its identification with
   `ProbabilityTheory.cdf (MeasureTheory.Measure.dirac a)`, `ProbabilityTheory.IsCdf`, and exact
   generalized quantiles `genInvCdf (heaviside a) τ = a` on `(0, 1]`.
2. **Upper and lower deformation operator pairs**: `IsDeformationOperatorPair` axiomatizing
   continuous families of upper and lower CDF deformations indexed by `ρ ∈ [0, 1)` with identity
   at `ρ = 0`, monotonicity in `ρ`, and robustness convergence as `ρ → 1⁻` to `heaviside 0` and
   `heaviside 1` at continuity points, automatic `[0, 1]` support bounds (`apply_hi_eq_zero_of_lt`,
   `apply_lo_eq_one_of_le`), CDF sandwiching, and the general quantile limit theorem
   `genInvCdf (O_hi ρ F) τ → 0` and `genInvCdf (O_lo ρ F) τ → 1` for every `τ ∈ (0, 1)`.
3. **Double-power deformation operators**: the dual univariate distortions `doublePowerUpper` and
   `doublePowerLower` (and induced CDF operators `doublePowerUpperOp`, `doublePowerLowerOp`),
   verified to be mutually inverse strictly increasing `ProbabilityTheory.IsDistortionFun` maps on
   `[0, 1]`, monotone/antitone in `ρ ∈ [0, 1)`, convergent to `1`/`0` as `ρ → 1⁻`, forming an
   `IsDeformationOperatorPair`, and satisfying exact quantile composition formulas.
4. **Source discrepancy counterexamples**: formal disproofs showing that the literal equation
`(13a)` in
   `arXiv:2209.08639` collapses to the identity map and fails the robustness limit, and that the
   double-power deformation satisfies reflection duality rather than literal pointwise symmetry
   `F̄(x) - F(x) = F(x) - F̲(x)`.

## Main declarations

* `Papers.arxiv_2209_08639.heaviside`, `Papers.arxiv_2209_08639.heaviside_eq_cdf_dirac`,
  `Papers.arxiv_2209_08639.isCdf_heaviside`, `Papers.arxiv_2209_08639.genInvCdf_heaviside`:
  Heaviside step CDF and its exact quantile on `(0, 1]`.
* `Papers.arxiv_2209_08639.IsDeformationOperatorPair`,
  `Papers.arxiv_2209_08639.isDeformationOperatorPair_iff`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.le_hi`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.lo_le`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.lo_le_hi`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_hi_eq_zero_of_lt`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_lo_eq_one_of_le`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_hi`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_lo`: abstract upper/lower
  deformation operators and quantile convergence in the robust limit `ρ → 1⁻`.
* `Papers.arxiv_2209_08639.doublePowerUpper`, `Papers.arxiv_2209_08639.doublePowerLower`,
  `Papers.arxiv_2209_08639.doublePowerUpperOp`, `Papers.arxiv_2209_08639.doublePowerLowerOp`,
  `Papers.arxiv_2209_08639.doublePowerUpper_eq_dualDistortion`,
  `Papers.arxiv_2209_08639.isDistortionFun_doublePowerLower`,
  `Papers.arxiv_2209_08639.isDistortionFun_doublePowerUpper`,
  `Papers.arxiv_2209_08639.doublePowerUpper_doublePowerLower`,
  `Papers.arxiv_2209_08639.doublePowerLower_doublePowerUpper`,
  `Papers.arxiv_2209_08639.distortionQuantile_doublePowerUpper`,
  `Papers.arxiv_2209_08639.distortionQuantile_doublePowerLower`,
  `Papers.arxiv_2209_08639.doublePowerLower_anti_rho`,
  `Papers.arxiv_2209_08639.doublePowerUpper_mono_rho`,
  `Papers.arxiv_2209_08639.tendsto_doublePowerLower`,
  `Papers.arxiv_2209_08639.tendsto_doublePowerUpper`,
  `Papers.arxiv_2209_08639.isDeformationOperatorPair_doublePower`,
  `Papers.arxiv_2209_08639.genInvCdf_doublePowerUpperOp`,
  `Papers.arxiv_2209_08639.genInvCdf_doublePowerLowerOp`: repaired double-power deformation
  operators and full distortion/quantile API.
* `Papers.arxiv_2209_08639.doublePowerUpperLiteral`,
  `Papers.arxiv_2209_08639.doublePowerUpperLiteral_eq_self`,
  `Papers.arxiv_2209_08639.not_tendsto_doublePowerUpperLiteral`,
  `Papers.arxiv_2209_08639.doublePower_reflection_symm`,
  `Papers.arxiv_2209_08639.doublePower_midpoint_symm`,
  `Papers.arxiv_2209_08639.doublePower_not_pointwise_symm`,
  `Papers.arxiv_2209_08639.exists_isDeformationOperatorPair_doublePower`: errata counterexamples,
  exact reflection symmetry, and concrete uniform-CDF non-vacuity witness.

## Source correspondence

* `\label{def:deformationoperators}` in `main.tex` (lines 328–336):
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair`,
  `Papers.arxiv_2209_08639.isDeformationOperatorPair_iff`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.le_hi`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.lo_le`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.lo_le_hi`.
* Double-power deformation operator (`eqs. (13a)–(13b)`) in
  `main.tex` (lines 340–352):
  `Papers.arxiv_2209_08639.doublePowerUpper`, `Papers.arxiv_2209_08639.doublePowerLower`,
  `Papers.arxiv_2209_08639.doublePowerUpperOp`, `Papers.arxiv_2209_08639.doublePowerLowerOp`,
  `Papers.arxiv_2209_08639.isDeformationOperatorPair_doublePower`,
  `Papers.arxiv_2209_08639.genInvCdf_doublePowerUpperOp`,
  `Papers.arxiv_2209_08639.genInvCdf_doublePowerLowerOp`.
* `\label{app:proofrobustnewsvendor1}` in `main.tex`
  (lines 650–661): `Papers.arxiv_2209_08639.heaviside`,
  `Papers.arxiv_2209_08639.heaviside_eq_cdf_dirac`,
  `Papers.arxiv_2209_08639.genInvCdf_heaviside`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_hi_eq_zero_of_lt`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.apply_lo_eq_one_of_le`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_hi`,
  `Papers.arxiv_2209_08639.IsDeformationOperatorPair.tendsto_genInvCdf_lo`.

## Formalization Notes

1. In `main.tex` (Section 3.1, eq. `(13a)`, line 344), the upper
   double-power deformation formula is written `(1 - (1 - F^(1 / (1 - ρ))))^(1 - ρ)`, which
   simplifies identically to `F` for `F ≥ 0` and `ρ < 1` (`doublePowerUpperLiteral_eq_self`) and
   therefore does not converge to `1` as `ρ → 1⁻` (`not_tendsto_doublePowerUpperLiteral`). The
   survival-dual formula `(1 - (1 - F)^(1 / (1 - ρ)))^(1 - ρ)` (`doublePowerUpper`) satisfies all
   axioms of `IsDeformationOperatorPair`.
2. In `main.tex` (Section 3.1, line 351), the double-power
   deformation is described as satisfying pointwise symmetry
   `F̄(x) - F(x) = F(x) - F̲(x)` for all `x ∈ [0, 1]`. While the pair satisfies reflection duality
   `doublePowerUpper ρ (1 - u) = 1 - doublePowerLower ρ u` (`doublePower_reflection_symm`) and
   midpoint symmetry at `u = 1 / 2` (`doublePower_midpoint_symm`), literal pointwise symmetry
   fails in general, e.g., at `ρ = 1 / 2` and `u = 1 / 4` (`doublePower_not_pointwise_symm`).
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Heaviside step functions at support endpoints -/

section Heaviside

/-- Right-continuous Heaviside step function centered at `a : ℝ`, equal to `1` for `a ≤ x` and `0`
for `x < a`. -/
noncomputable def heaviside (a x : ℝ) : ℝ :=
  if a ≤ x then 1 else 0

/-- Function-level unfolding of `Papers.arxiv_2209_08639.heaviside`. -/
theorem heaviside_def (a : ℝ) : heaviside a = fun x ↦ if a ≤ x then 1 else 0 :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.heaviside`. -/
theorem heaviside_apply (a x : ℝ) : heaviside a x = if a ≤ x then 1 else 0 :=
  (rfl)

/-- At `x ≥ a`, `heaviside a x = 1`. -/
@[simp]
theorem heaviside_of_le {a x : ℝ} (h : a ≤ x) : heaviside a x = 1 :=
  ite_eq_left h

/-- At `x < a`, `heaviside a x = 0`. -/
@[simp]
theorem heaviside_of_lt {a x : ℝ} (h : x < a) : heaviside a x = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- The Heaviside step function `heaviside a` coincides with `ProbabilityTheory.cdf` of the Dirac
probability measure at `a`. -/
theorem heaviside_eq_cdf_dirac (a : ℝ) :
    heaviside a = ProbabilityTheory.cdf (MeasureTheory.Measure.dirac a) := by
  ext x
  rw [heaviside_apply, TauCeti.Probability.cdf_dirac]

/-- Every Heaviside step function `heaviside a` is a cumulative distribution function. -/
theorem isCdf_heaviside (a : ℝ) : ProbabilityTheory.IsCdf (heaviside a) := by
  rw [heaviside_eq_cdf_dirac]
  exact ProbabilityTheory.isCdf_cdf (MeasureTheory.Measure.dirac a)

/-- The generalized inverse quantile of `heaviside a` equals `a` at every level `τ ∈ (0, 1]`. -/
theorem genInvCdf_heaviside (a : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ProbabilityTheory.genInvCdf (heaviside a) τ = a := by
  rw [heaviside_eq_cdf_dirac, ProbabilityTheory.genInvCdf_cdf,
    MeasureTheory.Measure.quantile_dirac a hτ0 hτ1]

end Heaviside

/-! ### Abstract upper and lower deformation operators -/

section DeformationOperatorPair

/-- A pair `(O_hi, O_lo)` of upper and lower deformation operators on a reference cumulative
distribution function `F` indexed by `ρ ∈ [0, 1)`: each deformed function is a CDF, varies
continuously in `ρ ∈ [0, 1)`, coincides with `F` at `ρ = 0`, is monotone/antitone in `ρ`, and
converges pointwise as `ρ → 1⁻` to `heaviside 0` (at `x ≠ 0`) and `heaviside 1` (at `x ≠ 1`). -/
structure IsDeformationOperatorPair (O_hi O_lo : ℝ → (ℝ → ℝ) → (ℝ → ℝ)) (F : ℝ → ℝ) : Prop where
  /-- For every `ρ ∈ [0, 1)`, the upper deformed function is a CDF. -/
  isCdf_hi : ∀ ρ ∈ Set.Ico (0 : ℝ) 1, ProbabilityTheory.IsCdf (O_hi ρ F)
  /-- For every `ρ ∈ [0, 1)`, the lower deformed function is a CDF. -/
  isCdf_lo : ∀ ρ ∈ Set.Ico (0 : ℝ) 1, ProbabilityTheory.IsCdf (O_lo ρ F)
  /-- Pointwise continuity of `ρ ↦ O_hi ρ F x` on `[0, 1)`. -/
  continuousOn_hi : ∀ x, ContinuousOn (fun ρ ↦ O_hi ρ F x) (Set.Ico 0 1)
  /-- Pointwise continuity of `ρ ↦ O_lo ρ F x` on `[0, 1)`. -/
  continuousOn_lo : ∀ x, ContinuousOn (fun ρ ↦ O_lo ρ F x) (Set.Ico 0 1)
  /-- Identity axiom for the upper deformation operator at `ρ = 0`. -/
  identity_hi : O_hi 0 F = F
  /-- Identity axiom for the lower deformation operator at `ρ = 0`. -/
  identity_lo : O_lo 0 F = F
  /-- Robustness limit of the upper deformation operator as `ρ → 1⁻` at all continuity points of
  `heaviside 0`. -/
  robust_hi : ∀ x ≠ 0,
    Filter.Tendsto (fun ρ ↦ O_hi ρ F x) (nhdsWithin 1 (Set.Iio 1)) (nhds (heaviside 0 x))
  /-- Robustness limit of the lower deformation operator as `ρ → 1⁻` at all continuity points of
  `heaviside 1`. -/
  robust_lo : ∀ x ≠ 1,
    Filter.Tendsto (fun ρ ↦ O_lo ρ F x) (nhdsWithin 1 (Set.Iio 1)) (nhds (heaviside 1 x))
  /-- Monotonicity of the upper deformation operator in `ρ ∈ [0, 1)`. -/
  mono_hi : ∀ ⦃ρ ρ'⦄, ρ ∈ Set.Ico (0 : ℝ) 1 → ρ' ∈ Set.Ico (0 : ℝ) 1 → ρ ≤ ρ' →
    ∀ x, O_hi ρ F x ≤ O_hi ρ' F x
  /-- Antitonicity of the lower deformation operator in `ρ ∈ [0, 1)`. -/
  anti_lo : ∀ ⦃ρ ρ'⦄, ρ ∈ Set.Ico (0 : ℝ) 1 → ρ' ∈ Set.Ico (0 : ℝ) 1 → ρ ≤ ρ' →
    ∀ x, O_lo ρ' F x ≤ O_lo ρ F x

/-- Characterization of `Papers.arxiv_2209_08639.IsDeformationOperatorPair` by its defining
axioms. -/
@[simp, grind =]
theorem isDeformationOperatorPair_iff {O_hi O_lo : ℝ → (ℝ → ℝ) → (ℝ → ℝ)} {F : ℝ → ℝ} :
    IsDeformationOperatorPair O_hi O_lo F ↔
      (∀ ρ ∈ Set.Ico (0 : ℝ) 1, ProbabilityTheory.IsCdf (O_hi ρ F)) ∧
      (∀ ρ ∈ Set.Ico (0 : ℝ) 1, ProbabilityTheory.IsCdf (O_lo ρ F)) ∧
      (∀ x, ContinuousOn (fun ρ ↦ O_hi ρ F x) (Set.Ico 0 1)) ∧
      (∀ x, ContinuousOn (fun ρ ↦ O_lo ρ F x) (Set.Ico 0 1)) ∧
      O_hi 0 F = F ∧ O_lo 0 F = F ∧
      (∀ x ≠ 0, Filter.Tendsto (fun ρ ↦ O_hi ρ F x)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (heaviside 0 x))) ∧
      (∀ x ≠ 1, Filter.Tendsto (fun ρ ↦ O_lo ρ F x)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (heaviside 1 x))) ∧
      (∀ ⦃ρ ρ'⦄, ρ ∈ Set.Ico (0 : ℝ) 1 → ρ' ∈ Set.Ico (0 : ℝ) 1 → ρ ≤ ρ' →
        ∀ x, O_hi ρ F x ≤ O_hi ρ' F x) ∧
      (∀ ⦃ρ ρ'⦄, ρ ∈ Set.Ico (0 : ℝ) 1 → ρ' ∈ Set.Ico (0 : ℝ) 1 → ρ ≤ ρ' →
        ∀ x, O_lo ρ' F x ≤ O_lo ρ F x) :=
  ⟨fun h ↦ ⟨h.isCdf_hi, h.isCdf_lo, h.continuousOn_hi, h.continuousOn_lo, h.identity_hi,
      h.identity_lo, h.robust_hi, h.robust_lo, h.mono_hi, h.anti_lo⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

variable {O_hi O_lo : ℝ → (ℝ → ℝ) → (ℝ → ℝ)} {F : ℝ → ℝ}

/-- Every upper deformation dominates the reference CDF `F` pointwise on `ℝ`. -/
theorem IsDeformationOperatorPair.le_hi (h : IsDeformationOperatorPair O_hi O_lo F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) : F x ≤ O_hi ρ F x := by
  simpa only [h.identity_hi] using h.mono_hi ⟨le_rfl, zero_lt_one⟩ hρ hρ.1 x

/-- Every lower deformation is dominated by the reference CDF `F` pointwise on `ℝ`. -/
theorem IsDeformationOperatorPair.lo_le (h : IsDeformationOperatorPair O_hi O_lo F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) : O_lo ρ F x ≤ F x := by
  simpa only [h.identity_lo] using h.anti_lo ⟨le_rfl, zero_lt_one⟩ hρ hρ.1 x

/-- The lower deformation is bounded above by the upper deformation pointwise on `ℝ`. -/
theorem IsDeformationOperatorPair.lo_le_hi (h : IsDeformationOperatorPair O_hi O_lo F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) : O_lo ρ F x ≤ O_hi ρ F x :=
  (h.lo_le hρ x).trans (h.le_hi hρ x)

/-- Any upper deformation in a deformation operator pair vanishes on `(-∞, 0)` for all
`ρ ∈ [0, 1)`. -/
theorem IsDeformationOperatorPair.apply_hi_eq_zero_of_lt
    (h : IsDeformationOperatorPair O_hi O_lo F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) {x : ℝ} (hx : x < 0) :
    O_hi ρ F x = 0 := by
  have hnonneg : 0 ≤ O_hi ρ F x := (h.isCdf_hi ρ hρ).nonneg x
  have hlim : Filter.Tendsto (fun ρ' ↦ O_hi ρ' F x) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [heaviside_of_lt hx] using h.robust_hi x hx.ne
  have hev : ∀ᶠ ρ' in nhdsWithin (1 : ℝ) (Set.Iio 1), O_hi ρ F x ≤ O_hi ρ' F x := by
    filter_upwards [Ioo_mem_nhdsLT hρ.2] with ρ' hρ'
    exact h.mono_hi hρ ⟨hρ.1.trans hρ'.1.le, hρ'.2⟩ hρ'.1.le x
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev) hnonneg

/-- Any lower deformation in a deformation operator pair equals `1` on `[1, ∞)` for all
`ρ ∈ [0, 1)`. -/
theorem IsDeformationOperatorPair.apply_lo_eq_one_of_le
    (h : IsDeformationOperatorPair O_hi O_lo F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    O_lo ρ F x = 1 := by
  have hgt1 : ∀ z > 1, O_lo ρ F z = 1 := by
    intro z hz
    have hle1 : O_lo ρ F z ≤ 1 := (h.isCdf_lo ρ hρ).le_one z
    have hlim : Filter.Tendsto (fun ρ' ↦ O_lo ρ' F z) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      simpa only [heaviside_of_le hz.le] using h.robust_lo z hz.ne'
    have hev : ∀ᶠ ρ' in nhdsWithin (1 : ℝ) (Set.Iio 1), O_lo ρ' F z ≤ O_lo ρ F z := by
      filter_upwards [Ioo_mem_nhdsLT hρ.2] with ρ' hρ'
      exact h.anti_lo hρ ⟨hρ.1.trans hρ'.1.le, hρ'.2⟩ hρ'.1.le z
    exact le_antisymm hle1 (le_of_tendsto_of_tendsto hlim tendsto_const_nhds hev)
  have hcont : ContinuousWithinAt (O_lo ρ F) (Set.Ici x) x :=
    (h.isCdf_lo ρ hρ).continuousWithinAt_Ici x
  have hlimx : Filter.Tendsto (O_lo ρ F) (nhdsWithin x (Set.Ioi x)) (nhds (O_lo ρ F x)) :=
    hcont.mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
  have hlim1 : Filter.Tendsto (O_lo ρ F) (nhdsWithin x (Set.Ioi x)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hgt1 z (hx.trans_lt hz)).symm
  exact tendsto_nhds_unique hlimx hlim1

/-- Quantile limit for the upper deformation operator: for every `τ ∈ (0, 1)`,
`genInvCdf (O_hi ρ F) τ → 0` as `ρ → 1⁻`. -/
theorem IsDeformationOperatorPair.tendsto_genInvCdf_hi (h : IsDeformationOperatorPair O_hi O_lo F)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun ρ ↦ ProbabilityTheory.genInvCdf (O_hi ρ F) τ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Filter.Tendsto (fun ρ ↦ O_hi ρ F (ε / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
    simpa only [heaviside_of_le hε2.le] using h.robust_hi (ε / 2) hε2.ne'
  have hmem_Ico : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ρ ∈ Set.Ico (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ
    exact ⟨hρ.1.le, hρ.2⟩
  filter_upwards [hmem_Ico, hlim.eventually (lt_mem_nhds hτ.2)] with ρ hρ hgt
  have hcdf : ProbabilityTheory.IsCdf (O_hi ρ F) := h.isCdf_hi ρ hρ
  have hq_nonneg : 0 ≤ ProbabilityTheory.genInvCdf (O_hi ρ F) τ := by
    by_contra! hlt
    have hle : O_hi ρ F (ProbabilityTheory.genInvCdf (O_hi ρ F) τ) = 0 :=
      h.apply_hi_eq_zero_of_lt hρ hlt
    have hτle : τ ≤ O_hi ρ F (ProbabilityTheory.genInvCdf (O_hi ρ F) τ) :=
      hcdf.le_apply_genInvCdf hτ.2
    linarith [hτ.1]
  have hq_le : ProbabilityTheory.genInvCdf (O_hi ρ F) τ ≤ ε / 2 :=
    (hcdf.genInvCdf_le_iff hτ.1 hτ.2).mpr hgt.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nonneg]
  linarith

/-- Quantile limit for the lower deformation operator: for every `τ ∈ (0, 1)`,
`genInvCdf (O_lo ρ F) τ → 1` as `ρ → 1⁻`. -/
theorem IsDeformationOperatorPair.tendsto_genInvCdf_lo (h : IsDeformationOperatorPair O_hi O_lo F)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun ρ ↦ ProbabilityTheory.genInvCdf (O_lo ρ F) τ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Filter.Tendsto (fun ρ ↦ O_lo ρ F (1 - ε / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hlt1 : 1 - ε / 2 < 1 := by linarith
    simpa only [heaviside_of_lt hlt1] using h.robust_lo (1 - ε / 2) hlt1.ne
  have hmem_Ico : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ρ ∈ Set.Ico (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ
    exact ⟨hρ.1.le, hρ.2⟩
  filter_upwards [hmem_Ico, hlim.eventually (gt_mem_nhds hτ.1)] with ρ hρ hlt
  have hcdf : ProbabilityTheory.IsCdf (O_lo ρ F) := h.isCdf_lo ρ hρ
  have hq_le_one : ProbabilityTheory.genInvCdf (O_lo ρ F) τ ≤ 1 :=
    (hcdf.genInvCdf_le_iff hτ.1 hτ.2).mpr
      (by rw [h.apply_lo_eq_one_of_le hρ le_rfl]; exact hτ.2.le)
  have hq_ge : 1 - ε / 2 ≤ ProbabilityTheory.genInvCdf (O_lo ρ F) τ :=
    hcdf.le_genInvCdf_of_lt hτ.2 hlt
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq_le_one)]
  linarith

end DeformationOperatorPair

/-! ### Double-power deformation operators -/

section DoublePower

/-- Upper double-power distortion function `u ↦ (1 - (1 - u) ^ (1 / (1 - ρ))) ^ (1 - ρ)` on
`[0, 1]` for deformation parameter `ρ ∈ [0, 1)`. -/
noncomputable def doublePowerUpper (ρ u : ℝ) : ℝ :=
  (1 - (1 - u) ^ (1 / (1 - ρ))) ^ (1 - ρ)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.doublePowerUpper`. -/
theorem doublePowerUpper_def (ρ : ℝ) :
    doublePowerUpper ρ = fun u ↦ (1 - (1 - u) ^ (1 / (1 - ρ))) ^ (1 - ρ) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.doublePowerUpper`. -/
@[simp, grind =]
theorem doublePowerUpper_apply (ρ u : ℝ) :
    doublePowerUpper ρ u = (1 - (1 - u) ^ (1 / (1 - ρ))) ^ (1 - ρ) :=
  (rfl)

/-- Lower double-power distortion function `u ↦ 1 - (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ)` on `[0, 1]`
for deformation parameter `ρ ∈ [0, 1)`. -/
noncomputable def doublePowerLower (ρ u : ℝ) : ℝ :=
  1 - (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.doublePowerLower`. -/
theorem doublePowerLower_def (ρ : ℝ) :
    doublePowerLower ρ = fun u ↦ 1 - (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.doublePowerLower`. -/
@[simp, grind =]
theorem doublePowerLower_apply (ρ u : ℝ) :
    doublePowerLower ρ u = 1 - (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ) :=
  (rfl)

/-- Upper double-power CDF deformation operator `F ↦ doublePowerUpper ρ ∘ F`. -/
noncomputable def doublePowerUpperOp (ρ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  doublePowerUpper ρ (F x)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.doublePowerUpperOp`. -/
theorem doublePowerUpperOp_def (ρ : ℝ) (F : ℝ → ℝ) :
    doublePowerUpperOp ρ F = doublePowerUpper ρ ∘ F :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.doublePowerUpperOp`. -/
@[simp, grind =]
theorem doublePowerUpperOp_apply (ρ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    doublePowerUpperOp ρ F x = doublePowerUpper ρ (F x) :=
  (rfl)

/-- Lower double-power CDF deformation operator `F ↦ doublePowerLower ρ ∘ F`. -/
noncomputable def doublePowerLowerOp (ρ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  doublePowerLower ρ (F x)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.doublePowerLowerOp`. -/
theorem doublePowerLowerOp_def (ρ : ℝ) (F : ℝ → ℝ) :
    doublePowerLowerOp ρ F = doublePowerLower ρ ∘ F :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.doublePowerLowerOp`. -/
@[simp, grind =]
theorem doublePowerLowerOp_apply (ρ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    doublePowerLowerOp ρ F x = doublePowerLower ρ (F x) :=
  (rfl)

/-- Survival-duality identity: `doublePowerUpper ρ` is the exact `dualDistortion` of
`doublePowerLower ρ` on `ℝ`. -/
theorem doublePowerUpper_eq_dualDistortion (ρ : ℝ) :
    doublePowerUpper ρ = ProbabilityTheory.dualDistortion (doublePowerLower ρ) := by
  ext u
  simp only [doublePowerUpper_apply, ProbabilityTheory.dualDistortion_apply, doublePowerLower_apply,
    sub_sub_cancel]

/-- Reflection symmetry relating `doublePowerUpper` and `doublePowerLower` across `u ↦ 1 - u`. -/
theorem doublePower_reflection_symm (ρ u : ℝ) :
    doublePowerUpper ρ (1 - u) = 1 - doublePowerLower ρ u := by
  simp only [doublePowerUpper_apply, doublePowerLower_apply, sub_sub_cancel]

/-- Exact midpoint symmetry of the double-power deformation operators at `u = 1 / 2`. -/
theorem doublePower_midpoint_symm (ρ : ℝ) :
    doublePowerUpper ρ (1 / 2) - 1 / 2 = 1 / 2 - doublePowerLower ρ (1 / 2) := by
  have h := doublePower_reflection_symm ρ (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- At `ρ = 0`, `doublePowerLower 0` is the identity on `ℝ`. -/
theorem doublePowerLower_zero (u : ℝ) : doublePowerLower 0 u = u := by
  simp [doublePowerLower_apply]

/-- At `ρ = 0`, `doublePowerUpper 0` is the identity on `ℝ`. -/
theorem doublePowerUpper_zero (u : ℝ) : doublePowerUpper 0 u = u := by
  simp [doublePowerUpper_apply]

/-- For every `ρ < 1`, `doublePowerLower ρ 0 = 0`. -/
theorem doublePowerLower_at_zero {ρ : ℝ} (hρ : ρ < 1) : doublePowerLower ρ 0 = 0 := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [doublePowerLower_apply, Real.zero_rpow (one_div_pos.mpr ha).ne', sub_zero, Real.one_rpow,
    sub_self]

/-- For every `ρ < 1`, `doublePowerLower ρ 1 = 1`. -/
theorem doublePowerLower_at_one {ρ : ℝ} (hρ : ρ < 1) : doublePowerLower ρ 1 = 1 := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  simp [doublePowerLower_apply, Real.zero_rpow ha.ne']

/-- For every `ρ < 1`, `doublePowerUpper ρ 0 = 0`. -/
theorem doublePowerUpper_at_zero {ρ : ℝ} (hρ : ρ < 1) : doublePowerUpper ρ 0 = 0 := by
  rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply, sub_zero,
    doublePowerLower_at_one hρ, sub_self]

/-- For every `ρ < 1`, `doublePowerUpper ρ 1 = 1`. -/
theorem doublePowerUpper_at_one {ρ : ℝ} (hρ : ρ < 1) : doublePowerUpper ρ 1 = 1 := by
  rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply, sub_self,
    doublePowerLower_at_zero hρ, sub_zero]

/-- For every `ρ < 1`, `doublePowerLower ρ` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_doublePowerLower {ρ : ℝ} (hρ : ρ < 1) :
    StrictMonoOn (doublePowerLower ρ) (Set.Icc 0 1) := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  have hinv : 0 < 1 / (1 - ρ) := one_div_pos.mpr ha
  intro u hu v hv huv
  simp only [doublePowerLower_apply]
  have hpow : u ^ (1 / (1 - ρ)) < v ^ (1 / (1 - ρ)) :=
    Real.rpow_lt_rpow hu.1 huv hinv
  have hsub_nonneg : 0 ≤ 1 - v ^ (1 / (1 - ρ)) :=
    sub_nonneg.mpr (Real.rpow_le_one hv.1 hv.2 hinv.le)
  exact sub_lt_sub_left (Real.rpow_lt_rpow hsub_nonneg (sub_lt_sub_left hpow 1) ha) 1

/-- For every `ρ < 1`, `doublePowerUpper ρ` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_doublePowerUpper {ρ : ℝ} (hρ : ρ < 1) :
    StrictMonoOn (doublePowerUpper ρ) (Set.Icc 0 1) := by
  rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.strictMonoOn_dualDistortion_iff]
  exact strictMonoOn_doublePowerLower hρ

/-- For every `ρ < 1`, `doublePowerLower ρ` is a univariate probability distortion function. -/
theorem isDistortionFun_doublePowerLower {ρ : ℝ} (hρ : ρ < 1) :
    ProbabilityTheory.IsDistortionFun (doublePowerLower ρ) := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  have hinv : 0 < 1 / (1 - ρ) := one_div_pos.mpr ha
  refine ⟨?_, (strictMonoOn_doublePowerLower hρ).monotoneOn,
    doublePowerLower_at_zero hρ, doublePowerLower_at_one hρ⟩
  have hcont : Continuous (doublePowerLower ρ) := by
    rw [doublePowerLower_def]
    exact continuous_const.sub
      ((Real.continuous_rpow_const ha.le).comp
        (continuous_const.sub (Real.continuous_rpow_const hinv.le)))
  exact hcont.continuousOn

/-- For every `ρ < 1`, `doublePowerUpper ρ` is a univariate probability distortion function. -/
theorem isDistortionFun_doublePowerUpper {ρ : ℝ} (hρ : ρ < 1) :
    ProbabilityTheory.IsDistortionFun (doublePowerUpper ρ) := by
  rw [doublePowerUpper_eq_dualDistortion]
  exact (isDistortionFun_doublePowerLower hρ).dualDistortion

/-- Exact left-inverse identity `doublePowerUpper ρ (doublePowerLower ρ u) = u` on `[0, 1]` for
every `ρ < 1`. -/
theorem doublePowerUpper_doublePowerLower {ρ u : ℝ} (hρ : ρ < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    doublePowerUpper ρ (doublePowerLower ρ u) = u := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  have hinv : 0 < 1 / (1 - ρ) := one_div_pos.mpr ha
  have hsub_nonneg : 0 ≤ 1 - u ^ (1 / (1 - ρ)) :=
    sub_nonneg.mpr (Real.rpow_le_one hu.1 hu.2 hinv.le)
  simp only [doublePowerUpper_apply, doublePowerLower_apply, sub_sub_cancel]
  rw [← Real.rpow_mul hsub_nonneg, mul_one_div_cancel ha.ne', Real.rpow_one, sub_sub_cancel,
    ← Real.rpow_mul hu.1, one_div_mul_cancel ha.ne', Real.rpow_one]

/-- Exact right-inverse identity `doublePowerLower ρ (doublePowerUpper ρ u) = u` on `[0, 1]` for
every `ρ < 1`. -/
theorem doublePowerLower_doublePowerUpper {ρ u : ℝ} (hρ : ρ < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    doublePowerLower ρ (doublePowerUpper ρ u) = u := by
  have h1 := doublePowerUpper_doublePowerLower hρ (Set.Icc.one_sub_mem hu)
  rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply] at h1 ⊢
  have h2 : doublePowerLower ρ (1 - doublePowerLower ρ (1 - u)) = u := by linarith
  simpa only [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply] using h2

/-- The unit-interval quantile of `doublePowerUpper ρ` is `doublePowerLower ρ` on `[0, 1]`. -/
theorem distortionQuantile_doublePowerUpper {ρ u : ℝ} (hρ : ρ < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.distortionQuantile (doublePowerUpper ρ) u = doublePowerLower ρ u := by
  have hdu : ProbabilityTheory.IsDistortionFun (doublePowerUpper ρ) :=
    isDistortionFun_doublePowerUpper hρ
  have hdl : ProbabilityTheory.IsDistortionFun (doublePowerLower ρ) :=
    isDistortionFun_doublePowerLower hρ
  have hinv := hdu.unitQuantile_apply_of_strictMonoOn (strictMonoOn_doublePowerUpper hρ)
    (hdl.mem_Icc hu)
  rwa [doublePowerUpper_doublePowerLower hρ hu] at hinv

/-- The unit-interval quantile of `doublePowerLower ρ` is `doublePowerUpper ρ` on `[0, 1]`. -/
theorem distortionQuantile_doublePowerLower {ρ u : ℝ} (hρ : ρ < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.distortionQuantile (doublePowerLower ρ) u = doublePowerUpper ρ u := by
  have hdu : ProbabilityTheory.IsDistortionFun (doublePowerUpper ρ) :=
    isDistortionFun_doublePowerUpper hρ
  have hdl : ProbabilityTheory.IsDistortionFun (doublePowerLower ρ) :=
    isDistortionFun_doublePowerLower hρ
  have hinv := hdl.unitQuantile_apply_of_strictMonoOn (strictMonoOn_doublePowerLower hρ)
    (hdu.mem_Icc hu)
  rwa [doublePowerLower_doublePowerUpper hρ hu] at hinv

/-- Antitonicity of `doublePowerLower` in the deformation radius `ρ ∈ [0, 1)`: larger `ρ`
produces a smaller lower distortion on `[0, 1]`. -/
theorem doublePowerLower_anti_rho {ρ₁ ρ₂ u : ℝ} (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ico (0 : ℝ) 1) (hρ : ρ₁ ≤ ρ₂) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    doublePowerLower ρ₂ u ≤ doublePowerLower ρ₁ u := by
  have ha₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have ha₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂.2
  have ha_le : 1 - ρ₂ ≤ 1 - ρ₁ := sub_le_sub_left hρ 1
  let r : ℝ := (1 - ρ₁) / (1 - ρ₂)
  have hr : 1 ≤ r := (one_le_div ha₂).mpr ha_le
  let v : ℝ := u ^ (1 / (1 - ρ₁))
  have hv0 : 0 ≤ v := Real.rpow_nonneg hu.1 _
  have hv1 : v ≤ 1 := Real.rpow_le_one hu.1 hu.2 (one_div_pos.mpr ha₁).le
  have h1v0 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  have h1v1 : 1 - v ≤ 1 := sub_le_self 1 hv0
  have hvr : v ^ r = u ^ (1 / (1 - ρ₂)) := by
    dsimp only [v, r]
    rw [← Real.rpow_mul hu.1]
    congr 1
    field_simp [ha₁.ne', ha₂.ne']
  have hsum : (1 - v) ^ r + v ^ r ≤ 1 := by
    have h1 : (1 - v) ^ r ≤ 1 - v := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' h1v0 h1v1 zero_le_one hr
    have h2 : v ^ r ≤ v := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hv0 hv1 zero_le_one hr
    linarith
  have hpow_le : (1 - v) ^ r ≤ 1 - v ^ r := by linarith
  have hmain : (1 - v) ^ (1 - ρ₁) ≤ (1 - v ^ r) ^ (1 - ρ₂) := by
    have hstep := Real.rpow_le_rpow (Real.rpow_nonneg h1v0 r) hpow_le ha₂.le
    rw [← Real.rpow_mul h1v0] at hstep
    have hr_mul : r * (1 - ρ₂) = 1 - ρ₁ := div_mul_cancel₀ (1 - ρ₁) ha₂.ne'
    rwa [hr_mul] at hstep
  rw [doublePowerLower_apply, doublePowerLower_apply, ← hvr]
  linarith

/-- Monotonicity of `doublePowerUpper` in the deformation radius `ρ ∈ [0, 1)`: larger `ρ`
produces a larger upper distortion on `[0, 1]`. -/
theorem doublePowerUpper_mono_rho {ρ₁ ρ₂ u : ℝ} (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ico (0 : ℝ) 1) (hρ : ρ₁ ≤ ρ₂) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    doublePowerUpper ρ₁ u ≤ doublePowerUpper ρ₂ u := by
  rw [doublePowerUpper_eq_dualDistortion, doublePowerUpper_eq_dualDistortion,
    ProbabilityTheory.dualDistortion_apply, ProbabilityTheory.dualDistortion_apply]
  exact sub_le_sub_left (doublePowerLower_anti_rho hρ₁ hρ₂ hρ (Set.Icc.one_sub_mem hu)) 1

/-- Continuity of `ρ ↦ doublePowerLower ρ u` on `[0, 1)` for every `u ∈ [0, 1]`. -/
theorem continuousOn_doublePowerLower_rho {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun ρ ↦ doublePowerLower ρ u) (Set.Ico 0 1) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun ρ hρ ↦ ?_
    exact doublePowerLower_at_zero hρ.2
  rcases hu.2.eq_or_lt with rfl | hu1
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun ρ hρ ↦ ?_
    exact doublePowerLower_at_one hρ.2
  rw [show (fun ρ ↦ doublePowerLower ρ u) =
      fun ρ ↦ 1 - (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ) from rfl]
  have h1sub : ContinuousOn (fun ρ : ℝ ↦ 1 - ρ) (Set.Ico 0 1) :=
    continuousOn_const.sub continuousOn_id
  have h1sub_ne : ∀ ρ ∈ Set.Ico (0 : ℝ) 1, 1 - ρ ≠ 0 := fun _ hρ ↦ (sub_pos.mpr hρ.2).ne'
  have hinv : ContinuousOn (fun ρ : ℝ ↦ 1 / (1 - ρ)) (Set.Ico 0 1) :=
    continuousOn_const.div h1sub h1sub_ne
  have hupow : ContinuousOn (fun ρ : ℝ ↦ u ^ (1 / (1 - ρ))) (Set.Ico 0 1) :=
    continuousOn_const.rpow hinv fun _ _ ↦ Or.inl hu0.ne'
  have hbase : ContinuousOn (fun ρ : ℝ ↦ 1 - u ^ (1 / (1 - ρ))) (Set.Ico 0 1) :=
    continuousOn_const.sub hupow
  have hbase_ne : ∀ ρ ∈ Set.Ico (0 : ℝ) 1, 1 - u ^ (1 / (1 - ρ)) ≠ 0 := by
    intro ρ hρ
    have hpos : 0 < 1 / (1 - ρ) := one_div_pos.mpr (sub_pos.mpr hρ.2)
    have hlt : u ^ (1 / (1 - ρ)) < 1 := Real.rpow_lt_one hu0.le hu1 hpos
    exact (sub_pos.mpr hlt).ne'
  exact continuousOn_const.sub (hbase.rpow h1sub fun ρ hρ ↦ Or.inl (hbase_ne ρ hρ))

/-- Continuity of `ρ ↦ doublePowerUpper ρ u` on `[0, 1)` for every `u ∈ [0, 1]`. -/
theorem continuousOn_doublePowerUpper_rho {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun ρ ↦ doublePowerUpper ρ u) (Set.Ico 0 1) := by
  have heq : (fun ρ ↦ doublePowerUpper ρ u) = fun ρ ↦ 1 - doublePowerLower ρ (1 - u) := by
    ext ρ
    rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply]
  rw [heq]
  exact continuousOn_const.sub (continuousOn_doublePowerLower_rho (Set.Icc.one_sub_mem hu))

/-- Robustness limit for `doublePowerLower`: for every `u ∈ [0, 1)`, `doublePowerLower ρ u → 0`
as `ρ → 1⁻`. -/
theorem tendsto_doublePowerLower {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto (fun ρ ↦ doublePowerLower ρ u) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (doublePowerLower_at_zero hρ).symm
  have h1sub_pos : Filter.Tendsto (fun ρ : ℝ ↦ 1 - ρ)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ρ : ℝ ↦ 1 - ρ) := continuous_const.sub continuous_id
      simpa only [sub_self] using (hcont.continuousWithinAt (s := Set.Iio 1) (x := (1 : ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact sub_pos.mpr hρ
  have hinv_top : Filter.Tendsto (fun ρ : ℝ ↦ 1 / (1 - ρ))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    have hcomp := tendsto_inv_nhdsGT_zero.comp h1sub_pos
    simpa only [Function.comp_def, one_div] using hcomp
  have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu.2
  have hmul_bot : Filter.Tendsto (fun ρ : ℝ ↦ Real.log u * (1 / (1 - ρ)))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hlog_neg hinv_top
  have hupow_zero : Filter.Tendsto (fun ρ : ℝ ↦ u ^ (1 / (1 - ρ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have heq : (fun ρ : ℝ ↦ u ^ (1 / (1 - ρ))) =
        fun ρ ↦ Real.exp (Real.log u * (1 / (1 - ρ))) := by
      ext ρ
      exact Real.rpow_def_of_pos hu0 _
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hmul_bot
  have hbase_one : Filter.Tendsto (fun ρ : ℝ ↦ 1 - u ^ (1 / (1 - ρ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hupow_zero
  have hexp_zero : Filter.Tendsto (fun ρ : ℝ ↦ 1 - ρ) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    tendsto_nhds_of_tendsto_nhdsWithin h1sub_pos
  have hrpow_one : Filter.Tendsto (fun ρ : ℝ ↦ (1 - u ^ (1 / (1 - ρ))) ^ (1 - ρ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa only [Real.rpow_zero] using hbase_one.rpow hexp_zero (Or.inl one_ne_zero)
  simpa only [doublePowerLower_apply, sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow_one

/-- Robustness limit for `doublePowerUpper`: for every `u ∈ (0, 1]`, `doublePowerUpper ρ u → 1`
as `ρ → 1⁻`. -/
theorem tendsto_doublePowerUpper {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun ρ ↦ doublePowerUpper ρ u) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h1u : 1 - u ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_lt_self 1 hu.1⟩
  have heq : (fun ρ ↦ doublePowerUpper ρ u) = fun ρ ↦ 1 - doublePowerLower ρ (1 - u) := by
    ext ρ
    rw [doublePowerUpper_eq_dualDistortion, ProbabilityTheory.dualDistortion_apply]
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_doublePowerLower h1u)

/-- Any cumulative distribution function `F` supported on `[0, 1]` with `0 < F x < 1` on `(0, 1)`
admits `(doublePowerUpperOp, doublePowerLowerOp)` as a deformation operator pair. -/
theorem isDeformationOperatorPair_doublePower {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1)
    (hFint : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < F x ∧ F x < 1) :
    IsDeformationOperatorPair doublePowerUpperOp doublePowerLowerOp F where
  isCdf_hi ρ hρ := by
    rw [doublePowerUpperOp_def]
    exact hF.comp_isDistortionFun (isDistortionFun_doublePowerUpper hρ.2)
  isCdf_lo ρ hρ := by
    rw [doublePowerLowerOp_def]
    exact hF.comp_isDistortionFun (isDistortionFun_doublePowerLower hρ.2)
  continuousOn_hi x := continuousOn_doublePowerUpper_rho (hF.mem_Icc x)
  continuousOn_lo x := continuousOn_doublePowerLower_rho (hF.mem_Icc x)
  identity_hi := by
    ext x
    simp
  identity_lo := by
    ext x
    simp
  robust_hi x hx := by
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · rw [heaviside_of_lt hxlt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [doublePowerUpperOp_apply, hF0 x hxlt, doublePowerUpper_at_zero hρ]
    · rw [heaviside_of_le hxgt.le]
      have hFx_pos : 0 < F x := by
        rcases lt_or_ge x 1 with hx1 | hx1
        · exact (hFint x ⟨hxgt, hx1⟩).1
        · rw [hF1 x hx1]
          exact zero_lt_one
      exact tendsto_doublePowerUpper ⟨hFx_pos, hF.le_one x⟩
  robust_lo x hx := by
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · rw [heaviside_of_lt hxlt]
      have hFx_lt : F x < 1 := by
        rcases lt_or_ge x 0 with hx0 | hx0
        · rw [hF0 x hx0]
          exact zero_lt_one
        · rcases hx0.eq_or_lt with rfl | hx0'
          · exact (hF.monotone (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans_lt
              (hFint (1 / 2) ⟨by norm_num, by norm_num⟩).2
          · exact (hFint x ⟨hx0', hxlt⟩).2
      exact tendsto_doublePowerLower ⟨hF.nonneg x, hFx_lt⟩
    · rw [heaviside_of_le hxgt.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [doublePowerLowerOp_apply, hF1 x hxgt.le, doublePowerLower_at_one hρ]
  mono_hi _ _ hρ₁ hρ₂ hρ x := doublePowerUpper_mono_rho hρ₁ hρ₂ hρ (hF.mem_Icc x)
  anti_lo _ _ hρ₁ hρ₂ hρ x := doublePowerLower_anti_rho hρ₁ hρ₂ hρ (hF.mem_Icc x)

/-- Exact quantile identity for the upper double-power deformed CDF:
`genInvCdf (doublePowerUpperOp ρ F) τ = genInvCdf F (doublePowerLower ρ τ)`. -/
theorem genInvCdf_doublePowerUpperOp {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    {ρ τ : ℝ} (hρ : ρ < 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.genInvCdf (doublePowerUpperOp ρ F) τ =
      ProbabilityTheory.genInvCdf F (doublePowerLower ρ τ) := by
  rw [doublePowerUpperOp_def,
    (isDistortionFun_doublePowerUpper hρ).genInvCdf_comp hF hτ.2,
    distortionQuantile_doublePowerUpper hρ hτ]

/-- Exact quantile identity for the lower double-power deformed CDF:
`genInvCdf (doublePowerLowerOp ρ F) τ = genInvCdf F (doublePowerUpper ρ τ)`. -/
theorem genInvCdf_doublePowerLowerOp {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    {ρ τ : ℝ} (hρ : ρ < 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.genInvCdf (doublePowerLowerOp ρ F) τ =
      ProbabilityTheory.genInvCdf F (doublePowerUpper ρ τ) := by
  rw [doublePowerLowerOp_def,
    (isDistortionFun_doublePowerLower hρ).genInvCdf_comp hF hτ.2,
    distortionQuantile_doublePowerLower hρ hτ]

/-- Non-vacuity witness: the uniform cumulative distribution function `x ↦ max 0 (min 1 x)` on
`[0, 1]` admits `(doublePowerUpperOp, doublePowerLowerOp)` as a deformation operator pair. -/
theorem exists_isDeformationOperatorPair_doublePower :
    ∃ F : ℝ → ℝ, ProbabilityTheory.IsCdf F ∧
      IsDeformationOperatorPair doublePowerUpperOp doublePowerLowerOp F := by
  let F : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hF : ProbabilityTheory.IsCdf F := by
    refine ⟨fun x y hxy ↦ max_le_max_left 0 (min_le_min_left 1 hxy),
      fun x ↦ (continuous_const.max (continuous_const.min continuous_id)).continuousWithinAt,
      ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      dsimp only [F]
      rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp only [F]
      rw [min_eq_left hx, max_eq_right zero_le_one]
  refine ⟨F, hF, isDeformationOperatorPair_doublePower hF ?_ ?_ ?_⟩
  · intro x hx
    dsimp only [F]
    rw [min_eq_right (hx.le.trans zero_le_one), max_eq_left hx.le]
  · intro x hx
    dsimp only [F]
    rw [min_eq_left hx, max_eq_right zero_le_one]
  · intro x hx
    dsimp only [F]
    rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
    exact hx

end DoublePower

/-! ### Source discrepancy disproofs -/

section SourceErrata

/-- Ungrouped-complement upper double-power expression
`(1 - (1 - u ^ (1 / (1 - ρ)))) ^ (1 - ρ)` that algebraically simplifies to `u` on `[0, ∞)` for
every `ρ < 1`. -/
noncomputable def doublePowerUpperLiteral (ρ u : ℝ) : ℝ :=
  (1 - (1 - u ^ (1 / (1 - ρ)))) ^ (1 - ρ)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.doublePowerUpperLiteral`. -/
theorem doublePowerUpperLiteral_def (ρ : ℝ) :
    doublePowerUpperLiteral ρ = fun u ↦ (1 - (1 - u ^ (1 / (1 - ρ)))) ^ (1 - ρ) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.doublePowerUpperLiteral`. -/
@[simp, grind =]
theorem doublePowerUpperLiteral_apply (ρ u : ℝ) :
    doublePowerUpperLiteral ρ u = (1 - (1 - u ^ (1 / (1 - ρ)))) ^ (1 - ρ) :=
  (rfl)

/-- For every `0 ≤ u` and `ρ < 1`, the literal upper double-power formula collapses identically
to `u`. -/
theorem doublePowerUpperLiteral_eq_self {ρ u : ℝ} (hu : 0 ≤ u) (hρ : ρ < 1) :
    doublePowerUpperLiteral ρ u = u := by
  have ha : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [doublePowerUpperLiteral_apply, sub_sub_cancel, ← Real.rpow_mul hu,
    one_div_mul_cancel ha.ne', Real.rpow_one]

/-- The literal upper double-power formula does not converge to `1` at `u = 1 / 2` as `ρ → 1⁻`,
failing the robustness axiom of a deformation operator pair. -/
theorem not_tendsto_doublePowerUpperLiteral :
    ¬ Filter.Tendsto (fun ρ ↦ doublePowerUpperLiteral ρ (1 / 2))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  intro hlim
  have hconst : Filter.Tendsto (fun ρ ↦ doublePowerUpperLiteral ρ (1 / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (doublePowerUpperLiteral_eq_self (by norm_num) hρ).symm
  have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim hconst
  norm_num at heq

/-- Counterexample refuting literal pointwise symmetry `F̄(x) - F(x) = F(x) - F̲(x)` for the
double-power deformation operators at `ρ = 1 / 2` and `F(x) = 1 / 4`. -/
theorem doublePower_not_pointwise_symm :
    doublePowerUpper (1 / 2) (1 / 4) - 1 / 4 ≠ 1 / 4 - doublePowerLower (1 / 2) (1 / 4) := by
  intro h
  have hhi : doublePowerUpper (1 / 2) (1 / 4) = Real.sqrt (7 / 16) := by
    rw [doublePowerUpper_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two,
      show (1 : ℝ) - (1 - 1 / 4) ^ 2 = 7 / 16 by norm_num, Real.sqrt_eq_rpow]
  have hlo : doublePowerLower (1 / 2) (1 / 4) = 1 - Real.sqrt (15 / 16) := by
    rw [doublePowerLower_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two,
      show (1 : ℝ) - (1 / 4 : ℝ) ^ 2 = 15 / 16 by norm_num, Real.sqrt_eq_rpow]
  rw [hhi, hlo] at h
  have hdiff : Real.sqrt (15 / 16) - Real.sqrt (7 / 16) = 1 / 2 := by linarith
  have hsq : (Real.sqrt (15 / 16) - Real.sqrt (7 / 16)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [hdiff]
  have hprod : Real.sqrt (15 / 16) * Real.sqrt (7 / 16) = 9 / 16 := by
    have hs15 : Real.sqrt (15 / 16) ^ 2 = 15 / 16 := Real.sq_sqrt (by norm_num)
    have hs7 : Real.sqrt (7 / 16) ^ 2 = 7 / 16 := Real.sq_sqrt (by norm_num)
    linarith [hsq, hs15, hs7]
  have hprod_sq : (Real.sqrt (15 / 16) * Real.sqrt (7 / 16)) ^ 2 = (9 / 16 : ℝ) ^ 2 := by
    rw [hprod]
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hprod_sq
  norm_num at hprod_sq

end SourceErrata

end Papers.arxiv_2209_08639
