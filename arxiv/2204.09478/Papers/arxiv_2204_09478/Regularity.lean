module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. N. Namboodiri, "Regularity Of The
   Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups",
   arXiv:2204.09478 (v1), https://arxiv.org/abs/2204.09478v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import PaperLib.MeasureTheory.Group.CompactConvolution.Convolution
public import PaperLib.MeasureTheory.Group.CompactConvolution.WendelKawadaIto
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Data.ZMod.Basic

import Mathlib.Topology.UrysohnsBounded

/-!
# Algebraic Non-Regularity and Elementary Regular Elements in $P(G)$

This module formalizes Sections 2 and 3 of M. N. N. Namboodiri,
*Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological
Groups* (`arXiv:2204.09478v1`, 2022-04-20):

1. **Preliminaries and Borel convolution**: real-valued Borel convolution formula
   `mul_apply_real`, regularity of `Matrix (Fin N) (Fin N) ℂ`, and reuse of
   `MeasureTheory.RegularProbabilityMeasure`, `IsInnerInverse`, `IsVonNeumannRegularElem`,
   `IsSemigroupInverse`, and `Semigroup.IsRegular`.
2. **Non-regularity of `RegularProbabilityMeasure G`**: `not_isRegular_regularProbabilityMeasure`
   and `isRegular_regularProbabilityMeasure_iff_subsingleton`, together with the half-Dirac
   criterion `isVonNeumannRegularElem_halfDiracOneAdd_iff` and the two-element group
   classification `isVonNeumannRegularElem_iff_of_card_eq_two`.
3. **Convex Dirac submonoid and Dirac extreme points**: `convDiracSubmonoid`,
   `mem_convDiracSubmonoid_iff_exists_finsetSum`, `isVonNeumannRegularElem_convDiracSubmonoid_iff`,
   `IsExtremePoint`, `eq_dirac_of_convex_combo_eq_dirac`, and `isExtremePoint_iff_exists_eq_dirac`
   (bridged to `WeakDual ℝ C(G, ℝ)`, `Set.extremePoints ℝ`, and Krein–Milman in
   `Papers.arxiv_2204_09478.WeakStarConvex`).
4. **Reflexive generalized inverse formulas and finite exponent-2 supports**: compiling
   counterexamples and repaired statements for the paper's general semigroup inverse remark
   and finite-support exponent-2 example, plus the permutation-matrix non-regularity obstruction
   via strict diagonal dominance and its `4`-element Klein four-group instantiation.

## Main declarations

* `Papers.arxiv_2204_09478.mul_apply_real`, `Papers.arxiv_2204_09478.isRegular_matrix_complex`
* `Papers.arxiv_2204_09478.twoPointMeasure`, `Papers.arxiv_2204_09478.halfDiracOneAdd`
* `Papers.arxiv_2204_09478.not_isRegular_regularProbabilityMeasure`,
  `Papers.arxiv_2204_09478.isRegular_regularProbabilityMeasure_iff_subsingleton`
* `Papers.arxiv_2204_09478.isVonNeumannRegularElem_halfDiracOneAdd_iff`,
  `Papers.arxiv_2204_09478.isVonNeumannRegularElem_iff_of_card_eq_two`
* `Papers.arxiv_2204_09478.convDiracSubmonoid`,
  `Papers.arxiv_2204_09478.isVonNeumannRegularElem_convDiracSubmonoid_iff`,
  `Papers.arxiv_2204_09478.IsExtremePoint`,
  `Papers.arxiv_2204_09478.eq_dirac_of_convex_combo_eq_dirac`,
  `Papers.arxiv_2204_09478.isExtremePoint_iff_exists_eq_dirac`
* `Papers.arxiv_2204_09478.obstructionMatrix`,
  `Papers.arxiv_2204_09478.not_isVonNeumannRegularElem_of_isUnit_obstructionMatrix`,
  `Papers.arxiv_2204_09478.not_isVonNeumannRegularElem_of_one_half_lt`,
  `Papers.arxiv_2204_09478.not_isVonNeumannRegularElem_finFour_of_four_fifths_lt`

## Source correspondence

* Section 2 (`sec2`): `mul_apply_real`, `isRegular_matrix_complex`,
  `MeasureTheory.RegularProbabilityMeasure`, `IsInnerInverse`, `IsVonNeumannRegularElem`.
* Section 3 (`sec3`): `not_isRegular_regularProbabilityMeasure`,
  `isVonNeumannRegularElem_halfDiracOneAdd_iff`,
  `isVonNeumannRegularElem_iff_of_card_eq_two`, `convDiracSubmonoid`,
  `isVonNeumannRegularElem_convDiracSubmonoid_iff`, `IsExtremePoint`,
  `eq_dirac_of_convex_combo_eq_dirac`, `isExtremePoint_iff_exists_eq_dirac`, `obstructionMatrix`,
  `not_isVonNeumannRegularElem_of_one_half_lt`,
  `not_isVonNeumannRegularElem_finFour_of_four_fifths_lt`.

## Formalization Notes

* Remark 3.7 (`Regularity.tex:264-275`): literal hypothesis `ω * g * ω = g` and formula
  `ω * g * ω` refuted on both `P(G)` and `Matrix (Fin 2) (Fin 2) ℝ`; repaired via
  `rem37_repaired`.
* Example 3.8 & Remark 3.9 (`Regularity.tex:276-344, 479`): literal uniform measure over an
  arbitrary finite subset refuted on `Multiplicative (ZMod 2 × ZMod 2)` and
  `Multiplicative (ZMod 2)`; repaired for uniform averages over finite subgroups via
  `uniformSubgroupMeasure_isVonNeumannRegularElem`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal Matrix NNReal Pointwise

namespace Papers.arxiv_2204_09478

section Preliminaries

/-- Real-valued Borel evaluation formula for convolution of regular probability measures on a
compact Hausdorff topological group. -/
theorem mul_apply_real {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ ν : RegularProbabilityMeasure G) {B : Set G} (hB : MeasurableSet B) :
    (μ * ν).toMeasure.real B = ∫ y, μ.toMeasure.real (B * {y⁻¹}) ∂ν.toMeasure := by
  have hae := RegularProbabilityMeasure.aemeasurable_measure_mul_inv μ ν hB
  have hint : Integrable (fun y : G ↦ μ.toMeasure.real (B * {y⁻¹})) ν.toMeasure := by
    refine ⟨hae.ennreal_toReal.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := (1 : ℝ)) (Eventually.of_forall fun y ↦ ?_)⟩
    change ‖μ.toMeasure.real (B * {y⁻¹})‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hof : ENNReal.ofReal (∫ y, μ.toMeasure.real (B * {y⁻¹}) ∂ν.toMeasure) =
      ∫⁻ y, μ.toMeasure (B * {y⁻¹}) ∂ν.toMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun y ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hnn : 0 ≤ ∫ y, μ.toMeasure.real (B * {y⁻¹}) ∂ν.toMeasure :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  rw [← ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg hnn, hof,
    ← RegularProbabilityMeasure.mul_apply μ ν hB, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Every finite complex square matrix ring `Matrix (Fin N) (Fin N) ℂ` is a regular semigroup via
the Moore–Penrose pseudoinverse `Matrix.pinv`. -/
theorem isRegular_matrix_complex (N : ℕ) :
    Semigroup.IsRegular (Matrix (Fin N) (Fin N) ℂ) :=
  fun A ↦ ⟨A.pinv, Matrix.mul_pinv_mul_self A⟩

end Preliminaries

section MainRegularity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_continuous_zero_one_pair {x y : G} (hxy : x ≠ y) :
    ∃ f : C(G, ℝ), f x = 1 ∧ f y = 0 := by
  obtain ⟨f, hfx, hfy, _⟩ := exists_bounded_zero_one_of_closed (X := G)
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hxy.symm)
  exact ⟨f.toContinuousMap, hfy (Set.mem_singleton x), hfx (Set.mem_singleton y)⟩

/-- Convex combination `α • δ₁ + (1 - α) • δₐ` in `RegularProbabilityMeasure G` for `0 ≤ α ≤ 1`
and `a : G`. -/
noncomputable def twoPointMeasure (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : G) :
    RegularProbabilityMeasure G :=
  RegularProbabilityMeasure.finsetSum
    (fun i : Fin 2 ↦ if i = 0 then ⟨α, h0⟩ else ⟨1 - α, sub_nonneg.mpr h1⟩)
    (NNReal.coe_inj.mp (by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [NNReal.coe_sum, Fin.sum_univ_two]
      simp only [h10, ↓reduceIte]
      change α + (1 - α) = 1
      ring))
    (fun i : Fin 2 ↦ if i = 0 then 1 else a)

/-- Integration of a real continuous function against `twoPointMeasure`. -/
@[simp]
theorem integral_twoPointMeasure (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : G) (f : C(G, ℝ)) :
    ∫ x, f x ∂(twoPointMeasure α h0 h1 a).toMeasure = α * f 1 + (1 - α) * f a := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [twoPointMeasure, RegularProbabilityMeasure.integral_finsetSum, Fin.sum_univ_two]
  simp only [h10, smul_eq_mul, ↓reduceIte]
  rfl

/-- When `a ≠ 1`, `twoPointMeasure` is injective in the weight parameter `α ∈ [0, 1]`. -/
theorem twoPointMeasure_eq_iff_of_ne_one {a : G} (ha : a ≠ 1)
    {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hb0 : 0 ≤ β) (hb1 : β ≤ 1) :
    twoPointMeasure α h0 h1 a = twoPointMeasure β hb0 hb1 a ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain ⟨f, hf1, hfa⟩ := exists_continuous_zero_one_pair ha.symm
  have hint := congrArg (fun ρ : RegularProbabilityMeasure G ↦ ∫ x, f x ∂ρ.toMeasure) h
  simpa [integral_twoPointMeasure, hf1, hfa] using hint

omit [CompactSpace G] in
/-- Support inclusion `(twoPointMeasure α h0 h1 a).support ⊆ {1, a}`. -/
theorem support_twoPointMeasure_subset (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (a : G) :
    (twoPointMeasure α h0 h1 a).support ⊆ ({1, a} : Set G) := by
  intro x hx
  rw [twoPointMeasure, RegularProbabilityMeasure.support_finsetSum] at hx
  rcases hx with ⟨i, -, rfl⟩
  fin_cases i <;> simp

omit [CompactSpace G] in
/-- For strictly interior weights `0 < α < 1`, `(twoPointMeasure α h0 h1 a).support = {1, a}`. -/
theorem support_twoPointMeasure_of_pos_of_lt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a : G) :
    (twoPointMeasure α h0.le h1.le a).support = {1, a} := by
  refine Set.Subset.antisymm (support_twoPointMeasure_subset α h0.le h1.le a) ?_
  intro x hx
  rw [twoPointMeasure, RegularProbabilityMeasure.support_finsetSum]
  rcases hx with rfl | rfl
  · refine ⟨0, ?_, rfl⟩
    rw [← NNReal.coe_lt_coe]
    exact h0
  · refine ⟨1, ?_, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [← NNReal.coe_lt_coe]
    simp only [h10, ↓reduceIte]
    exact sub_pos.mpr h1

omit [CompactSpace G] in
/-- When `a = 1`, `twoPointMeasure α h0 h1 1 = dirac 1`. -/
theorem twoPointMeasure_one (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    twoPointMeasure α h0 h1 (1 : G) = RegularProbabilityMeasure.dirac 1 := by
  refine RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton ?_
  simpa [Set.pair_eq_singleton] using support_twoPointMeasure_subset α h0 h1 (1 : G)

omit [CompactSpace G] in
private lemma twoPointMeasure_zero_weight (h0 : 0 ≤ (0 : ℝ)) (h1 : (0 : ℝ) ≤ 1) (a : G) :
    twoPointMeasure 0 h0 h1 a = RegularProbabilityMeasure.dirac a := by
  refine RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton ?_
  intro x hx
  rw [twoPointMeasure, RegularProbabilityMeasure.support_finsetSum] at hx
  rcases hx with ⟨i, hi, rfl⟩
  fin_cases i
  · exfalso
    rw [← NNReal.coe_lt_coe] at hi
    exact absurd hi (lt_irrefl _)
  · simp

omit [CompactSpace G] in
private lemma twoPointMeasure_one_weight (h0 : 0 ≤ (1 : ℝ)) (h1 : (1 : ℝ) ≤ 1) (a : G) :
    twoPointMeasure 1 h0 h1 a = RegularProbabilityMeasure.dirac 1 := by
  refine RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton ?_
  intro x hx
  rw [twoPointMeasure, RegularProbabilityMeasure.support_finsetSum] at hx
  rcases hx with ⟨i, hi, rfl⟩
  fin_cases i
  · simp
  · exfalso
    rw [← NNReal.coe_lt_coe] at hi
    change (0 : ℝ) < (if (1 : Fin 2) = 0 then (1 : ℝ) else 1 - 1) at hi
    norm_num at hi

/-- Convolution formula for `twoPointMeasure` at an involution `a` satisfying `a ^ 2 = 1`. -/
theorem twoPointMeasure_mul_twoPointMeasure {a : G} (ha : a ^ 2 = 1)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (β : ℝ) (hb0 : 0 ≤ β) (hb1 : β ≤ 1) :
    twoPointMeasure α h0 h1 a * twoPointMeasure β hb0 hb1 a =
      twoPointMeasure (α * β + (1 - α) * (1 - β))
        (by nlinarith)
        (by have : 1 - (α * β + (1 - α) * (1 - β)) = α * (1 - β) + (1 - α) * β := by ring
            nlinarith)
        a := by
  refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
  rw [RegularProbabilityMeasure.integral_mul]
  have hf1 : ∫ y, f (1 * y) ∂(twoPointMeasure β hb0 hb1 a).toMeasure =
      β * f 1 + (1 - β) * f a := by
    simp_rw [one_mul]
    exact integral_twoPointMeasure β hb0 hb1 a f
  have hfa : ∫ y, f (a * y) ∂(twoPointMeasure β hb0 hb1 a).toMeasure =
      β * f a + (1 - β) * f 1 := by
    have haa : a * a = 1 := by rwa [← pow_two]
    have hint := integral_twoPointMeasure β hb0 hb1 a ⟨fun y ↦ f (a * y), by fun_prop⟩
    simpa only [ContinuousMap.coe_mk, mul_one, haa] using hint
  change (∫ x, RegularProbabilityMeasure.convSectionRight (twoPointMeasure β hb0 hb1 a) f x
    ∂(twoPointMeasure α h0 h1 a).toMeasure) = _
  rw [integral_twoPointMeasure, integral_twoPointMeasure]
  simp only [RegularProbabilityMeasure.convSectionRight_apply]
  rw [hf1, hfa]
  ring

/-- The uniform two-point probability measure `(δ₁ + δ_g) / 2` on `G`. -/
noncomputable def halfDiracOneAdd (g : G) : RegularProbabilityMeasure G :=
  twoPointMeasure (1 / 2) (by norm_num) (by norm_num) g

/-- Integration formula for `halfDiracOneAdd g`. -/
@[simp]
theorem integral_halfDiracOneAdd (g : G) (f : C(G, ℝ)) :
    ∫ x, f x ∂(halfDiracOneAdd g).toMeasure = (f 1 + f g) / 2 := by
  rw [halfDiracOneAdd, integral_twoPointMeasure]
  ring

omit [CompactSpace G] in
/-- Support of `halfDiracOneAdd g` is `{1, g}`. -/
@[simp]
theorem support_halfDiracOneAdd (g : G) : (halfDiracOneAdd g).support = {1, g} :=
  support_twoPointMeasure_of_pos_of_lt_one (by norm_num) (by norm_num) g

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Support-set reduction: if `H * {1, a} = {1, a}` for a subgroup `H ≤ G` and `a ^ 2 ≠ 1`,
then `H = ⊥`. -/
private lemma subgroup_eq_bot_of_mul_pair_eq_pair {a : G} (ha : a ^ 2 ≠ 1)
    {H : Subgroup G} (hmul : (H : Set G) * ({1, a} : Set G) = {1, a}) : H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  have h1mem : h * 1 ∈ (H : Set G) * ({1, a} : Set G) :=
    Set.mul_mem_mul hh (by simp)
  have hamem : h * a ∈ (H : Set G) * ({1, a} : Set G) :=
    Set.mul_mem_mul hh (by simp)
  rw [hmul] at h1mem hamem
  rcases h1mem with h1 | ha1
  · simpa using h1
  · rw [mul_one] at ha1
    subst ha1
    rcases hamem with hae | haa
    · exact False.elim (ha (by simpa [pow_two] using hae))
    · exact mul_right_cancel (haa.trans (one_mul _).symm)

/-- If `g ^ 2 ≠ 1`, then `(δ₁ + δ_g) / 2` has no generalized inverse in
`RegularProbabilityMeasure G`. -/
private theorem not_isVonNeumannRegularElem_halfDiracOneAdd_of_sq_ne_one {g : G}
    (hg : g ^ 2 ≠ 1) : ¬ IsVonNeumannRegularElem (halfDiracOneAdd g) := by
  rintro ⟨ν, hν⟩
  have hgne1 : g ≠ 1 := fun h1 ↦ hg (by simp [h1])
  have hidem : IsIdempotentElem (halfDiracOneAdd g * ν) :=
    (show IsInnerInverse (halfDiracOneAdd g) ν from hν).isIdempotentElem_mul_right
  let H := RegularProbabilityMeasure.supportSubgroup hidem
  have hHmul : (H : Set G) * ({1, g} : Set G) = {1, g} := by
    rw [RegularProbabilityMeasure.coe_supportSubgroup, ← support_halfDiracOneAdd g,
      ← RegularProbabilityMeasure.support_mul, hν, support_halfDiracOneAdd]
  have hHbot : H = ⊥ := subgroup_eq_bot_of_mul_pair_eq_pair hg hHmul
  have hsupp_sub : (halfDiracOneAdd g * ν).support ⊆ ({1} : Set G) := by
    change (H : Set G) ⊆ {1}
    rw [hHbot]
    simp
  have hid : halfDiracOneAdd g * ν = 1 :=
    RegularProbabilityMeasure.eq_dirac_one_of_isIdempotentElem_of_support_subset_singleton
      hidem hsupp_sub
  have hsupp_one : ({1, g} : Set G) * ν.support = {1} := by
    rw [← support_halfDiracOneAdd g, ← RegularProbabilityMeasure.support_mul, hid,
      RegularProbabilityMeasure.support_one]
  obtain ⟨f, hf⟩ := ν.support_nonempty
  have hgf : g * f ∈ ({1} : Set G) := hsupp_one ▸ Set.mul_mem_mul (by simp) hf
  have h1f : 1 * f ∈ ({1} : Set G) := hsupp_one ▸ Set.mul_mem_mul (by simp) hf
  rw [Set.mem_singleton_iff] at hgf h1f
  rw [one_mul] at h1f
  subst h1f
  exact hgne1 (by simpa using hgf)

private theorem eq_twoPointMeasure_of_support_subset_pair {ν : RegularProbabilityMeasure G} {a : G}
    (hsub : ν.support ⊆ ({1, a} : Set G)) :
    ∃ β : ℝ, ∃ hb0 : 0 ≤ β, ∃ hb1 : β ≤ 1, ν = twoPointMeasure β hb0 hb1 a := by
  classical
  let s : Finset G := {1, a}
  have hs : ν.support ⊆ (s : Set G) := by simpa [s] using hsub
  obtain ⟨w, hw1, rfl⟩ := RegularProbabilityMeasure.exists_eq_finsetSum_of_support_subset hs
  let β : ℝ := ∑ x : s, if x.1 = 1 then (w x : ℝ) else 0
  have hb0 : 0 ≤ β := Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity
  have hw_real : ∑ x : s, (w x : ℝ) = 1 := by
    have := congrArg NNReal.toReal hw1
    simpa using this
  have hb1 : β ≤ 1 := by
    rw [← hw_real]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs <;> simp
  refine ⟨β, hb0, hb1, RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_⟩
  rw [RegularProbabilityMeasure.integral_finsetSum, integral_twoPointMeasure]
  simp only [smul_eq_mul]
  by_cases ha1 : a = 1
  · have hall1 : ∀ x : s, x.1 = 1 := fun x ↦ by
      have hx := x.2
      simp only [s, Finset.mem_insert, Finset.mem_singleton, ha1, or_self] at hx
      exact hx
    have hβ1 : β = 1 := by
      rw [← hw_real]
      refine Finset.sum_congr rfl fun x _ ↦ by simp [hall1 x]
    rw [hβ1, ha1]
    simp only [sub_self, zero_mul, add_zero, one_mul]
    calc ∑ x : s, (w x : ℝ) * f x.1 = ∑ x : s, (w x : ℝ) * f 1 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hall1 x]
      _ = (∑ x : s, (w x : ℝ)) * f 1 := (Finset.sum_mul _ _ _).symm
      _ = f 1 := by rw [hw_real, one_mul]
  · have h1β : 1 - β = ∑ x : s, if x.1 = 1 then 0 else (w x : ℝ) := by
      rw [← hw_real]
      simp only [β]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [h1β, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := x.2
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxa
    · simp [hx1]
    · simp [hxa, ha1]

/-- If `a ≠ 1` and `a ^ 2 = 1`, then `α • δ₁ + (1 - α) • δₐ` is von Neumann regular in
`RegularProbabilityMeasure G` if and only if `α = 0 ∨ α = 1 / 2 ∨ α = 1`. -/
theorem isVonNeumannRegularElem_twoPointMeasure_iff {a : G} (ha : a ≠ 1) (ha2 : a ^ 2 = 1)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsVonNeumannRegularElem (twoPointMeasure α h0 h1 a) ↔ α = 0 ∨ α = 1 / 2 ∨ α = 1 := by
  constructor
  · rintro ⟨ν, hν⟩
    by_cases hα0 : α = 0
    · exact Or.inl hα0
    · by_cases hα1 : α = 1
      · exact Or.inr (Or.inr hα1)
      · have hαpos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα0)
        have hαlt1 : α < 1 := lt_of_le_of_ne h1 hα1
        have hsupp_μ : (twoPointMeasure α h0 h1 a).support = {1, a} :=
          support_twoPointMeasure_of_pos_of_lt_one hαpos hαlt1 a
        have hsupp_ν : ν.support ⊆ ({1, a} : Set G) := by
          intro h hh
          have hmem : 1 * h * 1 ∈
              (twoPointMeasure α h0 h1 a).support * ν.support *
                (twoPointMeasure α h0 h1 a).support :=
            Set.mul_mem_mul (Set.mul_mem_mul (hsupp_μ ▸ by simp) hh) (hsupp_μ ▸ by simp)
          rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul,
            hν, hsupp_μ] at hmem
          simpa using hmem
        obtain ⟨β, hb0, hb1, rfl⟩ := eq_twoPointMeasure_of_support_subset_pair hsupp_ν
        rw [isInnerInverse_iff, twoPointMeasure_mul_twoPointMeasure ha2,
          twoPointMeasure_mul_twoPointMeasure ha2, twoPointMeasure_eq_iff_of_ne_one ha] at hν
        have halg : (2 * α - 1) ^ 2 * (2 * β - 1) = 2 * α - 1 := by linarith
        by_contra hnot
        have hhalf : α ≠ 1 / 2 := fun h ↦ hnot (Or.inr (Or.inl h))
        have hne : 2 * α - 1 ≠ 0 := fun h ↦ hhalf (by linarith)
        have habs_α : |2 * α - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have habs_β : |2 * β - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsq_lt : |2 * α - 1| ^ 2 < |2 * α - 1| := by
          have := mul_lt_mul_of_pos_left habs_α (abs_pos.mpr hne)
          simpa [sq] using this
        have heq_abs : |2 * α - 1| ^ 2 * |2 * β - 1| = |2 * α - 1| := by
          calc |2 * α - 1| ^ 2 * |2 * β - 1|
              = |(2 * α - 1) ^ 2 * (2 * β - 1)| := by rw [abs_mul, abs_pow]
            _ = |2 * α - 1| := by rw [halg]
        have hle_abs : |2 * α - 1| ^ 2 * |2 * β - 1| ≤ |2 * α - 1| ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) habs_β
        linarith
  · rintro (rfl | rfl | rfl)
    · rw [twoPointMeasure_zero_weight h0 h1 a]
      exact ((RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac _).mpr
        ⟨a, rfl⟩).isVonNeumannRegularElem
    · have hidem : IsIdempotentElem (twoPointMeasure (1 / 2 : ℝ) h0 h1 a) := by
        change twoPointMeasure (1 / 2 : ℝ) h0 h1 a * twoPointMeasure (1 / 2 : ℝ) h0 h1 a = _
        rw [twoPointMeasure_mul_twoPointMeasure ha2]
        congr 1
        norm_num
      exact hidem.isVonNeumannRegularElem
    · rw [twoPointMeasure_one_weight h0 h1 a]
      exact ((RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac _).mpr
        ⟨1, rfl⟩).isVonNeumannRegularElem

/-- For every nontrivial compact Hausdorff topological group `G`, `RegularProbabilityMeasure G` is
not a regular semigroup. -/
theorem not_isRegular_regularProbabilityMeasure [Nontrivial G] :
    ¬ Semigroup.IsRegular (RegularProbabilityMeasure G) := by
  intro hreg
  by_cases hsq : ∃ a : G, a ^ 2 ≠ 1
  · obtain ⟨a, ha⟩ := hsq
    exact not_isVonNeumannRegularElem_halfDiracOneAdd_of_sq_ne_one ha (hreg (halfDiracOneAdd a))
  · push Not at hsq
    obtain ⟨a, ha1⟩ := exists_ne (1 : G)
    have hmem := hreg (twoPointMeasure (1 / 3) (by norm_num) (by norm_num) a)
    rw [isVonNeumannRegularElem_twoPointMeasure_iff ha1 (hsq a)] at hmem
    norm_num at hmem

/-- When `G` is trivial (`Subsingleton G`), `RegularProbabilityMeasure G` is a singleton and hence
regular. -/
theorem isRegular_regularProbabilityMeasure_of_subsingleton [Subsingleton G] :
    Semigroup.IsRegular (RegularProbabilityMeasure G) := by
  intro μ
  refine ⟨1, ?_⟩
  have h1 : μ = 1 := RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton
    fun x _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x 1)
  subst h1
  simp

/-- Equivalence characterizing when `RegularProbabilityMeasure G` is a regular semigroup:
precisely when `G` is trivial (`Subsingleton G`). -/
theorem isRegular_regularProbabilityMeasure_iff_subsingleton :
    Semigroup.IsRegular (RegularProbabilityMeasure G) ↔ Subsingleton G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isRegular_regularProbabilityMeasure_of_subsingleton⟩
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  exact not_isRegular_regularProbabilityMeasure h

/-- The uniform two-point measure `(δ₁ + δ_g) / 2` is von Neumann regular in
`RegularProbabilityMeasure G` if and only if `g ^ 2 = 1`. -/
theorem isVonNeumannRegularElem_halfDiracOneAdd_iff (g : G) :
    IsVonNeumannRegularElem (halfDiracOneAdd g) ↔ g ^ 2 = 1 := by
  constructor
  · intro h
    by_contra hg
    exact not_isVonNeumannRegularElem_halfDiracOneAdd_of_sq_ne_one hg h
  · intro hg
    have hidem : IsIdempotentElem (halfDiracOneAdd g) := by
      change halfDiracOneAdd g * halfDiracOneAdd g = halfDiracOneAdd g
      rw [halfDiracOneAdd, twoPointMeasure_mul_twoPointMeasure hg]
      congr 1
      norm_num
    exact hidem.isVonNeumannRegularElem

/-- On a two-element group `G = {1, a}`, the only von Neumann regular elements of
`RegularProbabilityMeasure G` are `δ₁`, `δₐ`, and `(δ₁ + δₐ) / 2`. -/
theorem isVonNeumannRegularElem_iff_of_card_eq_two [Fintype G] (hcard : Fintype.card G = 2)
    {a : G} (ha : a ≠ 1) (μ : RegularProbabilityMeasure G) :
    IsVonNeumannRegularElem μ ↔
      μ = RegularProbabilityMeasure.dirac 1 ∨
      μ = RegularProbabilityMeasure.dirac a ∨
      μ = halfDiracOneAdd a := by
  classical
  have huniv : (Set.univ : Set G) = {1, a} := by
    have hfin : (Finset.univ : Finset G) = {1, a} := by
      refine Finset.eq_of_subset_of_card_le (fun x _ ↦ Finset.mem_univ x) ?_ |>.symm
      rw [Finset.card_pair ha.symm, Finset.card_univ, hcard]
    rw [← Finset.coe_univ, hfin]
    simp
  have ha2 : a ^ 2 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  constructor
  · intro hμ
    obtain ⟨α, h0, h1, rfl⟩ := eq_twoPointMeasure_of_support_subset_pair (a := a)
      (huniv ▸ Set.subset_univ μ.support)
    rw [isVonNeumannRegularElem_twoPointMeasure_iff ha ha2] at hμ
    rcases hμ with rfl | rfl | rfl
    · right; left; exact twoPointMeasure_zero_weight h0 h1 a
    · right; right; rfl
    · left; exact twoPointMeasure_one_weight h0 h1 a
  · rintro (rfl | rfl | rfl)
    · exact ((RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac _).mpr
        ⟨1, rfl⟩).isVonNeumannRegularElem
    · exact ((RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac _).mpr
        ⟨a, rfl⟩).isVonNeumannRegularElem
    · exact (isVonNeumannRegularElem_halfDiracOneAdd_iff a).mpr ha2

variable (G) in
/-- The convex hull submonoid `conv{δ_g : g ∈ G}` inside `RegularProbabilityMeasure G`,
characterized by finite support. -/
def convDiracSubmonoid :
    Submonoid (RegularProbabilityMeasure G) where
  carrier := {μ | ∃ s : Finset G, μ.support ⊆ s}
  one_mem' := ⟨{1}, by simp⟩
  mul_mem' {μ ν} hμ hν := by
    classical
    obtain ⟨s, hs⟩ := hμ
    obtain ⟨t, ht⟩ := hν
    refine ⟨s * t, ?_⟩
    rw [RegularProbabilityMeasure.support_mul, Finset.coe_mul]
    exact Set.mul_subset_mul hs ht

/-- Membership characterization of `convDiracSubmonoid G` via finite convex combinations of Dirac
measures. -/
theorem mem_convDiracSubmonoid_iff_exists_finsetSum (μ : RegularProbabilityMeasure G) :
    μ ∈ convDiracSubmonoid G ↔
      ∃ (n : ℕ) (w : Fin n → ℝ≥0) (hw : ∑ i, w i = 1) (x : Fin n → G),
        μ = RegularProbabilityMeasure.finsetSum w hw x := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw, hμ⟩ := RegularProbabilityMeasure.exists_eq_finsetSum_of_support_subset hs
    let e := s.equivFin
    refine ⟨s.card, w ∘ e.symm, ?_, Subtype.val ∘ e.symm, ?_⟩
    · simpa [Fintype.sum_equiv e.symm _ w fun _ ↦ rfl] using hw
    · rw [hμ]
      refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
      rw [RegularProbabilityMeasure.integral_finsetSum,
        RegularProbabilityMeasure.integral_finsetSum]
      exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  · rintro ⟨n, w, hw, x, rfl⟩
    refine ⟨Finset.univ.image x, fun y hy ↦ ?_⟩
    rw [RegularProbabilityMeasure.support_finsetSum] at hy
    rcases hy with ⟨i, -, rfl⟩
    simp

/-- An element of `convDiracSubmonoid G` is von Neumann regular in `convDiracSubmonoid G` if and
only if it is von Neumann regular in `RegularProbabilityMeasure G`. -/
theorem isVonNeumannRegularElem_convDiracSubmonoid_iff (μ : convDiracSubmonoid G) :
    IsVonNeumannRegularElem μ ↔ IsVonNeumannRegularElem (μ : RegularProbabilityMeasure G) := by
  classical
  refine ⟨fun ⟨ν, hν⟩ ↦ ⟨ν, congrArg Subtype.val hν⟩, fun ⟨ν, hν⟩ ↦ ?_⟩
  rcases μ with ⟨μ, s, hs⟩
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have hν_mem : ν ∈ convDiracSubmonoid G := by
    refine ⟨s.image fun z ↦ a⁻¹ * z * a⁻¹, fun b hb ↦ ?_⟩
    have hmem : a * b * a ∈ μ.support * ν.support * μ.support :=
      Set.mul_mem_mul (Set.mul_mem_mul ha hb) ha
    rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul,
      hν.eq] at hmem
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a * b * a, ?_, by group⟩)
    exact Finset.mem_coe.mp (hs hmem)
  exact ⟨⟨ν, hν_mem⟩, Subtype.ext hν⟩

/-- Extreme-point predicate on `RegularProbabilityMeasure G`: `μ` is extreme if every strict
convex decomposition `μ = t • ν₁ + (1 - t) • ν₂` (`0 < t < 1`) forces `ν₁ = μ` and `ν₂ = μ`. -/
def IsExtremePoint (μ : RegularProbabilityMeasure G) : Prop :=
  ∀ (ν₁ ν₂ : RegularProbabilityMeasure G) (t : ℝ≥0), 0 < t → t < 1 →
    μ.toMeasure = t • ν₁.toMeasure + (1 - t) • ν₂.toMeasure → ν₁ = μ ∧ ν₂ = μ

omit [CompactSpace G] in
/-- Dirac point masses are extreme points of `RegularProbabilityMeasure G`. -/
theorem eq_dirac_of_convex_combo_eq_dirac {μ ν : RegularProbabilityMeasure G} {x : G}
    {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : t • μ.toMeasure + (1 - t) • ν.toMeasure =
      (RegularProbabilityMeasure.dirac x).toMeasure) :
    μ = RegularProbabilityMeasure.dirac x ∧ ν = RegularProbabilityMeasure.dirac x := by
  have hcompl : (t • μ.toMeasure + (1 - t) • ν.toMeasure) ({x}ᶜ) = 0 := by
    rw [hcomb, RegularProbabilityMeasure.toMeasure_dirac',
      Measure.dirac_apply' x (measurableSet_singleton x).compl]
    simp
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, add_eq_zero] at hcompl
  have hμ0 : μ.toMeasure ({x}ᶜ) = 0 :=
    (smul_eq_zero.mp hcompl.1).resolve_left ht0.ne'
  have hν0 : ν.toMeasure ({x}ᶜ) = 0 :=
    (smul_eq_zero.mp hcompl.2).resolve_left (tsub_pos_of_lt ht1).ne'
  have hμ_sub : μ.support ⊆ {x} := RegularProbabilityMeasure.support_subset_of_isClosed
    isClosed_singleton (by
      rw [← prob_compl_eq_zero_iff (measurableSet_singleton x)]
      exact hμ0)
  have hν_sub : ν.support ⊆ {x} := RegularProbabilityMeasure.support_subset_of_isClosed
    isClosed_singleton (by
      rw [← prob_compl_eq_zero_iff (measurableSet_singleton x)]
      exact hν0)
  exact ⟨RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton hμ_sub,
    RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton hν_sub⟩

omit [CompactSpace G] in
/-- A regular probability measure on `G` is an extreme point of `RegularProbabilityMeasure G` if
and only if it is a Dirac measure. -/
theorem isExtremePoint_iff_exists_eq_dirac (μ : RegularProbabilityMeasure G) :
    IsExtremePoint μ ↔ ∃ x : G, μ = RegularProbabilityMeasure.dirac x := by
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := μ.support_nonempty
    refine ⟨x, RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton fun y hy ↦ ?_⟩
    by_contra hyx
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation (Ne.symm hyx)
    have hμU_pos : 0 < μ.toMeasure U :=
      (RegularProbabilityMeasure.mem_support_iff μ).mp hx U hxU hUo
    have hμV_pos : 0 < μ.toMeasure V :=
      (RegularProbabilityMeasure.mem_support_iff μ).mp hy V hyV hVo
    have hμUc_pos : 0 < μ.toMeasure Uᶜ :=
      lt_of_lt_of_le hμV_pos (measure_mono hUV.subset_compl_left)
    have hsum : μ.toMeasure U + μ.toMeasure Uᶜ = 1 := by
      rw [measure_add_measure_compl hUo.measurableSet, μ.measure_univ]
    have hμU_lt1 : μ.toMeasure U < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : μ.toMeasure U = 1 := le_antisymm prob_le_one hge
      rw [h1] at hsum
      have h0 : μ.toMeasure Uᶜ = 0 := by
        simpa using congrArg (· - (1 : ℝ≥0∞)) hsum
      exact hμUc_pos.ne' h0
    let t : ℝ≥0 := (μ.toMeasure U).toNNReal
    have ht0 : 0 < t := ENNReal.toNNReal_pos hμU_pos.ne' (measure_ne_top _ _)
    have ht_coe : (t : ℝ≥0∞) = μ.toMeasure U := ENNReal.coe_toNNReal (measure_ne_top _ _)
    have ht1 : t < 1 := by
      rw [← ENNReal.coe_lt_coe, ht_coe, ENNReal.coe_one]
      exact hμU_lt1
    have h1t_coe : ((1 - t : ℝ≥0) : ℝ≥0∞) = μ.toMeasure Uᶜ := by
      rw [ENNReal.coe_sub, ENNReal.coe_one, ht_coe]
      exact ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) (by rw [add_comm, hsum])
    let ν₁ : RegularProbabilityMeasure G :=
      { toMeasure := t⁻¹ • μ.toMeasure.restrict U
        isProbabilityMeasure := ⟨by
          rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
            ENNReal.smul_def, smul_eq_mul, ← ht_coe, ENNReal.coe_inv ht0.ne',
            ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr ht0.ne') ENNReal.coe_ne_top]⟩
        regular := by
          have : IsFiniteMeasure (t⁻¹ • μ.toMeasure.restrict U) := ⟨by
            rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, ENNReal.smul_def,
              smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
          have hac : t⁻¹ • μ.toMeasure.restrict U ≪ μ.toMeasure :=
            (Measure.restrict_le_self (μ := μ.toMeasure) (s := U)).absolutelyContinuous.smul_left _
          exact hac.regular }
    let ν₂ : RegularProbabilityMeasure G :=
      { toMeasure := (1 - t)⁻¹ • μ.toMeasure.restrict Uᶜ
        isProbabilityMeasure := ⟨by
          have h1t_pos : (0 : ℝ≥0) < 1 - t := tsub_pos_of_lt ht1
          rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
            ENNReal.smul_def, smul_eq_mul, ← h1t_coe, ENNReal.coe_inv h1t_pos.ne',
            ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr h1t_pos.ne') ENNReal.coe_ne_top]⟩
        regular := by
          have : IsFiniteMeasure ((1 - t)⁻¹ • μ.toMeasure.restrict Uᶜ) := ⟨by
            rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, ENNReal.smul_def,
              smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
          have hac : (1 - t)⁻¹ • μ.toMeasure.restrict Uᶜ ≪ μ.toMeasure :=
            (Measure.restrict_le_self
              (μ := μ.toMeasure) (s := Uᶜ)).absolutelyContinuous.smul_left _
          exact hac.regular }
    have hcomb : μ.toMeasure = t • ν₁.toMeasure + (1 - t) • ν₂.toMeasure := by
      have h1t_pos : (0 : ℝ≥0) < 1 - t := tsub_pos_of_lt ht1
      dsimp only [ν₁, ν₂]
      rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul,
        smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul,
        Measure.restrict_add_restrict_compl hUo.measurableSet]
    have hν₁_eq : ν₁ = μ := (hμ ν₁ ν₂ t ht0 ht1 hcomb).1
    have hV0 : ν₁.toMeasure V = 0 := by
      dsimp only [ν₁]
      rw [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply hVo.measurableSet,
        hUV.symm.inter_eq, measure_empty, smul_zero]
    rw [hν₁_eq] at hV0
    exact hμV_pos.ne' hV0
  · rintro ⟨x, rfl⟩ ν₁ ν₂ t ht0 ht1 hcomb
    exact eq_dirac_of_convex_combo_eq_dirac ht0 ht1 hcomb.symm

end MainRegularity

section ErrataAndObstructions

/-! ### Erratum 1: General semigroup reflexive inverse counterexamples and repair -/

/-- Counterexample on `RegularProbabilityMeasure G` for any nontrivial compact Hausdorff group `G`
showing that `ω * g * ω = g` need not make `ω * g * ω` a semigroup inverse of `ω`. -/
theorem rem37_literal_counterexample_prob (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Nontrivial G] :
    ∃ ω g : RegularProbabilityMeasure G,
      ω * g * ω = g ∧ ¬ IsSemigroupInverse ω (ω * g * ω) := by
  refine ⟨1, RegularProbabilityMeasure.haarProb G, by simp, ?_⟩
  rintro ⟨h1, -⟩
  simp only [one_mul, mul_one] at h1
  have hsupp : (RegularProbabilityMeasure.haarProb G).support =
      (1 : RegularProbabilityMeasure G).support :=
    congrArg RegularProbabilityMeasure.support h1
  rw [RegularProbabilityMeasure.support_haarProb, RegularProbabilityMeasure.support_one] at hsupp
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (Set.mem_singleton_iff.mp (hsupp ▸ Set.mem_univ x))

/-- Counterexample in `Matrix (Fin 2) (Fin 2) ℝ` showing that `ω * g * ω = g` need not make
`ω * g * ω` a semigroup inverse of `ω`. -/
theorem rem37_literal_counterexample_matrix :
    ∃ ω g : Matrix (Fin 2) (Fin 2) ℝ,
      ω * g * ω = g ∧ ¬ IsSemigroupInverse ω (ω * g * ω) := by
  refine ⟨1, 0, by simp, ?_⟩
  rintro ⟨h1, -⟩
  simp at h1

/-- Counterexample showing that even under `IsInnerInverse ω g`, the formula `ω * g * ω` need not
be a semigroup inverse of `ω` in `RegularProbabilityMeasure (Multiplicative (ZMod 3))`. -/
theorem rem37_formula_counterexample_prob :
    let _ : MeasurableSpace (Multiplicative (ZMod 3)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 3)) := ⟨rfl⟩
    ∃ ω g : RegularProbabilityMeasure (Multiplicative (ZMod 3)),
      IsInnerInverse ω g ∧ ¬ IsSemigroupInverse ω (ω * g * ω) := by
  intro _ _
  let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  refine ⟨RegularProbabilityMeasure.dirac a, RegularProbabilityMeasure.dirac a⁻¹, ?_, ?_⟩
  · rw [isInnerInverse_iff, RegularProbabilityMeasure.dirac_mul_dirac,
      RegularProbabilityMeasure.dirac_mul_dirac, mul_inv_cancel, one_mul]
  · rintro ⟨h1, -⟩
    simp only [RegularProbabilityMeasure.dirac_mul_dirac, mul_inv_cancel, one_mul] at h1
    have ha3 : a * a * a = 1 := by decide
    rw [ha3] at h1
    have hne : (1 : Multiplicative (ZMod 3)) ≠ a := by decide
    exact hne (RegularProbabilityMeasure.dirac_injective h1)

/-- Counterexample showing that even under `IsInnerInverse ω g`, the formula `ω * g * ω` need not
be a semigroup inverse of `ω` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem rem37_formula_counterexample_matrix :
    ∃ ω g : Matrix (Fin 2) (Fin 2) ℝ,
      IsInnerInverse ω g ∧ ¬ IsSemigroupInverse ω (ω * g * ω) := by
  let ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨ω, g, ?_, ?_⟩
  · rw [isInnerInverse_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ω, g, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨h1, -⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h1
    simp [ω, g, Matrix.mul_apply] at h01

/-- If `g` is an inner `{1}`-inverse of `ω` in a semigroup, then `g * ω * g` is a reflexive
`{1,2}`-semigroup inverse of `ω`. -/
theorem rem37_repaired {Ω : Type*} [Semigroup Ω] {ω g : Ω} (h : IsInnerInverse ω g) :
    IsSemigroupInverse ω (g * ω * g) :=
  h.isSemigroupInverse_mul_self

/-! ### Erratum 2: Uniform averages over subsets of exponent-2 groups and repairs -/

/-- Counterexample on `V₄ = Multiplicative (ZMod 2 × ZMod 2)`: every element satisfies
`x ^ 2 = 1`, yet the uniform average over `{1, g₁, g₂}` is not von Neumann regular. -/
theorem ex38_literal_counterexample_kleinFour :
    let _ : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2 × ZMod 2)) := ⟨rfl⟩
    (∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1) ∧
    ∃ (g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)),
      let μ := RegularProbabilityMeasure.finsetSum (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0))
        (by norm_num) ![1, g₁, g₂]
      ¬ IsVonNeumannRegularElem μ := by
  intro _ _
  refine ⟨by decide, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), ?_⟩
  intro μ ⟨ν, hν⟩
  let g₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let g₂ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hsupp_μ : μ.support = {1, g₁, g₂} := by
    dsimp only [μ]
    rw [RegularProbabilityMeasure.support_finsetSum]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, -, rfl⟩
      fin_cases i <;> simp [g₁, g₂]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
  have hsupp_eq : μ.support * ν.support * μ.support = μ.support := by
    rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul, hν]
  obtain ⟨h, hh⟩ := ν.support_nonempty
  have hhμ : h ∈ μ.support := by
    have h1h1 : 1 * h * 1 ∈ μ.support * ν.support * μ.support :=
      Set.mul_mem_mul (Set.mul_mem_mul (hsupp_μ ▸ by simp) hh) (hsupp_μ ▸ by simp)
    simpa [hsupp_eq] using h1h1
  rw [hsupp_μ] at hhμ
  have hnot : g₁ * g₂ ∉ ({1, g₁, g₂} : Set (Multiplicative (ZMod 2 × ZMod 2))) := by decide
  have hmem : g₁ * g₂ ∈ ({1, g₁, g₂} : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
    rw [← hsupp_μ, ← hsupp_eq]
    rcases hhμ with rfl | rfl | rfl
    · have h_in : g₁ * 1 * g₂ ∈ μ.support * ν.support * μ.support :=
        Set.mul_mem_mul (Set.mul_mem_mul (hsupp_μ ▸ by simp) hh) (hsupp_μ ▸ by simp)
      simpa [mul_one, hsupp_μ] using h_in
    · have h_in : 1 * g₁ * g₂ ∈ μ.support * ν.support * μ.support :=
        Set.mul_mem_mul (Set.mul_mem_mul (hsupp_μ ▸ by simp) hh) (hsupp_μ ▸ by simp)
      simpa [one_mul, hsupp_μ] using h_in
    · have h_in : g₁ * g₂ * 1 ∈ μ.support * ν.support * μ.support :=
        Set.mul_mem_mul (Set.mul_mem_mul (hsupp_μ ▸ by simp) hh) (hsupp_μ ▸ by simp)
      simpa [mul_one, hsupp_μ] using h_in
  exact hnot hmem

/-- Counterexample with repeated points on `G = Multiplicative (ZMod 2)`: `![1, a, a]` has
unweighted average `(δ₁ + 2 δₐ) / 3`, which is not von Neumann regular even though `{1, a} = G`. -/
theorem ex38_literal_counterexample_zmod2 :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
    (∀ x : Multiplicative (ZMod 2), x ^ 2 = 1) ∧
    ∃ a : Multiplicative (ZMod 2),
      let μ := RegularProbabilityMeasure.finsetSum (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0))
        (by norm_num) ![1, a, a]
      ¬ IsVonNeumannRegularElem μ := by
  intro _ _
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨by decide, a, ?_⟩
  intro μ
  have hμ_eq : μ = twoPointMeasure (1 / 3) (by norm_num) (by norm_num) a := by
    refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
    dsimp only [μ]
    rw [RegularProbabilityMeasure.integral_finsetSum, integral_twoPointMeasure]
    simp [Fin.sum_univ_three, smul_eq_mul]
    ring
  have ha1 : a ≠ 1 := by decide
  have ha2 : a ^ 2 = 1 := by decide
  rw [hμ_eq, isVonNeumannRegularElem_twoPointMeasure_iff ha1 ha2]
  norm_num

/-- Mass normalization mismatch for `(k + 1)` equal weights of size `1 / k` (`k ≥ 1`). -/
theorem rem39_literal_mass_ne_one {k : ℕ} (hk : 1 ≤ k) :
    ((∑ _ : Fin (k + 1), (1 / (k : ℝ))) : ℝ) ≠ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
  intro h
  have hmul : ((k : ℝ) + 1) = k := by
    calc (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ * k := by
          push_cast; field_simp [hk_pos.ne']
      _ = 1 * k := by rw [h]
      _ = k := one_mul _
  linarith

/-- Uniform probability measure supported on a finite subgroup `H ≤ G`. -/
noncomputable def uniformSubgroupMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Fintype H] : RegularProbabilityMeasure G :=
  RegularProbabilityMeasure.finsetSum
    (fun _ : H ↦ (1 / (Fintype.card H : ℝ≥0)))
    (by
      have hpos : (Fintype.card H : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hpos)
    Subtype.val

/-- Integration formula against `uniformSubgroupMeasure H`. -/
@[simp]
theorem integral_uniformSubgroupMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Fintype H] (f : C(G, ℝ)) :
    ∫ x, f x ∂(uniformSubgroupMeasure H).toMeasure =
      ((Fintype.card H : ℝ)⁻¹) * ∑ h : H, f h.1 := by
  rw [uniformSubgroupMeasure, RegularProbabilityMeasure.integral_finsetSum]
  simp [smul_eq_mul, Finset.mul_sum]

/-- Uniform subgroup measures lie in `convDiracSubmonoid G`. -/
theorem uniformSubgroupMeasure_mem_convDiracSubmonoid {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Fintype H] :
    uniformSubgroupMeasure H ∈ convDiracSubmonoid G :=
  (mem_convDiracSubmonoid_iff_exists_finsetSum (uniformSubgroupMeasure H)).mpr
    ⟨Fintype.card H, fun _ : Fin (Fintype.card H) ↦ (1 / (Fintype.card H : ℝ≥0)), by
      have hpos : (Fintype.card H : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hpos,
      fun k ↦ ((Fintype.equivFin H).symm k).1, by
      refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
      rw [integral_uniformSubgroupMeasure, RegularProbabilityMeasure.integral_finsetSum]
      simp only [smul_eq_mul, one_div, NNReal.coe_inv, NNReal.coe_natCast, ← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_bijective (Fintype.equivFin H).symm (Equiv.bijective _)
        (fun k ↦ f ((Fintype.equivFin H).symm k).1) (fun x ↦ f x.1) fun _ ↦ rfl).symm⟩

/-- The uniform probability measure on any finite subgroup `H ≤ G` is idempotent (`μ * μ = μ`). -/
theorem uniformSubgroupMeasure_isIdempotentElem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Fintype H] :
    IsIdempotentElem (uniformSubgroupMeasure H) := by
  change uniformSubgroupMeasure H * uniformSubgroupMeasure H = uniformSubgroupMeasure H
  refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
  rw [RegularProbabilityMeasure.integral_mul]
  change (∫ x, RegularProbabilityMeasure.convSectionRight (uniformSubgroupMeasure H) f x
    ∂(uniformSubgroupMeasure H).toMeasure) = _
  rw [integral_uniformSubgroupMeasure, integral_uniformSubgroupMeasure]
  have hshift : ∀ x : H,
      RegularProbabilityMeasure.convSectionRight (uniformSubgroupMeasure H) f x.1 =
        (Fintype.card H : ℝ)⁻¹ * ∑ y : H, f y.1 := fun x ↦ by
    rw [RegularProbabilityMeasure.convSectionRight_apply]
    refine (integral_uniformSubgroupMeasure H ⟨fun y ↦ f (x.1 * y), by fun_prop⟩).trans ?_
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y ↦ rfl
  have hsum : ∑ x : H, RegularProbabilityMeasure.convSectionRight (uniformSubgroupMeasure H) f x.1 =
      ∑ _ : H, ((Fintype.card H : ℝ)⁻¹ * ∑ y : H, f y.1) :=
    Finset.sum_congr rfl fun x _ ↦ hshift x
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Uniform subgroup measures are von Neumann regular in `RegularProbabilityMeasure G`. -/
theorem uniformSubgroupMeasure_isVonNeumannRegularElem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Fintype H] :
    IsVonNeumannRegularElem (uniformSubgroupMeasure H) :=
  (uniformSubgroupMeasure_isIdempotentElem H).isVonNeumannRegularElem

/-- Uniform subgroup measures are von Neumann regular inside `convDiracSubmonoid G`. -/
theorem uniformSubgroupMeasure_isVonNeumannRegularElem_convDiracSubmonoid {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [Fintype H] :
    IsVonNeumannRegularElem
      (⟨uniformSubgroupMeasure H, uniformSubgroupMeasure_mem_convDiracSubmonoid H⟩ :
        convDiracSubmonoid G) :=
  (isVonNeumannRegularElem_convDiracSubmonoid_iff _).mpr
    (uniformSubgroupMeasure_isVonNeumannRegularElem H)

/-- Support equality for reflexive inverses in an exponent-2 compact Hausdorff group: if every
`g : G` satisfies `g ^ 2 = 1` and `IsSemigroupInverse μ ν`, then `ν.support = μ.support`. -/
theorem support_eq_of_isSemigroupInverse_of_pow_two_eq_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (hsq : ∀ g : G, g ^ 2 = 1)
    {μ ν : RegularProbabilityMeasure G} (hinv : IsSemigroupInverse μ ν) :
    ν.support = μ.support := by
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
    have hxy : (x * y) ^ 2 = 1 := hsq (x * y)
    have hxy_inv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq x)
    have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq y)
    calc x * y = (x * y)⁻¹ := hxy_inv.symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hy_inv, hx_inv]
  refine Set.Subset.antisymm ?_ ?_
  · intro b hb
    obtain ⟨a, ha⟩ := μ.support_nonempty
    have hmem : a * b * a ∈ μ.support * ν.support * μ.support :=
      Set.mul_mem_mul (Set.mul_mem_mul ha hb) ha
    rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul,
      hinv.isInnerInverse_left.eq] at hmem
    have hab : a * b * a = b := by
      calc a * b * a = b * a * a := by rw [hcomm a b]
        _ = b * a ^ 2 := by rw [mul_assoc, ← pow_two]
        _ = b := by rw [hsq a, mul_one]
    rwa [hab] at hmem
  · intro a ha
    obtain ⟨b, hb⟩ := ν.support_nonempty
    have hmem : b * a * b ∈ ν.support * μ.support * ν.support :=
      Set.mul_mem_mul (Set.mul_mem_mul hb ha) hb
    rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul,
      hinv.isInnerInverse_right.eq] at hmem
    have hba : b * a * b = a := by
      calc b * a * b = a * b * b := by rw [hcomm b a]
        _ = a * b ^ 2 := by rw [mul_assoc, ← pow_two]
        _ = a := by rw [hsq b, mul_one]
    rwa [hba] at hmem

/-! ### Permutation-matrix non-regularity obstruction and four-element witness -/

section Obstruction

private lemma comm_of_subgroup_sq_eq_one {G : Type*} [Group G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x * y = y * x := by
  have hxy : (x * y) ^ 2 = 1 := hsq (x * y) (H.mul_mem hx hy)
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq x hx)
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq y hy)
  have hxyinv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hxy)
  calc x * y = (x * y)⁻¹ := hxyinv.symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hyinv, hxinv]

/-- Group-law index permutation `S j k` satisfying `g j * g k = g (S j k)` for an enumeration
`g : Fin (n + 1) → G` of a finite exponent-2 subgroup `H ≤ G`. -/
noncomputable def subgroupIndexPerm {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (g : Fin (n + 1) → G) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (j k : Fin (n + 1)) : Fin (n + 1) :=
  (Equiv.ofBijective _ hg_bij).symm ⟨g j * g k, H.mul_mem (hg_mem j) (hg_mem k)⟩

/-- Evaluation law for `subgroupIndexPerm`: `g (S j k) = g j * g k`. -/
theorem apply_subgroupIndexPerm {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (g : Fin (n + 1) → G) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H)) (j k : Fin (n + 1)) :
    g (subgroupIndexPerm g hg_mem hg_bij j k) = g j * g k := by
  have h := (Equiv.ofBijective _ hg_bij).apply_symm_apply
    ⟨g j * g k, H.mul_mem (hg_mem j) (hg_mem k)⟩
  exact congrArg Subtype.val h

/-- The obstruction matrix `A j k = α (S j k)` associated to weights `α : Fin (n + 1) → ℝ` on a
finite exponent-2 subgroup enumerated by `g : Fin (n + 1) → G`. -/
noncomputable def obstructionMatrix {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (g : Fin (n + 1) → G) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k ↦ α (subgroupIndexPerm g hg_mem hg_bij j k)

/-- For a nontrivial (`1 ≤ n`) finite exponent-2 subgroup `H ≤ G` enumerated with `g 0 = 1` and
strictly positive weights `α k > 0` (`∑ k, α k = 1`), if `obstructionMatrix` is a unit, then
`μ = ∑ k, α k • δ_{g k}` is not von Neumann regular in `RegularProbabilityMeasure G`. -/
theorem not_isVonNeumannRegularElem_of_isUnit_obstructionMatrix
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → G) (hg0 : g 0 = 1) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1)
    (hunit : IsUnit (obstructionMatrix g hg_mem hg_bij α)) :
    let w : Fin (n + 1) → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
    let hw : ∑ k, w k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
    ¬ IsVonNeumannRegularElem (RegularProbabilityMeasure.finsetSum w hw g) := by
  classical
  intro w hw hreg
  obtain ⟨ν, hν⟩ := (isVonNeumannRegularElem_iff_exists_isSemigroupInverse).mp hreg
  let μ := RegularProbabilityMeasure.finsetSum w hw g
  have hsupp_μ : μ.support = (H : Set G) := by
    dsimp only [μ]
    rw [RegularProbabilityMeasure.support_finsetSum]
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨k, -, rfl⟩; exact hg_mem k
    · intro hx
      obtain ⟨k, hk⟩ := hg_bij.2 ⟨x, hx⟩
      exact ⟨k, hαpos k, congrArg Subtype.val hk⟩
  have h1μ : (1 : G) ∈ μ.support := hsupp_μ ▸ H.one_mem
  have hsupp_ν : ν.support ⊆ (H : Set G) := by
    intro b hb
    have hmem : 1 * b * 1 ∈ μ.support * ν.support * μ.support :=
      Set.mul_mem_mul (Set.mul_mem_mul h1μ hb) h1μ
    rw [← RegularProbabilityMeasure.support_mul, ← RegularProbabilityMeasure.support_mul,
      hν.isInnerInverse_left.eq, hsupp_μ] at hmem
    simpa using hmem
  have hex_β : ∃ (β : Fin (n + 1) → ℝ≥0) (hβ : ∑ k, β k = 1),
      ν = RegularProbabilityMeasure.finsetSum β hβ g := by
    let s : Finset G := Finset.univ.image g
    have hs : ν.support ⊆ (s : Set G) := by
      intro x hx
      obtain ⟨k, hk⟩ := hg_bij.2 ⟨x, hsupp_ν hx⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, congrArg Subtype.val hk⟩)
    obtain ⟨u, hu1, hν_eq⟩ := RegularProbabilityMeasure.exists_eq_finsetSum_of_support_subset hs
    have hgs_inj : Function.Injective g := fun j k hjk ↦ hg_bij.1 (Subtype.ext hjk)
    let fFin : Fin (n + 1) → s := fun k ↦
      ⟨g k, Finset.mem_image_of_mem g (Finset.mem_univ k)⟩
    have hfFin_bij : Function.Bijective fFin := by
      refine ⟨fun j k h ↦ hgs_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨k, rfl⟩
    let β : Fin (n + 1) → ℝ≥0 := fun k ↦ u (fFin k)
    refine ⟨β, (Fintype.sum_bijective fFin hfFin_bij β u (fun _ ↦ rfl)).trans hu1, ?_⟩
    rw [hν_eq]
    refine RegularProbabilityMeasure.ext_of_integral_eq fun φ ↦ ?_
    rw [RegularProbabilityMeasure.integral_finsetSum,
      RegularProbabilityMeasure.integral_finsetSum]
    exact (Fintype.sum_bijective fFin hfFin_bij _ _ fun _ ↦ rfl).symm
  obtain ⟨β, hβ1, rfl⟩ := hex_β
  let S := subgroupIndexPerm g hg_mem hg_bij
  let A := obstructionMatrix g hg_mem hg_bij α
  have hS_apply : ∀ j k, g (S j k) = g j * g k := apply_subgroupIndexPerm g hg_mem hg_bij
  have hS_inj : ∀ j, Function.Injective (S j) := fun j k₁ k₂ hk ↦ by
    have heq : g j * g k₁ = g j * g k₂ := by rw [← hS_apply j k₁, ← hS_apply j k₂, hk]
    exact hg_bij.1 (Subtype.ext (mul_left_cancel heq))
  have hS_invol : ∀ j k, S j (S j k) = k := fun j k ↦ by
    apply hg_bij.1; apply Subtype.ext
    change g (S j (S j k)) = g k
    rw [hS_apply, hS_apply, ← mul_assoc, ← pow_two, hsq (g j) (hg_mem j), one_mul]
  have hconv_coeff : ∀ (x y : Fin (n + 1) → ℝ≥0) (hx : ∑ k, x k = 1) (hy : ∑ k, y k = 1),
      ∃ (z : Fin (n + 1) → ℝ≥0) (hz : ∑ k, z k = 1),
        (∀ j, (z j : ℝ) = ∑ k, (x (S j k) : ℝ) * (y k : ℝ)) ∧
        RegularProbabilityMeasure.finsetSum x hx g * RegularProbabilityMeasure.finsetSum y hy g =
          RegularProbabilityMeasure.finsetSum z hz g := by
    intro x y hx hy
    let zfun : Fin (n + 1) → ℝ := fun j ↦ ∑ k, (x (S j k) : ℝ) * (y k : ℝ)
    have hz_nn : ∀ j, 0 ≤ zfun j := fun j ↦ Finset.sum_nonneg fun k _ ↦ by positivity
    have hcol_bij : ∀ m : Fin (n + 1), Function.Bijective (fun j ↦ S j m) := fun m ↦ by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ hj ↦ ?_, rfl⟩
      dsimp only at hj
      have heq : g j₁ * g m = g j₂ * g m := by rw [← hS_apply j₁ m, ← hS_apply j₂ m, hj]
      exact hg_bij.1 (Subtype.ext (mul_right_cancel heq))
    have hz_sum : ∑ j, zfun j = 1 := by
      have hswap : ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (x (S j k) : ℝ) * (y k : ℝ) =
          ∑ k : Fin (n + 1), (y k : ℝ) * ∑ j : Fin (n + 1), (x (S j k) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hcol_sum : ∀ k : Fin (n + 1), ∑ j : Fin (n + 1), (x (S j k) : ℝ) = 1 := fun k ↦ by
        rw [Fintype.sum_bijective (fun j ↦ S j k) (hcol_bij k) _ (fun m ↦ (x m : ℝ))
          fun _ ↦ rfl]
        exact_mod_cast hx
      calc ∑ j, zfun j = ∑ k, (y k : ℝ) * ∑ j, (x (S j k) : ℝ) := hswap
        _ = ∑ k, (y k : ℝ) * 1 := Finset.sum_congr rfl fun k _ ↦ by rw [hcol_sum k]
        _ = 1 := by simpa using congrArg NNReal.toReal hy
    let z : Fin (n + 1) → ℝ≥0 := fun j ↦ ⟨zfun j, hz_nn j⟩
    have hz1 : ∑ j, z j = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hz_sum)
    refine ⟨z, hz1, fun j ↦ rfl, RegularProbabilityMeasure.ext_of_integral_eq fun φ ↦ ?_⟩
    rw [RegularProbabilityMeasure.finsetSum_mul_finsetSum,
      RegularProbabilityMeasure.integral_finsetSum,
      RegularProbabilityMeasure.integral_finsetSum, Fintype.sum_prod_type]
    simp only [smul_eq_mul, NNReal.coe_mul, z, zfun]
    calc ∑ i : Fin (n + 1), ∑ m : Fin (n + 1), (x i : ℝ) * (y m : ℝ) * φ (g i * g m)
        = ∑ m : Fin (n + 1), ∑ i : Fin (n + 1), (x i : ℝ) * (y m : ℝ) * φ (g i * g m) :=
          Finset.sum_comm
      _ = ∑ m : Fin (n + 1), ∑ j : Fin (n + 1), (x (S j m) : ℝ) * (y m : ℝ) * φ (g j) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          refine (Fintype.sum_bijective (fun j ↦ S j m) (hcol_bij m)
            (fun j ↦ (x (S j m) : ℝ) * (y m : ℝ) * φ (g j))
            (fun i ↦ (x i : ℝ) * (y m : ℝ) * φ (g i * g m)) fun j ↦ ?_).symm
          congr 1
          have hj_id : g (S j m) * g m = g j := by
            rw [hS_apply, mul_assoc, ← pow_two, hsq (g m) (hg_mem m), mul_one]
          rw [hj_id]
      _ = ∑ j : Fin (n + 1), ∑ m : Fin (n + 1), (x (S j m) : ℝ) * (y m : ℝ) * φ (g j) :=
          Finset.sum_comm
      _ = ∑ j : Fin (n + 1), (∑ m : Fin (n + 1), (x (S j m) : ℝ) * (y m : ℝ)) * φ (g j) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  obtain ⟨σ, hσ1, hσ_eq, hμν_eq⟩ := hconv_coeff w β hw hβ1
  obtain ⟨τ, hτ1, hτ_eq, hμνμ_eq⟩ := hconv_coeff σ w hσ1 hw
  have hμνμ : RegularProbabilityMeasure.finsetSum τ hτ1 g = μ := by
    rw [← hμνμ_eq, ← hμν_eq]
    exact hν.isInnerInverse_left.eq
  have hτ_val : ∀ j : Fin (n + 1), (τ j : ℝ) = α j := fun j ↦ by
    have hfin_eq : ∃ φ : C(G, ℝ), φ (g j) = 1 ∧ ∀ m ≠ j, φ (g m) = 0 := by
      let T : Set G := g '' {m : Fin (n + 1) | m ≠ j}
      have hT_closed : IsClosed T :=
        ((Set.finite_range g).subset (Set.image_subset_range _ _)).isClosed
      have hdisj : Disjoint T {g j} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨m, hm, hmg⟩
        exact hm (hg_bij.1 (Subtype.ext hmg))
      obtain ⟨φ, hφT, hφj, _⟩ := exists_bounded_zero_one_of_closed hT_closed isClosed_singleton
        hdisj
      exact ⟨φ.toContinuousMap, hφj (Set.mem_singleton _), fun m hm ↦ hφT ⟨m, hm, rfl⟩⟩
    obtain ⟨φ, hφj, hφne⟩ := hfin_eq
    have hint := congrArg (fun ρ : RegularProbabilityMeasure G ↦ ∫ z, φ z ∂ρ.toMeasure) hμνμ
    rw [RegularProbabilityMeasure.integral_finsetSum, RegularProbabilityMeasure.integral_finsetSum]
      at hint
    simp only [smul_eq_mul] at hint
    have hL : ∑ m, (τ m : ℝ) * φ (g m) = (τ j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · rw [hφj, mul_one]
      · intro m _ hm; rw [hφne m hm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hR : ∑ m, (w m : ℝ) * φ (g m) = α j := by
      rw [Finset.sum_eq_single j]
      · rw [hφj, mul_one]; rfl
      · intro m _ hm; rw [hφne m hm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hL, hR] at hint
    exact hint
  let β_real : Fin (n + 1) → ℝ := fun k ↦ (β k : ℝ)
  let σ_real : Fin (n + 1) → ℝ := fun k ↦ (σ k : ℝ)
  have hAβ : A *ᵥ β_real = σ_real := by
    ext j
    simp only [Matrix.mulVec, dotProduct, A, obstructionMatrix, Matrix.of_apply, S,
      hσ_eq j, β_real, σ_real]
    rfl
  have hAσ : A *ᵥ σ_real = α := by
    ext j
    have hcomm_symm : ∑ k, (σ (S j k) : ℝ) * α k = ∑ k, α (S j k) * (σ k : ℝ) := by
      rw [← Fintype.sum_bijective (S j)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hS_inj j, rfl⟩)
        (fun k ↦ α (S j k) * (σ k : ℝ))
        (fun k ↦ (σ (S j k) : ℝ) * α k)
        fun k ↦ by rw [hS_invol j k, mul_comm]]
    rw [← hτ_val j, hτ_eq j]
    exact hcomm_symm.symm
  have hAe0 : A *ᵥ Pi.single (0 : Fin (n + 1)) 1 = α := by
    ext j
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change obstructionMatrix g hg_mem hg_bij α j 0 = α j
    have hS0 : S j 0 = j := by
      apply hg_bij.1; apply Subtype.ext
      change g (S j 0) = g j
      rw [hS_apply, hg0, mul_one]
    change α (S j 0) = α j
    rw [hS0]
  have hσ_eq_e0 : σ_real = Pi.single 0 1 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (hAσ.trans hAe0.symm)
  have hβ_zero : ∀ k : Fin (n + 1), β_real k = 0 := by
    let j₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
    have hj₁_ne0 : j₁ ≠ 0 := by simp [j₁, Fin.ext_iff]
    have hrow : ∑ k : Fin (n + 1), A j₁ k * β_real k = 0 := by
      have h1 := congrFun hAβ j₁
      rw [hσ_eq_e0, Pi.single_eq_of_ne hj₁_ne0] at h1
      exact h1
    have hterm0 : ∀ k ∈ Finset.univ, A j₁ k * β_real k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        have hAk : 0 < A j₁ k := hαpos _
        have hβk : 0 ≤ β_real k := (β k).coe_nonneg
        exact mul_nonneg hAk.le hβk).mp hrow
    intro k
    have hk := mul_eq_zero.mp (hterm0 k (Finset.mem_univ k))
    exact hk.resolve_left (hαpos _).ne'
  have hsum0 : ∑ k : Fin (n + 1), β_real k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hβ_zero k
  have hsum1 : ∑ k : Fin (n + 1), β_real k = 1 := by
    simpa [β_real] using congrArg NNReal.toReal hβ1
  linarith

/-- Exact characterization of strict row diagonal dominance of `obstructionMatrix`:
it holds if and only if `1 / 2 < α 0`. -/
theorem isStrictlyRowDiagDominant_obstructionMatrix_iff {G : Type*} [Group G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {n : ℕ} (g : Fin (n + 1) → G) (hg0 : g 0 = 1)
    (hg_mem : ∀ k, g k ∈ H) (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1) :
    (obstructionMatrix g hg_mem hg_bij α).IsStrictlyRowDiagDominant ↔ (1 / 2 : ℝ) < α 0 := by
  let S := subgroupIndexPerm g hg_mem hg_bij
  have hS_apply : ∀ j k, g (S j k) = g j * g k := apply_subgroupIndexPerm g hg_mem hg_bij
  have hS_diag : ∀ j : Fin (n + 1), S j j = 0 := fun j ↦ by
    apply hg_bij.1; apply Subtype.ext
    change g (S j j) = g 0
    rw [hS_apply, ← pow_two, hsq (g j) (hg_mem j), hg0]
  have hS_inj : ∀ j : Fin (n + 1), Function.Injective (S j) := fun j k₁ k₂ hk ↦ by
    have heq : g j * g k₁ = g j * g k₂ := by rw [← hS_apply j k₁, ← hS_apply j k₂, hk]
    exact hg_bij.1 (Subtype.ext (mul_left_cancel heq))
  have hrow_sum : ∀ j : Fin (n + 1),
      (obstructionMatrix g hg_mem hg_bij α).offDiagRowSum j = 1 - α 0 := fun j ↦ by
    rw [Matrix.offDiagRowSum_def]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k ↦ ‖obstructionMatrix g hg_mem hg_bij α j k‖) (Finset.mem_univ j)
    have htot : ∑ k : Fin (n + 1), ‖obstructionMatrix g hg_mem hg_bij α j k‖ = 1 := by
      have hpos_sum : ∑ k : Fin (n + 1), ‖α (S j k)‖ = ∑ k : Fin (n + 1), α (S j k) :=
        Finset.sum_congr rfl fun k _ ↦ Real.norm_of_nonneg (hαpos _).le
      rw [show (∑ k : Fin (n + 1), ‖obstructionMatrix g hg_mem hg_bij α j k‖) =
          ∑ k : Fin (n + 1), ‖α (S j k)‖ from rfl, hpos_sum,
        Fintype.sum_bijective (S j)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hS_inj j, rfl⟩) _ _ fun _ ↦ rfl]
      exact hαsum
    have hdiag : ‖obstructionMatrix g hg_mem hg_bij α j j‖ = α 0 := by
      change ‖α (S j j)‖ = α 0
      rw [hS_diag j, Real.norm_of_nonneg (hαpos 0).le]
    linarith
  simp only [Matrix.isStrictlyRowDiagDominant_iff, hrow_sum]
  constructor
  · intro h
    have h0 := h 0
    have hdiag0 : ‖obstructionMatrix g hg_mem hg_bij α 0 0‖ = α 0 := by
      change ‖α (S 0 0)‖ = α 0
      rw [hS_diag 0, Real.norm_of_nonneg (hαpos 0).le]
    linarith
  · intro hα j
    have hdiagj : ‖obstructionMatrix g hg_mem hg_bij α j j‖ = α 0 := by
      change ‖α (S j j)‖ = α 0
      rw [hS_diag j, Real.norm_of_nonneg (hαpos 0).le]
    linarith

/-- Sharp obstruction threshold: if `1 / 2 < α 0`, then `μ = ∑ k, α k • δ_{g k}` is not von
Neumann regular in `RegularProbabilityMeasure G`. -/
theorem not_isVonNeumannRegularElem_of_one_half_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → G) (hg0 : g 0 = 1) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1)
    (hαhalf : (1 / 2 : ℝ) < α 0) :
    let w : Fin (n + 1) → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
    let hw : ∑ k, w k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
    ¬ IsVonNeumannRegularElem (RegularProbabilityMeasure.finsetSum w hw g) :=
  not_isVonNeumannRegularElem_of_isUnit_obstructionMatrix hsq hn g hg0 hg_mem hg_bij α hαpos hαsum
    (((isStrictlyRowDiagDominant_obstructionMatrix_iff hsq g hg0 hg_mem hg_bij α hαpos
      hαsum).mpr hαhalf).isUnit)

/-- Obstruction threshold `(n : ℝ) / (n + 1) < α 0` for `1 ≤ n`, deduced from
`not_isVonNeumannRegularElem_of_one_half_lt`. -/
theorem not_isVonNeumannRegularElem_of_n_div_succ_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → G) (hg0 : g 0 = 1) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1)
    (hαn : (n : ℝ) / (n + 1 : ℝ) < α 0) :
    let w : Fin (n + 1) → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
    let hw : ∑ k, w k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
    ¬ IsVonNeumannRegularElem (RegularProbabilityMeasure.finsetSum w hw g) := by
  have hle : (1 / 2 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by
    have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact not_isVonNeumannRegularElem_of_one_half_lt hsq hn g hg0 hg_mem hg_bij α hαpos hαsum
    (hle.trans_lt hαn)

/-- Non-regularity in the finite-support submonoid `convDiracSubmonoid G` under
`obstructionMatrix` invertibility. -/
theorem not_isVonNeumannRegularElem_convDiracSubmonoid_of_isUnit_obstructionMatrix
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hsq : ∀ x ∈ H, x ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → G) (hg0 : g 0 = 1) (hg_mem : ∀ k, g k ∈ H)
    (hg_bij : Function.Bijective fun k ↦ (⟨g k, hg_mem k⟩ : H))
    (α : Fin (n + 1) → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1)
    (hunit : IsUnit (obstructionMatrix g hg_mem hg_bij α)) :
    let w : Fin (n + 1) → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
    let hw : ∑ k, w k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
    let μ := RegularProbabilityMeasure.finsetSum w hw g
    ∀ hμ : μ ∈ convDiracSubmonoid G,
      ¬ IsVonNeumannRegularElem (⟨μ, hμ⟩ : convDiracSubmonoid G) := by
  intro w hw μ hμ hreg
  exact not_isVonNeumannRegularElem_of_isUnit_obstructionMatrix hsq hn g hg0 hg_mem hg_bij α
    hαpos hαsum hunit ((isVonNeumannRegularElem_convDiracSubmonoid_iff ⟨μ, hμ⟩).mp hreg)

/-- No group `G` in which `x ^ 2 = 1` for every `x : G` can have cardinality `3`. -/
theorem card_ne_three_of_forall_sq_eq_one {G : Type*} [Group G] [Fintype G]
    (hsq : ∀ x : G, x ^ 2 = 1) : Fintype.card G ≠ 3 := by
  intro hcard
  have h3 : ∃ x : G, x ≠ 1 := by
    by_contra h
    push Not at h
    let _ : Subsingleton G := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have hle1 : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨x, hx⟩ := h3
  have hx_ord : orderOf x = 2 := by
    have hgt1 : 1 < orderOf x := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(orderOf_pos x).ne', mt orderOf_eq_one_iff.mp hx⟩
    have hdvd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (hsq x)
    exact le_antisymm (Nat.le_of_dvd (by norm_num) hdvd2) hgt1
  have hdiv : orderOf x ∣ Fintype.card G := orderOf_dvd_card
  rw [hx_ord, hcard] at hdiv
  norm_num at hdiv

/-- Multiplication table of a `4`-element exponent-2 group enumerated as `![1, g₁, g₂, g₃]`. -/
theorem finFour_mul_table {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 4)
    (hsq : ∀ x : G, x ^ 2 = 1) (g : Fin 4 → G) (hg0 : g 0 = 1) (hg_inj : Function.Injective g) :
    g 1 * g 2 = g 3 ∧ g 2 * g 3 = g 1 ∧ g 1 * g 3 = g 2 := by
  have hg_surj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by simp [hcard]⟩ |>.2
  have h12_ne1 : g 1 * g 2 ≠ g 1 := fun h ↦ by
    have h2 : g 2 = 1 := mul_left_cancel (a := g 1) (h.trans (mul_one (g 1)).symm)
    have : (2 : Fin 4) = 0 := hg_inj (h2.trans hg0.symm)
    simp at this
  have h12_ne2 : g 1 * g 2 ≠ g 2 := fun h ↦ by
    have h1 : g 1 = 1 := mul_right_cancel (b := g 2) (h.trans (one_mul (g 2)).symm)
    have : (1 : Fin 4) = 0 := hg_inj (h1.trans hg0.symm)
    simp at this
  have h12_ne0 : g 1 * g 2 ≠ g 0 := fun h ↦ by
    rw [hg0] at h
    have h12 : g 1 = g 2 := by
      calc g 1 = g 1 * (g 2 * g 2) := by rw [← pow_two, hsq, mul_one]
        _ = (g 1 * g 2) * g 2 := (mul_assoc _ _ _).symm
        _ = g 2 := by rw [h, one_mul]
    have : (1 : Fin 4) = 2 := hg_inj h12
    simp at this
  obtain ⟨k, hk⟩ := hg_surj (g 1 * g 2)
  have hk3 : k = 3 := by
    fin_cases k
    · exact absurd hk.symm h12_ne0
    · exact absurd hk.symm h12_ne1
    · exact absurd hk.symm h12_ne2
    · rfl
  have h12 : g 1 * g 2 = g 3 := hk3 ▸ hk.symm
  have h13 : g 1 * g 3 = g 2 := by
    calc g 1 * g 3 = g 1 * (g 1 * g 2) := by rw [h12]
      _ = g 1 ^ 2 * g 2 := by rw [← mul_assoc, pow_two]
      _ = g 2 := by rw [hsq, one_mul]
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦
    comm_of_subgroup_sq_eq_one (H := ⊤) (fun z _ ↦ hsq z) (Subgroup.mem_top x) (Subgroup.mem_top y)
  have h23 : g 2 * g 3 = g 1 := by
    calc g 2 * g 3 = g 2 * (g 1 * g 2) := by rw [h12]
      _ = g 2 * (g 2 * g 1) := by rw [hcomm (g 1) (g 2)]
      _ = g 2 ^ 2 * g 1 := by rw [← mul_assoc, pow_two]
      _ = g 1 := by rw [hsq, one_mul]
  exact ⟨h12, h23, h13⟩

/-- Explicit `4 × 4` form of `obstructionMatrix` on a `4`-element exponent-2 group. -/
theorem obstructionMatrix_finFour_eq {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 4) (hsq : ∀ x : G, x ^ 2 = 1) (g : Fin 4 → G) (hg0 : g 0 = 1)
    (hg_inj : Function.Injective g) (α : Fin 4 → ℝ) :
    let hg_bij :
        Function.Bijective fun k ↦ (⟨g k, Subgroup.mem_top (g k)⟩ : (⊤ : Subgroup G)) :=
      ⟨fun j k h ↦ hg_inj (congrArg Subtype.val h), fun ⟨y, _⟩ ↦ by
        obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, by simp [hcard]⟩).2 y
        exact ⟨k, Subtype.ext hk⟩⟩
    obstructionMatrix g (fun k ↦ Subgroup.mem_top (g k)) hg_bij α =
      Matrix.of ![![α 0, α 1, α 2, α 3],
                  ![α 1, α 0, α 3, α 2],
                  ![α 2, α 3, α 0, α 1],
                  ![α 3, α 2, α 1, α 0]] := by
  intro hg_bij
  obtain ⟨h12, h23, h13⟩ := finFour_mul_table hcard hsq g hg0 hg_inj
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦
    comm_of_subgroup_sq_eq_one (H := ⊤) (fun z _ ↦ hsq z) (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hS : ∀ j k m : Fin 4, g j * g k = g m →
      subgroupIndexPerm g (fun r ↦ Subgroup.mem_top (g r)) hg_bij j k = m := fun j k m hjk ↦ by
    apply hg_bij.1; apply Subtype.ext
    change g (subgroupIndexPerm g _ hg_bij j k) = g m
    rw [apply_subgroupIndexPerm g _ hg_bij, hjk]
  have hg_sq : ∀ i : Fin 4, g i * g i = g 0 := fun i ↦ by
    rw [← pow_two, hsq, hg0]
  ext j k
  rw [Matrix.of_apply]
  change α (subgroupIndexPerm g (fun r ↦ Subgroup.mem_top (g r)) hg_bij j k) = _
  fin_cases j <;> fin_cases k <;> dsimp
  · rw [hS _ _ 0 (hg_sq _)]
  · rw [hS _ _ 1 (by rw [hg0, one_mul])]
  · rw [hS _ _ 2 (by rw [hg0, one_mul])]
  · rw [hS _ _ 3 (by rw [hg0, one_mul])]
  · rw [hS _ _ 1 (by rw [hg0, mul_one])]
  · rw [hS _ _ 0 (hg_sq _)]
  · rw [hS _ _ 3 h12]
  · rw [hS _ _ 2 h13]
  · rw [hS _ _ 2 (by rw [hg0, mul_one])]; rfl
  · rw [hS _ _ 3 (by rw [hcomm, h12])]; rfl
  · rw [hS _ _ 0 (hg_sq _)]; rfl
  · rw [hS _ _ 1 h23]; rfl
  · rw [hS _ _ 3 (by rw [hg0, mul_one])]; rfl
  · rw [hS _ _ 2 (by rw [hcomm, h13])]; rfl
  · rw [hS _ _ 1 (by rw [hcomm, h23])]; rfl
  · rw [hS _ _ 0 (hg_sq _)]; rfl

/-- On any `4`-element exponent-2 compact Hausdorff group, if `4 / 5 < α 0`, then
`∑ k, α k • δ_{g k}` is not von Neumann regular. -/
theorem not_isVonNeumannRegularElem_finFour_of_four_fifths_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype G]
    (hcard : Fintype.card G = 4) (hsq : ∀ x : G, x ^ 2 = 1)
    (g : Fin 4 → G) (hg0 : g 0 = 1) (hg_inj : Function.Injective g)
    (α : Fin 4 → ℝ) (hαpos : ∀ k, 0 < α k) (hαsum : ∑ k, α k = 1)
    (hα45 : (4 / 5 : ℝ) < α 0) :
    let w : Fin 4 → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
    let hw : ∑ k, w k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
    ¬ IsVonNeumannRegularElem (RegularProbabilityMeasure.finsetSum w hw g) := by
  have hg_bij :
      Function.Bijective fun k ↦ (⟨g k, Subgroup.mem_top (g k)⟩ : (⊤ : Subgroup G)) :=
    ⟨fun j k h ↦ hg_inj (congrArg Subtype.val h), fun ⟨y, _⟩ ↦ by
      obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by simp [hcard]⟩).2 y
      exact ⟨k, Subtype.ext hk⟩⟩
  exact not_isVonNeumannRegularElem_of_one_half_lt (H := ⊤) (fun x _ ↦ hsq x)
    (by decide : 1 ≤ 3) g hg0 (fun k ↦ Subgroup.mem_top (g k)) hg_bij α hαpos hαsum
    (by linarith)

/-- Concrete non-vacuous intended-domain witness on the Klein four-group
`V₄ = Multiplicative (ZMod 2 × ZMod 2)` with distinct positive weights `![51/60, 1/60, 2/60, 6/60]`.
-/
theorem example311_kleinFour_witness :
    let _ : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2 × ZMod 2)) := ⟨rfl⟩
    let g : Fin 4 → Multiplicative (ZMod 2 × ZMod 2) :=
      ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]
    let w : Fin 4 → ℝ≥0 := ![51 / 60, 1 / 60, 2 / 60, 6 / 60]
    let hw : ∑ k, w k = 1 := by
      rw [Fin.sum_univ_four]
      norm_num [w]
    ¬ IsVonNeumannRegularElem (RegularProbabilityMeasure.finsetSum w hw g) := by
  intro _ _ g w hw
  let α : Fin 4 → ℝ := ![51 / 60, 1 / 60, 2 / 60, 6 / 60]
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  have hsq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  have hg_inj : Function.Injective g := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hαpos : ∀ k, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hαsum : ∑ k, α k = 1 := by rw [Fin.sum_univ_four]; norm_num [α]
  have hnot := not_isVonNeumannRegularElem_finFour_of_four_fifths_lt hcard hsq g rfl hg_inj
    α hαpos hαsum (by norm_num [α])
  let w' : Fin 4 → ℝ≥0 := fun k ↦ ⟨α k, (hαpos k).le⟩
  have hw' : ∑ k, w' k = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_sum]; exact hαsum)
  have hμeq : RegularProbabilityMeasure.finsetSum w hw g =
      RegularProbabilityMeasure.finsetSum w' hw' g := by
    refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
    rw [RegularProbabilityMeasure.integral_finsetSum,
      RegularProbabilityMeasure.integral_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change (w k : ℝ) = α k
    fin_cases k <;> norm_num [w, α]
  rwa [hμeq]

end Obstruction

end ErrataAndObstructions

end Papers.arxiv_2204_09478
