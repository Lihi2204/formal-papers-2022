module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.AnnealedIdentities
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tail Integrals, 3D Log-Coordinate Jacobian, and Average Wedges (Theorem 2(i))

This module formalizes the 1D incomplete Gamma tail asymptotic, the 3D log-coordinate and linear
Jacobian reductions for triple Pareto integrals, and the complete Theorem 2(i) analysis in
$\mathbf{G}_n(\alpha, \varepsilon)$ (`0 < α < 1`):

1. **1D incomplete Gamma tail asymptotic (`halfOrderIntegral`)**: exact representation via
   `Real.upperIncompleteGamma (-α / 2) ε` and the limit
   `halfOrderIntegral α ε / ε ^ (α / 2) → -Real.Gamma (-α / 2)` as `ε → 0⁺`.
2. **3D log-coordinate and linear Jacobian reduction**: transformation of triple Pareto integrals
   over `(1, ∞)^3` to log-coordinates `posOctant` and via the linear isomorphism
   `sumPairsMap : (v 0, v 1, v 2) ↦ (v 0 + v 1, v 0 + v 2, v 1 + v 2)` (determinant `-2`) onto the
   triangle-inequality cone `triCone`, together with the complement split `R₀ ∪ R₁ ∪ R₂`.
3. **Theorem 2(i) (`theorem2_i_fixed_n`, `theorem2_i_seq`, `theorem2_i_critical`)**: proof of the
   `v3` `\asymp`-order statements (`=Θ` and `0 < c₁ ≤ liminf ... ≤ limsup ... ≤ C₂`) via the
   sharp exact asymptotics (`theorem2_i_exact_fixed_n`, `theorem2_i_exact_seq`,
   `theorem2_i_exact_critical`) and `wedgeAsympConst α < (Real.Gamma (-α / 2)) ^ 2 / α`
   (the `Θ(ε ^ α)` contribution of `R₀ ∪ R₁` omitted by `(xy, xz, yz)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Triangle asymptotics (Theorem 2(iii)) and the clustering ratio (Remark 3) are formalized in
`Papers.arxiv_2212_08462.TrianglesAsymptotics`; total-triangle concentration (Theorem 2(iv)
Part 1) is in `Papers.arxiv_2212_08462.TrianglesConcentration`; and the single-vertex triangle
analysis (Theorem 2(iv) Part 2) is in `Papers.arxiv_2212_08462.VertexTrianglesDisproof`.

## Source correspondence

- `RevisedversionOct2024.tex`: `\asymp` notation (L273–274) and
  Theorem 2(i) (L381–382, Section 5 `\label{Proof: Th 2}`, L906–964).

## Formalization notes

None; v3 states Theorem 2(i) up to `\asymp`, and we additionally prove the exact asymptotic
constant `wedgeAsympConst α < (Real.Gamma (-α / 2)) ^ 2 / α`.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. 1D Incomplete Gamma Tail Asymptotic -/

/-- The half-order tail integral
`∫ A in Set.Ioi (1 : ℝ), (1 - Real.exp (-(ε * A))) * A ^ (-(α / 2 + 1))`. -/
noncomputable def halfOrderIntegral (α ε : ℝ) : ℝ :=
  ∫ A in Ioi (1 : ℝ), (1 - Real.exp (-(ε * A))) * A ^ (-(α / 2 + 1))

/-- Unfolding lemma for `halfOrderIntegral`. -/
theorem halfOrderIntegral_def (α ε : ℝ) :
    halfOrderIntegral α ε =
      ∫ A in Ioi (1 : ℝ), (1 - Real.exp (-(ε * A))) * A ^ (-(α / 2 + 1)) := by
  rfl

/-- For `0 < α < 1`, `-Real.Gamma (-α / 2)` is strictly positive. -/
theorem neg_gamma_neg_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < -Real.Gamma (-α / 2) := by
  have hG1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hrec : Real.Gamma (1 - α / 2) = (-α / 2) * Real.Gamma (-α / 2) := by
    have h := Real.Gamma_add_one (by linarith : -α / 2 ≠ 0)
    rwa [show -α / 2 + 1 = 1 - α / 2 by ring] at h
  have hprod : 0 < (α / 2) * (-Real.Gamma (-α / 2)) := by
    calc (α / 2) * (-Real.Gamma (-α / 2)) = (-α / 2) * Real.Gamma (-α / 2) := by ring
      _ = Real.Gamma (1 - α / 2) := hrec.symm
      _ > 0 := hG1
  exact pos_of_mul_pos_right hprod (by linarith)

private lemma integral_rpow_half_Ioi_one {α : ℝ} (hα : 0 < α) :
    ∫ A in Ioi (1 : ℝ), A ^ (-(α / 2 + 1)) = 2 / α := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -(α / 2 + 1) < -1) zero_lt_one, Real.one_rpow]
  field_simp [hα.ne']; ring

/-- Exact incomplete Gamma representation of `halfOrderIntegral α ε` for `0 < α` and `0 < ε`. -/
theorem halfOrderIntegral_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    halfOrderIntegral α ε = 2 / α - ε ^ (α / 2) * Real.upperIncompleteGamma (-α / 2) ε := by
  have hint1 : IntegrableOn (fun A : ℝ ↦ A ^ (-(α / 2 + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint2 : IntegrableOn (fun A : ℝ ↦ A ^ (-α / 2 - 1) * Real.exp (-(ε * A))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi hε zero_lt_one
  have hcongr : EqOn (fun A : ℝ ↦ (1 - Real.exp (-(ε * A))) * A ^ (-(α / 2 + 1)))
      (fun A : ℝ ↦ A ^ (-(α / 2 + 1)) - A ^ (-α / 2 - 1) * Real.exp (-(ε * A))) (Ioi 1) := by
    intro A _; rw [show -(α / 2 + 1) = -α / 2 - 1 by ring]; ring
  rw [halfOrderIntegral_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_sub hint1 hint2, integral_rpow_half_Ioi_one hα,
    Real.integral_Ioi_one_rpow_mul_exp_neg_mul (-α / 2) hε, Real.scaledUpperGamma_def,
    show -(-α / 2) = α / 2 by ring]

/-- Recurrence-shifted form of `halfOrderIntegral α ε` suitable for taking `ε → 0⁺`. -/
theorem halfOrderIntegral_eq_add {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    halfOrderIntegral α ε =
      (2 / α) * (1 - Real.exp (-ε)) +
        (2 / α) * ε ^ (α / 2) * Real.upperIncompleteGamma (1 - α / 2) ε := by
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (-α / 2) hε
  rw [show -α / 2 + 1 = 1 - α / 2 by ring] at hrec
  have hpow : ε ^ (α / 2) * ε ^ (-α / 2) = 1 := by
    rw [← Real.rpow_add hε, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
  rw [halfOrderIntegral_eq hα hε, hrec]
  have hmul : (2 / α) * ε ^ (α / 2) *
      ((-α / 2) * Real.upperIncompleteGamma (-α / 2) ε + ε ^ (-α / 2) * Real.exp (-ε)) =
      -(ε ^ (α / 2) * Real.upperIncompleteGamma (-α / 2) ε) +
        (2 / α) * (ε ^ (α / 2) * ε ^ (-α / 2)) * Real.exp (-ε) := by
    field_simp [hα.ne']
  rw [hmul, hpow]
  ring

/-- Small-`ε` asymptotic of `halfOrderIntegral`: for `0 < α < 1`,
`halfOrderIntegral α ε / ε ^ (α / 2) → -Real.Gamma (-α / 2)` as `ε → 0⁺`. -/
theorem tendsto_one_sub_exp_pareto_half_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦ halfOrderIntegral α ε / ε ^ (α / 2))
      (𝓝[>] 0) (𝓝 (-Real.Gamma (-α / 2))) := by
  have heq : (fun ε : ℝ ↦ halfOrderIntegral α ε / ε ^ (α / 2)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (2 / α) * ((1 - Real.exp (-ε)) / ε ^ (α / 2)) +
        (2 / α) * Real.upperIncompleteGamma (1 - α / 2) ε) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpow_ne : ε ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hε (α / 2)).ne'
    rw [halfOrderIntegral_eq_add hα0 hε]; field_simp [hpow_ne]
  refine Tendsto.congr' heq.symm ?_
  have hterm1 : Tendsto (fun ε : ℝ ↦ (2 / α) * ((1 - Real.exp (-ε)) / ε ^ (α / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α / 2)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - α / 2))) :=
      (Real.continuousAt_rpow_const 0 (1 - α / 2)
        (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (by linarith)] at hup
    have hsq : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-ε)) / ε ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -ε ≤ 0)])
          (Real.rpow_pos_of_pos hε (α / 2)).le
      · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hle := div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-ε)] :
          1 - Real.exp (-ε) ≤ ε) (Real.rpow_pos_of_pos hε (α / 2)).le
        refine hle.trans_eq ?_
        calc ε / ε ^ (α / 2) = ε ^ (1 : ℝ) * ε ^ (-(α / 2)) := by
              rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg hε.le]
          _ = ε ^ (1 - α / 2) := by rw [← Real.rpow_add hε, ← sub_eq_add_neg]
    simpa only [mul_zero] using hsq.const_mul (2 / α)
  have hterm2 : Tendsto (fun ε : ℝ ↦ (2 / α) * Real.upperIncompleteGamma (1 - α / 2) ε)
      (𝓝[>] 0) (𝓝 (-Real.Gamma (-α / 2))) := by
    have hlim := (((Real.continuous_upperIncompleteGamma
      (by linarith : 0 < 1 - α / 2)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (2 / α)
    rw [Real.upperIncompleteGamma_zero_right (by linarith : 0 < 1 - α / 2)] at hlim
    have hrec : Real.Gamma (1 - α / 2) = (-α / 2) * Real.Gamma (-α / 2) := by
      have h := Real.Gamma_add_one (by linarith : -α / 2 ≠ 0)
      rwa [show -α / 2 + 1 = 1 - α / 2 by ring] at h
    have hid : (2 / α) * Real.Gamma (1 - α / 2) = -Real.Gamma (-α / 2) := by
      rw [hrec]; field_simp [hα0.ne']
    rwa [hid] at hlim
  simpa only [zero_add] using hterm1.add hterm2

/-! ### 2. 3D Log-Coordinate Transform and Linear Jacobian -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Positive open octant in `Fin 3 → ℝ`. -/
def posOctant : Set (Fin 3 → ℝ) := {v | ∀ i, 0 < v i}

/-- Unfolding lemma for `posOctant`. -/
theorem posOctant_def : posOctant = {v : Fin 3 → ℝ | ∀ i, 0 < v i} := by rfl

/-- Triangle-inequality cone `Ω'`, the bijective image of `posOctant` under `sumPairsMap`. -/
def triCone : Set (Fin 3 → ℝ) :=
  {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 < q 1 + q 2 ∧ q 1 < q 0 + q 2 ∧ q 2 < q 0 + q 1}

/-- Unfolding lemma for `triCone`. -/
theorem triCone_def :
    triCone =
      {q : Fin 3 → ℝ |
        0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 < q 1 + q 2 ∧ q 1 < q 0 + q 2 ∧ q 2 < q 0 + q 1} := by
  rfl

/-- Complement sub-region `R₀ = {q ∈ posOctant | q 1 + q 2 ≤ q 0}`. -/
def coneCompZero : Set (Fin 3 → ℝ) := {q | (∀ i, 0 < q i) ∧ q 1 + q 2 ≤ q 0}

/-- Unfolding lemma for `coneCompZero`. -/
theorem coneCompZero_def : coneCompZero = {q : Fin 3 → ℝ | (∀ i, 0 < q i) ∧ q 1 + q 2 ≤ q 0} := by
  rfl

/-- Complement sub-region `R₁ = {q ∈ posOctant | q 0 + q 2 ≤ q 1}`. -/
def coneCompOne : Set (Fin 3 → ℝ) := {q | (∀ i, 0 < q i) ∧ q 0 + q 2 ≤ q 1}

/-- Unfolding lemma for `coneCompOne`. -/
theorem coneCompOne_def : coneCompOne = {q : Fin 3 → ℝ | (∀ i, 0 < q i) ∧ q 0 + q 2 ≤ q 1} := by
  rfl

/-- Complement sub-region `R₂ = {q ∈ posOctant | q 0 + q 1 ≤ q 2}`. -/
def coneCompTwo : Set (Fin 3 → ℝ) := {q | (∀ i, 0 < q i) ∧ q 0 + q 1 ≤ q 2}

/-- Unfolding lemma for `coneCompTwo`. -/
theorem coneCompTwo_def : coneCompTwo = {q : Fin 3 → ℝ | (∀ i, 0 < q i) ∧ q 0 + q 1 ≤ q 2} := by
  rfl

/-- Linear map `T(v₀, v₁, v₂) = (v₀ + v₁, v₀ + v₂, v₁ + v₂)` corresponding to `(A, B, C) =
(x y, x z, y z)` in log-coordinates. -/
noncomputable def sumPairsMap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0 + v 1, v 0 + v 2, v 1 + v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate evaluation of `sumPairsMap`. -/
@[simp]
lemma sumPairsMap_apply (v : Fin 3 → ℝ) :
    sumPairsMap v = ![v 0 + v 1, v 0 + v 2, v 1 + v 2] := by rfl

private lemma sumPairsMap_eval (v : Fin 3 → ℝ) :
    sumPairsMap v 0 = v 0 + v 1 ∧ sumPairsMap v 1 = v 0 + v 2 ∧
      sumPairsMap v 2 = v 1 + v 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Determinant of `sumPairsMap` equals `-2`. -/
lemma linearMap_det_sumPairsMap : LinearMap.det sumPairsMap = -2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) sumPairsMap, Matrix.det_fin_three]
  simp; norm_num

/-- Preimage of `triCone` under `sumPairsMap` is `posOctant`. -/
lemma sumPairsMap_preimage_triCone : sumPairsMap ⁻¹' triCone = posOctant := by
  ext v
  have ⟨h0, h1, h2⟩ := sumPairsMap_eval v
  simp only [mem_preimage, triCone_def, posOctant_def, mem_ofPred_eq, h0, h1, h2, forall_fin_three]
  exact ⟨fun ⟨_, _, _, ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩⟩

/-- `posOctant` is Borel measurable. -/
lemma measurableSet_posOctant : MeasurableSet posOctant := by
  rw [posOctant_def, show {v : Fin 3 → ℝ | ∀ i, 0 < v i} =
      ⋂ i : Fin 3, (fun v : Fin 3 → ℝ ↦ v i) ⁻¹' Ioi 0 by ext v; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)

/-- `triCone` is Borel measurable. -/
lemma measurableSet_triCone : MeasurableSet triCone := by
  rw [triCone_def]
  have h0 : MeasurableSet {q : Fin 3 → ℝ | 0 < q 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin 3))
  have h1 : MeasurableSet {q : Fin 3 → ℝ | 0 < q 1} :=
    measurableSet_lt measurable_const (measurable_pi_apply (1 : Fin 3))
  have h2 : MeasurableSet {q : Fin 3 → ℝ | 0 < q 2} :=
    measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
  have h012 : MeasurableSet {q : Fin 3 → ℝ | q 0 < q 1 + q 2} :=
    measurableSet_lt (measurable_pi_apply (0 : Fin 3))
      ((measurable_pi_apply (1 : Fin 3)).add (measurable_pi_apply (2 : Fin 3)))
  have h102 : MeasurableSet {q : Fin 3 → ℝ | q 1 < q 0 + q 2} :=
    measurableSet_lt (measurable_pi_apply (1 : Fin 3))
      ((measurable_pi_apply (0 : Fin 3)).add (measurable_pi_apply (2 : Fin 3)))
  have h201 : MeasurableSet {q : Fin 3 → ℝ | q 2 < q 0 + q 1} :=
    measurableSet_lt (measurable_pi_apply (2 : Fin 3))
      ((measurable_pi_apply (0 : Fin 3)).add (measurable_pi_apply (1 : Fin 3)))
  rw [show {q : Fin 3 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 < q 1 + q 2 ∧
      q 1 < q 0 + q 2 ∧ q 2 < q 0 + q 1} =
      ({q | 0 < q 0} ∩ {q | 0 < q 1} ∩ {q | 0 < q 2} ∩ {q | q 0 < q 1 + q 2} ∩
        {q | q 1 < q 0 + q 2} ∩ {q | q 2 < q 0 + q 1}) by ext q; simp [and_assoc]]
  exact ((((h0.inter h1).inter h2).inter h012).inter h102).inter h201

/-- `coneCompZero` is Borel measurable. -/
lemma measurableSet_coneCompZero : MeasurableSet coneCompZero := by
  rw [coneCompZero_def]
  exact measurableSet_posOctant.inter (measurableSet_le
    ((measurable_pi_apply (1 : Fin 3)).add (measurable_pi_apply (2 : Fin 3)))
    (measurable_pi_apply (0 : Fin 3)))

/-- `coneCompOne` is Borel measurable. -/
lemma measurableSet_coneCompOne : MeasurableSet coneCompOne := by
  rw [coneCompOne_def]
  exact measurableSet_posOctant.inter (measurableSet_le
    ((measurable_pi_apply (0 : Fin 3)).add (measurable_pi_apply (2 : Fin 3)))
    (measurable_pi_apply (1 : Fin 3)))

/-- `coneCompTwo` is Borel measurable. -/
lemma measurableSet_coneCompTwo : MeasurableSet coneCompTwo := by
  rw [coneCompTwo_def]
  exact measurableSet_posOctant.inter (measurableSet_le
    ((measurable_pi_apply (0 : Fin 3)).add (measurable_pi_apply (1 : Fin 3)))
    (measurable_pi_apply (2 : Fin 3)))

private lemma posOctant_eq_union :
    posOctant = triCone ∪ (coneCompZero ∪ (coneCompOne ∪ coneCompTwo)) := by
  ext q
  simp only [posOctant_def, triCone_def, coneCompZero_def, coneCompOne_def, coneCompTwo_def,
    mem_union, mem_ofPred_eq, forall_fin_three]
  constructor
  · rintro ⟨hq0, hq1, hq2⟩
    by_cases h0 : q 0 < q 1 + q 2
    · by_cases h1 : q 1 < q 0 + q 2
      · by_cases h2 : q 2 < q 0 + q 1
        · exact Or.inl ⟨hq0, hq1, hq2, h0, h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hq0, hq1, hq2⟩, not_lt.mp h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hq0, hq1, hq2⟩, not_lt.mp h1⟩))
    · exact Or.inr (Or.inl ⟨⟨hq0, hq1, hq2⟩, not_lt.mp h0⟩)
  · rintro (⟨h0, h1, h2, _⟩ | ⟨⟨h0, h1, h2⟩, _⟩ | ⟨⟨h0, h1, h2⟩, _⟩ | ⟨⟨h0, h1, h2⟩, _⟩) <;>
      exact ⟨h0, h1, h2⟩

private lemma triCone_disjoint_comps :
    Disjoint triCone (coneCompZero ∪ (coneCompOne ∪ coneCompTwo)) := by
  rw [Set.disjoint_left, triCone_def, coneCompZero_def, coneCompOne_def, coneCompTwo_def]
  rintro q ⟨_, _, _, h0, h1, h2⟩ (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith

private lemma coneCompZero_disjoint_one_two :
    Disjoint coneCompZero (coneCompOne ∪ coneCompTwo) := by
  rw [Set.disjoint_left, coneCompZero_def, coneCompOne_def, coneCompTwo_def]
  rintro q ⟨hq, h0⟩ (⟨_, h1⟩ | ⟨_, h2⟩) <;> linarith [hq 1, hq 2]

private lemma coneCompOne_disjoint_two : Disjoint coneCompOne coneCompTwo := by
  rw [Set.disjoint_left, coneCompOne_def, coneCompTwo_def]
  rintro q ⟨hq, h1⟩ ⟨_, h2⟩; linarith [hq 0]

/-- Jacobian identity on `posOctant`: for any measurable `g : (Fin 3 → ℝ) → ℝ`,
`∫ v in posOctant, g (sumPairsMap v) = (1 / 2) * ∫ q in triCone, g q`. -/
theorem integral_posOctant_comp_sumPairsMap {g : (Fin 3 → ℝ) → ℝ} (hg : Measurable g) :
    ∫ v in posOctant, g (sumPairsMap v) = (1 / 2 : ℝ) * ∫ q in triCone, g q := by
  have hdet_ne : LinearMap.det sumPairsMap ≠ 0 := by rw [linearMap_det_sumPairsMap]; norm_num
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
  have hmeas_T : Measurable (sumPairsMap : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
    Continuous.measurable (LinearMap.continuous_of_finiteDimensional _)
  have hint := setIntegral_map (μ := (volume : Measure (Fin 3 → ℝ))) measurableSet_triCone
    hg.aestronglyMeasurable hmeas_T.aemeasurable
  rw [sumPairsMap_preimage_triCone] at hint
  rw [← hint, hmap, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    linearMap_det_sumPairsMap, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

/-- Measurability of `t ↦ 1 - exp (-c * t)`. -/
private lemma measurable_one_sub_exp_mul (c : ℝ) :
    Measurable (fun t : ℝ ↦ 1 - Real.exp (-c * t)) := by fun_prop

/-- Norm bound `‖1 - exp (-c * t)‖ ≤ 1` for `0 ≤ c` and `0 ≤ t`. -/
private lemma norm_one_sub_exp_mul_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ‖1 - Real.exp (-c * t)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  linarith [Real.exp_pos (-c * t)]

/-- Log-coordinate substitution on `(1, ∞)`:
`∫ x in Ioi 1, g x = ∫ u in Ioi 0, exp u * g (exp u)`. -/
private lemma integral_Ioi_one_eq_exp_Ioi_zero (g : ℝ → ℝ) :
    ∫ x in Ioi (1 : ℝ), g x = ∫ u in Ioi (0 : ℝ), Real.exp u * g (Real.exp u) := by
  have h := MeasureTheory.integral_comp_exp_Ioi g 0
  rw [Real.exp_zero] at h
  exact h.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ rfl)

private lemma integral_paretoMeasure_one_alpha_log {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(paretoMeasure 1 α) =
      α * ∫ u in Ioi (0 : ℝ), f (Real.exp u) * Real.exp (-α * u) := by
  rw [integral_paretoMeasure_one_alpha_eq hα f, integral_Ioi_one_eq_exp_Ioi_zero,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hexp : Real.exp u * (Real.exp u) ^ (-(α + 1)) = Real.exp (-α * u) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  calc Real.exp u * (f (Real.exp u) * (α * (Real.exp u) ^ (-(α + 1))))
      = α * (f (Real.exp u) * (Real.exp u * (Real.exp u) ^ (-(α + 1)))) := by ring
    _ = α * (f (Real.exp u) * Real.exp (-α * u)) := by rw [hexp]

private lemma ae_paretoProd2 {α : ℝ} (hα : 0 < α) :
    ∀ᵐ q : ℝ × ℝ ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)), 1 ≤ q.1 ∧ 1 ≤ q.2 := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hae₁ := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hae₁ |>.and
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hae₁)

private lemma ae_paretoProd3 {α : ℝ} (hα : 0 < α) :
    ∀ᵐ p : ℝ × ℝ × ℝ
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))),
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).ae
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α) |>.and
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).ae (ae_paretoProd2 hα))

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) :=
  (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hc le_rfl).congr_fun
    (fun u _ ↦ by simp [sub_self, Real.rpow_zero, neg_mul]) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi_of_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ u in Ioi a, Real.exp (-c * u) = Real.exp (-c * a) / c := by
  have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (1 : ℝ) hc ha
  simp only [sub_self, Real.rpow_zero, one_mul,
    Real.upperIncompleteGamma_one_left (mul_nonneg hc.le ha), Real.rpow_neg_one] at h
  have hc' : EqOn (fun u ↦ Real.exp (-c * u)) (fun u ↦ Real.exp (-(c * u))) (Ioi a) :=
    fun u _ ↦ congrArg Real.exp (neg_mul c u)
  rw [setIntegral_congr_fun measurableSet_Ioi hc', h, neg_mul, div_eq_inv_mul]

private lemma measurePreserving_finThreeArrow_volume :
    MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) volume volume := by
  have h := TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)
  rwa [← Measure.volume_eq_prod ℝ ℝ, ← Measure.volume_eq_prod ℝ (ℝ × ℝ)] at h

private lemma posOctant_preimage_finThreeArrow :
    TauCeti.finThreeArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ (Ioi 0 ×ˢ Ioi 0)) = posOctant := by
  ext v; simp [posOctant_def, TauCeti.finThreeArrow_apply, forall_fin_three]

private lemma integrableOn_exp_neg_posOctant {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v : Fin 3 → ℝ ↦ Real.exp (-c * (v 0 + v 1 + v 2))) posOctant := by
  have h1 := integrableOn_exp_neg_mul_Ioi hc
  have h3 : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-c * p.1) * (Real.exp (-c * p.2.1) * Real.exp (-c * p.2.2)))
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict]
    exact h1.mul_prod (h1.mul_prod h1)
  have hmp := measurePreserving_finThreeArrow_volume
  have hemb := (TauCeti.finThreeArrow (β := ℝ)).measurableEmbedding
  rw [← posOctant_preimage_finThreeArrow]
  have hint := (MeasurePreserving.integrableOn_comp_preimage hmp hemb).mpr h3
  refine hint.congr_fun (fun v _ ↦ ?_) ((measurableSet_Ioi.prod
    (measurableSet_Ioi.prod measurableSet_Ioi)).preimage hemb.measurable)
  simp only [Function.comp_apply, TauCeti.finThreeArrow_apply, ← Real.exp_add]
  congr 1; ring

/-- Triple Pareto expectation reduced to log-coordinates on `posOctant` for bounded measurable
functions on `[1, ∞)³`. -/
theorem integral_paretoTriple_eq_log_octant {α : ℝ} (hα : 0 < α)
    {F : ℝ → ℝ → ℝ → ℝ} (hF_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hF_bound : ∃ C : ℝ, ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → ‖F x y z‖ ≤ C) :
    ∫ p : ℝ × ℝ × ℝ, F p.1 p.2.1 p.2.2
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) =
      α ^ 3 * ∫ v in posOctant,
        F (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2)) *
          Real.exp (-α * (v 0 + v 1 + v 2)) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  rcases hF_bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let F' : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ if 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z then F x y z else 0
  have hF'_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2) := by
    refine Measurable.ite ?_ hF_meas measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_snd)))
  have hF'_bound : ∀ x y z : ℝ, ‖F' x y z‖ ≤ C' := fun x y z ↦ by
    dsimp only [F']; split_ifs with h
    · exact (hC x y z h.1 h.2.1 h.2.2).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  have hF'_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) :=
    Integrable.of_bound hF'_meas.aestronglyMeasurable C' (ae_of_all _ fun _ ↦ hF'_bound _ _ _)
  have hae_F : (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) =ᵐ[μ.prod (μ.prod μ)]
      (fun p ↦ F' p.1 p.2.1 p.2.2) :=
    (ae_paretoProd3 hα).mono fun p hp ↦ (ite_eq_left hp).symm
  rw [integral_congr_ae hae_F, integral_prod _ hF'_int]
  have hstep1 : ∀ x : ℝ, (∫ q : ℝ × ℝ, F' x q.1 q.2 ∂(μ.prod μ)) =
      α ^ 2 * ∫ v in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ),
        F' x (Real.exp v) (Real.exp w) * Real.exp (-α * v) * Real.exp (-α * w) := by
    intro x
    have hqx : Integrable (fun q : ℝ × ℝ ↦ F' x q.1 q.2) (μ.prod μ) :=
      Integrable.of_bound
        (hF'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C' (ae_of_all _ fun _ ↦ hF'_bound _ _ _)
    rw [integral_prod _ hqx]
    have hlog_y : ∀ y : ℝ, ∫ z, F' x y z ∂μ =
        α * ∫ w in Ioi (0 : ℝ), F' x y (Real.exp w) * Real.exp (-α * w) :=
      fun y ↦ integral_paretoMeasure_one_alpha_log hα (F' x y)
    simp_rw [hlog_y]
    rw [integral_const_mul, integral_paretoMeasure_one_alpha_log hα (fun y ↦ ∫ w in Ioi 0,
      F' x y (Real.exp w) * Real.exp (-α * w)), ← mul_assoc, ← sq]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  simp_rw [hstep1, integral_const_mul]
  rw [integral_paretoMeasure_one_alpha_log hα (fun x ↦ ∫ v in Ioi 0, ∫ w in Ioi 0,
    F' x (Real.exp v) (Real.exp w) * Real.exp (-α * v) * Real.exp (-α * w)),
    ← mul_assoc, mul_comm (α ^ 2) α, ← pow_succ']
  congr 1
  let Gp : ℝ × ℝ × ℝ → ℝ := fun p ↦
    F (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2) * Real.exp (-α * (p.1 + p.2.1 + p.2.2))
  have hGp_meas : Measurable Gp :=
    (hF_meas.comp ((Real.measurable_exp.comp measurable_fst).prodMk
      ((Real.measurable_exp.comp (measurable_fst.comp measurable_snd)).prodMk
        (Real.measurable_exp.comp (measurable_snd.comp measurable_snd))))).mul (by fun_prop)
  have h1 := integrableOn_exp_neg_mul_Ioi hα
  have hGp_int : IntegrableOn Gp (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ C' * Real.exp (-α * (p.1 + p.2.1 + p.2.2)))
        (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ,
        ← Measure.prod_restrict, ← Measure.prod_restrict]
      exact ((h1.mul_prod (h1.mul_prod h1)).const_mul C').congr
        (Eventually.of_forall fun p ↦ by
          dsimp only; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    refine hdom.mono' hGp_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with p ⟨hp1, hp2, hp3⟩
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right ((hC _ _ _ (Real.one_le_exp hp1.le)
      (Real.one_le_exp hp2.le) (Real.one_le_exp hp3.le)).trans (le_max_left _ _))
      (Real.exp_pos _).le
  have hmp := measurePreserving_finThreeArrow_volume
  have hemb := (TauCeti.finThreeArrow (β := ℝ)).measurableEmbedding
  have hfin3 : (∫ v in posOctant, F (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2)) *
        Real.exp (-α * (v 0 + v 1 + v 2))) = ∫ p in Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0), Gp p := by
    have hcongr : (∫ v in posOctant, F (Real.exp (v 0)) (Real.exp (v 1)) (Real.exp (v 2)) *
          Real.exp (-α * (v 0 + v 1 + v 2))) =
        ∫ v in TauCeti.finThreeArrow ⁻¹' (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)),
          Gp (TauCeti.finThreeArrow v) := by
      rw [posOctant_preimage_finThreeArrow]
      refine setIntegral_congr_fun measurableSet_posOctant fun v _ ↦ ?_
      simp [Gp, TauCeti.finThreeArrow_apply]
    rw [hcongr]
    exact hmp.setIntegral_preimage_emb hemb Gp (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0))
  rw [hfin3]
  have hprod1 : ∫ p in Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0), Gp p =
      ∫ u in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Gp (u, q) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hGp_int
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact setIntegral_prod Gp hGp_int
  rw [hprod1]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hGp_yz : IntegrableOn (fun q : ℝ × ℝ ↦ Gp (u, q)) (Ioi 0 ×ˢ Ioi 0) := by
    have hdom : IntegrableOn (fun q : ℝ × ℝ ↦
        C' * Real.exp (-α * u) * (Real.exp (-α * q.1) * Real.exp (-α * q.2)))
        (Ioi 0 ×ˢ Ioi 0) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (h1.mul_prod h1).const_mul _
    refine hdom.mono'
      (hGp_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -α * (u + q.1 + q.2) = -α * u + (-α * q.1 + -α * q.2) by ring, Real.exp_add,
      Real.exp_add]
    calc ‖F (Real.exp u) (Real.exp q.1) (Real.exp q.2)‖ *
            (Real.exp (-α * u) * (Real.exp (-α * q.1) * Real.exp (-α * q.2)))
        ≤ C' * (Real.exp (-α * u) * (Real.exp (-α * q.1) * Real.exp (-α * q.2))) :=
          mul_le_mul_of_nonneg_right ((hC _ _ _ (Real.one_le_exp hu.le)
            (Real.one_le_exp hq.1.le) (Real.one_le_exp hq.2.le)).trans (le_max_left _ _))
            (by positivity)
      _ = C' * Real.exp (-α * u) * (Real.exp (-α * q.1) * Real.exp (-α * q.2)) := by ring
  have hprod2 : ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Gp (u, q) =
      ∫ v in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), Gp (u, (v, w)) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ] at hGp_yz
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod (fun q : ℝ × ℝ ↦ Gp (u, q)) hGp_yz
  rw [hprod2, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  dsimp only [Gp, F']
  rw [ite_eq_left (⟨Real.one_le_exp hu.le, Real.one_le_exp hv.le, Real.one_le_exp hw.le⟩ :
    1 ≤ Real.exp u ∧ 1 ≤ Real.exp v ∧ 1 ≤ Real.exp w),
    show -α * (u + v + w) = -α * v + (-α * w) + (-α * u) by ring, Real.exp_add, Real.exp_add]
  ring

/-- Master `T`-transform reduction for triple Pareto integrals of `φ₀(xy) φ₁(xz) φ₂(yz)`. -/
theorem integral_paretoTriple_prod_eq_triCone {α : ℝ} (hα : 0 < α)
    {φ₀ φ₁ φ₂ : ℝ → ℝ}
    (hφ₀_meas : Measurable φ₀) (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hφ_bound : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖φ₀ t‖ ≤ C ∧ ‖φ₁ t‖ ≤ C ∧ ‖φ₂ t‖ ≤ C) :
    ∫ p : ℝ × ℝ × ℝ, φ₀ (p.1 * p.2.1) * φ₁ (p.1 * p.2.2) * φ₂ (p.2.1 * p.2.2)
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) =
      (α ^ 3 / 2) * ∫ q in triCone,
        φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
          Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) := by
  rcases hφ_bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hF_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦
      φ₀ (p.1 * p.2.1) * φ₁ (p.1 * p.2.2) * φ₂ (p.2.1 * p.2.2)) :=
    ((hφ₀_meas.comp (measurable_fst.mul (measurable_fst.comp measurable_snd))).mul
      (hφ₁_meas.comp (measurable_fst.mul (measurable_snd.comp measurable_snd)))).mul
      (hφ₂_meas.comp ((measurable_fst.comp measurable_snd).mul
        (measurable_snd.comp measurable_snd)))
  have hF_bound : ∃ B : ℝ, ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      ‖φ₀ (x * y) * φ₁ (x * z) * φ₂ (y * z)‖ ≤ B := by
    refine ⟨C' ^ 3, fun x y z hx hy hz ↦ ?_⟩
    rw [norm_mul, norm_mul]
    have h0 := (hC _ (one_le_mul_of_one_le_of_one_le hx hy)).1.trans (le_max_left C 0)
    have h1 := (hC _ (one_le_mul_of_one_le_of_one_le hx hz)).2.1.trans (le_max_left C 0)
    have h2 := (hC _ (one_le_mul_of_one_le_of_one_le hy hz)).2.2.trans (le_max_left C 0)
    calc ‖φ₀ (x * y)‖ * ‖φ₁ (x * z)‖ * ‖φ₂ (y * z)‖
        ≤ C' * C' * C' := mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) (le_max_right C 0))
          h2 (norm_nonneg _) (mul_nonneg (le_max_right C 0) (le_max_right C 0))
      _ = C' ^ 3 := by ring
  rw [integral_paretoTriple_eq_log_octant hα hF_meas hF_bound]
  let g : (Fin 3 → ℝ) → ℝ := fun q ↦
    φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
      Real.exp (-(α / 2) * (q 0 + q 1 + q 2))
  have hg_meas : Measurable g :=
    (((hφ₀_meas.comp ((measurable_pi_apply 0).exp)).mul
      (hφ₁_meas.comp ((measurable_pi_apply 1).exp))).mul
      (hφ₂_meas.comp ((measurable_pi_apply 2).exp))).mul (by fun_prop)
  have hcomp : ∫ v in posOctant,
        φ₀ (Real.exp (v 0) * Real.exp (v 1)) * φ₁ (Real.exp (v 0) * Real.exp (v 2)) *
          φ₂ (Real.exp (v 1) * Real.exp (v 2)) * Real.exp (-α * (v 0 + v 1 + v 2)) =
      ∫ v in posOctant, g (sumPairsMap v) := by
    refine setIntegral_congr_fun measurableSet_posOctant fun v _ ↦ ?_
    have ⟨h0, h1, h2⟩ := sumPairsMap_eval v
    have hexp : Real.exp (-α * (v 0 + v 1 + v 2)) =
        Real.exp (-(α / 2) * ((v 0 + v 1) + (v 0 + v 2) + (v 1 + v 2))) := by
      congr 1; ring
    dsimp only [g]
    rw [h0, h1, h2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hexp]
  rw [hcomp, integral_posOctant_comp_sumPairsMap hg_meas]
  ring

/-- Integrability over `posOctant` for `φ₀(e^{q₀}) φ₁(e^{q₁}) φ₂(e^{q₂}) e^{-(α/2)(q₀+q₁+q₂)}`. -/
lemma integrableOn_prod_exp_half_posOctant {α : ℝ} (hα : 0 < α)
    {φ₀ φ₁ φ₂ : ℝ → ℝ}
    (hφ₀_meas : Measurable φ₀) (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hφ_bound : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖φ₀ t‖ ≤ C ∧ ‖φ₁ t‖ ≤ C ∧ ‖φ₂ t‖ ≤ C) :
    IntegrableOn (fun q : Fin 3 → ℝ ↦
      φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
        Real.exp (-(α / 2) * (q 0 + q 1 + q 2))) posOctant := by
  rcases hφ_bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hmeas : Measurable (fun q : Fin 3 → ℝ ↦
      φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
        Real.exp (-(α / 2) * (q 0 + q 1 + q 2))) :=
    (((hφ₀_meas.comp ((measurable_pi_apply 0).exp)).mul
      (hφ₁_meas.comp ((measurable_pi_apply 1).exp))).mul
      (hφ₂_meas.comp ((measurable_pi_apply 2).exp))).mul (by fun_prop)
  have hdom := (integrableOn_exp_neg_posOctant (half_pos hα)).const_mul (C' ^ 3)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_posOctant] with q hq
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have b0 := (hC _ (Real.one_le_exp (hq 0).le)).1.trans (le_max_left C 0)
  have b1 := (hC _ (Real.one_le_exp (hq 1).le)).2.1.trans (le_max_left C 0)
  have b2 := (hC _ (Real.one_le_exp (hq 2).le)).2.2.trans (le_max_left C 0)
  have b012 : ‖φ₀ (Real.exp (q 0))‖ * ‖φ₁ (Real.exp (q 1))‖ * ‖φ₂ (Real.exp (q 2))‖ ≤ C' ^ 3 :=
    (mul_le_mul (mul_le_mul b0 b1 (norm_nonneg _) (le_max_right C 0))
      b2 (norm_nonneg _) (mul_nonneg (le_max_right C 0) (le_max_right C 0))).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right b012 (Real.exp_pos _).le

/-- Product factorization of the `posOctant` integral back into three `(1, ∞)` integrals. -/
lemma integral_posOctant_prod_eq {α : ℝ} {φ₀ φ₁ φ₂ : ℝ → ℝ} :
    ∫ q in posOctant,
        φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
          Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) =
      (∫ A in Ioi (1 : ℝ), φ₀ A * A ^ (-(α / 2 + 1))) *
      (∫ B in Ioi (1 : ℝ), φ₁ B * B ^ (-(α / 2 + 1))) *
      (∫ C in Ioi (1 : ℝ), φ₂ C * C ^ (-(α / 2 + 1))) := by
  have hmp := measurePreserving_finThreeArrow_volume
  have hemb := (TauCeti.finThreeArrow (β := ℝ)).measurableEmbedding
  let hp : ℝ × ℝ × ℝ → ℝ := fun p ↦
    (φ₀ (Real.exp p.1) * Real.exp (-(α / 2) * p.1)) *
    ((φ₁ (Real.exp p.2.1) * Real.exp (-(α / 2) * p.2.1)) *
      (φ₂ (Real.exp p.2.2) * Real.exp (-(α / 2) * p.2.2)))
  have heq : ∫ q in posOctant,
        φ₀ (Real.exp (q 0)) * φ₁ (Real.exp (q 1)) * φ₂ (Real.exp (q 2)) *
          Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) =
      ∫ q in TauCeti.finThreeArrow ⁻¹' (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)),
        hp (TauCeti.finThreeArrow q) := by
    rw [posOctant_preimage_finThreeArrow]
    refine setIntegral_congr_fun measurableSet_posOctant fun q _ ↦ ?_
    simp only [hp, TauCeti.finThreeArrow_apply,
      show -(α / 2) * (q 0 + q 1 + q 2) = -(α / 2) * q 0 + (-(α / 2) * q 1 + -(α / 2) * q 2) by
        ring, Real.exp_add]
    ring
  rw [heq, hmp.setIntegral_preimage_emb hemb hp (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)),
    Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod_mul
      (fun x ↦ φ₀ (Real.exp x) * Real.exp (-(α / 2) * x))
      (fun q : ℝ × ℝ ↦ (φ₁ (Real.exp q.1) * Real.exp (-(α / 2) * q.1)) *
        (φ₂ (Real.exp q.2) * Real.exp (-(α / 2) * q.2))),
    Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul
      (fun y ↦ φ₁ (Real.exp y) * Real.exp (-(α / 2) * y))
      (fun z ↦ φ₂ (Real.exp z) * Real.exp (-(α / 2) * z))]
  have h1d : ∀ φ : ℝ → ℝ, (∫ u in Ioi (0 : ℝ), φ (Real.exp u) * Real.exp (-(α / 2) * u)) =
      ∫ A in Ioi (1 : ℝ), φ A * A ^ (-(α / 2 + 1)) := by
    intro φ; rw [integral_Ioi_one_eq_exp_Ioi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Real.exp u * (Real.exp u) ^ (-(α / 2 + 1)) = Real.exp (-(α / 2) * u) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    calc φ (Real.exp u) * Real.exp (-(α / 2) * u)
        = φ (Real.exp u) * (Real.exp u * (Real.exp u) ^ (-(α / 2 + 1))) := by rw [hexp]
      _ = Real.exp u * (φ (Real.exp u) * (Real.exp u) ^ (-(α / 2 + 1))) := by ring
  rw [h1d φ₀, h1d φ₁, h1d φ₂, ← mul_assoc]

/-- Complement split of `triCone` inside `posOctant` into `coneCompZero ∪ coneCompOne ∪
coneCompTwo`. -/
lemma integral_triCone_split {g : (Fin 3 → ℝ) → ℝ} (hg : IntegrableOn g posOctant) :
    ∫ q in triCone, g q =
      (∫ q in posOctant, g q) -
        ((∫ q in coneCompZero, g q) + (∫ q in coneCompOne, g q) + (∫ q in coneCompTwo, g q)) := by
  have h012 : IntegrableOn g (coneCompZero ∪ (coneCompOne ∪ coneCompTwo)) :=
    hg.mono_set (by rw [posOctant_eq_union]; exact subset_union_right)
  have h12 : IntegrableOn g (coneCompOne ∪ coneCompTwo) := h012.mono_set subset_union_right
  have htri : IntegrableOn g triCone :=
    hg.mono_set (by rw [posOctant_eq_union]; exact subset_union_left)
  have hu1 := setIntegral_union triCone_disjoint_comps
    (measurableSet_coneCompZero.union (measurableSet_coneCompOne.union measurableSet_coneCompTwo))
    htri h012
  have hu2 := setIntegral_union coneCompZero_disjoint_one_two
    (measurableSet_coneCompOne.union measurableSet_coneCompTwo)
    (h012.mono_set subset_union_left) h12
  have hu3 := setIntegral_union coneCompOne_disjoint_two measurableSet_coneCompTwo
    (h12.mono_set subset_union_left) (h12.mono_set subset_union_right)
  rw [← posOctant_eq_union] at hu1
  linarith

/-- Fubini factorization over `{q : Fin 3 → ℝ | a < q 1 ∧ 0 < q 2 ∧ q 1 + q 2 ≤ q 0}`. -/
lemma integral_wedgeRegion_factor {α a : ℝ} (hα0 : 0 < α) (ha : 0 ≤ a)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hb : ∀ u : ℝ, 0 < u → ‖f₁ u‖ ≤ 1 ∧ ‖f₂ u‖ ≤ 1) :
    ∫ q in {q : Fin 3 → ℝ | a < q 1 ∧ 0 < q 2 ∧ q 1 + q 2 ≤ q 0},
        f₁ (q 1) * f₂ (q 2) * Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) =
      (2 / α) * (∫ y in Ioi a, f₁ y * Real.exp (-α * y)) *
        (∫ z in Ioi (0 : ℝ), f₂ z * Real.exp (-α * z)) := by
  let S : Set (Fin 3 → ℝ) := {q | a < q 1 ∧ 0 < q 2 ∧ q 1 + q 2 ≤ q 0}
  let S' : Set (ℝ × ℝ × ℝ) := {p | a < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1 + p.2.2 ≤ p.1}
  have hS'_meas : MeasurableSet S' :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le ((measurable_fst.comp measurable_snd).add
          (measurable_snd.comp measurable_snd)) measurable_fst))
  have hS_sub : S ⊆ posOctant := fun q ⟨hq1, hq2, hq0⟩ ↦
    forall_fin_three.mpr ⟨by linarith, ha.trans_lt hq1, hq2⟩
  have hmp := measurePreserving_finThreeArrow_volume
  have hemb := (TauCeti.finThreeArrow (β := ℝ)).measurableEmbedding
  have hpre : TauCeti.finThreeArrow ⁻¹' S' = S := by
    ext q; simp [S, S', TauCeti.finThreeArrow_apply]
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦
    f₁ p.2.1 * f₂ p.2.2 * Real.exp (-(α / 2) * (p.1 + p.2.1 + p.2.2))
  have hS_meas : MeasurableSet S := hpre ▸ hS'_meas.preimage hemb.measurable
  have hS_int : IntegrableOn (fun q : Fin 3 → ℝ ↦ F (TauCeti.finThreeArrow q)) S := by
    have hdom := (integrableOn_exp_neg_posOctant (half_pos hα0)).mono_set hS_sub
    have hF_meas : Measurable F :=
      ((hf₁.comp (measurable_fst.comp measurable_snd)).mul
        (hf₂.comp (measurable_snd.comp measurable_snd))).mul (by fun_prop)
    have hmeas : Measurable (fun q : Fin 3 → ℝ ↦ F (TauCeti.finThreeArrow q)) :=
      hF_meas.comp hemb.measurable
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with q hq
    have hqpos := hS_sub hq
    rw [TauCeti.finThreeArrow_apply, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have b12 : ‖f₁ (q 1)‖ * ‖f₂ (q 2)‖ ≤ 1 :=
      (mul_le_mul (hb (q 1) (hqpos 1)).1 (hb (q 2) (hqpos 2)).2
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_right b12 (Real.exp_pos _).le).trans_eq (one_mul _)
  have hF_int : Integrable (S'.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ (ℝ × ℝ), integrable_indicator_iff hS'_meas]
    exact (MeasurePreserving.integrableOn_comp_preimage hmp hemb).mp (hpre ▸ hS_int)
  have hpre_int : ∫ q in S, f₁ (q 1) * f₂ (q 2) * Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) =
      ∫ p in S', F p := by
    have hcongr : ∫ q in S, f₁ (q 1) * f₂ (q 2) * Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) =
        ∫ q in TauCeti.finThreeArrow ⁻¹' S', F (TauCeti.finThreeArrow q) := by
      rw [hpre]
      refine setIntegral_congr_fun hS_meas fun q _ ↦ ?_
      simp [F, TauCeti.finThreeArrow_apply]
    rw [hcongr]
    exact hmp.setIntegral_preimage_emb hemb F S'
  rw [hpre_int, ← integral_indicator hS'_meas, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    integral_prod_symm _ hF_int]
  have hinner : ∀ yz : ℝ × ℝ, (∫ x : ℝ, S'.indicator F (x, yz)) =
      if a < yz.1 ∧ 0 < yz.2 then
        (2 / α) * ((f₁ yz.1 * Real.exp (-α * yz.1)) * (f₂ yz.2 * Real.exp (-α * yz.2)))
      else 0 := by
    intro yz; by_cases hyz : a < yz.1 ∧ 0 < yz.2
    · rw [ite_eq_left hyz]
      have hind : (fun x : ℝ ↦ S'.indicator F (x, yz)) =
          (Ici (yz.1 + yz.2)).indicator (fun x : ℝ ↦ F (x, yz)) := by
        ext x; by_cases hx : yz.1 + yz.2 ≤ x <;> simp [S', hyz.1, hyz.2, hx]
      rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hfact : ∫ x in Ioi (yz.1 + yz.2), F (x, yz) =
          (∫ x in Ioi (yz.1 + yz.2), Real.exp (-(α / 2) * x)) *
            (f₁ yz.1 * f₂ yz.2 * Real.exp (-(α / 2) * (yz.1 + yz.2))) := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        dsimp only [F]
        rw [show -(α / 2) * (x + yz.1 + yz.2) = -(α / 2) * x + -(α / 2) * (yz.1 + yz.2) by ring,
          Real.exp_add]; ring
      rw [hfact, integral_exp_neg_mul_Ioi_of_nonneg (half_pos hα0) (by linarith [hyz.1, hyz.2])]
      have he : Real.exp (-(α / 2) * (yz.1 + yz.2)) * Real.exp (-(α / 2) * (yz.1 + yz.2)) =
          Real.exp (-α * yz.1) * Real.exp (-α * yz.2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(α / 2) * (yz.1 + yz.2)) / (α / 2) *
            (f₁ yz.1 * f₂ yz.2 * Real.exp (-(α / 2) * (yz.1 + yz.2)))
          = (2 / α) * (Real.exp (-(α / 2) * (yz.1 + yz.2)) *
              Real.exp (-(α / 2) * (yz.1 + yz.2))) * (f₁ yz.1 * f₂ yz.2) := by ring
        _ = (2 / α) * ((f₁ yz.1 * Real.exp (-α * yz.1)) * (f₂ yz.2 * Real.exp (-α * yz.2))) := by
            rw [he]; ring
    · rw [ite_eq_right hyz,
        show (fun x : ℝ ↦ S'.indicator F (x, yz)) = fun _ ↦ 0 from
          funext fun x ↦ indicator_of_notMem
            (fun (h : a < yz.1 ∧ 0 < yz.2 ∧ yz.1 + yz.2 ≤ x) ↦ hyz ⟨h.1, h.2.1⟩) _,
        integral_zero]
  simp_rw [hinner]
  have hset : (fun yz : ℝ × ℝ ↦ if a < yz.1 ∧ 0 < yz.2 then
        (2 / α) * ((f₁ yz.1 * Real.exp (-α * yz.1)) * (f₂ yz.2 * Real.exp (-α * yz.2))) else 0) =
      (Ioi a ×ˢ Ioi (0 : ℝ)).indicator (fun yz : ℝ × ℝ ↦
        (2 / α) * ((f₁ yz.1 * Real.exp (-α * yz.1)) * (f₂ yz.2 * Real.exp (-α * yz.2)))) := by
    ext yz; simp [indicator_apply, mem_prod, mem_Ioi]
  rw [hset, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), integral_const_mul,
    Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul
      (fun y ↦ f₁ y * Real.exp (-α * y)) (fun z ↦ f₂ z * Real.exp (-α * z)), mul_assoc]

/-! ### 3. Theorem 2(i) — Average Number of Wedges -/

/-- Exact asymptotic constant for `E[W_n(i)]`:
`wedgeAsympConst α = ∫ s in Ioi 0, s^(α - 1) * (∫ t in Ioi s, (1 - exp (-t)) t^(-(α+1)))^2`. -/
noncomputable def wedgeAsympConst (α : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (α - 1) *
    (∫ t in Ioi s, (1 - Real.exp (-t)) * t ^ (-(α + 1))) ^ 2

/-- Unfolding lemma for `wedgeAsympConst`. -/
theorem wedgeAsympConst_def (α : ℝ) :
    wedgeAsympConst α =
      ∫ s in Ioi (0 : ℝ), s ^ (α - 1) *
        (∫ t in Ioi s, (1 - Real.exp (-t)) * t ^ (-(α + 1))) ^ 2 := by
  rfl

private noncomputable def wedgeKernel (α s : ℝ) : ℝ :=
  ∫ t in Ioi s, (1 - Real.exp (-t)) * t ^ (-(α + 1))

private noncomputable def wedgeOuterIntegrand (α s : ℝ) : ℝ :=
  s ^ (α - 1) * (wedgeKernel α s) ^ 2

private lemma integrableOn_wedgeKernel_integrand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) := by fun_prop
  have h01 : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (Real.rpow_nonneg ht0.le _))]
    calc (1 - Real.exp (-t)) * t ^ (-(α + 1))
        ≤ t * t ^ (-(α + 1)) := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (-t)]) (Real.rpow_nonneg ht0.le _)
      _ = t ^ (1 : ℝ) * t ^ (-(α + 1)) := by rw [Real.rpow_one]
      _ = t ^ (-α) := by rw [← Real.rpow_add ht0]; congr 1; ring
  have h1inf : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) zero_lt_one).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (Real.rpow_nonneg ht0.le _))]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-t)])
      (Real.rpow_nonneg ht0.le _)).trans_eq (one_mul _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

private lemma wedgeKernel_nonneg {α s : ℝ} (hs : 0 ≤ s) : 0 ≤ wedgeKernel α s := by
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : s < t) ↦ ?_
  have ht0 : 0 ≤ t := hs.trans ht.le
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.rpow_nonneg ht0 _)

private lemma wedgeKernel_antitone_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AntitoneOn (wedgeKernel α) (Ici 0) := by
  intro s₁ hs₁ _ _ h12
  refine setIntegral_mono_set ((integrableOn_wedgeKernel_integrand hα0 hα1).mono_set
    (Ioi_subset_Ioi hs₁)) ?_ (Eventually.of_forall (Ioi_subset_Ioi h12))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : s₁ < t)
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs₁.trans_lt ht])))
    (Real.rpow_nonneg (hs₁.trans_lt ht).le _)

private lemma wedgeKernel_pos {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    0 < wedgeKernel α s := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    ((integrableOn_wedgeKernel_integrand hα0 hα1).mono_set (Ioi_subset_Ioi hs.le))).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : s < t)
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.trans ht])))
      (Real.rpow_nonneg (hs.trans ht).le _)
  · have hsup : Function.support (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) ∩ Ioi s =
        Ioi s := by
      ext t; simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro ht; exact mul_ne_zero (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr
        (by linarith [hs.trans ht])).ne') (Real.rpow_pos_of_pos (hs.trans ht) _).ne'
    rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top

private lemma wedgeKernel_le_of_pos {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    wedgeKernel α s ≤ s ^ (-α) / α := by
  have hle : wedgeKernel α s ≤ ∫ t in Ioi s, t ^ (-(α + 1)) := by
    refine setIntegral_mono_on
      ((integrableOn_wedgeKernel_integrand hα0 hα1).mono_set (Ioi_subset_Ioi hs.le))
      (integrableOn_Ioi_rpow_of_lt (by linarith) hs) measurableSet_Ioi fun t ht ↦ ?_
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-t)])
      (Real.rpow_nonneg (hs.trans ht).le _)).trans_eq (one_mul _)
  refine hle.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) hs, show -(α + 1) + 1 = -α by ring]
  field_simp [hα0.ne']

private lemma aestronglyMeasurable_wedgeOuterIntegrand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AEStronglyMeasurable (wedgeOuterIntegrand α) (volume.restrict (Ioi (0 : ℝ))) := by
  let g : ℝ → ℝ := fun s ↦ if 0 ≤ s then wedgeKernel α s else wedgeKernel α 0
  have hg_anti : Antitone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with hb ha ha
    · exact wedgeKernel_antitone_on hα0 hα1 ha hb hab
    · exact wedgeKernel_antitone_on hα0 hα1 le_rfl hb hb
    · exact absurd (ha.trans hab) hb
    · exact le_rfl
  have hmeas : Measurable (fun s : ℝ ↦ s ^ (α - 1) * (g s) ^ 2) :=
    (measurable_id.pow_const _).mul (hg_anti.measurable.pow_const 2)
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  simp only [wedgeOuterIntegrand, g, ite_eq_left hs.le]

private lemma integrableOn_wedgeOuterIntegrand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (wedgeOuterIntegrand α) (Ioi 0) := by
  let M : ℝ := wedgeKernel α 0
  have hmeas := aestronglyMeasurable_wedgeOuterIntegrand hα0 hα1
  have h01 : IntegrableOn (wedgeOuterIntegrand α) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ M ^ 2 * s ^ (α - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul _
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [wedgeOuterIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _))]
    have hle := wedgeKernel_antitone_on hα0 hα1 le_rfl hs.1.le hs.1.le
    calc s ^ (α - 1) * (wedgeKernel α s) ^ 2 ≤ s ^ (α - 1) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wedgeKernel_nonneg hs.1.le) hle 2)
            (Real.rpow_nonneg hs.1.le _)
      _ = M ^ 2 * s ^ (α - 1) := mul_comm _ _
  have h1inf : IntegrableOn (wedgeOuterIntegrand α) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (1 / α ^ 2) * s ^ (-(α + 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    dsimp only [wedgeOuterIntegrand]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (sq_nonneg _))]
    have hle := wedgeKernel_le_of_pos hα0 hα1 hs0
    calc s ^ (α - 1) * (wedgeKernel α s) ^ 2 ≤ s ^ (α - 1) * (s ^ (-α) / α) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wedgeKernel_nonneg hs0.le) hle 2)
            (Real.rpow_nonneg hs0.le _)
      _ = (1 / α ^ 2) * (s ^ (α - 1) * (s ^ (-α)) ^ 2) := by ring
      _ = (1 / α ^ 2) * s ^ (-(α + 1)) := by
          congr 1; rw [← Real.rpow_mul_natCast hs0.le, ← Real.rpow_add hs0]; congr 1; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

/-- Positivity of `wedgeAsympConst α` for `0 < α < 1`. -/
theorem wedgeAsympConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < wedgeAsympConst α := by
  rw [wedgeAsympConst_def]
  change 0 < ∫ s in Ioi (0 : ℝ), wedgeOuterIntegrand α s
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_wedgeOuterIntegrand hα0 hα1)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)
  · have hsup : Function.support (wedgeOuterIntegrand α) ∩ Ioi 0 = Ioi 0 := by
      ext s; simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hs; exact mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (pow_ne_zero 2 (wedgeKernel_pos hα0 hα1 hs).ne')
    rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Triple Pareto wedge integrand integral `I₂(ε)`. -/
noncomputable def wedgePairIntegral (α ε : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ × ℝ, edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2
    ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α)))

/-- Unfolding lemma for `wedgePairIntegral`. -/
theorem wedgePairIntegral_def (α ε : ℝ) :
    wedgePairIntegral α ε =
      ∫ p : ℝ × ℝ × ℝ, edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  rfl

private lemma wedgePairIntegral_eq_scaled {α ε : ℝ} (hα0 : 0 < α) (hε : 0 < ε) :
    wedgePairIntegral α ε = α ^ 3 * ε ^ α * ∫ s in Ioi ε, wedgeOuterIntegrand α s := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let F' : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    if 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z then edgeConnProb ε x y * edgeConnProb ε x z else 0
  have hF'_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2) := by
    refine Measurable.ite ?_ (by simp only [edgeConnProb_apply]; fun_prop) measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_snd)))
  have hF'_bound : ∀ x y z : ℝ, ‖F' x y z‖ ≤ 1 := fun x y z ↦ by
    dsimp only [F']; split_ifs with h
    · have h01 := edgeConnProb_nonneg hε.le (zero_le_one.trans h.1) (zero_le_one.trans h.2.1)
      have h02 := edgeConnProb_nonneg hε.le (zero_le_one.trans h.1) (zero_le_one.trans h.2.2)
      rw [Real.norm_of_nonneg (mul_nonneg h01 h02)]
      exact (mul_le_mul (edgeConnProb_le_one ε x y) (edgeConnProb_le_one ε x z) h02
        zero_le_one).trans_eq (one_mul 1)
    · rw [norm_zero]; exact zero_le_one
  have hF'_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ F' p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) :=
    Integrable.of_bound hF'_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ hF'_bound _ _ _)
  rw [wedgePairIntegral_def, integral_congr_ae ((ae_paretoProd3 hα0).mono fun p hp ↦
    (ite_eq_left hp).symm), integral_prod _ hF'_int]
  have hinner : ∀ x : ℝ, (∫ q : ℝ × ℝ, F' x q.1 q.2 ∂(μ.prod μ)) =
      if 1 ≤ x then α ^ 2 * (∫ y in Ioi (1 : ℝ),
        (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) ^ 2 else 0 := by
    intro x; by_cases hx : 1 ≤ x
    · rw [ite_eq_left hx, integral_congr_ae ((ae_paretoProd2 hα0).mono fun q hq ↦
        show F' x q.1 q.2 = edgeConnProb ε x q.1 * edgeConnProb ε x q.2 from
          ite_eq_left ⟨hx, hq.1, hq.2⟩),
        integral_prod_mul (edgeConnProb ε x) (edgeConnProb ε x), ← sq,
        integral_paretoMeasure_one_alpha_eq hα0]
      have hmul : (∫ y in Ioi (1 : ℝ), edgeConnProb ε x y * (α * y ^ (-(α + 1)))) =
          α * ∫ y in Ioi (1 : ℝ), (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          simp only [edgeConnProb_apply]; ring
      rw [hmul, mul_pow]
    · rw [ite_eq_right hx]; simp [F', hx]
  simp_rw [hinner]
  rw [integral_paretoMeasure_one_alpha_eq hα0]
  have hpull : (∫ x in Ioi (1 : ℝ),
        (if 1 ≤ x then α ^ 2 * (∫ y in Ioi (1 : ℝ),
          (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) ^ 2 else 0) *
          (α * x ^ (-(α + 1)))) =
      α ^ 3 * ∫ x in Ioi (1 : ℝ), x ^ (-(α + 1)) *
        (∫ y in Ioi (1 : ℝ), (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ by
      rw [ite_eq_left hx.le]; ring
  rw [hpull]
  have hinner_sub : ∀ x : ℝ, 1 < x →
      (∫ y in Ioi (1 : ℝ), (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) =
        (ε * x) ^ α * wedgeKernel α (ε * x) := by
    intro x hx; have hex : 0 < ε * x := mul_pos hε (zero_lt_one.trans hx)
    have hcongr : (∫ y in Ioi (1 : ℝ), (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) =
        ∫ y in Ioi (1 : ℝ), (ε * x) ^ (α + 1) *
          ((1 - Real.exp (-((ε * x) * y))) * ((ε * x) * y) ^ (-(α + 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
      rw [Real.mul_rpow hex.le (zero_lt_one.trans hy).le]
      have hpow : (ε * x) ^ (α + 1) * (ε * x) ^ (-(α + 1)) = 1 := by
        rw [← Real.rpow_add hex, add_neg_cancel, Real.rpow_zero]
      calc (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))
          = ((ε * x) ^ (α + 1) * (ε * x) ^ (-(α + 1))) *
              ((1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) := by rw [hpow, one_mul]
        _ = (ε * x) ^ (α + 1) * ((1 - Real.exp (-((ε * x) * y))) *
              ((ε * x) ^ (-(α + 1)) * y ^ (-(α + 1)))) := by ring
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-(α + 1))) 1 hex,
      mul_one, smul_eq_mul, ← mul_assoc]
    congr 1; rw [← Real.rpow_neg_one, mul_comm ((ε * x) ^ (α + 1)) _, ← Real.rpow_add hex]
    congr 1; ring
  have houter_congr : (∫ x in Ioi (1 : ℝ), x ^ (-(α + 1)) *
        (∫ y in Ioi (1 : ℝ), (1 - Real.exp (-(ε * x * y))) * y ^ (-(α + 1))) ^ 2) =
      ∫ x in Ioi (1 : ℝ), ε ^ (α + 1) * wedgeOuterIntegrand α (ε * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hex : 0 < ε * x := mul_pos hε hx0
    rw [hinner_sub x hx, mul_pow, ← Real.rpow_mul_natCast hex.le,
      show α * ((2 : ℕ) : ℝ) = 2 * α by ring, Real.mul_rpow hε.le hx0.le]
    have hpow_x : x ^ (-(α + 1)) * x ^ (2 * α) = x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hpow_eps : ε ^ (2 * α) * x ^ (α - 1) = ε ^ (α + 1) * (ε * x) ^ (α - 1) := by
      rw [Real.mul_rpow hε.le hx0.le, ← mul_assoc, ← Real.rpow_add hε]; congr 1; congr 1; ring
    dsimp only [wedgeOuterIntegrand]
    calc x ^ (-(α + 1)) * (ε ^ (2 * α) * x ^ (2 * α) * (wedgeKernel α (ε * x)) ^ 2)
        = (ε ^ (2 * α) * (x ^ (-(α + 1)) * x ^ (2 * α))) * (wedgeKernel α (ε * x)) ^ 2 := by ring
      _ = ε ^ (α + 1) * ((ε * x) ^ (α - 1) * (wedgeKernel α (ε * x)) ^ 2) := by
          rw [hpow_x, hpow_eps]; ring
  rw [houter_congr, integral_const_mul, integral_comp_mul_left_Ioi (wedgeOuterIntegrand α) 1 hε,
    mul_one, smul_eq_mul]
  have hpow_fin : ε ^ (α + 1) * ε⁻¹ = ε ^ α := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hε, add_neg_cancel_right]
  calc α ^ 3 * (ε ^ (α + 1) * (ε⁻¹ * ∫ s in Ioi ε, wedgeOuterIntegrand α s))
      = α ^ 3 * (ε ^ (α + 1) * ε⁻¹) * ∫ s in Ioi ε, wedgeOuterIntegrand α s := by ring
    _ = α ^ 3 * ε ^ α * ∫ s in Ioi ε, wedgeOuterIntegrand α s := by rw [hpow_fin]

/-- Normalized small-`ε` limit of `wedgePairIntegral`:
`wedgePairIntegral α ε / (α ^ 3 * ε ^ α) → wedgeAsympConst α` as `ε → 0⁺`. -/
lemma tendsto_wedgePairIntegral_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦ wedgePairIntegral α ε / (α ^ 3 * ε ^ α))
      (𝓝[>] 0) (𝓝 (wedgeAsympConst α)) := by
  have heq : (fun ε : ℝ ↦ wedgePairIntegral α ε / (α ^ 3 * ε ^ α)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ), if ε < s then wedgeOuterIntegrand α s else 0) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden_ne : α ^ 3 * ε ^ α ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hα0.ne') (Real.rpow_pos_of_pos hε α).ne'
    rw [wedgePairIntegral_eq_scaled hα0 hε, mul_div_cancel_left₀ _ hden_ne]
    have hset_eq : (∫ s in Ioi ε, wedgeOuterIntegrand α s) =
        ∫ s in Ioi (0 : ℝ), (Ioi ε).indicator (wedgeOuterIntegrand α) s := by
      rw [setIntegral_indicator measurableSet_Ioi,
        show Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε by exact inter_eq_right.mpr (Ioi_subset_Ioi hε.le)]
    rw [hset_eq]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [indicator_apply, mem_Ioi]
  refine Tendsto.congr' heq.symm ?_
  rw [wedgeAsympConst_def]
  change Tendsto (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ),
      if ε < s then wedgeOuterIntegrand α s else 0)
    (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), wedgeOuterIntegrand α s))
  have hmeas_w := aestronglyMeasurable_wedgeOuterIntegrand hα0 hα1
  refine tendsto_integral_filter_of_dominated_convergence (wedgeOuterIntegrand α)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) (Eventually.of_forall fun _ ↦ ?_)
    (integrableOn_wedgeOuterIntegrand hα0 hα1) ?_
  · refine ((AEStronglyMeasurable.indicator hmeas_w (measurableSet_Ioi (a := ε))).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    simp [indicator_apply, mem_Ioi]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hnn : 0 ≤ wedgeOuterIntegrand α s := mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)
    split_ifs
    · rw [Real.norm_of_nonneg hnn]
    · rw [norm_zero]; exact hnn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε; rw [ite_eq_left hε.2]

private lemma integral_coneCompZero_lower_bound {α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (1 - Real.exp (-1)) ^ 2 * (2 / α ^ 3) * ε ^ α ≤
      ∫ q in coneCompZero,
        (1 - Real.exp (-ε * Real.exp (q 0))) * (1 - Real.exp (-ε * Real.exp (q 1))) *
          Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) := by
  let g₂ : (Fin 3 → ℝ) → ℝ := fun q ↦
    (1 - Real.exp (-ε * Real.exp (q 0))) * (1 - Real.exp (-ε * Real.exp (q 1))) *
      Real.exp (-(α / 2) * (q 0 + q 1 + q 2))
  let a : ℝ := Real.log (1 / ε)
  have ha_pos : 0 < a := Real.log_pos (one_lt_one_div hε0 hε1)
  let S₀ : Set (Fin 3 → ℝ) := {q | a < q 1 ∧ 0 < q 2 ∧ q 1 + q 2 ≤ q 0}
  have hS₀_sub : S₀ ⊆ coneCompZero := by
    rintro q ⟨hq1, hq2, hq0⟩
    refine ⟨forall_fin_three.mpr ⟨by linarith, ha_pos.trans hq1, hq2⟩, hq0⟩
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
        (measurableSet_le ((measurable_pi_apply (1 : Fin 3)).add (measurable_pi_apply (2 : Fin 3)))
          (measurable_pi_apply 0)))
  have hφ_b : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖1 - Real.exp (-ε * t)‖ ≤ C ∧ ‖1 - Real.exp (-ε * t)‖ ≤ C ∧ ‖(1 : ℝ)‖ ≤ C :=
    ⟨1, fun t ht ↦ ⟨norm_one_sub_exp_mul_le hε0.le (zero_le_one.trans ht),
      norm_one_sub_exp_mul_le hε0.le (zero_le_one.trans ht), norm_one.le⟩⟩
  have hg₂_int : IntegrableOn g₂ coneCompZero := by
    have hsub : coneCompZero ⊆ posOctant := fun _ hq ↦ hq.1
    exact ((integrableOn_prod_exp_half_posOctant hα0 (measurable_one_sub_exp_mul ε)
      (measurable_one_sub_exp_mul ε) measurable_const hφ_b).mono_set hsub).congr_fun
      (fun _ _ ↦ by ring) measurableSet_coneCompZero
  have hnn : ∀ q ∈ coneCompZero, 0 ≤ g₂ q := fun q _ ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [Real.exp_pos (q 0)])))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (q 1)]))))
      (Real.exp_pos _).le
  let c : ℝ := (1 - Real.exp (-1)) ^ 2
  have hpt_le : ∀ q ∈ S₀, c * Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) ≤ g₂ q := by
    intro q ⟨hq1, _, hq0⟩
    have hq0_log : a < q 0 := by linarith
    have he1 : 1 ≤ ε * Real.exp (q 1) := by
      have h1 : 1 / ε < Real.exp (q 1) := by
        simpa only [a, Real.exp_log (one_div_pos.mpr hε0)] using Real.exp_strictMono hq1
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε0.ne']
        _ ≤ ε * Real.exp (q 1) := mul_le_mul_of_nonneg_left h1.le hε0.le
    have he0 : 1 ≤ ε * Real.exp (q 0) := by
      have h1 : 1 / ε < Real.exp (q 0) := by
        simpa only [a, Real.exp_log (one_div_pos.mpr hε0)] using Real.exp_strictMono hq0_log
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε0.ne']
        _ ≤ ε * Real.exp (q 0) := mul_le_mul_of_nonneg_left h1.le hε0.le
    have hb0 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-ε * Real.exp (q 0)) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -ε * Real.exp (q 0) ≤ -1)]
    have hb1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-ε * Real.exp (q 1)) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -ε * Real.exp (q 1) ≤ -1)]
    have hb_nn : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hmul := mul_le_mul hb0 hb1 hb_nn (hb_nn.trans hb0)
    rw [← sq] at hmul
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hexp_int : IntegrableOn (fun q : Fin 3 → ℝ ↦
      Real.exp (-(α / 2) * (q 0 + q 1 + q 2))) S₀ :=
    (integrableOn_exp_neg_posOctant (half_pos hα0)).mono_set (fun q hq ↦ (hS₀_sub hq).1)
  have hS₀_lower : c * ∫ q in S₀, Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) ≤ ∫ q in S₀, g₂ q := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hexp_int.const_mul c) (hg₂_int.mono_set hS₀_sub) hS₀_meas hpt_le
  have hfac := integral_wedgeRegion_factor hα0 ha_pos.le (f₁ := fun _ ↦ (1 : ℝ))
    (f₂ := fun _ ↦ (1 : ℝ)) measurable_const measurable_const (fun _ _ ↦ ⟨norm_one.le, norm_one.le⟩)
  simp only [one_mul, integral_exp_neg_mul_Ioi_of_nonneg hα0 ha_pos.le,
    integral_exp_neg_mul_Ioi_of_nonneg hα0 le_rfl, mul_zero, Real.exp_zero] at hfac
  have heval : ∫ q in S₀, Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) = (2 / α ^ 3) * ε ^ α := by
    have hexp_a : Real.exp (-α * a) = ε ^ α := by
      dsimp only [a]
      rw [mul_comm (-α), Real.exp_mul, Real.exp_log (one_div_pos.mpr hε0), one_div,
        Real.inv_rpow hε0.le, Real.rpow_neg hε0.le, inv_inv]
    rw [hfac, hexp_a]; field_simp [hα0.ne']
  calc (1 - Real.exp (-1)) ^ 2 * (2 / α ^ 3) * ε ^ α
      = c * ((2 / α ^ 3) * ε ^ α) := by ring
    _ = c * ∫ q in S₀, Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) := by rw [heval]
    _ ≤ ∫ q in S₀, g₂ q := hS₀_lower
    _ ≤ ∫ q in coneCompZero, g₂ q := setIntegral_mono_set hg₂_int
          (ae_restrict_of_forall_mem measurableSet_coneCompZero hnn) (Eventually.of_forall hS₀_sub)

/-- Strict asymptotic constant gap: for every `0 < α < 1`,
`wedgeAsympConst α < (Real.Gamma (-α / 2)) ^ 2 / α`. -/
theorem wedgeAsympConst_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    wedgeAsympConst α < (Real.Gamma (-α / 2)) ^ 2 / α := by
  have hupp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      wedgePairIntegral α ε / ε ^ α ≤
        α ^ 2 * (halfOrderIntegral α ε / ε ^ (α / 2)) ^ 2 - (1 - Real.exp (-1)) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-ε * t)
    have hφ_meas : Measurable φ := measurable_one_sub_exp_mul ε
    have hφ_b : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖φ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖(1 : ℝ)‖ ≤ C :=
      ⟨1, fun t ht ↦ ⟨norm_one_sub_exp_mul_le hε0.le (zero_le_one.trans ht),
        norm_one_sub_exp_mul_le hε0.le (zero_le_one.trans ht), norm_one.le⟩⟩
    have htriple : wedgePairIntegral α ε =
        (α ^ 3 / 2) * ∫ q in triCone,
          (1 - Real.exp (-ε * Real.exp (q 0))) * (1 - Real.exp (-ε * Real.exp (q 1))) *
            Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) := by
      have heq_f : (fun p : ℝ × ℝ × ℝ ↦ edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2) =
          (fun p : ℝ × ℝ × ℝ ↦ φ (p.1 * p.2.1) * φ (p.1 * p.2.2) * (1 : ℝ)) := by
        ext p; simp only [edgeConnProb_apply, φ, mul_one]; ring_nf
      rw [wedgePairIntegral_def, heq_f,
        integral_paretoTriple_prod_eq_triCone hα0 hφ_meas hφ_meas measurable_const hφ_b]
      congr 1; exact setIntegral_congr_fun measurableSet_triCone fun q _ ↦ by simp [φ]
    let g₂ : (Fin 3 → ℝ) → ℝ := fun q ↦
      (1 - Real.exp (-ε * Real.exp (q 0))) * (1 - Real.exp (-ε * Real.exp (q 1))) *
        Real.exp (-(α / 2) * (q 0 + q 1 + q 2))
    have hg₂_int : IntegrableOn g₂ posOctant :=
      (integrableOn_prod_exp_half_posOctant hα0 hφ_meas hφ_meas measurable_const hφ_b).congr_fun
        (fun q _ ↦ by simp [g₂, φ]) measurableSet_posOctant
    have hsplit := integral_triCone_split hg₂_int
    have hg₂_nonneg : ∀ q ∈ posOctant, 0 ≤ g₂ q := fun q _ ↦
      mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (q 0)])))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (q 1)]))))
        (Real.exp_pos _).le
    have hR1_nn : 0 ≤ ∫ q in coneCompOne, g₂ q :=
      setIntegral_nonneg measurableSet_coneCompOne fun q hq ↦ hg₂_nonneg q hq.1
    have hR2_nn : 0 ≤ ∫ q in coneCompTwo, g₂ q :=
      setIntegral_nonneg measurableSet_coneCompTwo fun q hq ↦ hg₂_nonneg q hq.1
    have hpos_eval : ∫ q in posOctant, g₂ q = (2 / α) * (halfOrderIntegral α ε) ^ 2 := by
      have heq_p : ∫ q in posOctant, g₂ q =
          ∫ q in posOctant, φ (Real.exp (q 0)) * φ (Real.exp (q 1)) * (1 : ℝ) *
            Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) :=
        setIntegral_congr_fun measurableSet_posOctant fun q _ ↦ by simp [g₂, φ]
      rw [heq_p, integral_posOctant_prod_eq (φ₀ := φ) (φ₁ := φ) (φ₂ := fun _ ↦ (1 : ℝ))]
      have h1 : (∫ A in Ioi (1 : ℝ), φ A * A ^ (-(α / 2 + 1))) = halfOrderIntegral α ε := by
        rw [halfOrderIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [φ]
      rw [h1, show (∫ C in Ioi (1 : ℝ), (1 : ℝ) * C ^ (-(α / 2 + 1))) = 2 / α by
        simpa only [one_mul] using integral_rpow_half_Ioi_one hα0]
      ring
    have hR₀ := integral_coneCompZero_lower_bound hα0 hε0 hε1
    have htri_le : ∫ q in triCone, g₂ q ≤
        (2 / α) * (halfOrderIntegral α ε) ^ 2 - (1 - Real.exp (-1)) ^ 2 * (2 / α ^ 3) * ε ^ α := by
      linarith
    have hle_I₂ : wedgePairIntegral α ε ≤
        α ^ 2 * (halfOrderIntegral α ε) ^ 2 - (1 - Real.exp (-1)) ^ 2 * ε ^ α := by
      calc wedgePairIntegral α ε = (α ^ 3 / 2) * ∫ q in triCone, g₂ q := htriple
        _ ≤ (α ^ 3 / 2) * ((2 / α) * (halfOrderIntegral α ε) ^ 2 -
              (1 - Real.exp (-1)) ^ 2 * (2 / α ^ 3) * ε ^ α) :=
            mul_le_mul_of_nonneg_left htri_le (by positivity)
        _ = α ^ 2 * (halfOrderIntegral α ε) ^ 2 - (1 - Real.exp (-1)) ^ 2 * ε ^ α := by
            field_simp [hα0.ne']
    have hpow_eps : (ε ^ (α / 2)) ^ 2 = ε ^ α := by
      rw [← Real.rpow_mul_natCast hε0.le]; congr 1; ring
    have hpow_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε0 α
    calc wedgePairIntegral α ε / ε ^ α
        ≤ (α ^ 2 * (halfOrderIntegral α ε) ^ 2 - (1 - Real.exp (-1)) ^ 2 * ε ^ α) / ε ^ α :=
          div_le_div_of_nonneg_right hle_I₂ hpow_pos.le
      _ = α ^ 2 * (halfOrderIntegral α ε / ε ^ (α / 2)) ^ 2 - (1 - Real.exp (-1)) ^ 2 := by
          rw [sub_div, mul_div_cancel_right₀ _ hpow_pos.ne', div_pow, hpow_eps, mul_div_assoc]
  have hlim_L : Tendsto (fun ε : ℝ ↦ wedgePairIntegral α ε / ε ^ α)
      (𝓝[>] 0) (𝓝 (α ^ 3 * wedgeAsympConst α)) := by
    refine ((tendsto_wedgePairIntegral_div hα0 hα1).const_mul (α ^ 3)).congr fun ε ↦ ?_
    field_simp [hα0.ne']
  have hlim_R : Tendsto (fun ε : ℝ ↦
        α ^ 2 * (halfOrderIntegral α ε / ε ^ (α / 2)) ^ 2 - (1 - Real.exp (-1)) ^ 2)
      (𝓝[>] 0) (𝓝 (α ^ 2 * (Real.Gamma (-α / 2)) ^ 2 - (1 - Real.exp (-1)) ^ 2)) := by
    simpa only [neg_sq] using (((tendsto_one_sub_exp_pareto_half_div hα0 hα1).pow 2).const_mul
      (α ^ 2)).sub_const ((1 - Real.exp (-1)) ^ 2)
  have hgap : 0 < (1 - Real.exp (-1)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hlim_ineq := le_of_tendsto_of_tendsto hlim_L hlim_R hupp
  have hstrict : α ^ 3 * wedgeAsympConst α < α ^ 2 * (Real.Gamma (-α / 2)) ^ 2 := by linarith
  calc wedgeAsympConst α = α ^ 3 * wedgeAsympConst α / α ^ 3 := by field_simp [hα0.ne']
    _ < α ^ 2 * (Real.Gamma (-α / 2)) ^ 2 / α ^ 3 :=
        div_lt_div_of_pos_right hstrict (pow_pos hα0 3)
    _ = (Real.Gamma (-α / 2)) ^ 2 / α := by field_simp [hα0.ne']

/-- Scaling identity `((n : ℝ) ^ (-1 / α)) ^ α = (n : ℝ)⁻¹` for `0 < α`. -/
private lemma rpow_neg_inv_mul_eq {α : ℝ} (hα : 0 < α) {n : ℕ} :
    ((n : ℝ) ^ (-1 / α)) ^ α = (n : ℝ)⁻¹ := by
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show (-1 / α) * α = -1 by field_simp [hα.ne'],
    Real.rpow_neg_one]

/-- The critical scaling sequence `ε_n = n ^ (-1 / α)` tends to `0`. -/
private lemma tendsto_crit_eps_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / α)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [neg_div]

/-- Asymptotic `(n - 1) * (n - 2) / n ^ 2 → 1`. -/
private lemma tendsto_sub_one_mul_sub_two_div_sq :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) =ᶠ[atTop]
      (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; field_simp [hn0]
  refine Tendsto.congr' heq.symm ?_
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul
    (tendsto_const_nhds (x := (1 : ℝ)).sub (h0.const_mul 2))

/-- Sharp asymptotic of `E[W_n(i)]` for fixed `n ≥ 3` as `ε → 0⁺`. -/
theorem theorem2_i_exact_fixed_n {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : Fin n) :
    (fun ε : ℝ ↦ ∫ G, vertexWedges G i ∂(inhomogeneousGraphMeasure n α ε)) ~[𝓝[>] 0]
      (fun ε : ℝ ↦ ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / 2 * α ^ 3 * wedgeAsympConst α * ε ^ α) := by
  have hW_pos := wedgeAsympConst_pos hα0 hα1
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hn1 hn2) two_ne_zero)
      (pow_ne_zero 3 hα0.ne')) hW_pos.ne') (Real.rpow_pos_of_pos hε α).ne'
  have heq : (fun ε : ℝ ↦
      (∫ G, vertexWedges G i ∂(inhomogeneousGraphMeasure n α ε)) /
        (((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / 2 * α ^ 3 * wedgeAsympConst α * ε ^ α)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (wedgePairIntegral α ε / (α ^ 3 * ε ^ α)) / wedgeAsympConst α) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [integral_inhomogeneousGraphMeasure_vertexWedges hα0 hε.le i, ← wedgePairIntegral_def]
    have hpow_ne : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε α).ne'
    field_simp [hn1, hn2, hα0.ne', hW_pos.ne', hpow_ne]
  refine Tendsto.congr' heq.symm ?_
  simpa [div_self hW_pos.ne'] using (tendsto_wedgePairIntegral_div hα0 hα1).div_const
    (wedgeAsympConst α)

/-- Sharp asymptotic of `E[W_n(i_n)]` for any positive sequence `ε n → 0`. -/
theorem theorem2_i_exact_seq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexWedges G (i n hn) ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / 2 * α ^ 3 * wedgeAsympConst α * (ε n) ^ α) := by
  have hW_pos := wedgeAsympConst_pos hα0 hα1
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hn_ne) two_ne_zero)
      (pow_ne_zero 3 hα0.ne')) hW_pos.ne') (Real.rpow_pos_of_pos hεn α).ne'
  have hI₂_lim := (tendsto_wedgePairIntegral_div hα0 hα1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _
      hε_tendsto hε_pos)
  have hlim : Tendsto (fun n : ℕ ↦
      (((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        ((wedgePairIntegral α (ε n) / (α ^ 3 * (ε n) ^ α)) / wedgeAsympConst α))
      atTop (𝓝 (1 * (wedgeAsympConst α / wedgeAsympConst α))) :=
    tendsto_sub_one_mul_sub_two_div_sq.mul (hI₂_lim.div_const (wedgeAsympConst α))
  rw [div_self hW_pos.ne', one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (ε n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hεn α).ne'
  dsimp only [Pi.div_apply]
  rw [dite_eq_left (by omega : 0 < n),
    integral_inhomogeneousGraphMeasure_vertexWedges hα0 hεn.le (i n (by omega)),
    ← wedgePairIntegral_def]
  field_simp [hn_ne, hα0.ne', hW_pos.ne', hpow_ne]

/-- Sharp asymptotic of `E[W_n(i_n)]` at the critical scaling `ε_n = n ^ (-1 / α)`. -/
theorem theorem2_i_exact_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) ~[atTop]
      (fun n : ℕ ↦ α ^ 3 / 2 * wedgeAsympConst α * (n : ℝ)) := by
  have hseq := theorem2_i_exact_seq hα0 hα1 (ε := fun n : ℕ ↦ (n : ℝ) ^ (-1 / α))
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (tendsto_crit_eps_zero hα0) i
  refine hseq.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rpow_neg_inv_mul_eq hα0]; field_simp [hne]

private lemma isTheta_and_asymp_of_const_mul_eqv {β : Type*} {l : Filter β} [l.NeBot]
    {f g : β → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ᶠ x in l, g x ≠ 0)
    (h : f ~[l] fun x ↦ L * g x) :
    f =Θ[l] g ∧ ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ c₁ ≤ Filter.liminf (fun x ↦ f x / g x) l ∧
      Filter.liminf (fun x ↦ f x / g x) l ≤ Filter.limsup (fun x ↦ f x / g x) l ∧
      Filter.limsup (fun x ↦ f x / g x) l ≤ C₂ := by
  refine ⟨(Asymptotics.isTheta_const_mul_right hL.ne').mp h.isTheta, ?_⟩
  have h1 := (isEquivalent_iff_tendsto_one (hg.mono fun x hx ↦ mul_ne_zero hL.ne' hx)).mp h
  have hlim : Tendsto (fun x ↦ f x / g x) l (𝓝 L) := by
    have hmul : Tendsto (fun x ↦ f x / g x) l (𝓝 (L * 1)) := (h1.const_mul L).congr'
      (hg.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field_simp [hL.ne', hx])
    rwa [mul_one] at hmul
  exact ⟨L, L, hL, hL, hlim.liminf_eq.ge, by rw [hlim.liminf_eq, hlim.limsup_eq],
    hlim.limsup_eq.le⟩

/-- Exact-order (`=Θ` and positive `liminf` and `limsup` ratio bounds) expected single-vertex
wedge count for fixed `n ≥ 3` as `ε → 0⁺`: `E[W_n(i)] ≍ ε ^ α * n ^ 2`. -/
theorem theorem2_i_fixed_n {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : Fin n) :
    (fun ε : ℝ ↦ ∫ G, vertexWedges G i ∂(inhomogeneousGraphMeasure n α ε)) =Θ[𝓝[>] 0]
        (fun ε : ℝ ↦ ε ^ α * (n : ℝ) ^ 2) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun ε : ℝ ↦ (∫ G, vertexWedges G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ α * (n : ℝ) ^ 2)) (𝓝[>] 0) ∧
        Filter.liminf (fun ε : ℝ ↦ (∫ G, vertexWedges G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ α * (n : ℝ) ^ 2)) (𝓝[>] 0) ≤
        Filter.limsup (fun ε : ℝ ↦ (∫ G, vertexWedges G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ α * (n : ℝ) ^ 2)) (𝓝[>] 0) ∧
        Filter.limsup (fun ε : ℝ ↦ (∫ G, vertexWedges G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ α * (n : ℝ) ^ 2)) (𝓝[>] 0) ≤ C₂ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : ℝ := ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) * α ^ 3 * wedgeAsympConst α
  have hL : 0 < L := by
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW := wedgeAsympConst_pos hα0 hα1; positivity
  exact isTheta_and_asymp_of_const_mul_eqv hL
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      mul_ne_zero (Real.rpow_pos_of_pos hε α).ne' (pow_ne_zero 2 hn_ne))
    ((theorem2_i_exact_fixed_n hn hα0 hα1 i).congr_right (Eventually.of_forall fun ε ↦ by
      dsimp only [L]; field_simp [hn_ne]))

/-- Exact-order (`=Θ` and positive `liminf` and `limsup` ratio bounds) expected single-vertex
wedge count for any positive sequence `ε n → 0`: `E[W_n(i_n)] ≍ (ε n) ^ α * n ^ 2`. -/
theorem theorem2_i_seq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexWedges G (i n hn) ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) =Θ[atTop]
        (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ) ^ 2) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) / ((ε n) ^ α * (n : ℝ) ^ 2)) atTop ∧
        Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) / ((ε n) ^ α * (n : ℝ) ^ 2)) atTop ≤
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) / ((ε n) ^ α * (n : ℝ) ^ 2)) atTop ∧
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) / ((ε n) ^ α * (n : ℝ) ^ 2)) atTop ≤
          C₂ := by
  let L : ℝ := α ^ 3 / 2 * wedgeAsympConst α
  have hL : 0 < L := by have hW := wedgeAsympConst_pos hα0 hα1; positivity
  refine isTheta_and_asymp_of_const_mul_eqv hL ?_
    ((theorem2_i_exact_seq hα0 hα1 hε_pos hε_tendsto i).congr_right
      (Eventually.of_forall fun n ↦ by dsimp only [L]; ring))
  filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
  exact mul_ne_zero (Real.rpow_pos_of_pos hεn α).ne'
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))

/-- Exact-order (`=Θ` and positive `liminf` and `limsup` ratio bounds) expected single-vertex
wedge count at the critical scaling `ε_n = n ^ (-1 / α)`: `E[W_n(i_n)] ≍ n`. -/
theorem theorem2_i_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
        ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ)) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) / (n : ℝ)) atTop ∧
        Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) / (n : ℝ)) atTop ≤
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) / (n : ℝ)) atTop ∧
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexWedges G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) / (n : ℝ)) atTop ≤
          C₂ := by
  let L : ℝ := α ^ 3 / 2 * wedgeAsympConst α
  have hL : 0 < L := by have hW := wedgeAsympConst_pos hα0 hα1; positivity
  refine isTheta_and_asymp_of_const_mul_eqv hL ?_
    (theorem2_i_exact_critical hα0 hα1 i)
  filter_upwards [eventually_ge_atTop 1] with n hn; exact Nat.cast_ne_zero.mpr (by omega)

/-- Exact finite-`n` annealed expectation of `totalWedges G`. -/
theorem integral_inhomogeneousGraphMeasure_totalWedges {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε) =
      ((n : ℝ) * ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ)) / 2 * wedgePairIntegral α ε := by
  simp_rw [totalWedges_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
  simp_rw [integral_inhomogeneousGraphMeasure_vertexWedges hα hε]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← wedgePairIntegral_def]; ring

end Papers.arxiv_2212_08462
