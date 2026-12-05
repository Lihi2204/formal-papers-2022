module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03977.LargeNAsymptotics
public import Papers.arxiv_2201_03977.SpiderMoments

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Switching Examples and Discrete-Continuous Comparisons (`arXiv:2201.03977v1`, Sections 5.1–5.2)

This module formalizes the five explicit ray-switching stochastic matrices and their stationary
ray probability distributions on `Fin d`, instantiating the stationary Ornstein--Uhlenbeck spider
joint density `spiderJointDensity` on each mechanism, together with the quantitative and asymptotic
discrete-continuous comparisons between the critical multi-type Ehrenfest stationary distribution
`stationaryProb 1 N` and the scaled zero-drift spider density and moments as $N \to \infty$.

## Main declarations

* `Papers.arxiv_2201_03977.uniformSwitchMatrix`, `Papers.arxiv_2201_03977.uniformRayDist`,
  `Papers.arxiv_2201_03977.offDiagSwitchMatrix`, `Papers.arxiv_2201_03977.cyclicSwitchMatrix`:
  uniform, uniform off-diagonal, and clockwise cyclic ray-switching matrices on `Fin d` sharing the
  uniform stationary distribution `uniformRayDist d`, with uniqueness for `uniformSwitchMatrix` and
  `IsSpiderDiffusionDensity` instantiations.
* `Papers.arxiv_2201_03977.absorbingSwitchMatrix`, `Papers.arxiv_2201_03977.absorbingRayDist`,
  `Papers.arxiv_2201_03977.eq_absorbingRayDist_of_isStationaryMeasure`:
  sequential ray-switching matrix with absorbing boundary ray $d - 1$ and unique stationary
  point-mass distribution `absorbingRayDist d`.
* `Papers.arxiv_2201_03977.randomWalkSwitchMatrix`,
  `Papers.arxiv_2201_03977.randomWalkStatLast`, `Papers.arxiv_2201_03977.randomWalkRayDist`,
  `Papers.arxiv_2201_03977.symmRandomWalkRayDist`:
  reflecting adjacent random-walk switching matrix on `Fin d` and its closed-form stationary ray
  distributions in both the asymmetric ($p \ne 1 / 2$) and symmetric ($p = 1 / 2$) regimes.
* `Papers.arxiv_2201_03977.spiderMarginalDensity_zero_scaled`,
  `Papers.arxiv_2201_03977.stationaryProb_one_isEquivalent_spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.spiderDiscreteRelDiff`,
  `Papers.arxiv_2201_03977.tendsto_spiderDiscreteRelDiff_atTop`,
  `Papers.arxiv_2201_03977.statMean_eq_one_isEquivalent_spiderMean`,
  `Papers.arxiv_2201_03977.statVar_eq_one_isEquivalent_spiderVar`:
  exact scaled zero-drift spider density and moment formulas, pointwise asymptotic equivalence
  $\rho(k) \sim w(k\epsilon)\epsilon$, vanishing relative error $\Delta(k) \to 0$, and mean and
  variance equivalences $\mathbb{E}[\mathcal{N}] \sim \mathbb{E}[X / \epsilon]$ and
  $\mathrm{Var}[\mathcal{N}] \sim \mathrm{Var}[X / \epsilon]$ as $N \to \infty$.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 5.1,
Example 5.1 (lines 1765–1905) and Subsection 5.2 (, lines 1908–1999):

* Example 5.1, Case 1 (lines 1771–1775, 1814–1815): `uniformSwitchMatrix`, `uniformRayDist`,
  `isStochasticMatrix_uniformSwitchMatrix`, `isProbDist_uniformRayDist`,
  `isStationaryMeasure_uniformSwitchMatrix`, `eq_uniformRayDist_of_isStationaryMeasure`,
  `isSpiderDiffusionDensity_uniformSwitchMatrix`.
* Example 5.1, Case 2 (lines 1777–1790, 1814–1815): `offDiagSwitchMatrix`,
  `isStochasticMatrix_offDiagSwitchMatrix`, `isStationaryMeasure_offDiagSwitchMatrix`,
  `isSpiderDiffusionDensity_offDiagSwitchMatrix`.
* Example 5.1, Case 3 (lines 1792–1815): `cyclicSwitchMatrix`, `cyclicSwitchMatrix_apply_of_lt`,
  `cyclicSwitchMatrix_apply_last`, `isStochasticMatrix_cyclicSwitchMatrix`,
  `isStationaryMeasure_cyclicSwitchMatrix`, `isSpiderDiffusionDensity_cyclicSwitchMatrix`.
* Example 5.1, Case 4 (lines 1817–1841): `absorbingSwitchMatrix`, `absorbingRayDist`,
  `isStochasticMatrix_absorbingSwitchMatrix`, `isProbDist_absorbingRayDist`,
  `isStationaryMeasure_absorbingSwitchMatrix`, `eq_absorbingRayDist_of_isStationaryMeasure`,
  `isSpiderDiffusionDensity_absorbingSwitchMatrix`.
* Example 5.1, Case 5 (lines 1843–1902): `randomWalkSwitchMatrix`,
  `isStochasticMatrix_randomWalkSwitchMatrix`, `randomWalkStatLast`, `randomWalkRayDist`,
  `randomWalkStatLast_denom_ne_zero`, `randomWalkStatLast_pos`, `randomWalkRayDist_pos`,
  `isProbDist_randomWalkRayDist`, `isStationaryMeasure_randomWalkSwitchMatrix`,
  `isProbDist_and_isStationaryMeasure_randomWalkSwitchMatrix`,
  `isSpiderDiffusionDensity_randomWalkSwitchMatrix`, `symmRandomWalkRayDist`,
  `symmRandomWalkRayDist_pos`, `isProbDist_symmRandomWalkRayDist`,
  `isStationaryMeasure_symmRandomWalkSwitchMatrix`,
  `isSpiderDiffusionDensity_symmRandomWalkSwitchMatrix`.
* Subsection 5.2 (, lines 1918–1945, Table 3 scaling, and ,
  lines 1980–1999): `sqrt_spiderSigmaSq_mul_sq`, `spiderMarginalDensity_zero_scaled`,
  `stationaryProb_one_isEquivalent_spiderMarginalDensity`,
  `stationaryProb_one_isEquivalent_spiderMarginalDensity_const`, `spiderDiscreteRelDiff`,
  `tendsto_spiderDiscreteRelDiff_atTop`, `tendsto_spiderDiscreteRelDiff_const_atTop`,
  `integral_div_mul_spiderMarginalDensity`, `integral_sq_div_sub_spiderMarginalDensity`,
  `spiderMeanFormula_zero_scaled`, `spiderVarFormula_zero_scaled`,
  `statMean_eq_one_isEquivalent_spiderMean`, `statMean_eq_one_isEquivalent_spiderMean_const`,
  `statVar_eq_one_isEquivalent_spiderVar`, `statVar_eq_one_isEquivalent_spiderVar_const`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Uniform, off-diagonal, and cyclic ray-switching examples -/

section UniformStationaryExamples

/-- Uniform ray-switching matrix $C_{l, j} = 1 / d$ on `Fin d`. -/
def uniformSwitchMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 1 / (d : ℝ)

/-- Definitional expansion of `uniformSwitchMatrix`. -/
theorem uniformSwitchMatrix_def (d : ℕ) : uniformSwitchMatrix d = fun _ _ ↦ 1 / (d : ℝ) := by rfl

/-- Entrywise evaluation of `uniformSwitchMatrix`. -/
@[simp, grind =]
theorem uniformSwitchMatrix_apply (d : ℕ) (l j : Fin d) :
    uniformSwitchMatrix d l j = 1 / (d : ℝ) := by rfl

/-- Uniform ray probability vector $\pi_j = 1 / d$ on `Fin d`. -/
def uniformRayDist (d : ℕ) : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)

/-- Definitional expansion of `uniformRayDist`. -/
theorem uniformRayDist_def (d : ℕ) : uniformRayDist d = fun _ ↦ 1 / (d : ℝ) := by rfl

/-- Entrywise evaluation of `uniformRayDist`. -/
@[simp, grind =]
theorem uniformRayDist_apply (d : ℕ) (j : Fin d) : uniformRayDist d j = 1 / (d : ℝ) := by rfl

/-- For $1 \le d$, `uniformSwitchMatrix d` is a row-stochastic matrix. -/
theorem isStochasticMatrix_uniformSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStochasticMatrix (uniformSwitchMatrix d) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp [div_eq_mul_inv, mul_inv_cancel₀ hd0]⟩

/-- For $1 \le d$, `uniformRayDist d` is a probability distribution on `Fin d`. -/
theorem isProbDist_uniformRayDist {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsProbDist (uniformRayDist d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨fun _ ↦ by simp, by simp [div_eq_mul_inv, mul_inv_cancel₀ hd0]⟩

/-- For $1 \le d$, `uniformRayDist d` is a stationary measure of `uniformSwitchMatrix d`. -/
theorem isStationaryMeasure_uniformSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStationaryMeasure (uniformSwitchMatrix d) (uniformRayDist d) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  simp only [Matrix.vecMul, dotProduct, uniformRayDist_apply, uniformSwitchMatrix_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]

/-- Uniqueness of the stationary probability vector for `uniformSwitchMatrix d`: every stationary
probability distribution equals `uniformRayDist d`. -/
theorem eq_uniformRayDist_of_isStationaryMeasure {d : ℕ} {π : Fin d → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π)
    (hstat : ProbabilityTheory.IsStationaryMeasure (uniformSwitchMatrix d) π) :
    π = uniformRayDist d := by
  ext j
  rw [← congr_fun (ProbabilityTheory.isStationaryMeasure_iff _ _ |>.mp hstat) j]
  simp only [Matrix.vecMul, dotProduct, uniformSwitchMatrix_apply, ← Finset.sum_mul,
    hπ.sum_eq_one, one_mul, uniformRayDist_apply]

/-- Stationary spider joint density instantiation for `uniformSwitchMatrix d` and
`uniformRayDist d` when $1 \le d$, $\alpha > 0$, and $\sigma > 0$. -/
theorem isSpiderDiffusionDensity_uniformSwitchMatrix {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (uniformSwitchMatrix d)
      (fun x j _t ↦ spiderJointDensity d α β σ (uniformRayDist d) x j) :=
  isSpiderDiffusionDensity_spiderJointDensity hα β hσ (isStationaryMeasure_uniformSwitchMatrix hd)

/-- Uniform off-diagonal ray-switching matrix $C_{l, j} = 1 / (d - 1)$ for $l \ne j$ and $0$ on
the diagonal. -/
def offDiagSwitchMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun l j ↦ if l ≠ j then 1 / ((d : ℝ) - 1) else 0

/-- Definitional expansion of `offDiagSwitchMatrix`. -/
theorem offDiagSwitchMatrix_def (d : ℕ) :
    offDiagSwitchMatrix d = fun l j ↦ if l ≠ j then 1 / ((d : ℝ) - 1) else 0 := by rfl

/-- Entrywise evaluation of `offDiagSwitchMatrix`. -/
@[simp, grind =]
theorem offDiagSwitchMatrix_apply (d : ℕ) (l j : Fin d) :
    offDiagSwitchMatrix d l j = if l ≠ j then 1 / ((d : ℝ) - 1) else 0 := by rfl

/-- For $2 \le d$, `offDiagSwitchMatrix d` is a row-stochastic matrix. -/
theorem isStochasticMatrix_offDiagSwitchMatrix {d : ℕ} (hd : 2 ≤ d) :
    ProbabilityTheory.IsStochasticMatrix (offDiagSwitchMatrix d) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨fun l j ↦ by rw [offDiagSwitchMatrix_apply]; split_ifs <;> positivity, fun l ↦ ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have hoff : ∀ j ∈ Finset.univ.erase l, offDiagSwitchMatrix d l j = 1 / ((d : ℝ) - 1) :=
    fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  rw [show offDiagSwitchMatrix d l l = 0 by simp, zero_add, Finset.sum_congr rfl hoff,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    mul_one_div_cancel hd1.ne']

/-- For $2 \le d$, `uniformRayDist d` is a stationary measure of `offDiagSwitchMatrix d`. -/
theorem isStationaryMeasure_offDiagSwitchMatrix {d : ℕ} (hd : 2 ≤ d) :
    ProbabilityTheory.IsStationaryMeasure (offDiagSwitchMatrix d) (uniformRayDist d) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, uniformRayDist_apply, ← Finset.mul_sum]
  simp_rw [show ∀ l : Fin d, offDiagSwitchMatrix d l j = offDiagSwitchMatrix d j l from
    fun l ↦ by simp [ne_comm]]
  rw [(isStochasticMatrix_offDiagSwitchMatrix hd).row_sum j, mul_one]

/-- Stationary spider joint density instantiation for `offDiagSwitchMatrix d` and
`uniformRayDist d` when $2 \le d$, $\alpha > 0$, and $\sigma > 0$. -/
theorem isSpiderDiffusionDensity_offDiagSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (offDiagSwitchMatrix d)
      (fun x j _t ↦ spiderJointDensity d α β σ (uniformRayDist d) x j) :=
  isSpiderDiffusionDensity_spiderJointDensity hα β hσ (isStationaryMeasure_offDiagSwitchMatrix hd)

/-- Clockwise cyclic ray-switching matrix on `Fin d`, sending ray $l$ to $(l + 1) \bmod d$. -/
def cyclicSwitchMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun l j ↦ if j.val = (l.val + 1) % d then 1 else 0

/-- Definitional expansion of `cyclicSwitchMatrix`. -/
theorem cyclicSwitchMatrix_def (d : ℕ) :
    cyclicSwitchMatrix d = fun l j ↦ if j.val = (l.val + 1) % d then 1 else 0 := by rfl

/-- Entrywise evaluation of `cyclicSwitchMatrix`. -/
@[simp, grind =]
theorem cyclicSwitchMatrix_apply (d : ℕ) (l j : Fin d) :
    cyclicSwitchMatrix d l j = if j.val = (l.val + 1) % d then 1 else 0 := by rfl

/-- On non-final rays $l + 1 < d$, `cyclicSwitchMatrix d` transitions deterministically to
$l + 1$. -/
theorem cyclicSwitchMatrix_apply_of_lt {d : ℕ} {l : Fin d} (hl : l.val + 1 < d) (j : Fin d) :
    cyclicSwitchMatrix d l j = if j.val = l.val + 1 then 1 else 0 := by
  rw [cyclicSwitchMatrix_apply, Nat.mod_eq_of_lt hl]

/-- On the final ray $l + 1 = d$, `cyclicSwitchMatrix d` wraps deterministically to ray $0$. -/
theorem cyclicSwitchMatrix_apply_last {d : ℕ} {l : Fin d} (hl : l.val + 1 = d) (j : Fin d) :
    cyclicSwitchMatrix d l j = if j.val = 0 then 1 else 0 := by
  rw [cyclicSwitchMatrix_apply, hl, Nat.mod_self]

/-- For $1 \le d$, `cyclicSwitchMatrix d` is a row-stochastic matrix. -/
theorem isStochasticMatrix_cyclicSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStochasticMatrix (cyclicSwitchMatrix d) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun l j ↦ by rw [cyclicSwitchMatrix_apply]; split_ifs <;> norm_num, fun l ↦ ?_⟩
  let j₀ : Fin d := ⟨(l.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [show j.val ≠ (l.val + 1) % d from
      fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp [j₀]

private lemma sum_col_cyclicSwitchMatrix {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    ∑ l : Fin d, cyclicSwitchMatrix d l j = 1 := by
  by_cases hj : j.val = 0
  · let l₀ : Fin d := ⟨d - 1, by omega⟩
    rw [Finset.sum_eq_single l₀]
    · simp [hj, show (l₀.val + 1) % d = 0 by
        rw [show l₀.val + 1 = d by dsimp [l₀]; omega, Nat.mod_self]]
    · intro l _ hne
      have hlt : l.val + 1 < d := by
        have : l.val ≠ d - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hmod : (l.val + 1) % d ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hj, hmod.symm]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · let l₀ : Fin d := ⟨j.val - 1, by omega⟩
    rw [Finset.sum_eq_single l₀]
    · simp [show (l₀.val + 1) % d = j.val by
        rw [show l₀.val + 1 = j.val by dsimp [l₀]; omega, Nat.mod_eq_of_lt j.isLt]]
    · intro l _ hne
      have hmod : j.val ≠ (l.val + 1) % d := by
        by_cases hlast : l.val + 1 = d
        · rw [hlast, Nat.mod_self]; exact hj
        · rw [Nat.mod_eq_of_lt (by omega : l.val + 1 < d)]
          exact fun heq ↦ hne (Fin.ext (by dsimp [l₀]; omega))
      simp [hmod]
    · intro h; exact absurd (Finset.mem_univ l₀) h

/-- For $1 \le d$, `uniformRayDist d` is a stationary measure of `cyclicSwitchMatrix d`. -/
theorem isStationaryMeasure_cyclicSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStationaryMeasure (cyclicSwitchMatrix d) (uniformRayDist d) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, uniformRayDist_apply, ← Finset.mul_sum,
    sum_col_cyclicSwitchMatrix hd j, mul_one]

/-- Stationary spider joint density instantiation for `cyclicSwitchMatrix d` and
`uniformRayDist d` when $1 \le d$, $\alpha > 0$, and $\sigma > 0$. -/
theorem isSpiderDiffusionDensity_cyclicSwitchMatrix {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (cyclicSwitchMatrix d)
      (fun x j _t ↦ spiderJointDensity d α β σ (uniformRayDist d) x j) :=
  isSpiderDiffusionDensity_spiderJointDensity hα β hσ (isStationaryMeasure_cyclicSwitchMatrix hd)

end UniformStationaryExamples

/-! ### 2. Sequential absorbing ray switching -/

section AbsorbingExample

/-- Sequential ray-switching matrix on `Fin d` advancing $l \mapsto l + 1$ for $l + 1 < d$ and
absorbing at ray $d - 1$. -/
def absorbingSwitchMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun l j ↦
    if l.val + 1 < d then (if j.val = l.val + 1 then 1 else 0)
    else (if j.val = d - 1 then 1 else 0)

/-- Definitional expansion of `absorbingSwitchMatrix`. -/
theorem absorbingSwitchMatrix_def (d : ℕ) :
    absorbingSwitchMatrix d = fun l j ↦
      if l.val + 1 < d then (if j.val = l.val + 1 then 1 else 0)
      else (if j.val = d - 1 then 1 else 0) := by rfl

/-- Entrywise evaluation of `absorbingSwitchMatrix`. -/
@[simp, grind =]
theorem absorbingSwitchMatrix_apply (d : ℕ) (l j : Fin d) :
    absorbingSwitchMatrix d l j =
      if l.val + 1 < d then (if j.val = l.val + 1 then 1 else 0)
      else (if j.val = d - 1 then 1 else 0) := by rfl

/-- Absorbing ray probability distribution concentrated at ray $d - 1$ on `Fin d`. -/
def absorbingRayDist (d : ℕ) : Fin d → ℝ := fun j ↦ if j.val = d - 1 then 1 else 0

/-- Definitional expansion of `absorbingRayDist`. -/
theorem absorbingRayDist_def (d : ℕ) :
    absorbingRayDist d = fun j ↦ if j.val = d - 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `absorbingRayDist`. -/
@[simp, grind =]
theorem absorbingRayDist_apply (d : ℕ) (j : Fin d) :
    absorbingRayDist d j = if j.val = d - 1 then 1 else 0 := by rfl

/-- For $1 \le d$, `absorbingSwitchMatrix d` is a row-stochastic matrix. -/
theorem isStochasticMatrix_absorbingSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStochasticMatrix (absorbingSwitchMatrix d) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun l j ↦ by rw [absorbingSwitchMatrix_apply]; split_ifs <;> norm_num, fun l ↦ ?_⟩
  by_cases hl : l.val + 1 < d
  · let j₀ : Fin d := ⟨l.val + 1, hl⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hl, show j.val ≠ l.val + 1 from
        fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [hl, j₀]
  · let j₀ : Fin d := ⟨d - 1, by omega⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hl, show j.val ≠ d - 1 from
        fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [hl, j₀]

/-- For $1 \le d$, `absorbingRayDist d` is a probability distribution on `Fin d`. -/
theorem isProbDist_absorbingRayDist {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsProbDist (absorbingRayDist d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ by rw [absorbingRayDist_apply]; split_ifs <;> norm_num, ?_⟩
  let j₀ : Fin d := ⟨d - 1, by omega⟩
  rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [show j.val ≠ d - 1 from
      fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp [j₀]

/-- For $1 \le d$, `absorbingRayDist d` is a stationary measure of `absorbingSwitchMatrix d`. -/
theorem isStationaryMeasure_absorbingSwitchMatrix {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsStationaryMeasure (absorbingSwitchMatrix d) (absorbingRayDist d) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct]
  let l₀ : Fin d := ⟨d - 1, by omega⟩
  rw [Finset.sum_eq_single l₀ (fun l _ hne ↦ by simp [show l.val ≠ d - 1 from
      fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ l₀) h)]
  simp [l₀, show ¬ (l₀.val + 1 < d) by dsimp [l₀]; omega]

private lemma stationary_absorbing_eq_zero_of_lt {d : ℕ} {π : Fin d → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure (absorbingSwitchMatrix d) π) :
    ∀ k : ℕ, ∀ j : Fin d, j.val = k → k + 1 < d → π j = 0
  | 0, j, hj, hk => by
    rw [← congr_fun (ProbabilityTheory.isStationaryMeasure_iff _ _ |>.mp hstat) j]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.val + 1 < d
    · simp [absorbingSwitchMatrix_apply, hl, hj]
    · simp [absorbingSwitchMatrix_apply, hl, hj, show 0 ≠ d - 1 by omega]
  | k + 1, j, hj, hk => by
    rw [← congr_fun (ProbabilityTheory.isStationaryMeasure_iff _ _ |>.mp hstat) j]
    simp only [Matrix.vecMul, dotProduct]
    let l₀ : Fin d := ⟨k, by omega⟩
    rw [Finset.sum_eq_single l₀]
    · simp [stationary_absorbing_eq_zero_of_lt hstat k l₀ rfl (by omega)]
    · intro l _ hne
      by_cases hl : l.val + 1 < d
      · simp [absorbingSwitchMatrix_apply, hl,
          show j.val ≠ l.val + 1 from fun heq ↦ hne (Fin.ext (by dsimp [l₀]; omega))]
      · simp [absorbingSwitchMatrix_apply, hl, show j.val ≠ d - 1 by omega]
    · intro h; exact absurd (Finset.mem_univ l₀) h

/-- Uniqueness of the stationary probability vector for `absorbingSwitchMatrix d`: every stationary
probability distribution equals `absorbingRayDist d`. -/
theorem eq_absorbingRayDist_of_isStationaryMeasure {d : ℕ} {π : Fin d → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π)
    (hstat : ProbabilityTheory.IsStationaryMeasure (absorbingSwitchMatrix d) π) :
    π = absorbingRayDist d := by
  ext j
  by_cases hj : j.val = d - 1
  · have hsum := hπ.sum_eq_one
    rw [Finset.sum_eq_single j] at hsum
    · simp [absorbingRayDist_apply, hj, hsum]
    · intro i _ hne
      have hilt : i.val + 1 < d := by
        have : i.val ≠ d - 1 := fun h ↦ hne (Fin.ext (h.trans hj.symm))
        omega
      exact stationary_absorbing_eq_zero_of_lt hstat i.val i rfl hilt
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [stationary_absorbing_eq_zero_of_lt hstat j.val j rfl (by omega), absorbingRayDist_apply,
      ite_eq_right hj]

/-- Stationary spider joint density instantiation for `absorbingSwitchMatrix d` and
`absorbingRayDist d` when $1 \le d$, $\alpha > 0$, and $\sigma > 0$. -/
theorem isSpiderDiffusionDensity_absorbingSwitchMatrix {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (absorbingSwitchMatrix d)
      (fun x j _t ↦ spiderJointDensity d α β σ (absorbingRayDist d) x j) :=
  isSpiderDiffusionDensity_spiderJointDensity hα β hσ (isStationaryMeasure_absorbingSwitchMatrix hd)

end AbsorbingExample

/-! ### 3. Reflecting adjacent random-walk ray switching -/

section RandomWalkExample

/-- Reflecting adjacent random-walk switching matrix on `Fin d`: boundary ray $0$ steps to $1$,
boundary ray $d - 1$ steps to $d - 2$, and interior rays $0 < l < d - 1$ step to $l - 1$ with
probability $1 - p$ and to $l + 1$ with probability $p$. -/
def randomWalkSwitchMatrix (d : ℕ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun l j ↦
    if l.val = 0 then (if j.val = 1 then 1 else 0)
    else if l.val + 1 < d then
      (if j.val + 1 = l.val then 1 - p else if j.val = l.val + 1 then p else 0)
    else (if j.val + 1 = d - 1 then 1 else 0)

/-- Definitional expansion of `randomWalkSwitchMatrix`. -/
theorem randomWalkSwitchMatrix_def (d : ℕ) (p : ℝ) :
    randomWalkSwitchMatrix d p = fun l j ↦
      if l.val = 0 then (if j.val = 1 then 1 else 0)
      else if l.val + 1 < d then
        (if j.val + 1 = l.val then 1 - p else if j.val = l.val + 1 then p else 0)
      else (if j.val + 1 = d - 1 then 1 else 0) := by rfl

/-- Entrywise evaluation of `randomWalkSwitchMatrix`. -/
@[simp, grind =]
theorem randomWalkSwitchMatrix_apply (d : ℕ) (p : ℝ) (l j : Fin d) :
    randomWalkSwitchMatrix d p l j =
      if l.val = 0 then (if j.val = 1 then 1 else 0)
      else if l.val + 1 < d then
        (if j.val + 1 = l.val then 1 - p else if j.val = l.val + 1 then p else 0)
      else (if j.val + 1 = d - 1 then 1 else 0) := by rfl

/-- For $2 \le d$ and $0 \le p \le 1$, `randomWalkSwitchMatrix d p` is a row-stochastic matrix. -/
theorem isStochasticMatrix_randomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (randomWalkSwitchMatrix d p) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun l j ↦ by rw [randomWalkSwitchMatrix_apply]; split_ifs <;> linarith, fun l ↦ ?_⟩
  by_cases hl0 : l.val = 0
  · let j₀ : Fin d := ⟨1, hd⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hl0, show j.val ≠ 1 from
        fun h ↦ hne (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [hl0, j₀]
  · by_cases hlt : l.val + 1 < d
    · let j₁ : Fin d := ⟨l.val - 1, by omega⟩
      let j₂ : Fin d := ⟨l.val + 1, hlt⟩
      have hj12 : j₁ ≠ j₂ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [j₁, j₂] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩)]
      have he1 : randomWalkSwitchMatrix d p l j₁ = 1 - p := by
        rw [randomWalkSwitchMatrix_apply, ite_eq_right hl0, ite_eq_left hlt,
          ite_eq_left (by dsimp [j₁]; omega)]
      have he2 : randomWalkSwitchMatrix d p l j₂ = p := by
        rw [randomWalkSwitchMatrix_apply, ite_eq_right hl0, ite_eq_left hlt,
          ite_eq_right (by dsimp [j₂]; omega), ite_eq_left rfl]
      have herest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, randomWalkSwitchMatrix d p l j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hl0, hlt, show j.val + 1 ≠ l.val from fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega)),
          show j.val ≠ l.val + 1 from fun h ↦ hj2 (Fin.ext h)]
      rw [he1, he2, herest]; ring
    · let j₀ : Fin d := ⟨d - 2, by omega⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hl0, hlt,
          show j.val + 1 ≠ d - 1 from fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [hl0, hlt, show j₀.val + 1 = d - 1 by dsimp [j₀]; omega]

/-- Stationary weight $\pi_d = \frac{(p - 1)(2p - 1)}{2p(p - 1 + (1/p - 1)^d p)}$ of the final ray
for the asymmetric reflecting random-walk switching matrix ($p \ne 1 / 2$). -/
def randomWalkStatLast (d : ℕ) (p : ℝ) : ℝ :=
  (p - 1) * (2 * p - 1) / (2 * p * (p - 1 + (1 / p - 1) ^ d * p))

/-- Definitional expansion of `randomWalkStatLast`. -/
theorem randomWalkStatLast_def (d : ℕ) (p : ℝ) :
    randomWalkStatLast d p =
      (p - 1) * (2 * p - 1) / (2 * p * (p - 1 + (1 / p - 1) ^ d * p)) := by rfl

/-- Stationary ray distribution $\pi$ on `Fin d` for the asymmetric reflecting random-walk
switching matrix ($p \ne 1 / 2$). -/
def randomWalkRayDist (d : ℕ) (p : ℝ) (j : Fin d) : ℝ :=
  if j.val = 0 then (1 / p - 1) ^ (d - 2) * randomWalkStatLast d p
  else if j.val + 1 < d then (1 / (1 - p)) * (1 / p - 1) ^ (d - 1 - j.val) * randomWalkStatLast d p
  else randomWalkStatLast d p

/-- Definitional expansion of `randomWalkRayDist`. -/
theorem randomWalkRayDist_def (d : ℕ) (p : ℝ) :
    randomWalkRayDist d p = fun j ↦
      if j.val = 0 then (1 / p - 1) ^ (d - 2) * randomWalkStatLast d p
      else if j.val + 1 < d then
        (1 / (1 - p)) * (1 / p - 1) ^ (d - 1 - j.val) * randomWalkStatLast d p
      else randomWalkStatLast d p := by rfl

/-- Entrywise evaluation of `randomWalkRayDist`. -/
@[simp, grind =]
theorem randomWalkRayDist_apply (d : ℕ) (p : ℝ) (j : Fin d) :
    randomWalkRayDist d p j =
      if j.val = 0 then (1 / p - 1) ^ (d - 2) * randomWalkStatLast d p
      else if j.val + 1 < d then
        (1 / (1 - p)) * (1 / p - 1) ^ (d - 1 - j.val) * randomWalkStatLast d p
      else randomWalkStatLast d p := by rfl

/-- Symmetric stationary ray distribution on `Fin d` for `randomWalkSwitchMatrix d (1 / 2)`, giving
weight $1 / (2(d - 1))$ to both boundary rays and $1 / (d - 1)$ to interior rays. -/
def symmRandomWalkRayDist (d : ℕ) (j : Fin d) : ℝ :=
  if j.val = 0 ∨ j.val = d - 1 then 1 / (2 * ((d : ℝ) - 1)) else 1 / ((d : ℝ) - 1)

/-- Definitional expansion of `symmRandomWalkRayDist`. -/
theorem symmRandomWalkRayDist_def (d : ℕ) :
    symmRandomWalkRayDist d = fun j ↦
      if j.val = 0 ∨ j.val = d - 1 then 1 / (2 * ((d : ℝ) - 1)) else 1 / ((d : ℝ) - 1) := by rfl

/-- Entrywise evaluation of `symmRandomWalkRayDist`. -/
@[simp, grind =]
theorem symmRandomWalkRayDist_apply (d : ℕ) (j : Fin d) :
    symmRandomWalkRayDist d j =
      if j.val = 0 ∨ j.val = d - 1 then 1 / (2 * ((d : ℝ) - 1)) else 1 / ((d : ℝ) - 1) := by rfl

private def rwWeight (d : ℕ) (p : ℝ) (j : Fin d) : ℝ :=
  if j.val = 0 then (1 / p - 1) ^ (d - 2)
  else if j.val + 1 < d then (1 / (1 - p)) * (1 / p - 1) ^ (d - 1 - j.val)
  else 1

private lemma rw_denom_factor {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : p ≠ 0) :
    p - 1 + (1 / p - 1) ^ d * p = (1 - p) * ((1 / p - 1) ^ (d - 1) - 1) := by
  have hqp : (1 / p - 1) * p = 1 - p := by field_simp [hp0]
  have hd_eq : (1 / p - 1) ^ d * p = (1 / p - 1) ^ (d - 1) * ((1 / p - 1) * p) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [hd_eq, hqp]; ring

/-- Non-vanishing of the denominator of `randomWalkStatLast d p` for $2 \le d$, $0 < p < 1$, and
$p \ne 1 / 2$. -/
theorem randomWalkStatLast_denom_ne_zero {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    2 * p * (p - 1 + (1 / p - 1) ^ d * p) ≠ 0 := by
  rw [rw_denom_factor (by omega) hp0.ne']
  have hq_pos : 0 < 1 / p - 1 := by linarith [one_lt_one_div hp0 hp1]
  have hpow_ne : (1 / p - 1) ^ (d - 1) - 1 ≠ 0 := by
    rcases lt_or_gt_of_ne hp_half with hlt | hgt
    · have hq_gt : 1 < 1 / p - 1 := by linarith [(lt_div_iff₀ hp0).mpr (by linarith : 2 * p < 1)]
      linarith [one_lt_pow₀ hq_gt (by omega : d - 1 ≠ 0)]
    · have hq_lt : 1 / p - 1 < 1 := by linarith [(div_lt_iff₀ hp0).mpr (by linarith : 1 < 2 * p)]
      linarith [pow_lt_one₀ hq_pos.le hq_lt (by omega : d - 1 ≠ 0)]
  exact mul_ne_zero (by linarith) (mul_ne_zero (by linarith) hpow_ne)

/-- Strict positivity $\pi_d > 0$ of `randomWalkStatLast d p` for $2 \le d$, $0 < p < 1$, and
$p \ne 1 / 2$. -/
theorem randomWalkStatLast_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    0 < randomWalkStatLast d p := by
  rw [randomWalkStatLast_def, rw_denom_factor (by omega) hp0.ne']
  have hq_pos : 0 < 1 / p - 1 := by linarith [one_lt_one_div hp0 hp1]
  rcases lt_or_gt_of_ne hp_half with hlt | hgt
  · have hq_gt : 1 < 1 / p - 1 := by linarith [(lt_div_iff₀ hp0).mpr (by linarith : 2 * p < 1)]
    have hpow : 0 < (1 / p - 1) ^ (d - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq_gt (by omega))
    exact div_pos (by nlinarith) (mul_pos (by linarith) (mul_pos (by linarith) hpow))
  · have hq_lt : 1 / p - 1 < 1 := by linarith [(div_lt_iff₀ hp0).mpr (by linarith : 1 < 2 * p)]
    have hpow : (1 / p - 1) ^ (d - 1) - 1 < 0 :=
      sub_neg.mpr (pow_lt_one₀ hq_pos.le hq_lt (by omega))
    exact div_pos_of_neg_of_neg (by nlinarith)
      (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) hpow))

/-- Strict positivity $\pi_j > 0$ of `randomWalkRayDist d p j` on every ray for $2 \le d$,
$0 < p < 1$, and $p \ne 1 / 2$. -/
theorem randomWalkRayDist_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) (j : Fin d) :
    0 < randomWalkRayDist d p j := by
  have hlast := randomWalkStatLast_pos hd hp0 hp1 hp_half
  have hq_pos : 0 < 1 / p - 1 := by linarith [one_lt_one_div hp0 hp1]
  have h1p : 0 < 1 - p := by linarith
  rw [randomWalkRayDist_apply]; split_ifs <;> positivity

/-- Strict positivity of `symmRandomWalkRayDist d j` on every ray for $2 \le d$. -/
theorem symmRandomWalkRayDist_pos {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    0 < symmRandomWalkRayDist d j := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [symmRandomWalkRayDist_apply]; split_ifs <;> positivity

private lemma sum_rwWeight {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ j : Fin d, rwWeight d p j = 2 * ∑ m ∈ Finset.range (d - 1), (1 / p - 1) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  let q : ℝ := 1 / p - 1
  have h1p : 1 - p ≠ 0 := by linarith
  have hq_rel : (1 / (1 - p)) * q = q + 1 := by dsimp [q]; field_simp [hp0.ne', h1p]; ring
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then q ^ n
    else if k + 1 < n + 2 then (1 / (1 - p)) * q ^ (n + 1 - k)
    else 1
  have hsum_fin : ∑ j : Fin (n + 2), rwWeight (n + 2) p j = ∑ k ∈ Finset.range (n + 2), f k :=
    Fin.sum_univ_eq_sum_range f (n + 2)
  rw [hsum_fin, Finset.sum_range_succ, Finset.sum_range_succ']
  have hf_last : f (n + 1) = 1 := by dsimp [f]; rw [ite_eq_right (by omega)]
  have hf_zero : f 0 = q ^ n := rfl
  have hf_mid : ∀ i ∈ Finset.range n, f (i + 1) = q ^ (n - 1 - i + 1) + q ^ (n - 1 - i) := by
    intro i hi
    have hilt : i < n := Finset.mem_range.mp hi
    dsimp [f]
    rw [ite_eq_left (by omega), show n + 1 - (i + 1) = (n - 1 - i) + 1 by omega, pow_succ',
      ← mul_assoc, hq_rel]
    ring
  rw [hf_last, hf_zero, Finset.sum_congr rfl hf_mid, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun m ↦ q ^ m) n, Finset.sum_range_reflect (fun m ↦ q ^ (m + 1)) n]
  have hs1 : (∑ i ∈ Finset.range n, q ^ i) + q ^ n = ∑ m ∈ Finset.range (n + 1), q ^ m :=
    (Finset.sum_range_succ (fun m ↦ q ^ m) n).symm
  have hs2 : (∑ i ∈ Finset.range n, q ^ (i + 1)) + 1 = ∑ m ∈ Finset.range (n + 1), q ^ m := by
    simpa [pow_zero] using (Finset.sum_range_succ' (fun m ↦ q ^ m) n).symm
  dsimp [q] at hs1 hs2 ⊢
  linarith

private lemma rwWeight_mul_entry_up {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {l j : Fin d}
    (hj : j.val = l.val + 1) :
    rwWeight d p l * randomWalkSwitchMatrix d p l j = (1 / p - 1) ^ (d - 1 - j.val) := by
  by_cases hl0 : l.val = 0
  · have hj1 : j.val = 1 := by omega
    rw [rwWeight, ite_eq_left hl0, randomWalkSwitchMatrix_apply, ite_eq_left hl0, ite_eq_left hj1,
      mul_one, show d - 1 - j.val = d - 2 by omega]
  · have hlt : l.val + 1 < d := by omega
    have hj_ne : j.val + 1 ≠ l.val := by omega
    have h1p : 1 - p ≠ 0 := by linarith
    rw [rwWeight, ite_eq_right hl0, ite_eq_left hlt, randomWalkSwitchMatrix_apply,
      ite_eq_right hl0, ite_eq_left hlt, ite_eq_right hj_ne, ite_eq_left hj,
      show d - 1 - l.val = (d - 1 - j.val) + 1 by omega, pow_succ]
    field_simp [hp0.ne', h1p]

private lemma rwWeight_mul_entry_down {d : ℕ} {p : ℝ} (hp1 : p < 1) {l j : Fin d}
    (hj : j.val + 1 = l.val) :
    rwWeight d p l * randomWalkSwitchMatrix d p l j = (1 / p - 1) ^ (d - 2 - j.val) := by
  have hl0 : l.val ≠ 0 := by omega
  by_cases hlt : l.val + 1 < d
  · have h1p : 1 - p ≠ 0 := by linarith
    rw [rwWeight, ite_eq_right hl0, ite_eq_left hlt, randomWalkSwitchMatrix_apply,
      ite_eq_right hl0, ite_eq_left hlt, ite_eq_left hj,
      show d - 1 - l.val = d - 2 - j.val by omega]
    field_simp [h1p]
  · rw [rwWeight, ite_eq_right hl0, ite_eq_right hlt, randomWalkSwitchMatrix_apply,
      ite_eq_right hl0, ite_eq_right hlt, ite_eq_left (by omega : j.val + 1 = d - 1),
      show d - 2 - j.val = 0 by omega, pow_zero, mul_one]

private lemma randomWalkSwitchMatrix_eq_zero_of_nonadj {d : ℕ} (hd : 2 ≤ d) (p : ℝ) {l j : Fin d}
    (hup : j.val ≠ l.val + 1) (hdown : j.val + 1 ≠ l.val) :
    randomWalkSwitchMatrix d p l j = 0 := by
  by_cases hl0 : l.val = 0
  · simp [randomWalkSwitchMatrix_apply, hl0, show j.val ≠ 1 by omega]
  · by_cases hlt : l.val + 1 < d
    · simp [randomWalkSwitchMatrix_apply, hl0, hlt, hdown, hup]
    · simp [randomWalkSwitchMatrix_apply, hl0, hlt, show j.val + 1 ≠ d - 1 by omega]

private lemma rwWeight_vecMul {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin d) :
    (rwWeight d p ᵥ* randomWalkSwitchMatrix d p) j = rwWeight d p j := by
  simp only [Matrix.vecMul, dotProduct]
  by_cases hj0 : j.val = 0
  · let l₀ : Fin d := ⟨1, hd⟩
    rw [Finset.sum_eq_single l₀]
    · rw [rwWeight_mul_entry_down hp1 (by dsimp [l₀]; omega), rwWeight, ite_eq_left hj0, hj0,
        Nat.sub_zero]
    · intro l _ hne
      have hl_ne1 : l.val ≠ 1 := fun h ↦ hne (Fin.ext h)
      rw [randomWalkSwitchMatrix_eq_zero_of_nonadj hd p (by omega) (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · by_cases hjlt : j.val + 1 < d
    · let l₁ : Fin d := ⟨j.val - 1, by omega⟩
      let l₂ : Fin d := ⟨j.val + 1, hjlt⟩
      have hl12 : l₁ ≠ l₂ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [l₁, l₂] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hl12.symm, Finset.mem_univ l₂⟩),
        rwWeight_mul_entry_up hp0 hp1 (by dsimp [l₁]; omega), rwWeight_mul_entry_down hp1 rfl]
      have hrest : ∑ l ∈ (Finset.univ.erase l₁).erase l₂,
          rwWeight d p l * randomWalkSwitchMatrix d p l j = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hne2 : l ≠ l₂ := (Finset.mem_erase.mp hl).1
        have hne1 : l ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [randomWalkSwitchMatrix_eq_zero_of_nonadj hd p
          (fun h ↦ hne1 (Fin.ext (by dsimp [l₁]; omega))) (fun h ↦ hne2 (Fin.ext h.symm)),
          mul_zero]
      have h1p : 1 - p ≠ 0 := by linarith
      rw [hrest, add_zero, rwWeight, ite_eq_right hj0, ite_eq_left hjlt,
        show d - 1 - j.val = (d - 2 - j.val) + 1 by omega, pow_succ]
      field_simp [hp0.ne', h1p]
      ring
    · let l₀ : Fin d := ⟨d - 2, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · rw [rwWeight_mul_entry_up hp0 hp1 (by dsimp [l₀]; omega), rwWeight, ite_eq_right hj0,
          ite_eq_right hjlt, show d - 1 - j.val = 0 by omega, pow_zero]
      · intro l _ hne
        rw [randomWalkSwitchMatrix_eq_zero_of_nonadj hd p
          (fun h ↦ hne (Fin.ext (by dsimp [l₀]; omega))) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ l₀) h

/-- For $2 \le d$, $0 < p < 1$, and $p \ne 1 / 2$, `randomWalkRayDist d p` is a probability
distribution on `Fin d`. -/
theorem isProbDist_randomWalkRayDist {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    ProbabilityTheory.IsProbDist (randomWalkRayDist d p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ (randomWalkRayDist_pos hd hp0 hp1 hp_half j).le, ?_⟩
  have hrel : ∀ j : Fin d, randomWalkRayDist d p j = rwWeight d p j * randomWalkStatLast d p :=
    fun j ↦ by rw [randomWalkRayDist_apply, rwWeight]; split_ifs <;> ring
  simp_rw [hrel, ← Finset.sum_mul, sum_rwWeight hd hp0 hp1]
  have hq_ne_one : 1 / p - 1 ≠ 1 := fun h ↦
    hp_half (by have := (div_eq_iff hp0.ne').mp (by linarith : 1 / p = 2); linarith)
  rw [geom_sum_eq hq_ne_one (d - 1), randomWalkStatLast_def, rw_denom_factor (by omega) hp0.ne']
  have hq_sub : 1 / p - 1 - 1 = (1 - 2 * p) / p := by field_simp [hp0.ne']; ring
  set r : ℝ := (1 / p - 1) ^ (d - 1) - 1
  have hr : r ≠ 0 := fun h ↦ by
    have hden := randomWalkStatLast_denom_ne_zero hd hp0 hp1 hp_half
    rw [rw_denom_factor (by omega) hp0.ne'] at hden
    exact hden (by dsimp [r] at h; rw [h]; ring)
  have h1p : 1 - p ≠ 0 := by linarith
  have h2p1 : 1 - 2 * p ≠ 0 := fun h ↦ hp_half (by linarith)
  rw [hq_sub]
  field_simp [hp0.ne', h1p, h2p1, hr]
  ring

/-- For $2 \le d$ and $0 < p < 1$, `randomWalkRayDist d p` is a stationary measure of
`randomWalkSwitchMatrix d p`. -/
theorem isStationaryMeasure_randomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ProbabilityTheory.IsStationaryMeasure (randomWalkSwitchMatrix d p) (randomWalkRayDist d p) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  have hrel : randomWalkRayDist d p = fun j ↦ randomWalkStatLast d p * rwWeight d p j := by
    ext j; rw [randomWalkRayDist_apply, rwWeight]; split_ifs <;> ring
  ext j
  have hstep := rwWeight_vecMul hd hp0 hp1 j
  simp only [Matrix.vecMul, dotProduct] at hstep ⊢
  rw [hrel]; dsimp only
  simp_rw [mul_assoc, ← Finset.mul_sum, hstep]

/-- For $2 \le d$, $0 < p < 1$, and $p \ne 1 / 2$, `randomWalkRayDist d p` is a stationary
probability distribution of `randomWalkSwitchMatrix d p`. -/
theorem isProbDist_and_isStationaryMeasure_randomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) :
    ProbabilityTheory.IsProbDist (randomWalkRayDist d p) ∧
      ProbabilityTheory.IsStationaryMeasure (randomWalkSwitchMatrix d p)
        (randomWalkRayDist d p) :=
  ⟨isProbDist_randomWalkRayDist hd hp0 hp1 hp_half,
    isStationaryMeasure_randomWalkSwitchMatrix hd hp0 hp1⟩

/-- Normalized stationary spider joint density instantiation for `randomWalkSwitchMatrix d p` and
`randomWalkRayDist d p` when $2 \le d$, $0 < p < 1$, $p \ne 1 / 2$, $\alpha > 0$, and
$\sigma > 0$. -/
theorem isSpiderDiffusionDensity_randomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (randomWalkSwitchMatrix d p)
      (fun x j _t ↦ spiderJointDensity d α β σ (randomWalkRayDist d p) x j) ∧
      ∑ j : Fin d, ∫ x in Ici (0 : ℝ),
        spiderJointDensity d α β σ (randomWalkRayDist d p) x j = 1 :=
  ⟨isSpiderDiffusionDensity_spiderJointDensity hα β hσ
      (isStationaryMeasure_randomWalkSwitchMatrix hd hp0 hp1),
    sum_integral_spiderJointDensity_eq_one hα β hσ
      (isProbDist_randomWalkRayDist hd hp0 hp1 hp_half).sum_eq_one⟩

private lemma symmRandomWalkRayDist_eq_mul_rwWeight {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    symmRandomWalkRayDist d j = (1 / (2 * ((d : ℝ) - 1))) * rwWeight d (1 / 2) j := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq1 : (1 : ℝ) / (1 / 2) - 1 = 1 := by norm_num
  have h1p : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  by_cases hj0 : j.val = 0
  · rw [symmRandomWalkRayDist_apply, ite_eq_left (Or.inl hj0), rwWeight, ite_eq_left hj0, hq1,
      one_pow, mul_one]
  · by_cases hjlt : j.val + 1 < d
    · have hne_last : j.val ≠ d - 1 := by omega
      rw [symmRandomWalkRayDist_apply, ite_eq_right (by tauto), rwWeight, ite_eq_right hj0,
        ite_eq_left hjlt, hq1, one_pow, mul_one, h1p]
      field_simp [hd1]
    · rw [symmRandomWalkRayDist_apply, ite_eq_left (Or.inr (by omega : j.val = d - 1)), rwWeight,
        ite_eq_right hj0, ite_eq_right hjlt, mul_one]

/-- For $2 \le d$, `symmRandomWalkRayDist d` is a probability distribution on `Fin d`. -/
theorem isProbDist_symmRandomWalkRayDist {d : ℕ} (hd : 2 ≤ d) :
    ProbabilityTheory.IsProbDist (symmRandomWalkRayDist d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ (symmRandomWalkRayDist_pos hd j).le, ?_⟩
  simp_rw [symmRandomWalkRayDist_eq_mul_rwWeight hd, ← Finset.mul_sum,
    sum_rwWeight hd (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [show (1 : ℝ) / (1 / 2) - 1 = 1 by norm_num]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp [hd1]

/-- For $2 \le d$, `symmRandomWalkRayDist d` is a stationary measure of
`randomWalkSwitchMatrix d (1 / 2)`. -/
theorem isStationaryMeasure_symmRandomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) :
    ProbabilityTheory.IsStationaryMeasure (randomWalkSwitchMatrix d (1 / 2))
      (symmRandomWalkRayDist d) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  have hstep := rwWeight_vecMul hd (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) j
  simp only [Matrix.vecMul, dotProduct] at hstep ⊢
  simp_rw [symmRandomWalkRayDist_eq_mul_rwWeight hd, mul_assoc, ← Finset.mul_sum, hstep]

/-- Stationary spider joint density instantiation for `randomWalkSwitchMatrix d (1 / 2)` and
`symmRandomWalkRayDist d` when $2 \le d$, $\alpha > 0$, and $\sigma > 0$. -/
theorem isSpiderDiffusionDensity_symmRandomWalkSwitchMatrix {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSpiderDiffusionDensity d α β σ (randomWalkSwitchMatrix d (1 / 2))
      (fun x j _t ↦ spiderJointDensity d α β σ (symmRandomWalkRayDist d) x j) :=
  isSpiderDiffusionDensity_spiderJointDensity hα β hσ
    (isStationaryMeasure_symmRandomWalkSwitchMatrix hd)

end RandomWalkExample

/-! ### 4. Discrete-continuous comparisons for the critical symmetric regime -/

section DiscreteContinuousComparisons

/-- Identification $\sqrt{\mathrm{spiderSigmaSq}\,\alpha\,(N \epsilon^2)} =
\sqrt{\alpha N}\,\epsilon$ under the scaling $\sigma^2 = \alpha N \epsilon^2$ for $\alpha \ge 0$
and $\epsilon \ge 0$. -/
theorem sqrt_spiderSigmaSq_mul_sq {α : ℝ} (hα : 0 ≤ α) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (spiderSigmaSq α ((N : ℝ) * ε ^ 2)) = Real.sqrt (α * (N : ℝ)) * ε := by
  rw [spiderSigmaSq_def, ← mul_assoc, Real.sqrt_mul (mul_nonneg hα (Nat.cast_nonneg N)),
    Real.sqrt_sq hε]

/-- Exact evaluation of the scaled zero-drift stationary spider density at lattice sites
$x = k \epsilon$ under $\sigma = \sqrt{\alpha N}\,\epsilon$:
$w(k \epsilon)\,\epsilon = \frac{2}{\sqrt{\pi N}} \exp(-k^2 / N)$ for $1 \le N$, $\alpha > 0$, and
$\epsilon > 0$. -/
theorem spiderMarginalDensity_zero_scaled {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε) ((k : ℝ) * ε) * ε =
      (2 / Real.sqrt (Real.pi * (N : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQ : spiderNormConst α 0 (Real.sqrt (α * (N : ℝ)) * ε) =
      Real.sqrt (Real.pi * (N : ℝ)) * ε / 2 := by
    rw [spiderNormConst_def, mul_zero, TauCeti.Real.erf_zero, add_zero, mul_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    rw [Real.sqrt_mul hα.le (N : ℝ), Real.sqrt_mul Real.pi_pos.le (N : ℝ)]
    field_simp [(Real.sqrt_pos.mpr hα).ne']
  have hexp : -(2 * α * ((k : ℝ) * ε) / (Real.sqrt (α * (N : ℝ)) * ε) ^ 2) *
      ((k : ℝ) * ε / 2 - 0) = -((k : ℝ) ^ 2 / (N : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hα.le hNpos.le)]
    field_simp [hα.ne', hε.ne', hNpos.ne']
    ring
  rw [spiderMarginalDensity_def, hQ, hexp]
  have hpiN0 : Real.sqrt (Real.pi * (N : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hNpos)).ne'
  field_simp [hpiN0, hε.ne']

/-- Pointwise asymptotic equivalence $\rho(k) \sim w(k \epsilon_N)\,\epsilon_N$ as $N \to \infty$
between the critical Ehrenfest stationary distribution and the scaled zero-drift spider density for
any positive spatial step sequence $\epsilon_N > 0$. -/
theorem stationaryProb_one_isEquivalent_spiderMarginalDensity {α : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N) (k : ℕ) :
    (fun N : ℕ ↦ if hk : k ≤ N then stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩ else 0) ~[atTop]
      fun N : ℕ ↦
        spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε N) ((k : ℝ) * ε N) * ε N := by
  have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-((k : ℝ) ^ 2 / (N : ℝ)))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine (Real.continuous_exp.tendsto 0).comp ?_
    simpa using (tendsto_const_nhds (x := (k : ℝ) ^ 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.neg
  have hexp_eq : (fun N : ℕ ↦ Real.exp (-((k : ℝ) ^ 2 / (N : ℝ)))) ~[atTop]
      Function.const ℕ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).mpr hexp_lim
  have hspider : (fun N : ℕ ↦
      spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε N) ((k : ℝ) * ε N) * ε N) ~[atTop]
      fun N : ℕ ↦ 2 / Real.sqrt (Real.pi * (N : ℝ)) := by
    refine (((IsEquivalent.refl (u := fun N : ℕ ↦ 2 / Real.sqrt (Real.pi * (N : ℝ)))).mul
      hexp_eq).congr_left ?_).congr_right
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, Function.const]; ring)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (spiderMarginalDensity_zero_scaled hN hα (hε N) k).symm
  exact (stationaryProb_one_isEquivalent k).trans hspider.symm

/-- Constant-step specialization $\rho(k) \sim w(k \epsilon)\,\epsilon$ as $N \to \infty$ for fixed
$\epsilon > 0$ and $k \in \mathbb{N}$. -/
theorem stationaryProb_one_isEquivalent_spiderMarginalDensity_const {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (fun N : ℕ ↦ if hk : k ≤ N then stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩ else 0) ~[atTop]
      fun N : ℕ ↦ spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε) ((k : ℝ) * ε) * ε :=
  stationaryProb_one_isEquivalent_spiderMarginalDensity hα (fun _ ↦ hε) k

/-- Relative difference $\Delta(k) = (w(k \epsilon)\,\epsilon - \rho(k)) / \rho(k)$ between the
scaled zero-drift spider density and the critical Ehrenfest stationary probability at level $k$
(set to $0$ outside the discrete support $k \le N$). -/
def spiderDiscreteRelDiff (α : ℝ) (N : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ N then
    (spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε) ((k : ℝ) * ε) * ε -
      stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩) /
        stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩
  else 0

/-- Definitional expansion of `spiderDiscreteRelDiff`. -/
theorem spiderDiscreteRelDiff_def (α : ℝ) (N : ℕ) (ε : ℝ) (k : ℕ) :
    spiderDiscreteRelDiff α N ε k =
      if hk : k ≤ N then
        (spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε) ((k : ℝ) * ε) * ε -
          stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩) /
            stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩
      else 0 := by rfl

/-- Within the discrete state space $k \le N$, `spiderDiscreteRelDiff` evaluates directly to
$(w(k \epsilon)\,\epsilon - \rho(k)) / \rho(k)$. -/
theorem spiderDiscreteRelDiff_of_le (α : ℝ) {N : ℕ} (ε : ℝ) {k : ℕ} (hk : k ≤ N) :
    spiderDiscreteRelDiff α N ε k =
      (spiderMarginalDensity α 0 (Real.sqrt (α * (N : ℝ)) * ε) ((k : ℝ) * ε) * ε -
        stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩) /
          stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [spiderDiscreteRelDiff_def, hk]

/-- Vanishing relative difference $\lim_{N \to \infty} \Delta_N(k) = 0$ for every fixed level
$k \in \mathbb{N}$ and positive spatial step sequence $\epsilon_N > 0$. -/
theorem tendsto_spiderDiscreteRelDiff_atTop {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N)
    (k : ℕ) :
    Tendsto (fun N : ℕ ↦ spiderDiscreteRelDiff α N (ε N) k) atTop (𝓝 0) := by
  have heq := (stationaryProb_one_isEquivalent_spiderMarginalDensity hα hε k).symm
  have hne : ∀ᶠ N in atTop,
      (if hk : k ≤ N then stationaryProb 1 N ⟨k, Nat.lt_succ_of_le hk⟩ else 0) ≠ 0 := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp only [hN, ↓reduceDIte]
    exact (stationaryProb_pos zero_lt_one N ⟨k, Nat.lt_succ_of_le hN⟩).ne'
  have hsub := ((isEquivalent_iff_tendsto_one hne).mp heq).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  dsimp only [Pi.div_apply]
  simp only [hN, ↓reduceDIte, spiderDiscreteRelDiff_of_le α (ε N) hN]
  field_simp [(stationaryProb_pos zero_lt_one N ⟨k, Nat.lt_succ_of_le hN⟩).ne']

/-- Constant-step specialization $\lim_{N \to \infty} \Delta_N(k) = 0$ for fixed $\epsilon > 0$ and
$k \in \mathbb{N}$. -/
theorem tendsto_spiderDiscreteRelDiff_const_atTop {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    Tendsto (fun N : ℕ ↦ spiderDiscreteRelDiff α N ε k) atTop (𝓝 0) :=
  tendsto_spiderDiscreteRelDiff_atTop hα (fun _ ↦ hε) k

/-- Exact rescaled radial mean integral
$\mathbb{E}[X / \epsilon] = \int_{[0, \infty)} (x / \epsilon) w(x)\,dx =
\mathrm{spiderMeanFormula}\,\alpha\,\beta\,\sigma / \epsilon$. -/
theorem integral_div_mul_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (ε : ℝ) :
    ∫ x in Ici (0 : ℝ), (x / ε) * spiderMarginalDensity α β σ x =
      spiderMeanFormula α β σ / ε := by
  have heq : (fun x : ℝ ↦ (x / ε) * spiderMarginalDensity α β σ x) =
      fun x : ℝ ↦ ε⁻¹ * (x * spiderMarginalDensity α β σ x) := by ext x; ring
  rw [heq, integral_const_mul, integral_mul_spiderMarginalDensity hα β hσ, div_eq_inv_mul]

/-- Exact rescaled radial variance integral
$\mathrm{Var}[X / \epsilon] = \int_{[0, \infty)} (x / \epsilon - \mathbb{E}[X] / \epsilon)^2
w(x)\,dx = \mathrm{spiderVarFormula}\,\alpha\,\beta\,\sigma / \epsilon^2$. -/
theorem integral_sq_div_sub_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (ε : ℝ) :
    ∫ x in Ici (0 : ℝ),
        (x / ε - spiderMeanFormula α β σ / ε) ^ 2 * spiderMarginalDensity α β σ x =
      spiderVarFormula α β σ / ε ^ 2 := by
  have heq : (fun x : ℝ ↦
        (x / ε - spiderMeanFormula α β σ / ε) ^ 2 * spiderMarginalDensity α β σ x) =
      fun x : ℝ ↦
        (ε ^ 2)⁻¹ * ((x - spiderMeanFormula α β σ) ^ 2 * spiderMarginalDensity α β σ x) := by
    ext x; simp only [div_eq_mul_inv]; ring
  rw [heq, integral_const_mul, integral_sq_sub_spiderMarginalDensity hα β hσ, div_eq_inv_mul]

/-- Rescaled zero-drift stationary spider mean under $\sigma = \sqrt{\alpha N}\,\epsilon$:
$\mathbb{E}[X / \epsilon] = \sqrt{N} / \sqrt{\pi}$ for $\alpha > 0$ and $\epsilon > 0$. -/
theorem spiderMeanFormula_zero_scaled {α : ℝ} (hα : 0 < α) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    spiderMeanFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε) / ε =
      Real.sqrt (N : ℝ) / Real.sqrt Real.pi := by
  rw [spiderMeanFormula_zero, Real.sqrt_mul hα.le (N : ℝ), Real.sqrt_mul Real.pi_pos.le α]
  field_simp [(Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hε.ne']

/-- Rescaled zero-drift stationary spider variance under $\sigma = \sqrt{\alpha N}\,\epsilon$:
$\mathrm{Var}[X / \epsilon] = N (1 / 2 - 1 / \pi)$ for $\alpha > 0$ and $\epsilon > 0$. -/
theorem spiderVarFormula_zero_scaled {α : ℝ} (hα : 0 < α) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    spiderVarFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε) / ε ^ 2 =
      (N : ℝ) * (1 / 2 - 1 / Real.pi) := by
  rw [spiderVarFormula_zero, mul_pow, Real.sq_sqrt (mul_nonneg hα.le (Nat.cast_nonneg N))]
  field_simp [hα.ne', hε.ne', Real.pi_pos.ne']

/-- Mean asymptotic equivalence $\mathbb{E}[\mathcal{N}] \sim \mathbb{E}[X / \epsilon_N]$ as
$N \to \infty$ at $\varrho = 1$ and $\beta = 0$ for any positive spatial step sequence
$\epsilon_N > 0$. -/
theorem statMean_eq_one_isEquivalent_spiderMean {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε : ∀ N, 0 < ε N) :
    statMeanFormula 1 ~[atTop]
      fun N : ℕ ↦ spiderMeanFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε N) / ε N :=
  statMean_eq_one_isEquivalent.congr_right
    (Eventually.of_forall fun N ↦ (spiderMeanFormula_zero_scaled hα N (hε N)).symm)

/-- Constant-step mean asymptotic equivalence $\mathbb{E}[\mathcal{N}] \sim
\mathbb{E}[X / \epsilon]$ as $N \to \infty$ for fixed $\epsilon > 0$. -/
theorem statMean_eq_one_isEquivalent_spiderMean_const {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    statMeanFormula 1 ~[atTop]
      fun N : ℕ ↦ spiderMeanFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε) / ε :=
  statMean_eq_one_isEquivalent_spiderMean hα (fun _ ↦ hε)

/-- Variance asymptotic equivalence $\mathrm{Var}[\mathcal{N}] \sim \mathrm{Var}[X / \epsilon_N]$ as
$N \to \infty$ at $\varrho = 1$ and $\beta = 0$ for any positive spatial step sequence
$\epsilon_N > 0$. -/
theorem statVar_eq_one_isEquivalent_spiderVar {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε : ∀ N, 0 < ε N) :
    statVarFormula 1 ~[atTop]
      fun N : ℕ ↦ spiderVarFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε N) / (ε N) ^ 2 := by
  have hcpos : 0 < 1 / 2 - 1 / Real.pi := by
    rw [sub_pos, div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_d2]
  have hsub : (fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / Real.pi) -
      1 / 2 * Real.sqrt (N : ℝ) / Real.sqrt Real.pi) ~[atTop]
      fun N : ℕ ↦ (N : ℝ) * (1 / 2 - 1 / Real.pi) := by
    refine IsEquivalent.refl.sub_isLittleO ?_
    have hsqrt : (fun N : ℕ ↦ 1 / 2 * Real.sqrt (N : ℝ) / Real.sqrt Real.pi) =o[atTop]
        fun N : ℕ ↦ (N : ℝ) := by
      refine isLittleO_of_tendsto
        (fun N h ↦ by have h0 : N = 0 := Nat.cast_eq_zero.mp h; subst h0; simp) ?_
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (2 * Real.sqrt Real.pi * Real.sqrt (N : ℝ)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      field_simp [(Real.sqrt_pos.mpr hNpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hNpos.ne']
      linarith [hsq]
    exact hsqrt.trans_isBigO (((isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop).const_mul_right
      hcpos.ne').congr_right fun _ ↦ mul_comm _ _)
  exact (statVar_eq_one_isEquivalent.trans hsub).congr_right
    (Eventually.of_forall fun N ↦ (spiderVarFormula_zero_scaled hα N (hε N)).symm)

/-- Constant-step variance asymptotic equivalence
$\mathrm{Var}[\mathcal{N}] \sim \mathrm{Var}[X / \epsilon]$ as $N \to \infty$ for fixed
$\epsilon > 0$. -/
theorem statVar_eq_one_isEquivalent_spiderVar_const {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    statVarFormula 1 ~[atTop]
      fun N : ℕ ↦ spiderVarFormula α 0 (Real.sqrt (α * (N : ℝ)) * ε) / ε ^ 2 :=
  statVar_eq_one_isEquivalent_spiderVar hα (fun _ ↦ hε)

end DiscreteContinuousComparisons

end Papers.arxiv_2201_03977
