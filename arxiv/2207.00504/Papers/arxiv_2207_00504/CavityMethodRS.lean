module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Temperature Replica-Symmetric Cavity Equations, Free Energy, and Internal Energy

This module formalizes the finite-temperature Replica-Symmetric (RS) cavity method for binary
XORSAT / closest vector lossy compression (`arXiv:2207.00504v2`, Appendix B.1,
) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Residual degree distributions (`endDegreeResidual`, `excessDegreeResidual`)**:
   Formalizes `(37)` (`\tilde{λ}_d = d λ_d / ∑ i λ_i`) and the excess-degree shift
   `excessDegreeResidual w dMax d = endDegreeResidual w dMax (d + 1)` required in the recursive
   cavity equations `(30)`, `(32)`, `(177)`, `(239)`, and `(248)`.
2. **Single-edge BP star operators (`bpVarOp`, `bpFactorOp`, `bpVarNorm`, `bpFactorNorm`)**:
   Defines finite-`T` message updates on `SpinMsg := ZMod 2 → ℝ`, proves the crucial normalization
   identity `bpFactorNorm_eq_one` (`\hat{z}_{a→i} = 1` on probability laws), probability
   preservation, `[0, 1]` bounds, and measurability.
3. **RS distributional fixed-point equations, free energy, and internal energy**:
   Defines `IsRSMeasureFixedPoint` (`(30)-(32)`), `rsNegBetaFreeEnergy` (`-β F^{rs}` in
   `(41)-(48)`), `rsInternalEnergy` (`E^{rs}` in `(51)-(56)`), and `rsDistortion`, proves
   `E^{rs} ∈ [-1, 1]` and `D^{rs} ∈ [0, 1]`, and constructs a nontrivial RS fixed point at `β = 0`
   (`P = Q = δ_{(1/2, 1/2)}`, `E^{rs} = 0`, `D^{rs} = 1 / 2`).

## Source correspondence

* `sections/cavity_method_equations.tex:28-56`: RS distributional equations `(30)-(32)`, residual
  degrees `(37)`, free energy `(41)-(48)`, and internal energy `(51)-(56)`.

## Formalization Notes

* `sections/cavity_method_equations.tex:37` defines `\tilde{λ}_d = d λ_d / ∑_i i λ_i` (the total
  degree `d` of the node reached along a uniformly random edge), whereas the cavity equations
  `(30)`, `(32)`, `(177)`, `(239)`, and `(248)` index by excess degree `d - 1` (`d = 0..d_{max}-1`
  as written explicitly in `(177)`). Witnessed for a `(2, 3)`-regular degree profile in
  `exists_endDegreeResidual_ne_excessDegreeResidual`.
-/

public section

namespace Papers.arxiv_2207_00504

open Finset MeasureTheory ProbabilityTheory

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-! ### 1. Residual Degree Distributions and Excess-Degree Erratum -/

section ResidualDegrees

/-- End-node degree distribution `d w_d / ∑_{i=1}^{dMax} i w_i` reached along a random edge
(`(37)`). -/
noncomputable def endDegreeResidual (w : ℕ → ℝ) (dMax d : ℕ) : ℝ :=
  if d ∈ Finset.Icc 1 dMax then (d : ℝ) * w d / profileAvgDeg w dMax else 0

/-- Definitional unfolding of `endDegreeResidual`. -/
theorem endDegreeResidual_def (w : ℕ → ℝ) (dMax : ℕ) :
    endDegreeResidual w dMax = fun d ↦
      if d ∈ Finset.Icc 1 dMax then (d : ℝ) * w d / profileAvgDeg w dMax else 0 := by rfl

/-- Pointwise evaluation of `endDegreeResidual`. -/
@[simp, grind =]
theorem endDegreeResidual_apply (w : ℕ → ℝ) (dMax d : ℕ) :
    endDegreeResidual w dMax d =
      if d ∈ Finset.Icc 1 dMax then (d : ℝ) * w d / profileAvgDeg w dMax else 0 := by rfl

/-- Edge-excess residual degree distribution giving probability of `d` remaining incident edges
(i.e. total node degree `d + 1`), used in `(30)`, `(32)`, `(177)`, and `(239)`. -/
noncomputable def excessDegreeResidual (w : ℕ → ℝ) (dMax d : ℕ) : ℝ :=
  endDegreeResidual w dMax (d + 1)

/-- Definitional unfolding of `excessDegreeResidual`. -/
theorem excessDegreeResidual_def (w : ℕ → ℝ) (dMax : ℕ) :
    excessDegreeResidual w dMax = fun d ↦ endDegreeResidual w dMax (d + 1) := by rfl

/-- Pointwise evaluation of `excessDegreeResidual`. -/
@[simp, grind =]
theorem excessDegreeResidual_apply (w : ℕ → ℝ) (dMax d : ℕ) :
    excessDegreeResidual w dMax d = endDegreeResidual w dMax (d + 1) := by rfl

/-- Nonnegativity of `endDegreeResidual` for nonnegative degree weights. -/
theorem endDegreeResidual_nonneg {w : ℕ → ℝ} {dMax : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 dMax, 0 ≤ w i) (d : ℕ) :
    0 ≤ endDegreeResidual w dMax d := by
  rw [endDegreeResidual_apply]
  split_ifs with hd
  · have havg : 0 ≤ profileAvgDeg w dMax := by
      rw [profileAvgDeg_apply]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg i) (hw i hi)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hw d hd)) havg
  · exact le_rfl

/-- Nonnegativity of `excessDegreeResidual` for nonnegative degree weights. -/
theorem excessDegreeResidual_nonneg {w : ℕ → ℝ} {dMax : ℕ}
    (hw : ∀ i ∈ Finset.Icc 1 dMax, 0 ≤ w i) (d : ℕ) :
    0 ≤ excessDegreeResidual w dMax d :=
  endDegreeResidual_nonneg hw (d + 1)

/-- Normalization `∑_{d=1}^{dMax} endDegreeResidual w dMax d = 1` when `0 < profileAvgDeg`. -/
theorem sum_endDegreeResidual_eq_one {w : ℕ → ℝ} {dMax : ℕ}
    (havg : 0 < profileAvgDeg w dMax) :
    ∑ d ∈ Finset.Icc 1 dMax, endDegreeResidual w dMax d = 1 := by
  have hsum : ∑ d ∈ Finset.Icc 1 dMax, endDegreeResidual w dMax d =
      ∑ d ∈ Finset.Icc 1 dMax, (d : ℝ) * w d / profileAvgDeg w dMax :=
    Finset.sum_congr rfl fun d hd ↦ by
      rw [endDegreeResidual_apply, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  rw [hsum, ← Finset.sum_div, ← profileAvgDeg_apply, div_self havg.ne']

/-- Normalization `∑_{d=0}^{dMax - 1} excessDegreeResidual w dMax d = 1` when
`0 < profileAvgDeg`. -/
theorem sum_excessDegreeResidual_eq_one {w : ℕ → ℝ} {dMax : ℕ}
    (havg : 0 < profileAvgDeg w dMax) :
    ∑ d ∈ Finset.range dMax, excessDegreeResidual w dMax d = 1 := by
  have hbij : ∑ d ∈ Finset.range dMax, excessDegreeResidual w dMax d =
      ∑ d ∈ Finset.Icc 1 dMax, endDegreeResidual w dMax d := by
    refine Finset.sum_bij (fun d _ ↦ d + 1) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_range] at hd
      exact Finset.mem_Icc.mpr ⟨by omega, hd⟩
    · intro d₁ _ d₂ _ h
      omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro d _
      rw [excessDegreeResidual_apply]
  rw [hbij, sum_endDegreeResidual_eq_one havg]

/-- Concrete `(2, 3)`-regular degree-profile witness demonstrating the index discrepancy between
literal `(37)` (`endDegreeResidual`) and the excess-degree weights `excessDegreeResidual` used in
`(30)`, `(32)`, `(177)`, and `(239)`. -/
theorem exists_endDegreeResidual_ne_excessDegreeResidual :
    ∃ (lam p : ℕ → ℝ),
      (∀ i ∈ Finset.Icc 1 3, 0 ≤ lam i) ∧ (∑ i ∈ Finset.Icc 1 3, lam i = 1) ∧
      (∀ j ∈ Finset.Icc 1 3, 0 ≤ p j) ∧ (∑ j ∈ Finset.Icc 1 3, p j = 1) ∧
      endDegreeResidual lam 3 2 = 1 ∧ excessDegreeResidual lam 3 2 = 0 ∧
      excessDegreeResidual lam 3 1 = 1 ∧ endDegreeResidual p 3 3 = 1 ∧
      excessDegreeResidual p 3 2 = 1 ∧
      endDegreeResidual lam 3 2 ≠ excessDegreeResidual lam 3 2 := by
  let lam : ℕ → ℝ := fun d ↦ if d = 2 then 1 else 0
  let p : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
  refine ⟨lam, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; dsimp [lam]; split_ifs <;> norm_num
  · simp [lam]
  · intro j _; dsimp [p]; split_ifs <;> norm_num
  · simp [p]
  · simp [endDegreeResidual_apply, lam]
  · simp [excessDegreeResidual_apply, endDegreeResidual_apply, lam]
  · simp [excessDegreeResidual_apply, endDegreeResidual_apply, lam]
  · simp [endDegreeResidual_apply, p]
  · simp [excessDegreeResidual_apply, endDegreeResidual_apply, p]
  · simp [excessDegreeResidual_apply, endDegreeResidual_apply, lam]

end ResidualDegrees

/-! ### 2. Single-Edge Finite-`T` BP Star Operators -/

section BPStarOperators

/-- Binary spin probability law on `ZMod 2`. -/
abbrev SpinMsg : Type := ZMod 2 → ℝ

/-- Unnormalized variable-to-factor BP update `exp(β s σ) ∏_{a=1}^d mHat_a(σ)`. -/
noncomputable def bpVarUnnorm (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) (x : ZMod 2) : ℝ :=
  Real.exp (β * s * spinOfBit x) * ∏ a : Fin d, mHat a x

/-- Definitional unfolding of `bpVarUnnorm`. -/
theorem bpVarUnnorm_def (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) :
    bpVarUnnorm β s mHat = fun x ↦
      Real.exp (β * s * spinOfBit x) * ∏ a : Fin d, mHat a x := by rfl

/-- Pointwise evaluation of `bpVarUnnorm`. -/
@[simp, grind =]
theorem bpVarUnnorm_apply (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) (x : ZMod 2) :
    bpVarUnnorm β s mHat x = Real.exp (β * s * spinOfBit x) * ∏ a : Fin d, mHat a x := by rfl

/-- Normalization constant `z_{i→a}` / `Z_i` (`(44)`, `(90)`). -/
noncomputable def bpVarNorm (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) : ℝ :=
  ∑ x : ZMod 2, bpVarUnnorm β s mHat x

/-- Definitional unfolding of `bpVarNorm`. -/
theorem bpVarNorm_def (β s : ℝ) {d : ℕ} :
    (bpVarNorm β s : (Fin d → SpinMsg) → ℝ) = fun mHat ↦
      ∑ x : ZMod 2, bpVarUnnorm β s mHat x := by rfl

/-- Pointwise evaluation of `bpVarNorm`. -/
@[simp, grind =]
theorem bpVarNorm_apply (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) :
    bpVarNorm β s mHat = ∑ x : ZMod 2, bpVarUnnorm β s mHat x := by rfl

/-- Normalized variable-to-factor BP star operator `f^{bp}(mHat_1, ..., mHat_d; s)` (`(31)`). -/
noncomputable def bpVarOp (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) : SpinMsg :=
  fun x ↦ bpVarUnnorm β s mHat x / bpVarNorm β s mHat

/-- Definitional unfolding of `bpVarOp`. -/
theorem bpVarOp_def (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) :
    bpVarOp β s mHat = fun x ↦ bpVarUnnorm β s mHat x / bpVarNorm β s mHat := by rfl

/-- Pointwise evaluation of `bpVarOp`. -/
@[simp, grind =]
theorem bpVarOp_apply (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) (x : ZMod 2) :
    bpVarOp β s mHat x = bpVarUnnorm β s mHat x / bpVarNorm β s mHat := by rfl

/-- Unnormalized hard-constraint factor-to-variable BP sum
`∑_y I[x₀ + ∑_j y_j = 0] ∏_j m_j(y_j)`. -/
def bpFactorUnnorm {k : ℕ} (m : Fin k → SpinMsg) (x₀ : ZMod 2) : ℝ :=
  ∑ y : Fin k → ZMod 2, if x₀ + ∑ j, y j = 0 then ∏ j : Fin k, m j (y j) else 0

/-- Definitional unfolding of `bpFactorUnnorm`. -/
theorem bpFactorUnnorm_def {k : ℕ} (m : Fin k → SpinMsg) :
    bpFactorUnnorm m = fun x₀ ↦
      ∑ y : Fin k → ZMod 2, if x₀ + ∑ j, y j = 0 then ∏ j : Fin k, m j (y j) else 0 := by rfl

/-- Pointwise evaluation of `bpFactorUnnorm`. -/
@[simp, grind =]
theorem bpFactorUnnorm_apply {k : ℕ} (m : Fin k → SpinMsg) (x₀ : ZMod 2) :
    bpFactorUnnorm m x₀ =
      ∑ y : Fin k → ZMod 2, if x₀ + ∑ j, y j = 0 then ∏ j : Fin k, m j (y j) else 0 := by rfl

/-- Factor-to-variable BP normalization `\hat{z}_{a→i}` (`(92)`). -/
def bpFactorNorm {k : ℕ} (m : Fin k → SpinMsg) : ℝ :=
  ∑ x₀ : ZMod 2, bpFactorUnnorm m x₀

/-- Definitional unfolding of `bpFactorNorm`. -/
theorem bpFactorNorm_def {k : ℕ} :
    (bpFactorNorm : (Fin k → SpinMsg) → ℝ) = fun m ↦ ∑ x₀ : ZMod 2, bpFactorUnnorm m x₀ := by rfl

/-- Pointwise evaluation of `bpFactorNorm`. -/
@[simp, grind =]
theorem bpFactorNorm_apply {k : ℕ} (m : Fin k → SpinMsg) :
    bpFactorNorm m = ∑ x₀ : ZMod 2, bpFactorUnnorm m x₀ := by rfl

/-- Factor partition term `Z_a(m_1, ..., m_k) = ∑_y I[∑_j y_j = 0] ∏_j m_j(y_j)`
(`(45)`, `(104)`, `(117)`). -/
def bpFactorPartition {k : ℕ} (m : Fin k → SpinMsg) : ℝ :=
  bpFactorUnnorm m 0

/-- Definitional unfolding of `bpFactorPartition`. -/
theorem bpFactorPartition_def {k : ℕ} :
    (bpFactorPartition : (Fin k → SpinMsg) → ℝ) = fun m ↦ bpFactorUnnorm m 0 := by rfl

/-- Pointwise evaluation of `bpFactorPartition`. -/
@[simp, grind =]
theorem bpFactorPartition_apply {k : ℕ} (m : Fin k → SpinMsg) :
    bpFactorPartition m = bpFactorUnnorm m 0 := by rfl

/-- Normalized factor-to-variable BP star operator `\hat{f}^{bp}(m_1, ..., m_k)` (`(32)`). -/
noncomputable def bpFactorOp {k : ℕ} (m : Fin k → SpinMsg) : SpinMsg :=
  fun x₀ ↦ bpFactorUnnorm m x₀ / bpFactorNorm m

/-- Definitional unfolding of `bpFactorOp`. -/
theorem bpFactorOp_def {k : ℕ} (m : Fin k → SpinMsg) :
    bpFactorOp m = fun x₀ ↦ bpFactorUnnorm m x₀ / bpFactorNorm m := by rfl

/-- Pointwise evaluation of `bpFactorOp`. -/
@[simp, grind =]
theorem bpFactorOp_apply {k : ℕ} (m : Fin k → SpinMsg) (x₀ : ZMod 2) :
    bpFactorOp m x₀ = bpFactorUnnorm m x₀ / bpFactorNorm m := by rfl

/-- Edge partition normalization `Z_{ia}(m, mHat) = ∑_σ m(σ) mHat(σ)` (`(46)`, `(106)`). -/
def bpEdgeNorm (m mHat : SpinMsg) : ℝ :=
  ∑ x : ZMod 2, m x * mHat x

/-- Definitional unfolding of `bpEdgeNorm`. -/
theorem bpEdgeNorm_def :
    bpEdgeNorm = fun m mHat : SpinMsg ↦ ∑ x : ZMod 2, m x * mHat x := by rfl

/-- Pointwise evaluation of `bpEdgeNorm`. -/
@[simp, grind =]
theorem bpEdgeNorm_apply (m mHat : SpinMsg) :
    bpEdgeNorm m mHat = ∑ x : ZMod 2, m x * mHat x := by rfl

/-- Every coordinate of `m : SpinMsg` satisfying `IsProbDist m` lies in `[0, 1]`. -/
theorem isProbDist_mem_Icc {m : SpinMsg} (hm : IsProbDist m) (x : ZMod 2) :
    m x ∈ Set.Icc 0 1 :=
  hm.mem_Icc x

/-- Nonnegativity of `bpVarUnnorm` when all incoming messages are nonnegative. -/
theorem bpVarUnnorm_nonneg (β s : ℝ) {d : ℕ} {mHat : Fin d → SpinMsg}
    (hm : ∀ a x, 0 ≤ mHat a x) (x : ZMod 2) : 0 ≤ bpVarUnnorm β s mHat x := by
  rw [bpVarUnnorm_apply]
  exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun a _ ↦ hm a x)

/-- Nonnegativity of `bpVarNorm` when all incoming messages are nonnegative. -/
theorem bpVarNorm_nonneg (β s : ℝ) {d : ℕ} {mHat : Fin d → SpinMsg}
    (hm : ∀ a x, 0 ≤ mHat a x) : 0 ≤ bpVarNorm β s mHat := by
  rw [bpVarNorm_apply]
  exact Finset.sum_nonneg fun x _ ↦ bpVarUnnorm_nonneg β s hm x

/-- Pointwise `[0, 1]` bounds for `bpVarOp` on nonnegative messages. -/
theorem bpVarOp_mem_Icc (β s : ℝ) {d : ℕ} {mHat : Fin d → SpinMsg}
    (hm : ∀ a x, 0 ≤ mHat a x) (x : ZMod 2) :
    bpVarOp β s mHat x ∈ Set.Icc 0 1 := by
  rw [bpVarOp_apply]
  have hnum : 0 ≤ bpVarUnnorm β s mHat x := bpVarUnnorm_nonneg β s hm x
  have hden : 0 ≤ bpVarNorm β s mHat := bpVarNorm_nonneg β s hm
  refine ⟨div_nonneg hnum hden, ?_⟩
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos, bpVarNorm_apply]
    exact Finset.single_le_sum (fun y _ ↦ bpVarUnnorm_nonneg β s hm y) (Finset.mem_univ x)

/-- When `0 < bpVarNorm β s mHat` and incoming messages are nonnegative, `bpVarOp` is a
probability distribution on `ZMod 2`. -/
theorem isProbDist_bpVarOp (β s : ℝ) {d : ℕ} {mHat : Fin d → SpinMsg}
    (hm : ∀ a x, 0 ≤ mHat a x) (hz : 0 < bpVarNorm β s mHat) :
    IsProbDist (bpVarOp β s mHat) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ (bpVarOp_mem_Icc β s hm x).1, ?_⟩
  simp_rw [bpVarOp_apply, ← Finset.sum_div, ← bpVarNorm_apply]
  exact div_self hz.ne'

/-- Nonnegativity of `bpFactorUnnorm` when all incoming messages are nonnegative. -/
theorem bpFactorUnnorm_nonneg {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j x, 0 ≤ m j x) (x₀ : ZMod 2) : 0 ≤ bpFactorUnnorm m x₀ := by
  rw [bpFactorUnnorm_apply]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ ↦ hm j (y j)
  · exact le_rfl

/-- Exact factorization of `bpFactorNorm m` into `∏ j, ∑ x, m j x`. -/
theorem bpFactorNorm_eq_prod_sum {k : ℕ} (m : Fin k → SpinMsg) :
    bpFactorNorm m = ∏ j : Fin k, ∑ x : ZMod 2, m j x := by
  rw [bpFactorNorm_apply]
  simp_rw [bpFactorUnnorm_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin k → ZMod 2,
      (∑ x₀ : ZMod 2, if x₀ + ∑ j, y j = 0 then ∏ j : Fin k, m j (y j) else 0) =
        ∏ j : Fin k, m j (y j) := fun y ↦ by
    have huniq : ∀ x₀ : ZMod 2, x₀ + ∑ j, y j = 0 ↔ x₀ = ∑ j, y j := fun x₀ ↦ by
      revert x₀
      generalize ∑ j, y j = s
      revert s
      decide
    simp_rw [huniq]
    rw [Finset.sum_eq_single (∑ j, y j) (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  simp_rw [hinner]
  exact (Fintype.prod_sum (fun j x ↦ m j x)).symm

/-- Key identity (`(154)`): whenever every incoming message sums to `1`, `bpFactorNorm m = 1`
identically. -/
theorem bpFactorNorm_eq_one {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, ∑ x : ZMod 2, m j x = 1) :
    bpFactorNorm m = 1 := by
  rw [bpFactorNorm_eq_prod_sum, Finset.prod_eq_one fun j _ ↦ hm j]

/-- Specialization of `bpFactorNorm_eq_one` to `IsProbDist` inputs. -/
theorem bpFactorNorm_eq_one_of_isProbDist {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, IsProbDist (m j)) :
    bpFactorNorm m = 1 :=
  bpFactorNorm_eq_one fun j ↦ (hm j).sum_eq_one

/-- When `∀ j, ∑ x, m j x = 1`, `bpFactorOp m` reduces directly to `bpFactorUnnorm m`. -/
theorem bpFactorOp_eq_bpFactorUnnorm {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, ∑ x : ZMod 2, m j x = 1) :
    bpFactorOp m = bpFactorUnnorm m := by
  ext x₀
  rw [bpFactorOp_apply, bpFactorNorm_eq_one hm, div_one]

/-- Pointwise `[0, 1]` bounds for `bpFactorUnnorm` on probability-distribution inputs. -/
theorem bpFactorUnnorm_mem_Icc {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, IsProbDist (m j)) (x₀ : ZMod 2) :
    bpFactorUnnorm m x₀ ∈ Set.Icc 0 1 := by
  have hnn : ∀ y : ZMod 2, 0 ≤ bpFactorUnnorm m y :=
    bpFactorUnnorm_nonneg fun j x ↦ (hm j).nonneg x
  refine ⟨hnn x₀, ?_⟩
  rw [← bpFactorNorm_eq_one_of_isProbDist hm, bpFactorNorm_apply]
  exact Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_univ x₀)

/-- `bpFactorOp` preserves `IsProbDist`. -/
theorem isProbDist_bpFactorOp {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, IsProbDist (m j)) :
    IsProbDist (bpFactorOp m) := by
  rw [bpFactorOp_eq_bpFactorUnnorm fun j ↦ (hm j).sum_eq_one]
  refine isProbDist_iff.mpr ⟨bpFactorUnnorm_nonneg fun j x ↦ (hm j).nonneg x, ?_⟩
  rw [← bpFactorNorm_apply, bpFactorNorm_eq_one_of_isProbDist hm]

/-- `bpFactorPartition` lies in `[0, 1]` on probability-distribution inputs. -/
theorem bpFactorPartition_mem_Icc {k : ℕ} {m : Fin k → SpinMsg}
    (hm : ∀ j : Fin k, IsProbDist (m j)) :
    bpFactorPartition m ∈ Set.Icc 0 1 :=
  bpFactorUnnorm_mem_Icc hm 0

/-- `bpEdgeNorm m mHat` lies in `[0, 1]` on probability-distribution inputs. -/
theorem bpEdgeNorm_mem_Icc {m mHat : SpinMsg} (hm : IsProbDist m) (hmHat : IsProbDist mHat) :
    bpEdgeNorm m mHat ∈ Set.Icc 0 1 := by
  rw [bpEdgeNorm_apply]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm.nonneg x) (hmHat.nonneg x), ?_⟩
  calc ∑ x : ZMod 2, m x * mHat x
      ≤ ∑ x : ZMod 2, m x * 1 :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hmHat.le_one x) (hm.nonneg x)
    _ = 1 := by simpa using hm.sum_eq_one

/-- Measurability of `bpVarUnnorm β s · x`. -/
theorem measurable_bpVarUnnorm (β s : ℝ) (d : ℕ) (x : ZMod 2) :
    Measurable fun mHat : Fin d → SpinMsg ↦ bpVarUnnorm β s mHat x := by
  simp_rw [bpVarUnnorm_apply]
  refine Measurable.const_mul (Finset.measurable_fun_prod _ fun a _ ↦ ?_) _
  exact (measurable_pi_apply x).comp (measurable_pi_apply a)

/-- Measurability of `bpVarNorm β s`. -/
theorem measurable_bpVarNorm (β s : ℝ) (d : ℕ) :
    Measurable (bpVarNorm β s : (Fin d → SpinMsg) → ℝ) := by
  simp_rw [bpVarNorm_def]
  exact Finset.measurable_fun_sum _ fun x _ ↦ measurable_bpVarUnnorm β s d x

/-- Measurability of `bpVarOp β s`. -/
theorem measurable_bpVarOp (β s : ℝ) (d : ℕ) :
    Measurable (bpVarOp β s : (Fin d → SpinMsg) → SpinMsg) := by
  refine Measurable.of_eval fun x ↦ ?_
  simp_rw [bpVarOp_apply]
  exact (measurable_bpVarUnnorm β s d x).div (measurable_bpVarNorm β s d)

/-- Measurability of `bpFactorUnnorm · x₀`. -/
theorem measurable_bpFactorUnnorm (k : ℕ) (x₀ : ZMod 2) :
    Measurable fun m : Fin k → SpinMsg ↦ bpFactorUnnorm m x₀ := by
  simp_rw [bpFactorUnnorm_apply]
  refine Finset.measurable_fun_sum _ fun y _ ↦ ?_
  by_cases hy : x₀ + ∑ j, y j = 0
  · simp only [hy, ↓reduceIte]
    exact Finset.measurable_fun_prod _ fun j _ ↦
      (measurable_pi_apply (y j)).comp (measurable_pi_apply j)
  · simp only [hy, ↓reduceIte]
    exact measurable_const

/-- Measurability of `bpFactorNorm`. -/
theorem measurable_bpFactorNorm (k : ℕ) :
    Measurable (bpFactorNorm : (Fin k → SpinMsg) → ℝ) := by
  simp_rw [bpFactorNorm_def]
  exact Finset.measurable_fun_sum _ fun x₀ _ ↦ measurable_bpFactorUnnorm k x₀

/-- Measurability of `bpFactorPartition`. -/
theorem measurable_bpFactorPartition (k : ℕ) :
    Measurable (bpFactorPartition : (Fin k → SpinMsg) → ℝ) := by
  simp_rw [bpFactorPartition_def]
  exact measurable_bpFactorUnnorm k 0

/-- Measurability of `bpFactorOp`. -/
theorem measurable_bpFactorOp (k : ℕ) :
    Measurable (bpFactorOp : (Fin k → SpinMsg) → SpinMsg) := by
  refine Measurable.of_eval fun x₀ ↦ ?_
  simp_rw [bpFactorOp_apply]
  exact (measurable_bpFactorUnnorm k x₀).div (measurable_bpFactorNorm k)

/-- Measurability of `bpEdgeNorm` on `SpinMsg × SpinMsg`. -/
theorem measurable_bpEdgeNorm :
    Measurable fun p : SpinMsg × SpinMsg ↦ bpEdgeNorm p.1 p.2 := by
  simp_rw [bpEdgeNorm_apply]
  exact Finset.measurable_fun_sum _ fun x _ ↦
    ((measurable_pi_apply x).comp measurable_fst).mul ((measurable_pi_apply x).comp measurable_snd)

end BPStarOperators

/-! ### 3. Finite-`T` RS Fixed-Point Equations, Free Energy, and Internal Energy -/

section RSCavity

/-- Pushforward of `Q^⊗d` under `bpVarOp β s`. -/
noncomputable def bpStarPushforwardVar (Q : Measure SpinMsg) (β s : ℝ) (d : ℕ) : Measure SpinMsg :=
  Measure.map (bpVarOp β s) (Measure.pi fun _ : Fin d ↦ Q)

/-- Definitional unfolding of `bpStarPushforwardVar`. -/
theorem bpStarPushforwardVar_def (Q : Measure SpinMsg) (β s : ℝ) (d : ℕ) :
    bpStarPushforwardVar Q β s d =
      Measure.map (bpVarOp β s) (Measure.pi fun _ : Fin d ↦ Q) := by rfl

/-- Characterization of `bpStarPushforwardVar`. -/
@[simp, grind =]
theorem bpStarPushforwardVar_apply (Q : Measure SpinMsg) (β s : ℝ) (d : ℕ) :
    bpStarPushforwardVar Q β s d =
      Measure.map (bpVarOp β s) (Measure.pi fun _ : Fin d ↦ Q) := by rfl

/-- Pushforward of `P^⊗k` under `bpFactorOp`. -/
noncomputable def bpStarPushforwardFactor (P : Measure SpinMsg) (k : ℕ) : Measure SpinMsg :=
  Measure.map bpFactorOp (Measure.pi fun _ : Fin k ↦ P)

/-- Definitional unfolding of `bpStarPushforwardFactor`. -/
theorem bpStarPushforwardFactor_def (P : Measure SpinMsg) (k : ℕ) :
    bpStarPushforwardFactor P k = Measure.map bpFactorOp (Measure.pi fun _ : Fin k ↦ P) := by rfl

/-- Characterization of `bpStarPushforwardFactor`. -/
@[simp, grind =]
theorem bpStarPushforwardFactor_apply (P : Measure SpinMsg) (k : ℕ) :
    bpStarPushforwardFactor P k = Measure.map bpFactorOp (Measure.pi fun _ : Fin k ↦ P) := by rfl

/-- Right-hand side mixture of the RS variable-to-factor distributional equation `(30)` using
`excessDegreeResidual`. -/
noncomputable def rsVarUpdateMeasure (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Q : Measure SpinMsg) : Measure SpinMsg :=
  ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
    (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2, bpStarPushforwardVar Q β (spinOfBit y) d)

/-- Definitional unfolding of `rsVarUpdateMeasure`. -/
theorem rsVarUpdateMeasure_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) :
    rsVarUpdateMeasure lam dMax β = fun Q ↦
      ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
        (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2, bpStarPushforwardVar Q β (spinOfBit y) d) := by
  rfl

/-- Characterization of `rsVarUpdateMeasure`. -/
@[simp, grind =]
theorem rsVarUpdateMeasure_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Q : Measure SpinMsg) :
    rsVarUpdateMeasure lam dMax β Q =
      ∑ d ∈ Finset.range dMax, ENNReal.ofReal (excessDegreeResidual lam dMax d) •
        (ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2, bpStarPushforwardVar Q β (spinOfBit y) d) := by
  rfl

/-- Right-hand side mixture of the RS factor-to-variable distributional equation `(32)` using
`excessDegreeResidual`. -/
noncomputable def rsFactorUpdateMeasure (p : ℕ → ℝ) (kMax : ℕ)
    (P : Measure SpinMsg) : Measure SpinMsg :=
  ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
    bpStarPushforwardFactor P k

/-- Definitional unfolding of `rsFactorUpdateMeasure`. -/
theorem rsFactorUpdateMeasure_def (p : ℕ → ℝ) (kMax : ℕ) :
    rsFactorUpdateMeasure p kMax = fun P ↦
      ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
        bpStarPushforwardFactor P k := by rfl

/-- Characterization of `rsFactorUpdateMeasure`. -/
@[simp, grind =]
theorem rsFactorUpdateMeasure_apply (p : ℕ → ℝ) (kMax : ℕ) (P : Measure SpinMsg) :
    rsFactorUpdateMeasure p kMax P =
      ∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k) •
        bpStarPushforwardFactor P k := by rfl

/-- Finite-temperature Replica-Symmetric (RS) distributional fixed-point equations `(30)-(32)`. -/
def IsRSMeasureFixedPoint (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) : Prop :=
  P = rsVarUpdateMeasure lam dMax β Q ∧ Q = rsFactorUpdateMeasure p kMax P

/-- Definitional unfolding of `IsRSMeasureFixedPoint`. -/
theorem isRSMeasureFixedPoint_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) :
    IsRSMeasureFixedPoint lam p dMax kMax β P Q =
      (P = rsVarUpdateMeasure lam dMax β Q ∧ Q = rsFactorUpdateMeasure p kMax P) := by rfl

/-- Characterization of `IsRSMeasureFixedPoint`. -/
@[simp, grind =]
theorem isRSMeasureFixedPoint_iff (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) :
    IsRSMeasureFixedPoint lam p dMax kMax β P Q ↔
      P = rsVarUpdateMeasure lam dMax β Q ∧ Q = rsFactorUpdateMeasure p kMax P := by rfl

/-- Variable-node log-partition expectation `∫ log Z_i dQ^⊗d` in `(43)-(44)`. -/
noncomputable def rsVarFreeEnergyTerm (β s : ℝ) (d : ℕ) (Q : Measure SpinMsg) : ℝ :=
  ∫ mHat : Fin d → SpinMsg, Real.log (bpVarNorm β s mHat) ∂(Measure.pi fun _ : Fin d ↦ Q)

/-- Definitional unfolding of `rsVarFreeEnergyTerm`. -/
theorem rsVarFreeEnergyTerm_def (β s : ℝ) (d : ℕ) :
    rsVarFreeEnergyTerm β s d = fun Q ↦
      ∫ mHat : Fin d → SpinMsg, Real.log (bpVarNorm β s mHat) ∂(Measure.pi fun _ : Fin d ↦ Q) := by
  rfl

/-- Pointwise evaluation of `rsVarFreeEnergyTerm`. -/
@[simp, grind =]
theorem rsVarFreeEnergyTerm_apply (β s : ℝ) (d : ℕ) (Q : Measure SpinMsg) :
    rsVarFreeEnergyTerm β s d Q =
      ∫ mHat : Fin d → SpinMsg, Real.log (bpVarNorm β s mHat) ∂(Measure.pi fun _ : Fin d ↦ Q) := by
  rfl

/-- Factor-node log-partition expectation `∫ log Z_a dP^⊗k` in `(45)`. -/
noncomputable def rsFactorFreeEnergyTerm (k : ℕ) (P : Measure SpinMsg) : ℝ :=
  ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m) ∂(Measure.pi fun _ : Fin k ↦ P)

/-- Definitional unfolding of `rsFactorFreeEnergyTerm`. -/
theorem rsFactorFreeEnergyTerm_def (k : ℕ) :
    rsFactorFreeEnergyTerm k = fun P ↦
      ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m) ∂(Measure.pi fun _ : Fin k ↦ P) := by
  rfl

/-- Pointwise evaluation of `rsFactorFreeEnergyTerm`. -/
@[simp, grind =]
theorem rsFactorFreeEnergyTerm_apply (k : ℕ) (P : Measure SpinMsg) :
    rsFactorFreeEnergyTerm k P =
      ∫ m : Fin k → SpinMsg, Real.log (bpFactorPartition m) ∂(Measure.pi fun _ : Fin k ↦ P) := by
  rfl

/-- Edge log-partition expectation `∫ log Z_{ia} dP dQ` in `(46)`. -/
noncomputable def rsEdgeFreeEnergyTerm (P Q : Measure SpinMsg) : ℝ :=
  ∫ pq : SpinMsg × SpinMsg, Real.log (bpEdgeNorm pq.1 pq.2) ∂(P.prod Q)

/-- Definitional unfolding of `rsEdgeFreeEnergyTerm`. -/
theorem rsEdgeFreeEnergyTerm_def :
    rsEdgeFreeEnergyTerm = fun P Q ↦
      ∫ pq : SpinMsg × SpinMsg, Real.log (bpEdgeNorm pq.1 pq.2) ∂(P.prod Q) := by rfl

/-- Pointwise evaluation of `rsEdgeFreeEnergyTerm`. -/
@[simp, grind =]
theorem rsEdgeFreeEnergyTerm_apply (P Q : Measure SpinMsg) :
    rsEdgeFreeEnergyTerm P Q =
      ∫ pq : SpinMsg × SpinMsg, Real.log (bpEdgeNorm pq.1 pq.2) ∂(P.prod Q) := by rfl

/-- RS free-entropy density `-β F^{rs}(Λ, P, β)` (`(41)-(48)`). -/
noncomputable def rsNegBetaFreeEnergy (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) : ℝ :=
  (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax,
      lam d * rsVarFreeEnergyTerm β (spinOfBit y) d Q +
    (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
      p k * rsFactorFreeEnergyTerm k P -
    profileAvgDeg lam dMax * rsEdgeFreeEnergyTerm P Q

/-- Definitional unfolding of `rsNegBetaFreeEnergy`. -/
theorem rsNegBetaFreeEnergy_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ) :
    rsNegBetaFreeEnergy lam p dMax kMax β = fun P Q ↦
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax,
          lam d * rsVarFreeEnergyTerm β (spinOfBit y) d Q +
        (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
          p k * rsFactorFreeEnergyTerm k P -
        profileAvgDeg lam dMax * rsEdgeFreeEnergyTerm P Q := by rfl

/-- Pointwise evaluation of `rsNegBetaFreeEnergy`. -/
@[simp, grind =]
theorem rsNegBetaFreeEnergy_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) :
    rsNegBetaFreeEnergy lam p dMax kMax β P Q =
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax,
          lam d * rsVarFreeEnergyTerm β (spinOfBit y) d Q +
        (profileAvgDeg lam dMax / profileAvgDeg p kMax) * ∑ k ∈ Finset.Icc 1 kMax,
          p k * rsFactorFreeEnergyTerm k P -
        profileAvgDeg lam dMax * rsEdgeFreeEnergyTerm P Q := by rfl

/-- RS free-energy density `F^{rs} = -(-β F^{rs}) / β`. -/
noncomputable def rsFreeEnergy (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) : ℝ :=
  -rsNegBetaFreeEnergy lam p dMax kMax β P Q / β

/-- Definitional unfolding of `rsFreeEnergy`. -/
theorem rsFreeEnergy_def (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ) :
    rsFreeEnergy lam p dMax kMax β = fun P Q ↦
      -rsNegBetaFreeEnergy lam p dMax kMax β P Q / β := by rfl

/-- Pointwise evaluation of `rsFreeEnergy`. -/
@[simp, grind =]
theorem rsFreeEnergy_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) (β : ℝ)
    (P Q : Measure SpinMsg) :
    rsFreeEnergy lam p dMax kMax β P Q =
      -rsNegBetaFreeEnergy lam p dMax kMax β P Q / β := by rfl

/-- Single-site internal energy integrand `(∑_σ s σ e^{β s σ} ∏ mHat_a(σ)) / Z_i` (`(55)`). -/
noncomputable def rsVarEnergyIntegrand (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) : ℝ :=
  (∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s mHat σ) / bpVarNorm β s mHat

/-- Definitional unfolding of `rsVarEnergyIntegrand`. -/
theorem rsVarEnergyIntegrand_def (β s : ℝ) {d : ℕ} :
    (rsVarEnergyIntegrand β s : (Fin d → SpinMsg) → ℝ) = fun mHat ↦
      (∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s mHat σ) / bpVarNorm β s mHat := by rfl

/-- Pointwise evaluation of `rsVarEnergyIntegrand`. -/
@[simp, grind =]
theorem rsVarEnergyIntegrand_apply (β s : ℝ) {d : ℕ} (mHat : Fin d → SpinMsg) :
    rsVarEnergyIntegrand β s mHat =
      (∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s mHat σ) / bpVarNorm β s mHat := by rfl

/-- RS average internal energy density `E^{rs}(Λ, P, β)` (`(51)-(56)`). -/
noncomputable def rsInternalEnergy (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ)
    (Q : Measure SpinMsg) : ℝ :=
  -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
    ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
      ∂(Measure.pi fun _ : Fin d ↦ Q)

/-- Definitional unfolding of `rsInternalEnergy`. -/
theorem rsInternalEnergy_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) :
    rsInternalEnergy lam dMax β = fun Q ↦
      -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
        ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
          ∂(Measure.pi fun _ : Fin d ↦ Q) := by rfl

/-- Pointwise evaluation of `rsInternalEnergy`. -/
@[simp, grind =]
theorem rsInternalEnergy_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Q : Measure SpinMsg) :
    rsInternalEnergy lam dMax β Q =
      -(1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
        ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
          ∂(Measure.pi fun _ : Fin d ↦ Q) := by rfl

/-- RS predicted average Hamming distortion `D^{rs} = (1 + E^{rs}) / 2` (`(222)`, `(230)`). -/
noncomputable def rsDistortion (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Q : Measure SpinMsg) : ℝ :=
  (1 + rsInternalEnergy lam dMax β Q) / 2

/-- Definitional unfolding of `rsDistortion`. -/
theorem rsDistortion_def (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) :
    rsDistortion lam dMax β = fun Q ↦ (1 + rsInternalEnergy lam dMax β Q) / 2 := by rfl

/-- Pointwise evaluation of `rsDistortion`. -/
@[simp, grind =]
theorem rsDistortion_apply (lam : ℕ → ℝ) (dMax : ℕ) (β : ℝ) (Q : Measure SpinMsg) :
    rsDistortion lam dMax β Q = (1 + rsInternalEnergy lam dMax β Q) / 2 := by rfl

/-- Measurability of `rsVarEnergyIntegrand β s`. -/
theorem measurable_rsVarEnergyIntegrand (β s : ℝ) (d : ℕ) :
    Measurable (rsVarEnergyIntegrand β s : (Fin d → SpinMsg) → ℝ) := by
  simp_rw [rsVarEnergyIntegrand_def]
  refine (Finset.measurable_fun_sum _ fun σ _ ↦ ?_).div (measurable_bpVarNorm β s d)
  exact (measurable_bpVarUnnorm β s d σ).const_mul _

/-- Uniform bound `|rsVarEnergyIntegrand β s mHat| ≤ 1` when `|s| ≤ 1` and incoming messages are
nonnegative. -/
theorem abs_rsVarEnergyIntegrand_le_one (β : ℝ) {s : ℝ} (hs : |s| ≤ 1) {d : ℕ}
    {mHat : Fin d → SpinMsg} (hm : ∀ a x, 0 ≤ mHat a x) :
    |rsVarEnergyIntegrand β s mHat| ≤ 1 := by
  rw [rsVarEnergyIntegrand_apply, abs_div]
  have hden_nn : 0 ≤ bpVarNorm β s mHat := bpVarNorm_nonneg β s hm
  rcases eq_or_lt_of_le hden_nn with h0 | hpos
  · rw [← h0, abs_zero, div_zero]; norm_num
  · rw [abs_of_pos hpos, div_le_one hpos, bpVarNorm_apply]
    calc |∑ σ : ZMod 2, s * spinOfBit σ * bpVarUnnorm β s mHat σ|
        ≤ ∑ σ : ZMod 2, |s * spinOfBit σ * bpVarUnnorm β s mHat σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : ZMod 2, |s| * bpVarUnnorm β s mHat σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (bpVarUnnorm_nonneg β s hm σ)]
          rcases zmod2_cases σ with rfl | rfl <;> simp
      _ ≤ ∑ σ : ZMod 2, 1 * bpVarUnnorm β s mHat σ :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right hs (bpVarUnnorm_nonneg β s hm σ)
      _ = ∑ σ : ZMod 2, bpVarUnnorm β s mHat σ := by simp

private lemma ae_pi_isProbDist {Q : Measure SpinMsg} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ m ∂Q, IsProbDist m) (d : ℕ) :
    ∀ᵐ mHat : Fin d → SpinMsg ∂(Measure.pi fun _ : Fin d ↦ Q),
      ∀ a : Fin d, IsProbDist (mHat a) := by
  rw [ae_all_iff]
  intro a
  exact (measurePreserving_eval (fun _ : Fin d ↦ Q) a).quasiMeasurePreserving.ae hQ

/-- Integrability of `rsVarEnergyIntegrand β (spinOfBit y)` under `(Q)^⊗d` when `Q` is a
probability measure supported on `IsProbDist`. -/
theorem integrable_rsVarEnergyIntegrand (β : ℝ) (y : ZMod 2) (d : ℕ) {Q : Measure SpinMsg}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ m ∂Q, IsProbDist m) :
    Integrable (rsVarEnergyIntegrand β (spinOfBit y) : (Fin d → SpinMsg) → ℝ)
      (Measure.pi fun _ : Fin d ↦ Q) := by
  have hs : |spinOfBit y| ≤ 1 := by
    rcases zmod2_cases y with rfl | rfl <;> simp
  refine Integrable.of_bound
    (measurable_rsVarEnergyIntegrand β (spinOfBit y) d).aestronglyMeasurable 1 ?_
  filter_upwards [ae_pi_isProbDist hQ d] with mHat hmHat
  rw [Real.norm_eq_abs]
  exact abs_rsVarEnergyIntegrand_le_one β hs fun a x ↦ (hmHat a).nonneg x

/-- Physical range bound `rsInternalEnergy lam dMax β Q ∈ [-1, 1]` for normalized variable degree
weights and probability measures `Q` supported on `IsProbDist`. -/
theorem rsInternalEnergy_mem_Icc {lam : ℕ → ℝ} {dMax : ℕ}
    (hlam_nn : ∀ d ∈ Finset.Icc 1 dMax, 0 ≤ lam d)
    (hlam_sum : ∑ d ∈ Finset.Icc 1 dMax, lam d = 1) (β : ℝ) {Q : Measure SpinMsg}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ m ∂Q, IsProbDist m) :
    rsInternalEnergy lam dMax β Q ∈ Set.Icc (-1) 1 := by
  have hinterm : ∀ (y : ZMod 2) (d : ℕ),
      (∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
        ∂(Measure.pi fun _ : Fin d ↦ Q)) ∈ Set.Icc (-1) 1 := by
    intro y d
    have hs : |spinOfBit y| ≤ 1 := by
      rcases zmod2_cases y with rfl | rfl <;> simp
    have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ Q) := inferInstance
    have hi : Integrable (rsVarEnergyIntegrand β (spinOfBit y) : (Fin d → SpinMsg) → ℝ)
        (Measure.pi fun _ : Fin d ↦ Q) := integrable_rsVarEnergyIntegrand β y d hQ
    have hle1 : ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
        ∂(Measure.pi fun _ : Fin d ↦ Q) ≤ 1 := by
      calc ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
            ∂(Measure.pi fun _ : Fin d ↦ Q)
          ≤ ∫ _ : Fin d → SpinMsg, (1 : ℝ) ∂(Measure.pi fun _ : Fin d ↦ Q) := by
            refine integral_mono_ae hi (integrable_const 1) ?_
            filter_upwards [ae_pi_isProbDist hQ d] with mHat hmHat
            exact (abs_le.mp (abs_rsVarEnergyIntegrand_le_one β hs
              fun a x ↦ (hmHat a).nonneg x)).2
        _ = 1 := by simp
    have hge : -1 ≤ ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
        ∂(Measure.pi fun _ : Fin d ↦ Q) := by
      calc (-1 : ℝ) = ∫ _ : Fin d → SpinMsg, (-1 : ℝ) ∂(Measure.pi fun _ : Fin d ↦ Q) := by simp
        _ ≤ ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
              ∂(Measure.pi fun _ : Fin d ↦ Q) := by
            refine integral_mono_ae (integrable_const (-1)) hi ?_
            filter_upwards [ae_pi_isProbDist hQ d] with mHat hmHat
            exact (abs_le.mp (abs_rsVarEnergyIntegrand_le_one β hs
              fun a x ↦ (hmHat a).nonneg x)).1
    exact ⟨hge, hle1⟩
  have hsum_d : ∀ y : ZMod 2, (∑ d ∈ Finset.Icc 1 dMax, lam d *
      ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand β (spinOfBit y) mHat
        ∂(Measure.pi fun _ : Fin d ↦ Q)) ∈ Set.Icc (-1) 1 := fun y ↦ by
    refine ⟨?_, ?_⟩
    · calc (-1 : ℝ) = ∑ d ∈ Finset.Icc 1 dMax, lam d * (-1) := by
            rw [← Finset.sum_mul, hlam_sum, one_mul]
        _ ≤ ∑ d ∈ Finset.Icc 1 dMax, lam d * ∫ mHat, _ ∂_ :=
            Finset.sum_le_sum fun d hd ↦
              mul_le_mul_of_nonneg_left (hinterm y d).1 (hlam_nn d hd)
    · calc ∑ d ∈ Finset.Icc 1 dMax, lam d * ∫ mHat, _ ∂_
          ≤ ∑ d ∈ Finset.Icc 1 dMax, lam d * 1 :=
            Finset.sum_le_sum fun d hd ↦
              mul_le_mul_of_nonneg_left (hinterm y d).2 (hlam_nn d hd)
        _ = 1 := by simp [hlam_sum]
  rw [rsInternalEnergy_apply, zmod2_sum_univ]
  exact ⟨by linarith [(hsum_d 0).2, (hsum_d 1).2], by linarith [(hsum_d 0).1, (hsum_d 1).1]⟩

/-- Physical range bound `rsDistortion lam dMax β Q ∈ [0, 1]`. -/
theorem rsDistortion_mem_Icc {lam : ℕ → ℝ} {dMax : ℕ}
    (hlam_nn : ∀ d ∈ Finset.Icc 1 dMax, 0 ≤ lam d)
    (hlam_sum : ∑ d ∈ Finset.Icc 1 dMax, lam d = 1) (β : ℝ) {Q : Measure SpinMsg}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ m ∂Q, IsProbDist m) :
    rsDistortion lam dMax β Q ∈ Set.Icc 0 1 := by
  have hE := rsInternalEnergy_mem_Icc hlam_nn hlam_sum β hQ
  rw [rsDistortion_apply]
  exact ⟨by linarith [hE.1], by linarith [hE.2]⟩

/-- Uniform binary spin law `(1 / 2, 1 / 2)` on `ZMod 2`. -/
noncomputable def halfSpinMsg : SpinMsg := fun _ ↦ 1 / 2

/-- Definitional unfolding of `halfSpinMsg`. -/
theorem halfSpinMsg_def : halfSpinMsg = fun _ : ZMod 2 ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `halfSpinMsg`. -/
@[simp, grind =]
theorem halfSpinMsg_apply (x : ZMod 2) : halfSpinMsg x = 1 / 2 := by rfl

/-- `halfSpinMsg` is a probability distribution on `ZMod 2`. -/
theorem isProbDist_halfSpinMsg : IsProbDist halfSpinMsg := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  rw [zmod2_sum_univ]; norm_num

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (x : ι → α) : (Measure.pi fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i ↦ Measure.dirac (x i)) fun s hs ↦ ?_
  classical
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Measure.dirac_apply_of_mem hx]
    have hprod : ∀ i : ι, (Measure.dirac (x i)) (s i) = 1 := fun i ↦
      Measure.dirac_apply_of_mem (hx i (Set.mem_univ i))
    simp [hprod]
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

private lemma bpVarOp_zero_const_half (s : ℝ) (d : ℕ) :
    bpVarOp 0 s (fun _ : Fin d ↦ halfSpinMsg) = halfSpinMsg := by
  ext x
  simp [bpVarOp_apply, bpVarNorm_apply, bpVarUnnorm_apply]
  field_simp

private lemma bpFactorOp_const_half {k : ℕ} (hk : 1 ≤ k) :
    bpFactorOp (fun _ : Fin k ↦ halfSpinMsg) = halfSpinMsg := by
  have hm : ∀ j : Fin k, IsProbDist halfSpinMsg := fun _ ↦ isProbDist_halfSpinMsg
  rw [bpFactorOp_eq_bpFactorUnnorm fun j ↦ (hm j).sum_eq_one]
  let i₀ : Fin k := ⟨0, hk⟩
  let flip : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun y i ↦ if i = i₀ then y i + 1 else y i
  have hflip_inv : Function.Involutive flip := fun y ↦ by
    ext i; dsimp [flip]; split_ifs with h
    · simp [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide]
    · rfl
  have hsum_flip : ∀ y : Fin k → ZMod 2, ∑ i, flip y i = (∑ i, y i) + 1 := fun y ↦ by
    have hsplit : ∀ f : Fin k → ZMod 2, ∑ i, f i = f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i :=
      fun f ↦ (Finset.add_sum_erase _ f (Finset.mem_univ i₀)).symm
    rw [hsplit (flip y), hsplit y]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, flip y i = ∑ i ∈ Finset.univ.erase i₀, y i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [flip, (Finset.mem_erase.mp hi).1]
    simp [flip, hrest]; ring
  have heq_01 : bpFactorUnnorm (fun _ : Fin k ↦ halfSpinMsg) 0 =
      bpFactorUnnorm (fun _ : Fin k ↦ halfSpinMsg) 1 := by
    simp_rw [bpFactorUnnorm_apply, halfSpinMsg_apply, Finset.prod_const, Finset.card_fin]
    refine Finset.sum_bij (fun y _ ↦ flip y) (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ _ y₂ _ h ↦ hflip_inv.injective h)
      (fun y _ ↦ ⟨flip y, Finset.mem_univ _, hflip_inv y⟩) fun y _ ↦ ?_
    have hiff : (0 + ∑ i, y i = 0) ↔ (1 + ∑ i, flip y i = 0) := by
      rw [hsum_flip y, zero_add, add_comm 1, add_assoc,
        show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
    simp only [hiff]
  have htot : bpFactorUnnorm (fun _ : Fin k ↦ halfSpinMsg) 0 +
      bpFactorUnnorm (fun _ : Fin k ↦ halfSpinMsg) 1 = 1 := by
    rw [← zmod2_sum_univ, ← bpFactorNorm_apply]
    exact bpFactorNorm_eq_one_of_isProbDist hm
  ext x
  rcases zmod2_cases x with rfl | rfl <;> [simp only [halfSpinMsg_apply];
    simp only [halfSpinMsg_apply]] <;> linarith

/-- At inverse temperature `β = 0`, `(Measure.dirac halfSpinMsg, Measure.dirac halfSpinMsg)` is an
exact RS distributional fixed point whenever all factor nodes have degree `≥ 2` (`p 1 = 0`). -/
theorem isRSMeasureFixedPoint_dirac_halfSpinMsg_zero {lam p : ℕ → ℝ} {dMax kMax : ℕ}
    (havg_lam : 0 < profileAvgDeg lam dMax) (havg_p : 0 < profileAvgDeg p kMax)
    (hlam_nn : ∀ i ∈ Finset.Icc 1 dMax, 0 ≤ lam i)
    (hp_nn : ∀ j ∈ Finset.Icc 1 kMax, 0 ≤ p j) (hp1 : p 1 = 0) :
    IsRSMeasureFixedPoint lam p dMax kMax 0
      (Measure.dirac halfSpinMsg) (Measure.dirac halfSpinMsg) := by
  have hm_var : ∀ (s : ℝ) (d : ℕ),
      bpStarPushforwardVar (Measure.dirac halfSpinMsg) 0 s d = Measure.dirac halfSpinMsg := by
    intro s d
    rw [bpStarPushforwardVar_apply, measure_pi_dirac,
      Measure.map_dirac' (measurable_bpVarOp 0 s d), bpVarOp_zero_const_half]
  have hsum_var : rsVarUpdateMeasure lam dMax 0 (Measure.dirac halfSpinMsg) =
      Measure.dirac halfSpinMsg := by
    rw [rsVarUpdateMeasure_apply]
    have hinner : ∀ d : ℕ, ENNReal.ofReal (1 / 2) • ∑ y : ZMod 2,
        bpStarPushforwardVar (Measure.dirac halfSpinMsg) 0 (spinOfBit y) d =
        Measure.dirac halfSpinMsg := fun d ↦ by
      simp_rw [hm_var]
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
        smul_add, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_smul]
    simp_rw [hinner, ← Finset.sum_smul]
    have hcoef : (∑ d ∈ Finset.range dMax,
        ENNReal.ofReal (excessDegreeResidual lam dMax d)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ excessDegreeResidual_nonneg hlam_nn d,
        sum_excessDegreeResidual_eq_one havg_lam, ENNReal.ofReal_one]
    rw [hcoef, one_smul]
  have hsum_fac : rsFactorUpdateMeasure p kMax (Measure.dirac halfSpinMsg) =
      Measure.dirac halfSpinMsg := by
    rw [rsFactorUpdateMeasure_apply]
    have hterm : ∀ k ∈ Finset.range kMax,
        ENNReal.ofReal (excessDegreeResidual p kMax k) •
          bpStarPushforwardFactor (Measure.dirac halfSpinMsg) k =
        ENNReal.ofReal (excessDegreeResidual p kMax k) • Measure.dirac halfSpinMsg := fun k _ ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · have hex0 : excessDegreeResidual p kMax 0 = 0 := by
          simp [excessDegreeResidual_apply, endDegreeResidual_apply, hp1]
        rw [hex0, ENNReal.ofReal_zero, zero_smul, zero_smul]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [bpStarPushforwardFactor_apply, measure_pi_dirac,
          Measure.map_dirac' (measurable_bpFactorOp k), bpFactorOp_const_half hk1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hcoef : (∑ k ∈ Finset.range kMax, ENNReal.ofReal (excessDegreeResidual p kMax k)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ excessDegreeResidual_nonneg hp_nn k,
        sum_excessDegreeResidual_eq_one havg_p, ENNReal.ofReal_one]
    rw [hcoef, one_smul]
  exact (isRSMeasureFixedPoint_iff _ _ _ _ _ _ _).mpr ⟨hsum_var.symm, hsum_fac.symm⟩

/-- At `β = 0` on `Measure.dirac halfSpinMsg`, `rsInternalEnergy = 0` and `rsDistortion = 1 / 2`. -/
theorem rsInternalEnergy_dirac_halfSpinMsg_zero (lam : ℕ → ℝ) (dMax : ℕ) :
    rsInternalEnergy lam dMax 0 (Measure.dirac halfSpinMsg) = 0 ∧
      rsDistortion lam dMax 0 (Measure.dirac halfSpinMsg) = 1 / 2 := by
  have hint : ∀ (y : ZMod 2) (d : ℕ),
      ∫ mHat : Fin d → SpinMsg, rsVarEnergyIntegrand 0 (spinOfBit y) mHat
        ∂(Measure.pi fun _ : Fin d ↦ Measure.dirac halfSpinMsg) = 0 := by
    intro y d
    rw [measure_pi_dirac,
      integral_dirac' _ _ (measurable_rsVarEnergyIntegrand 0 (spinOfBit y) d).stronglyMeasurable]
    rw [rsVarEnergyIntegrand_apply, zmod2_sum_univ]
    simp [bpVarUnnorm_apply]
  have hE : rsInternalEnergy lam dMax 0 (Measure.dirac halfSpinMsg) = 0 := by
    rw [rsInternalEnergy_apply]
    simp_rw [hint]
    simp
  exact ⟨hE, by rw [rsDistortion_apply, hE]; norm_num⟩

/-- Concrete `(2, 3)`-regular non-vacuity witness for `IsRSMeasureFixedPoint` at `β = 0` with
`E^{rs} = 0` and `D^{rs} = 1 / 2`. -/
theorem exists_nontrivial_rsFixedPoint_zero :
    ∃ (lam p : ℕ → ℝ) (P Q : Measure SpinMsg),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ m ∂P, IsProbDist m) ∧ (∀ᵐ m ∂Q, IsProbDist m) ∧
      IsRSMeasureFixedPoint lam p 3 3 0 P Q ∧
      rsInternalEnergy lam 3 0 Q = 0 ∧ rsDistortion lam 3 0 Q = 1 / 2 := by
  let lam : ℕ → ℝ := fun d ↦ if d = 2 then 1 else 0
  let p : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
  have havg_lam : 0 < profileAvgDeg lam 3 := by
    rw [profileAvgDeg_apply]; simp [lam]
  have havg_p : 0 < profileAvgDeg p 3 := by
    rw [profileAvgDeg_apply]; simp [p]
  have hlam_nn : ∀ i ∈ Finset.Icc 1 3, 0 ≤ lam i := fun _ _ ↦ by
    dsimp [lam]; split_ifs <;> norm_num
  have hp_nn : ∀ j ∈ Finset.Icc 1 3, 0 ≤ p j := fun _ _ ↦ by
    dsimp [p]; split_ifs <;> norm_num
  have hp1 : p 1 = 0 := by simp [p]
  have hae : ∀ᵐ m ∂(Measure.dirac halfSpinMsg), IsProbDist m := by
    have hset : MeasurableSet {m : SpinMsg | IsProbDist m} := by
      have heq : {m : SpinMsg | IsProbDist m} =
          (⋂ x : ZMod 2, {m : SpinMsg | 0 ≤ m x}) ∩ {m : SpinMsg | ∑ x : ZMod 2, m x = 1} := by
        ext m; simp [isProbDist_iff]
      rw [heq]
      refine MeasurableSet.inter (MeasurableSet.iInter fun x ↦ ?_) ?_
      · exact measurableSet_le measurable_const (measurable_pi_apply x)
      · exact (measurableSet_singleton (1 : ℝ)).preimage
          (Finset.measurable_fun_sum _ fun x _ ↦ measurable_pi_apply x)
    exact (ae_dirac_iff hset).mpr isProbDist_halfSpinMsg
  obtain ⟨hE, hD⟩ := rsInternalEnergy_dirac_halfSpinMsg_zero lam 3
  exact ⟨lam, p, Measure.dirac halfSpinMsg, Measure.dirac halfSpinMsg, inferInstance, inferInstance,
    hae, hae, isRSMeasureFixedPoint_dirac_halfSpinMsg_zero havg_lam havg_p hlam_nn hp_nn hp1, hE,
    hD⟩

end RSCavity

end Papers.arxiv_2207_00504
