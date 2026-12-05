module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. Dutta, A. K. Das, "Computation
   of a new error bound for tensor complementarity problem with P tensor", arXiv:2209.14845v1,
   https://arxiv.org/abs/2209.14845. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import PaperLib.Optimization.Complementarity.Tensor
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Tensor Complementarity Error Bounds (`arXiv:2209.14845`)

Defines the tensor infinity norm, the positively homogeneous operators `T_A` and `F_A`, the
Song–Qi moduli `alpha(T_A)` and `alpha(F_A)`, residual and global error bound predicates
(Definition 2.1), feasibility, strict feasibility, and solvability of `TCP(q, A)`
(Definition 2.2, compiled as definition 2.1 in `main.tex` due to separate `definition`/`defn`
counters), strong `P`-tensors (Definition 2.4, compiled as definition 2.3 in `main.tex`),
positive diagonal tensors, and the error-bound quantities of Section 3 on canonical `PaperLib`
carriers.

## Main declarations

- `tensorInfNorm`, `opT`, `opF`, `opFInfNorm`, `alphaT`, `alphaF`.
- `IsResidualFunction`, `IsLowerGlobalErrorBound`, `IsUpperGlobalErrorBound` (Definition 2.1).
- `IsFeasibleTCP`, `IsStrictlyFeasibleTCP`, `IsSolvableTCP`
  (Definition 2.2, compiled as definition 2.1).
- `IsStrongPTensor` (Definition 2.4, compiled as definition 2.3), `IsPosDiagTensor`.
- `posPart`, `akdResidual`, `akdDiscriminant`, `akdLowerBound`, `akdUpperBound`,
  `zzhLowerBound`, `zzhUpperBound`.
-/

public section

namespace Papers.arxiv_2209_14845

open scoped Topology
open Complementarity

section OperatorsFintype

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The positively homogeneous operator `T_A : (ι → ℝ) → (ι → ℝ)` defined by
`T_A x = ‖x‖₂^{2 - m} A x^{m - 1}` for `x ≠ 0` and `0` at `x = 0` (Song–Qi 2015). -/
noncomputable def opT (A : (Fin m → ι) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  if x = 0 then 0 else (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ))) • tensorMulVec A x

theorem opT_def (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    opT A x = if x = 0 then 0 else
      (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ))) • tensorMulVec A x := by
  unfold opT; rfl

@[simp] theorem opT_zero (A : (Fin m → ι) → ℝ) : opT A 0 = 0 := by simp [opT]

theorem opT_of_ne_zero (A : (Fin m → ι) → ℝ) {x : ι → ℝ} (hx : x ≠ 0) :
    opT A x = (‖WithLp.toLp 2 x‖ ^ ((2 : ℝ) - (m : ℝ))) • tensorMulVec A x := by
  simp [opT, hx]

/-- The positively homogeneous operator `F_A : (ι → ℝ) → (ι → ℝ)` defined by
`(F_A x)_i = ((A x^{m - 1})_i)^{[1 / (m - 1)]}` (Song–Qi 2015). -/
noncomputable def opF (A : (Fin m → ι) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A x i)

theorem opF_def (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    opF A x = fun i ↦ signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A x i) := by
  unfold opF; rfl

@[simp] theorem opF_apply (A : (Fin m → ι) → ℝ) (x : ι → ℝ) (i : ι) :
    opF A x i = signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A x i) := by
  unfold opF; rfl

/-- The infinity operator norm `‖F_A‖_∞ = sup_{‖x‖_∞ = 1} ‖F_A x‖_∞`. -/
noncomputable def opFInfNorm (A : (Fin m → ι) → ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ ‖opF A x‖) '' Metric.sphere (0 : ι → ℝ) 1)

theorem opFInfNorm_def (A : (Fin m → ι) → ℝ) :
    opFInfNorm A = sSup ((fun x : ι → ℝ ↦ ‖opF A x‖) '' Metric.sphere (0 : ι → ℝ) 1) := by
  unfold opFInfNorm; rfl

end OperatorsFintype

section NormsAndModuli

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The infinity norm `‖A‖_∞ = max_{i} ∑_{i₂,...,i_m} |a_{i i₂ ... i_m}|` of a real tensor
`A : (Fin m → ι) → ℝ`. -/
def tensorInfNorm (A : (Fin m → ι) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
    ∑ α : Fin (m - 1) → ι, |rowSubtensor A i α|

theorem tensorInfNorm_def (A : (Fin m → ι) → ℝ) :
    tensorInfNorm A = Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦
      ∑ α : Fin (m - 1) → ι, |rowSubtensor A i α| := by
  unfold tensorInfNorm; rfl

theorem row_abs_sum_le_tensorInfNorm (A : (Fin m → ι) → ℝ) (i : ι) :
    (∑ α : Fin (m - 1) → ι, |rowSubtensor A i α|) ≤ tensorInfNorm A :=
  Finset.le_sup' (fun j : ι ↦ ∑ α : Fin (m - 1) → ι, |rowSubtensor A j α|) (Finset.mem_univ i)

theorem tensorInfNorm_nonneg (A : (Fin m → ι) → ℝ) : 0 ≤ tensorInfNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (row_abs_sum_le_tensorInfNorm A i₀)

/-- The Song–Qi modulus `α(T_A) = inf_{‖x‖_∞ = 1} max_i x_i (T_A x)_i`. -/
noncomputable def alphaT (A : (Fin m → ι) → ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opT A x i) ''
    Metric.sphere (0 : ι → ℝ) 1)

theorem alphaT_def (A : (Fin m → ι) → ℝ) :
    alphaT A = sInf ((fun x : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opT A x i) ''
        Metric.sphere (0 : ι → ℝ) 1) := by
  unfold alphaT; rfl

/-- The Song–Qi modulus `α(F_A) = inf_{‖x‖_∞ = 1} max_i x_i (F_A x)_i`. -/
noncomputable def alphaF (A : (Fin m → ι) → ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i) ''
    Metric.sphere (0 : ι → ℝ) 1)

theorem alphaF_def (A : (Fin m → ι) → ℝ) :
    alphaF A = sInf ((fun x : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i * opF A x i) ''
        Metric.sphere (0 : ι → ℝ) 1) := by
  unfold alphaF; rfl

end NormsAndModuli

section Definitions

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- **Definition 2.1(a)**: `e : (ι → ℝ) → ℝ` is a residual function for `TCP(q, A)` if
`0 ≤ e x` everywhere and `e x = 0 ↔ IsTCPSolution A q x`. -/
def IsResidualFunction (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) : Prop :=
  (∀ x : ι → ℝ, 0 ≤ e x) ∧ ∀ x : ι → ℝ, e x = 0 ↔ IsTCPSolution A q x

theorem isResidualFunction_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) :
    IsResidualFunction A q e ↔
      (∀ x : ι → ℝ, 0 ≤ e x) ∧ ∀ x : ι → ℝ, e x = 0 ↔ IsTCPSolution A q x := by
  unfold IsResidualFunction; rfl

/-- **Definition 2.1(b)**: `e` is a lower global error bound for `TCP(q, A)` (assuming a
nonempty solution set) if `∃ c₁ > 0, ∀ x, ∀ xbar ∈ tcpSolutionSet A q, c₁ * e x ≤ ‖x - xbar‖`. -/
def IsLowerGlobalErrorBound (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) : Prop :=
  IsResidualFunction A q e ∧ (tcpSolutionSet A q).Nonempty ∧
    ∃ c₁ > 0, ∀ x : ι → ℝ, ∀ xbar ∈ tcpSolutionSet A q, c₁ * e x ≤ ‖x - xbar‖

theorem isLowerGlobalErrorBound_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) :
    IsLowerGlobalErrorBound A q e ↔ IsResidualFunction A q e ∧ (tcpSolutionSet A q).Nonempty ∧
      ∃ c₁ > 0, ∀ x : ι → ℝ, ∀ xbar ∈ tcpSolutionSet A q, c₁ * e x ≤ ‖x - xbar‖ := by
  unfold IsLowerGlobalErrorBound; rfl

/-- **Definition 2.1(c)**: `e` is an upper global error bound for `TCP(q, A)` (assuming a
nonempty solution set) if `∃ c₂ > 0, ∀ x, ∀ xbar ∈ tcpSolutionSet A q, ‖x - xbar‖ ≤ c₂ * e x`. -/
def IsUpperGlobalErrorBound (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) : Prop :=
  IsResidualFunction A q e ∧ (tcpSolutionSet A q).Nonempty ∧
    ∃ c₂ > 0, ∀ x : ι → ℝ, ∀ xbar ∈ tcpSolutionSet A q, ‖x - xbar‖ ≤ c₂ * e x

theorem isUpperGlobalErrorBound_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (e : (ι → ℝ) → ℝ) :
    IsUpperGlobalErrorBound A q e ↔ IsResidualFunction A q e ∧ (tcpSolutionSet A q).Nonempty ∧
      ∃ c₂ > 0, ∀ x : ι → ℝ, ∀ xbar ∈ tcpSolutionSet A q, ‖x - xbar‖ ≤ c₂ * e x := by
  unfold IsUpperGlobalErrorBound; rfl

/-- **Definition 2.2 (compiled as definition 2.1 in `main.tex`)** (Song–Yu 2016): `TCP(q, A)` is
feasible if `tcpFeasibleSet A q` is nonempty. -/
def IsFeasibleTCP (A : (Fin m → ι) → ℝ) (q : ι → ℝ) : Prop :=
  (tcpFeasibleSet A q).Nonempty

theorem isFeasibleTCP_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    IsFeasibleTCP A q ↔ (tcpFeasibleSet A q).Nonempty := by
  unfold IsFeasibleTCP; rfl

/-- **Definition 2.2 (compiled as definition 2.1 in `main.tex`)** (Song–Yu 2016): `TCP(q, A)` is
strictly feasible if there exists `x : ι → ℝ` with `0 < x i` and `0 < (tensorMulVec A x + q) i`
for all `i`. -/
def IsStrictlyFeasibleTCP (A : (Fin m → ι) → ℝ) (q : ι → ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i : ι, 0 < x i) ∧ ∀ i : ι, 0 < (tensorMulVec A x + q) i

theorem isStrictlyFeasibleTCP_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    IsStrictlyFeasibleTCP A q ↔
      ∃ x : ι → ℝ, (∀ i : ι, 0 < x i) ∧ ∀ i : ι, 0 < (tensorMulVec A x + q) i := by
  unfold IsStrictlyFeasibleTCP; rfl

/-- **Definition 2.2 (compiled as definition 2.1 in `main.tex`)** (Song–Yu 2016): `TCP(q, A)` is
solvable if `tcpSolutionSet A q` is nonempty. -/
def IsSolvableTCP (A : (Fin m → ι) → ℝ) (q : ι → ℝ) : Prop :=
  (tcpSolutionSet A q).Nonempty

theorem isSolvableTCP_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    IsSolvableTCP A q ↔ (tcpSolutionSet A q).Nonempty := by
  unfold IsSolvableTCP; rfl

/-- **Definition 2.4 (compiled as definition 2.3 in `main.tex`)** (Bai–Huang–Wang 2016): `A` is a
strong `P`-tensor if for every `x ≠ y`, there exists `i : ι` with
`0 < (x i - y i) * (tensorMulVec A x i - tensorMulVec A y i)`. -/
def IsStrongPTensor (A : (Fin m → ι) → ℝ) : Prop :=
  ∀ x y : ι → ℝ, x ≠ y → ∃ i : ι, 0 < (x i - y i) * (tensorMulVec A x i - tensorMulVec A y i)

theorem isStrongPTensor_def (A : (Fin m → ι) → ℝ) :
    IsStrongPTensor A ↔
      ∀ x y : ι → ℝ, x ≠ y →
        ∃ i : ι, 0 < (x i - y i) * (tensorMulVec A x i - tensorMulVec A y i) := by
  unfold IsStrongPTensor; rfl

/-- A cubic tensor `A : CubicTensor m n ℝ` is a positive diagonal tensor if it is diagonal
(`CubicTensor.IsDiagonal A`) and every diagonal entry `A (fun _ ↦ i)` is strictly positive. -/
def IsPosDiagTensor {n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  A.IsDiagonal ∧ ∀ i : Fin n, 0 < A (fun _ ↦ i)

theorem isPosDiagTensor_def {n : ℕ} (A : CubicTensor m n ℝ) :
    IsPosDiagTensor A ↔ A.IsDiagonal ∧ ∀ i : Fin n, 0 < A (fun _ ↦ i) := by
  unfold IsPosDiagTensor; rfl

end Definitions

section PosPart

variable {ι : Type*}

/-- Componentwise positive part `x₊` of a vector `x : ι → ℝ`. -/
def posPart (x : ι → ℝ) : ι → ℝ := fun i ↦ max (x i) 0

theorem posPart_def (x : ι → ℝ) : posPart x = fun i ↦ max (x i) 0 := by
  unfold posPart; rfl

@[simp] theorem posPart_apply (x : ι → ℝ) (i : ι) : posPart x i = max (x i) 0 := by
  unfold posPart; rfl

end PosPart

section Residual

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The residual vector `v` in Theorem 3.2 (unnumbered display following Equation (3.4)) of
Deb–Dutta–Das:
`v_i = u_i - max(0, u_i - ((A (u - z)^{m - 1})_i^{[1/(m - 1)]} +
  (A z^{m - 1} + q)_i^{[1/(m - 1)]}))`. -/
noncomputable def akdResidual (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) : ι → ℝ :=
  fun i ↦ u i - max 0 (u i - (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (u - z) i) +
    signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A z i + q i)))

theorem akdResidual_def (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) :
    akdResidual A q z u = fun i ↦ u i - max 0 (u i -
      (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (u - z) i) +
        signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A z i + q i))) := by
  unfold akdResidual; rfl

@[simp] theorem akdResidual_apply (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (i : ι) :
    akdResidual A q z u i = u i - max 0 (u i -
      (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (u - z) i) +
        signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A z i + q i))) := by
  unfold akdResidual; rfl

/-- Equivalent `min` characterization of `akdResidual`: `a - max 0 (a - b) = min a b`. -/
theorem akdResidual_eq_min (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (i : ι) :
    akdResidual A q z u i = min (u i)
      (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (u - z) i) +
        signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A z i + q i)) := by
  rw [akdResidual_apply]
  set s := signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (u - z) i) +
    signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A z i + q i)
  rcases le_total (u i) s with hle | hge
  · rw [max_eq_left (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
  · rw [max_eq_right (sub_nonneg.mpr hge), sub_sub_cancel, min_eq_right hge]

end Residual

section ErrorBoundFormulas

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The discriminant `D` in Theorem 3.2 (unnumbered display following Equation (3.4)) of
Deb–Dutta–Das at index `t`. -/
noncomputable def akdDiscriminant (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) : ℝ :=
  let v := akdResidual A q z u
  ‖v‖ ^ 2 * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) ^ 2 - 4 * alphaF A * v t ^ 2

theorem akdDiscriminant_def (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) :
    akdDiscriminant A q z u t =
      ‖akdResidual A q z u‖ ^ 2 * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) ^ 2 -
        4 * alphaF A * akdResidual A q z u t ^ 2 := by
  unfold akdDiscriminant; rfl

/-- The lower global error bound `LB_AKD` in Equation (3.4) of Theorem 3.2. -/
noncomputable def akdLowerBound (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) : ℝ :=
  (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) -
    Real.sqrt (akdDiscriminant A q z u t)) / (2 * alphaF A)

theorem akdLowerBound_def (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) :
    akdLowerBound A q z u t =
      (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) -
        Real.sqrt (akdDiscriminant A q z u t)) / (2 * alphaF A) := by
  unfold akdLowerBound; rfl

/-- The upper global error bound `UB_AKD` in Equation (3.4) of Theorem 3.2. -/
noncomputable def akdUpperBound (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) : ℝ :=
  (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) +
    Real.sqrt (akdDiscriminant A q z u t)) / (2 * alphaF A)

theorem akdUpperBound_def (A : (Fin m → ι) → ℝ) (q z u : ι → ℝ) (t : ι) :
    akdUpperBound A q z u t =
      (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) +
        Real.sqrt (akdDiscriminant A q z u t)) / (2 * alphaF A) := by
  unfold akdUpperBound; rfl

/-- The Zheng–Zhang–Huang (2019) lower error bound `LB` in Equation (2.6) (Theorem 2.4). -/
noncomputable def zzhLowerBound (A : (Fin m → ι) → ℝ) (v : ι → ℝ) : ℝ :=
  (1 / (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1)))) * ‖v‖

theorem zzhLowerBound_def (A : (Fin m → ι) → ℝ) (v : ι → ℝ) :
    zzhLowerBound A v = (1 / (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1)))) * ‖v‖ := by
  unfold zzhLowerBound; rfl

/-- The Zheng–Zhang–Huang (2019) upper error bound `UB` in Equation (2.6) (Theorem 2.4). -/
noncomputable def zzhUpperBound (A : (Fin m → ι) → ℝ) (v : ι → ℝ) : ℝ :=
  ((1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) / alphaF A) * ‖v‖

theorem zzhUpperBound_def (A : (Fin m → ι) → ℝ) (v : ι → ℝ) :
    zzhUpperBound A v = ((1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) / alphaF A) * ‖v‖ := by
  unfold zzhUpperBound; rfl

end ErrorBoundFormulas

end Papers.arxiv_2209_14845
