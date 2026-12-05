module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.UnitIntervalBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Canonical Sobolev Carriers, Frequency Sets, and Problem Statements for `arxiv-2206.11323`

This module defines the shared Sobolev function spaces on `(0, 1)`, Dirichlet sine and cosine
Fourier index sets, auxiliary operators `Q_1`, `Q_2`, `Q`, `P`, the Cauchy problem for the
Helmholtz equation `\eqref{helmholtz}`--`\eqref{boundary1}` (including the auxiliary split
`\eqref{UU}`--`\eqref{VV}`), and the weak solution predicate of Definition 1
for `arXiv:2206.11323v2`.

## Main definitions

* `unitIntervalOpen`, `H1Unit`, `H01Unit`, `H2Unit`, `H1UnitDual`, `proj01`: canonical domain and
  Sobolev spaces on `(0, 1)`.
* `h1ValL`, `h1GradL`, `h01InclL`, `h01ValL`, `h01GradL`, `h2ValL`, `h2ToH1L`, `h2DerivH1L`,
  `h2SecondDerivL`, `h1EvalZero`, `h1EvalOne`, `l2ToH1Dual`: canonical maps and dual pairings.
* `dirichletCosineFun`, `dirichletCosineL2`, `eigenFreq`, `setA1`, `setA2`, `setA3`, `setB`,
  `finsetA3`, `finsetNotBUnionA3`: normalized cosine modes and frequency sets.
* `IsHelmholtzCauchySol`, `IsAuxiliaryU`, `IsAuxiliaryV`, `IsClassical2DHelmholtzSol`,
  `NoiseCondition`, `operatorQ2`, `operatorP`, `operatorQ1`, `operatorQ`, `IsWeakSolution`.

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* `\eqref{helmholtz}`, `\eqref{boundary}`, `\eqref{boundary1}` (L122--132):
  `IsHelmholtzCauchySol`, `IsClassical2DHelmholtzSol`.
* `\eqref{UU}`--`\eqref{VV}` (L135--149): `IsAuxiliaryU`, `IsAuxiliaryV`.
* Section 2 (L193--218): `dirichletCosineFun`, `dirichletCosineL2`, `eigenFreq`, `setA1`,
  `setA2`, `setA3`.
* `\eqref{noisecondition}` (L277--279): `NoiseCondition`.
* `\eqref{Q}`, `\eqref{reguHelm}` (L284--307, L973): `setB`, `operatorQ1`, `operatorQ2`,
  `operatorQ`, `operatorP`.
* Definition 1 (`\label{def:weak1}`, L337--347): `IsWeakSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Canonical Domain and Sobolev Spaces on `(0, 1)` -/

/-- The canonical bounded open interval `(0, 1) ⊆ ℝ`. -/
abbrev unitIntervalOpen : Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The canonical first-order Sobolev Hilbert space `H¹(0, 1) = W^{1,2}(0, 1)`. -/
abbrev H1Unit : Type :=
  TauCeti.W1p MeasureTheory.volume unitIntervalOpen 2

/-- The canonical zero-boundary Sobolev Hilbert space `H¹₀(0, 1) = W^{1,2}₀(0, 1)`. -/
abbrev H01Unit : Type :=
  TauCeti.W1p0 MeasureTheory.volume unitIntervalOpen 2

/-- The canonical second-order Sobolev space `H²(0, 1) = W^{2,2}(0, 1)`. -/
abbrev H2Unit : Type :=
  TauCeti.Wkp MeasureTheory.volume unitIntervalOpen 2 2

/-- The continuous dual space `(H¹(0, 1))'`. -/
abbrev H1UnitDual : Type :=
  StrongDual ℝ H1Unit

/-- Canonical projection `ℝ → [0, 1]` onto the closed unit interval. -/
abbrev proj01 (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one t

/-- Canonical continuous linear value map `H¹(0, 1) →L[ℝ] L²(0, 1)`. -/
def h1ValL : H1Unit →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p.valueL

@[simp]
theorem h1ValL_apply (u : H1Unit) :
    h1ValL u = TauCeti.W1p.value u := by
  exact TauCeti.W1p.valueL_apply u

/-- Canonical continuous linear derivative map `∂_y : H¹(0, 1) →L[ℝ] L²(0, 1)`. -/
def h1GradL : H1Unit →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p.gradientL

@[simp]
theorem h1GradL_apply (u : H1Unit) :
    h1GradL u = TauCeti.W1p.gradient u := by
  exact TauCeti.W1p.gradientL_apply u

/-- Canonical continuous linear inclusion `H¹₀(0, 1) →L[ℝ] H¹(0, 1)`. -/
def h01InclL : H01Unit →L[ℝ] H1Unit :=
  (TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2).toSubmodule.subtypeL

@[simp]
theorem h01InclL_apply (u : H01Unit) :
    h01InclL u = (u : H1Unit) := by
  rfl

/-- Canonical continuous linear value map `H¹₀(0, 1) →L[ℝ] L²(0, 1)`. -/
def h01ValL : H01Unit →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p0.valueL

@[simp]
theorem h01ValL_apply (u : H01Unit) :
    h01ValL u = TauCeti.W1p.value (u : H1Unit) := by
  exact TauCeti.W1p0.valueL_apply u

/-- Canonical continuous linear derivative map `∂_y : H¹₀(0, 1) →L[ℝ] L²(0, 1)`. -/
def h01GradL : H01Unit →L[ℝ] UnitIntervalL2 :=
  h1GradL.comp h01InclL

@[simp]
theorem h01GradL_apply (u : H01Unit) :
    h01GradL u = TauCeti.W1p.gradient (u : H1Unit) := by
  rw [h01GradL, ContinuousLinearMap.comp_apply, h1GradL_apply, h01InclL_apply]

/-- Canonical continuous linear value map `H²(0, 1) →L[ℝ] L²(0, 1)`. -/
def h2ValL : H2Unit →L[ℝ] UnitIntervalL2 :=
  TauCeti.Wkp.valueL 2

/-- Evaluation of `h2ValL`. -/
theorem h2ValL_apply (u : H2Unit) :
    h2ValL u = TauCeti.Wkp.value 2 u := by
  exact TauCeti.Wkp.valueL_apply 2 u

/-- Canonical continuous linear inclusion `H²(0, 1) →L[ℝ] H¹(0, 1)`. -/
def h2ToH1L : H2Unit →L[ℝ] H1Unit :=
  TauCeti.Wkp.lowerOrderL 1

/-- Evaluation of `h2ToH1L`. -/
theorem h2ToH1L_apply (u : H2Unit) :
    h2ToH1L u = TauCeti.Wkp.lowerOrder 1 u := by
  exact TauCeti.Wkp.lowerOrderL_apply 1 u

/-- Canonical continuous linear first-derivative map `∂_y : H²(0, 1) →L[ℝ] H¹(0, 1)`. -/
def h2DerivH1L : H2Unit →L[ℝ] H1Unit :=
  TauCeti.Wkp.lineDerivL (1 : ℝ) 1

/-- Definitional unfolding of `h2DerivH1L`. -/
theorem h2DerivH1L_def :
    h2DerivH1L = TauCeti.Wkp.lineDerivL (1 : ℝ) 1 := by
  rfl

/-- Canonical continuous linear second-derivative map `∂²_{yy} : H²(0, 1) →L[ℝ] L²(0, 1)`. -/
def h2SecondDerivL : H2Unit →L[ℝ] UnitIntervalL2 :=
  h1GradL.comp h2DerivH1L

/-- Definitional unfolding of `h2SecondDerivL`. -/
theorem h2SecondDerivL_def (u : H2Unit) :
    h2SecondDerivL u = TauCeti.W1p.gradient (h2DerivH1L u) := by
  rw [h2SecondDerivL, ContinuousLinearMap.comp_apply, h1GradL_apply]

/-- Continuous boundary evaluation functional `u ↦ u(0)` on `H¹(0, 1)`. -/
def h1EvalZero : H1UnitDual :=
  (ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr zero_le_one⟩).comp
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one)

/-- Continuous boundary evaluation functional `u ↦ u(1)` on `H¹(0, 1)`. -/
def h1EvalOne : H1UnitDual :=
  (ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.mpr zero_le_one⟩).comp
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one)

@[simp]
theorem h1EvalZero_apply (u : H1Unit) :
    h1EvalZero u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  rfl

@[simp]
theorem h1EvalOne_apply (u : H1Unit) :
    h1EvalOne u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  rfl

/-- Elements of `H¹₀(0, 1)` vanish at `y = 0` under `h1EvalZero`. -/
theorem h1EvalZero_h01InclL (u : H01Unit) : h1EvalZero (h01InclL u) = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

/-- Elements of `H¹₀(0, 1)` vanish at `y = 1` under `h1EvalOne`. -/
theorem h1EvalOne_h01InclL (u : H01Unit) : h1EvalOne (h01InclL u) = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

/-- Canonical continuous linear embedding `L²(0, 1) →L[ℝ] (H¹(0, 1))'` sending `g` to
`v ↦ ⟪g, h1ValL v⟫`. -/
def l2ToH1Dual : UnitIntervalL2 →L[ℝ] H1UnitDual :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (innerSL ℝ g).comp h1ValL
      map_add' := fun g₁ g₂ ↦ by
        ext v
        simp
      map_smul' := fun c g ↦ by
        ext v
        simp }
    1
    fun g ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
      change |⟪g, h1ValL v⟫| ≤ ‖g‖ * ‖v‖
      refine (abs_real_inner_le_norm g (h1ValL v)).trans ?_
      rw [h1ValL_apply]
      exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v) (norm_nonneg g)

@[simp]
theorem l2ToH1Dual_apply (g : UnitIntervalL2) (v : H1Unit) :
    l2ToH1Dual g v = ⟪g, h1ValL v⟫ := by
  rfl

/-- Operator norm bound `‖l2ToH1Dual‖ ≤ 1`. -/
theorem norm_l2ToH1Dual_le : ‖l2ToH1Dual‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Normalized Cosine Modes and Frequency Sets -/

/-- Normalized cosine derivative mode `φ_{j+1}' / √μ_{j+1} = √2 cos ((j + 1) π y)` on `[0, 1]`
(0-indexed `j : ℕ` corresponding to `j + 1 ∈ ℕ*`). -/
def dirichletCosineFun (j : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * y)

/-- Definitional unfolding of `dirichletCosineFun`. -/
theorem dirichletCosineFun_def (j : ℕ) (y : ℝ) :
    dirichletCosineFun j y = Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * y) := by
  rfl

/-- Equality of `dirichletCosineFun j` with `unitCosineMode (j + 1)`. -/
theorem dirichletCosineFun_eq_unitCosineMode (j : ℕ) (y : ℝ) :
    dirichletCosineFun j y = unitCosineMode (j + 1) y := by
  rw [dirichletCosineFun_def, unitCosineMode_succ]

/-- The `j`-th normalized cosine derivative mode as an element of `L²(0, 1)`. -/
def dirichletCosineL2 (j : ℕ) : UnitIntervalL2 :=
  unitCosineModeLp (j + 1)

/-- Definitional unfolding of `dirichletCosineL2`. -/
theorem dirichletCosineL2_def (j : ℕ) :
    dirichletCosineL2 j = unitCosineModeLp (j + 1) := by
  rfl

/-- Frequency quantity `λ_{j,k} = μ_{j+1} - k² = ((j + 1) π)² - k²` (`0`-indexed `j : ℕ`). -/
def eigenFreq (k : ℝ) (j : ℕ) : ℝ :=
  dirichletEigenvalue j - k ^ 2

/-- Definitional unfolding of `eigenFreq`. -/
theorem eigenFreq_def (k : ℝ) (j : ℕ) :
    eigenFreq k j = dirichletEigenvalue j - k ^ 2 := by
  rfl

/-- Positive frequency set `A₁ = { j ∈ ℕ | λ_{j,k} > 0 }`. -/
def setA1 (k : ℝ) : Set ℕ :=
  {j : ℕ | 0 < eigenFreq k j}

/-- Zero frequency set `A₂ = { j ∈ ℕ | λ_{j,k} = 0 }`. -/
def setA2 (k : ℝ) : Set ℕ :=
  {j : ℕ | eigenFreq k j = 0}

/-- Negative frequency set `A₃ = { j ∈ ℕ | λ_{j,k} < 0 }`. -/
def setA3 (k : ℝ) : Set ℕ :=
  {j : ℕ | eigenFreq k j < 0}

/-- High-frequency stabilization set `B = { j ∈ A₁ | λ_{j,k} > log²(γ) }`. -/
def setB (k γ : ℝ) : Set ℕ :=
  {j : ℕ | j ∈ setA1 k ∧ (Real.log γ) ^ 2 < eigenFreq k j}

@[simp]
theorem mem_setA1_iff (k : ℝ) (j : ℕ) : j ∈ setA1 k ↔ 0 < eigenFreq k j := by
  rfl

@[simp]
theorem mem_setA2_iff (k : ℝ) (j : ℕ) : j ∈ setA2 k ↔ eigenFreq k j = 0 := by
  rfl

@[simp]
theorem mem_setA3_iff (k : ℝ) (j : ℕ) : j ∈ setA3 k ↔ eigenFreq k j < 0 := by
  rfl

@[simp]
theorem mem_setB_iff (k γ : ℝ) (j : ℕ) :
    j ∈ setB k γ ↔ 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j := by
  rfl

private lemma dirichletEigenvalue_gt_sq_add_sq {k r : ℝ} {j : ℕ}
    (hj : Nat.ceil (|k| + |r|) + 1 ≤ j) :
    k ^ 2 + r ^ 2 < dirichletEigenvalue j := by
  have hceil : |k| + |r| ≤ (Nat.ceil (|k| + |r|) : ℝ) := Nat.le_ceil _
  have hjreal : (Nat.ceil (|k| + |r|) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjp1 : |k| + |r| + 1 < (j : ℝ) + 1 := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmul : |k| + |r| < ((j : ℝ) + 1) * Real.pi := by
    nlinarith [abs_nonneg k, abs_nonneg r]
  have hsq : (|k| + |r|) ^ 2 < (((j : ℝ) + 1) * Real.pi) ^ 2 :=
    pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
  rw [dirichletEigenvalue_def]
  nlinarith [abs_nonneg k, abs_nonneg r, sq_abs k, sq_abs r]

/-- Explicit `Finset ℕ` realization of `A₃`. -/
def finsetA3 (k : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil |k| + 1)).filter fun j ↦ eigenFreq k j < 0

/-- Membership characterization of `finsetA3`. -/
@[simp]
theorem mem_finsetA3_iff (k : ℝ) (j : ℕ) :
    j ∈ finsetA3 k ↔ j ∈ setA3 k := by
  simp only [finsetA3, Finset.mem_filter, Finset.mem_range, mem_setA3_iff, and_iff_right_iff_imp]
  intro hj
  by_contra hnot
  have hle : Nat.ceil (|k| + |(0 : ℝ)|) + 1 ≤ j := by
    simpa [abs_zero, add_zero] using Nat.le_of_not_lt hnot
  have hgt := dirichletEigenvalue_gt_sq_add_sq hle
  rw [eigenFreq_def] at hj
  linarith [sq_nonneg (0 : ℝ)]

/-- Explicit `Finset ℕ` realization of the complement `ℕ \ (B ∪ A₃)` where
`0 ≤ λ_{j,k} ≤ log²(γ)`. -/
def finsetNotBUnionA3 (k γ : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (|k| + |Real.log γ|) + 1)).filter
    fun j ↦ 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2

/-- Membership characterization of `finsetNotBUnionA3` by explicit bounds. -/
@[simp]
theorem mem_finsetNotBUnionA3_iff_bounds (k γ : ℝ) (j : ℕ) :
    j ∈ finsetNotBUnionA3 k γ ↔
      0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 := by
  simp only [finsetNotBUnionA3, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hge, hle⟩
  by_contra hnot
  have hgt := dirichletEigenvalue_gt_sq_add_sq (Nat.le_of_not_lt hnot)
  rw [eigenFreq_def] at hle
  linarith

/-- Membership characterization of `finsetNotBUnionA3` as `ℕ \ (B ∪ A₃)`. -/
theorem mem_finsetNotBUnionA3_iff (k γ : ℝ) (j : ℕ) :
    j ∈ finsetNotBUnionA3 k γ ↔ j ∉ setB k γ ∧ j ∉ setA3 k := by
  rw [mem_finsetNotBUnionA3_iff_bounds, mem_setB_iff, mem_setA3_iff]
  push Not
  constructor
  · rintro ⟨hge, hle⟩
    exact ⟨fun _ ↦ hle, hge⟩
  · rintro ⟨hB, hge⟩
    refine ⟨hge, ?_⟩
    rcases eq_or_lt_of_le hge with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · exact hB hpos

/-! ### Helmholtz Cauchy Problem, Perturbation Operators, and Weak Solution Definitions -/

/-- A function pair `(u, u_x)` in `C([0, 1]; H²(0, 1)) × C([0, 1]; H¹(0, 1))` is a solution of
the Helmholtz Cauchy problem `\eqref{helmholtz}`--`\eqref{boundary1}` with Cauchy data `(u₀, u₁)`
if `u(x, ·) ∈ H¹₀(0, 1)` for all `x ∈ [0, 1]`, `u_x` is the `x`-derivative of `u` in `L²(0, 1)`,
`u_{xx} = -(u_{yy} + k² u)` in `L²(0, 1)`, and `u(0) = u₀`, `u_x(0) = u₁`. -/
structure IsHelmholtzCauchySol (k : ℝ) (u0 u1 : H1Unit)
    (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit)) : Prop where
  /-- Homogeneous Dirichlet condition `u(x, 0) = u(x, 1) = 0` for all `x ∈ [0, 1]`. -/
  dirichlet_y : ∀ x : Set.Icc (0 : ℝ) 1,
    h2ToH1L (u x) ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2
  /-- `u_x` is the `x`-derivative of `u` in `L²(0, 1)` on `[0, 1]`. -/
  hasDeriv_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h2ValL (u (proj01 t))) (h1ValL (ux (proj01 x))) (Set.Icc 0 1) x
  /-- Helmholtz PDE `u_{xx} + u_{yy} + k² u = 0` on `[0, 1]`. -/
  hasDeriv_ux : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h1ValL (ux (proj01 t)))
      (-(h2SecondDerivL (u (proj01 x)) + (k ^ 2) • h2ValL (u (proj01 x)))) (Set.Icc 0 1) x
  /-- Initial Dirichlet Cauchy datum `u(0, ·) = u₀`. -/
  init_val : h2ToH1L (u ⟨0, left_mem_Icc.mpr zero_le_one⟩) = u0
  /-- Initial Neumann Cauchy datum `u_x(0, ·) = u₁`. -/
  init_deriv : ux ⟨0, left_mem_Icc.mpr zero_le_one⟩ = u1

/-- Auxiliary problem `\eqref{UU}`: Helmholtz PDE with homogeneous `y`-Dirichlet trace,
`U_x(0, ·) = u₁`, and `U(1, ·) = 0`. -/
structure IsAuxiliaryU (k : ℝ) (u1 : H1Unit)
    (U : C(Set.Icc (0 : ℝ) 1, H2Unit)) (Ux : C(Set.Icc (0 : ℝ) 1, H1Unit)) : Prop where
  /-- Homogeneous Dirichlet condition `U(x, 0) = U(x, 1) = 0`. -/
  dirichlet_y : ∀ x : Set.Icc (0 : ℝ) 1,
    h2ToH1L (U x) ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2
  /-- `U_x` is the `x`-derivative of `U` in `L²(0, 1)`. -/
  hasDeriv_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h2ValL (U (proj01 t))) (h1ValL (Ux (proj01 x))) (Set.Icc 0 1) x
  /-- Helmholtz PDE `U_{xx} + U_{yy} + k² U = 0`. -/
  hasDeriv_ux : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h1ValL (Ux (proj01 t)))
      (-(h2SecondDerivL (U (proj01 x)) + (k ^ 2) • h2ValL (U (proj01 x)))) (Set.Icc 0 1) x
  /-- Initial Neumann datum `U_x(0, ·) = u₁`. -/
  init_deriv : Ux ⟨0, left_mem_Icc.mpr zero_le_one⟩ = u1
  /-- Terminal Dirichlet condition `U(1, ·) = 0`. -/
  term_val : U ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0

/-- Auxiliary problem `\eqref{VV}`: Helmholtz Cauchy problem with datum `(u₀ - U(0), 0)`. -/
def IsAuxiliaryV (k : ℝ) (u0 : H1Unit) (U : C(Set.Icc (0 : ℝ) 1, H2Unit))
    (V : C(Set.Icc (0 : ℝ) 1, H2Unit)) (Vx : C(Set.Icc (0 : ℝ) 1, H1Unit)) : Prop :=
  IsHelmholtzCauchySol k (u0 - h2ToH1L (U ⟨0, left_mem_Icc.mpr zero_le_one⟩)) 0 V Vx

/-- Unfolding lemma for `IsAuxiliaryV`. -/
theorem isAuxiliaryV_iff (k : ℝ) (u0 : H1Unit) (U : C(Set.Icc (0 : ℝ) 1, H2Unit))
    (V : C(Set.Icc (0 : ℝ) 1, H2Unit)) (Vx : C(Set.Icc (0 : ℝ) 1, H1Unit)) :
    IsAuxiliaryV k u0 U V Vx ↔
      IsHelmholtzCauchySol k (u0 - h2ToH1L (U ⟨0, left_mem_Icc.mpr zero_le_one⟩)) 0 V Vx := by
  rfl

/-- Classical `C²` 2D Helmholtz Cauchy solution on `ℝ²` satisfying `Δw + k² w = 0`,
`w(x, 0) = w(x, 1) = 0`, `w(0, y) = u₀(y)`, and `w_x(0, y) = u₁(y)`. -/
structure IsClassical2DHelmholtzSol (k : ℝ) (u0 u1 : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop where
  /-- Classical `C²` regularity in `(x, y)` on `ℝ²`. -/
  contDiff : ContDiff ℝ 2 w
  /-- Classical pointwise Helmholtz PDE `w_{xx} + w_{yy} + k² w = 0` on `[0, 1]²`. -/
  pde : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    iteratedDeriv 2 (fun t ↦ w (t, y)) x + iteratedDeriv 2 (fun s ↦ w (x, s)) y +
      k ^ 2 * w (x, y) = 0
  /-- Boundary vanishing at `y = 0`. -/
  bc_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, w (x, 0) = 0
  /-- Boundary vanishing at `y = 1`. -/
  bc_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, w (x, 1) = 0
  /-- Initial value at `x = 0`. -/
  init_val : ∀ y ∈ Set.Icc (0 : ℝ) 1, w (0, y) = u0 y
  /-- Initial `x`-derivative at `x = 0`. -/
  init_deriv : ∀ y ∈ Set.Icc (0 : ℝ) 1, deriv (fun t ↦ w (t, y)) 0 = u1 y

/-- Measurement noise condition `\eqref{noisecondition}`: `‖u₀^ε - u₀‖_{H¹(0,1)} ≤ ε`. -/
def NoiseCondition (ε : ℝ) (u0 u0ε : H1Unit) : Prop :=
  ‖u0ε - u0‖ ≤ ε

/-- Definitional unfolding of `NoiseCondition`. -/
theorem noiseCondition_def (ε : ℝ) (u0 u0ε : H1Unit) :
    NoiseCondition ε u0 u0ε ↔ ‖u0ε - u0‖ ≤ ε := by
  rfl

/-- Low-frequency perturbation operator `Q₂ : L²(0, 1) →L[ℝ] L²(0, 1)` from `\eqref{Q}`:
`Q₂ v = 2 ∑_{j ∈ A₃} λ_{j,k} ⟨v, φ_j⟩ φ_j`. -/
def operatorQ2 (k : ℝ) : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  (2 : ℝ) • ∑ j ∈ finsetA3 k,
    (eigenFreq k j • (ContinuousLinearMap.smulRight (innerSL ℝ (dirichletSineL2 j))
      (dirichletSineL2 j)))

/-- Evaluation of `operatorQ2`. -/
@[simp]
theorem operatorQ2_apply (k : ℝ) (v : UnitIntervalL2) :
    operatorQ2 k v =
      (2 : ℝ) • ∑ j ∈ finsetA3 k,
        (eigenFreq k j * ⟪dirichletSineL2 j, v⟫) • dirichletSineL2 j := by
  simp [operatorQ2, mul_smul]

/-- Stabilized operator `P : L²(0, 1) →L[ℝ] L²(0, 1)` from `elsarticle-template.tex` (L285,
L306, L973): `P v = -2 ∑_{j ∉ B ∪ A₃} λ_{j,k} ⟨v, φ_j⟩ φ_j`. -/
def operatorP (k γ : ℝ) : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  (-2 : ℝ) • ∑ j ∈ finsetNotBUnionA3 k γ,
    (eigenFreq k j • (ContinuousLinearMap.smulRight (innerSL ℝ (dirichletSineL2 j))
      (dirichletSineL2 j)))

/-- Evaluation of `operatorP`. -/
@[simp]
theorem operatorP_apply (k γ : ℝ) (v : UnitIntervalL2) :
    operatorP k γ v =
      (-2 : ℝ) • ∑ j ∈ finsetNotBUnionA3 k γ,
        (eigenFreq k j * ⟪dirichletSineL2 j, v⟫) • dirichletSineL2 j := by
  simp [operatorP, mul_smul]

/-- High-frequency perturbation `Q₁ v = 2 ∑'_{j ∈ B} λ_{j,k} ⟨v, φ_j⟩ φ_j` in `L²(0, 1)`. -/
def operatorQ1 (k γ : ℝ) (v : UnitIntervalL2) : UnitIntervalL2 :=
  ∑' j : ℕ, (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
    2 * eigenFreq k j * ⟪dirichletSineL2 j, v⟫ else 0) •
    dirichletSineL2 j

/-- Definitional unfolding of `operatorQ1`. -/
theorem operatorQ1_def (k γ : ℝ) (v : UnitIntervalL2) :
    operatorQ1 k γ v = ∑' j : ℕ,
      (if 0 < eigenFreq k j ∧ (Real.log γ) ^ 2 < eigenFreq k j then
        2 * eigenFreq k j * ⟪dirichletSineL2 j, v⟫ else 0) •
        dirichletSineL2 j := by
  rfl

/-- Full perturbation operator `Q v = Q₁ v + Q₂ v` from `\eqref{Q}`. -/
def operatorQ (k γ : ℝ) (v : UnitIntervalL2) : UnitIntervalL2 :=
  operatorQ1 k γ v + operatorQ2 k v

/-- Definitional unfolding of `operatorQ`. -/
theorem operatorQ_def (k γ : ℝ) (v : UnitIntervalL2) :
    operatorQ k γ v = operatorQ1 k γ v + operatorQ2 k v := by
  rfl

/-- Weak solution predicate of Definition 1 (`\label{def:weak1}`, L337--347) for `\eqref{reguHelm}`:
`u^ε ∈ C([0,1]; H¹₀(0,1))`, `∂_x u^ε ∈ C([0,1]; L²(0,1))`,
`∂²_{xx} u^ε ∈ L²(0,1; (H¹(0,1))')`, weak equation tested against all `ψ ∈ H¹₀(0,1)` a.e.
on `(0,1)`, and initial data `u^ε(0) = u₀^ε`, `∂_x u^ε(0) = 0`. -/
structure IsWeakSolution (k γ : ℝ) (u0ε : H1Unit)
    (uε : C(Set.Icc (0 : ℝ) 1, H01Unit))
    (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
    (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) : Prop where
  /-- `u^ε_x` is the `x`-derivative of `u^ε` in `L²(0, 1)`. -/
  hasDeriv_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t ↦ h01ValL (uε (proj01 t))) (uεx (proj01 x)) (Set.Icc 0 1) x
  /-- `u^ε_{xx}` is the weak `x`-derivative of `u^ε_x` in `(H¹(0, 1))'`. -/
  hasWeakDeriv_ux : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
    (fun t ↦ l2ToH1Dual (uεx (proj01 t))) (uεxx : ℝ → H1UnitDual) 1
  /-- Weak variational identity (L343) for every test function `ψ ∈ H¹₀(0, 1)` a.e. on `(0, 1)`. -/
  weak_eq : ∀ ψ : H01Unit,
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      uεxx x (h01InclL ψ) +
        ⟪h01GradL (uε (proj01 x)), h01GradL ψ⟫ +
        ⟪operatorP k γ (h01ValL (uε (proj01 x))), h01ValL ψ⟫ =
        k ^ 2 * ⟪h01ValL (uε (proj01 x)), h01ValL ψ⟫
  /-- Initial value `u^ε(0) = u₀^ε` in `H¹(0, 1)`. -/
  init_val : h01InclL (uε ⟨0, left_mem_Icc.mpr zero_le_one⟩) = u0ε
  /-- Initial `x`-derivative `∂_x u^ε(0) = 0` in `L²(0, 1)`. -/
  init_deriv : uεx ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0

end Papers.arxiv_2206_11323
