module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiblock ADMM for Nonsmooth Nonconvex Optimization: Core Definitions

Core problem data, augmented Lagrangian, $\varepsilon$-stationarity, block surrogate functions,
block error conditions (Conditions 1–3), Algorithm 1 (`mADMM`), and parameter conditions from
Le Thi Khanh Hien and Dimitri Papadimitriou, *Multiblock ADMM for nonsmooth nonconvex
optimization with nonlinear coupling constraints* (`arXiv:2201.07657`, Sections 1–3).

## Main declarations

- `Papers.arxiv_2201_07657.blockUpdate`, `Papers.arxiv_2201_07657.cyclicPoint`: single-block
  replacement `(xᵢ, z_{≠ i})` and cyclic Gauss–Seidel iterate `x^{k,i}`.
- `Papers.arxiv_2201_07657.Problem`: multiblock composite optimization problem
  `min_{x, y} F(x) + h(y)` subject to `φ(x) + B y = 0`.
- `Papers.arxiv_2201_07657.Problem.smoothLag`, `Papers.arxiv_2201_07657.Problem.augLag`:
  smooth part `φ_β` and full augmented Lagrangian `L_β`.
- `Papers.arxiv_2201_07657.Problem.IsCriticalPoint`,
  `Papers.arxiv_2201_07657.Problem.IsEpsStationary`: augmented-Lagrangian criticality and
  `ε`-stationarity (Definition 1).
- `Papers.arxiv_2201_07657.IsBlockSurrogate`, `Papers.arxiv_2201_07657.ConditionC3`,
  `Papers.arxiv_2201_07657.ConditionC1`, `Papers.arxiv_2201_07657.ConditionC2`: block surrogate
  majorization and Conditions 1–3 (Definition 2, Conditions 1–3).
- `Papers.arxiv_2201_07657.MADMMTrajectory`, `Papers.arxiv_2201_07657.ParamCondition`:
  Algorithm 1 (`mADMM`) iterate trajectory and step/penalty parameter condition.

## Source correspondence

- `mADMM.tex`: Problem (1) (`eq:model`), Assumption 1
  (`(A1)`–`(A4)`), (2)–(4) (`Lagrangian`, `cond:critical_point`), Definition 1
  (`def:epsilon_opt`), Definition 2 (`def:surrogate-block`), Algorithm 1 (`alg:mADMM-linear`),
  Conditions 1–3 (`condition-C3`, `condition-C1`, `condition-C2`), (16)–(17) (`um-surrogate`,
  `eq:y_update`), and (22) (`para_condition_2`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 2 and Lemma 1.
-/

@[expose] public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

/-- Replace block `i` of `x : PiLp 2 E` with `xi : E i`, corresponding to `(x_i, z_{\neq i})` in
Definition 2 (`def:surrogate-block`). -/
noncomputable def blockUpdate {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) (i : Fin m) (xi : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update x.ofLp i xi)

/-- Definitional unfolding of `blockUpdate`. -/
theorem blockUpdate_def {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) (i : Fin m) (xi : E i) :
    blockUpdate x i xi = WithLp.toLp 2 (Function.update x.ofLp i xi) := rfl

@[simp, grind =]
theorem blockUpdate_self {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) (i : Fin m) :
    blockUpdate x i (x.ofLp i) = x := by
  ext j
  simp [blockUpdate_def]

@[simp, grind =]
theorem blockUpdate_ofLp_same {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) (i : Fin m) (xi : E i) :
    (blockUpdate x i xi).ofLp i = xi := by
  simp [blockUpdate_def]

@[simp, grind =]
theorem blockUpdate_ofLp_ne {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) {i j : Fin m} (hij : j ≠ i) (xi : E i) :
    (blockUpdate x i xi).ofLp j = x.ofLp j := by
  simp [blockUpdate_def, hij]

@[simp, grind =]
theorem blockUpdate_blockUpdate_same {m : ℕ} {E : Fin m → Type*}
    (x : PiLp 2 E) (i : Fin m) (xi₁ xi₂ : E i) :
    blockUpdate (blockUpdate x i xi₁) i xi₂ = blockUpdate x i xi₂ := by
  ext j
  by_cases h : j = i <;> simp [blockUpdate_def, h]

private lemma norm_sq_piLp {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) :
    ‖x‖ ^ 2 = ∑ i : Fin m, ‖x.ofLp i‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (β := E) x

/-- Distance between `blockUpdate x i xi` and `x` equals `‖xi - x.ofLp i‖`. -/
@[simp, grind =]
theorem norm_blockUpdate_sub_self {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : Fin m) (xi : E i) :
    ‖blockUpdate x i xi - x‖ = ‖xi - x.ofLp i‖ := by
  have hsq : ‖blockUpdate x i xi - x‖ ^ 2 = ‖xi - x.ofLp i‖ ^ 2 := by
    rw [norm_sq_piLp, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (blockUpdate x i xi - x), norm_nonneg (xi - x.ofLp i)]

/-- `blockUpdate x i` is continuous in its updated block coordinate. -/
theorem continuous_blockUpdate {m : ℕ} {E : Fin m → Type*}
    [∀ i, TopologicalSpace (E i)] (x : PiLp 2 E) (i : Fin m) :
    Continuous (blockUpdate x i) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

/-- Cyclic Gauss–Seidel iterate
`x^{k,r} = (x^{k+1}_1, …, x^{k+1}_r, x^k_{r+1}, …, x^k_m)` from Algorithm 1
(`alg:mADMM-linear`). -/
noncomputable def cyclicPoint {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) (r : ℕ) : PiLp 2 E :=
  WithLp.toLp 2 fun j : Fin m ↦ if (j : ℕ) < r then xNext.ofLp j else xPrev.ofLp j

/-- Definitional unfolding of `cyclicPoint`. -/
theorem cyclicPoint_def {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) (r : ℕ) :
    cyclicPoint xPrev xNext r =
      WithLp.toLp 2 fun j : Fin m ↦ if (j : ℕ) < r then xNext.ofLp j else xPrev.ofLp j := rfl

@[simp, grind =]
theorem cyclicPoint_zero {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) :
    cyclicPoint xPrev xNext 0 = xPrev := by
  ext j
  simp [cyclicPoint_def]

@[simp, grind =]
theorem cyclicPoint_of_le {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) {r : ℕ} (hr : m ≤ r) :
    cyclicPoint xPrev xNext r = xNext := by
  ext j
  have hj : (j : ℕ) < r := lt_of_lt_of_le j.isLt hr
  simp [cyclicPoint_def, hj]

@[simp, grind =]
theorem cyclicPoint_ofLp_at {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) (i : Fin m) :
    (cyclicPoint xPrev xNext (i : ℕ)).ofLp i = xPrev.ofLp i := by
  simp [cyclicPoint_def]

/-- Updating block `i` of `x^{k,i}` yields `x^{k,i+1}`. -/
theorem blockUpdate_cyclicPoint {m : ℕ} {E : Fin m → Type*}
    (xPrev xNext : PiLp 2 E) (i : Fin m) :
    blockUpdate (cyclicPoint xPrev xNext (i : ℕ)) i (xNext.ofLp i) =
      cyclicPoint xPrev xNext ((i : ℕ) + 1) := by
  ext j
  by_cases h : j = i
  · subst h
    simp [blockUpdate_def, cyclicPoint_def]
  · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h
    have hlt : ((j : ℕ) < (i : ℕ) + 1) ↔ (j : ℕ) < (i : ℕ) := by omega
    dsimp [blockUpdate, cyclicPoint]
    rw [Function.update_of_ne h]
    split_ifs <;> first | rfl | omega

/-- `‖x^{k+1} - x^{k,r}‖ ≤ ‖x^{k+1} - x^k‖` for every intermediate sweep index `r`. -/
theorem norm_sub_cyclicPoint_le {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (xPrev xNext : PiLp 2 E) (r : ℕ) :
    ‖xNext - cyclicPoint xPrev xNext r‖ ≤ ‖xNext - xPrev‖ := by
  have hsq : ‖xNext - cyclicPoint xPrev xNext r‖ ^ 2 ≤ ‖xNext - xPrev‖ ^ 2 := by
    rw [norm_sq_piLp, norm_sq_piLp]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < r
    · simp [cyclicPoint_def, hj]
    · simp [cyclicPoint_def, hj]
  nlinarith [norm_nonneg (xNext - cyclicPoint xPrev xNext r), norm_nonneg (xNext - xPrev)]

/-- Partial Fréchet gradient `∇_{x_i} ψ(x)` of a scalar function `ψ : PiLp 2 E → ℝ` with respect
to block `i`. -/
noncomputable def blockGrad {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (x : PiLp 2 E) : E i :=
  gradient (fun xi : E i ↦ ψ (blockUpdate x i xi)) (x.ofLp i)

/-- Definitional unfolding of `blockGrad`. -/
theorem blockGrad_def {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (x : PiLp 2 E) :
    blockGrad ψ i x = gradient (fun xi : E i ↦ ψ (blockUpdate x i xi)) (x.ofLp i) := rfl

/-- Partial limiting subdifferential `∂_{x_i} ψ(x)` of `ψ : PiLp 2 E → EReal` with respect to
block `i`. -/
noncomputable def blockLimitingSubdiff {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (ψ : PiLp 2 E → EReal) (i : Fin m) (x : PiLp 2 E) : Set (E i →L[ℝ] ℝ) :=
  VariationalAnalysis.limitingSubdiff (fun xi : E i ↦ ψ (blockUpdate x i xi)) (x.ofLp i)

/-- Definitional unfolding of `blockLimitingSubdiff`. -/
theorem blockLimitingSubdiff_def {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (ψ : PiLp 2 E → EReal) (i : Fin m) (x : PiLp 2 E) :
    blockLimitingSubdiff ψ i x =
      VariationalAnalysis.limitingSubdiff (fun xi : E i ↦ ψ (blockUpdate x i xi)) (x.ofLp i) :=
  rfl

/-- Problem data for the multiblock nonsmooth nonconvex optimization problem (1) (`eq:model`):
`min_{x, y} F(x) + h(y)` subject to `φ(x) + B y = 0`, where `F(x) = f(x) + ∑_{i=1}^m g_i(x_i)`. -/
structure Problem (m : ℕ) (E : Fin m → Type*) (Y W : Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  /-- Continuous (possibly nonsmooth) coupling objective term `f : X → ℝ`. -/
  f : PiLp 2 E → ℝ
  /-- Block-separable proper lower semicontinuous terms `g_i : E_i → ℝ ∪ {+∞}`. -/
  g : ∀ i : Fin m, E i → EReal
  /-- Smooth objective term `h : Y → ℝ`. -/
  h : Y → ℝ
  /-- Nonlinear coupling map `φ : X → W`. -/
  φ : PiLp 2 E → W
  /-- Linear coupling operator `B : Y →L[ℝ] W`. -/
  B : Y →L[ℝ] W

namespace Problem

section Core

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Extended-real block-separable nonsmooth part `g(x) = ∑_{i=1}^m g_i(x_i)`. -/
noncomputable def sepG (P : Problem m E Y W) (x : PiLp 2 E) : EReal :=
  ∑ i : Fin m, P.g i (x.ofLp i)

/-- Definitional unfolding of `Problem.sepG`. -/
theorem sepG_def (P : Problem m E Y W) (x : PiLp 2 E) :
    P.sepG x = ∑ i : Fin m, P.g i (x.ofLp i) := rfl

/-- Full nonsmooth objective `F(x) = f(x) + ∑_{i=1}^m g_i(x_i)` in `EReal`. -/
noncomputable def objectiveF (P : Problem m E Y W) (x : PiLp 2 E) : EReal :=
  (P.f x : EReal) + P.sepG x

/-- Definitional unfolding of `Problem.objectiveF`. -/
theorem objectiveF_def (P : Problem m E Y W) (x : PiLp 2 E) :
    P.objectiveF x = (P.f x : EReal) + P.sepG x := rfl

/-- Smooth part `φ_β(x, y, ω) = f(x) + h(y) + ⟪ω, φ(x) + B y⟫ + (β / 2) ‖φ(x) + B y‖²` of the
augmented Lagrangian (2) (`Lagrangian`). -/
noncomputable def smoothLag (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) : ℝ :=
  P.f x + P.h y + ⟪ω, P.φ x + P.B y⟫_ℝ + (β / 2) * ‖P.φ x + P.B y‖ ^ 2

/-- Definitional unfolding of `Problem.smoothLag`. -/
theorem smoothLag_def (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) :
    P.smoothLag β x y ω =
      P.f x + P.h y + ⟪ω, P.φ x + P.B y⟫_ℝ + (β / 2) * ‖P.φ x + P.B y‖ ^ 2 := rfl

/-- Augmented Lagrangian `L_β(x, y, ω) = φ_β(x, y, ω) + ∑_{i=1}^m g_i(x_i)` from (2)
(`Lagrangian`). -/
noncomputable def augLag (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) : EReal :=
  (P.smoothLag β x y ω : EReal) + P.sepG x

/-- Definitional unfolding of `Problem.augLag`. -/
theorem augLag_def (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) :
    P.augLag β x y ω = (P.smoothLag β x y ω : EReal) + P.sepG x := rfl

/-- Coupled smooth term `barφ_β(x, y, ω) = f(x) + ⟪ω, φ(x) + B y⟫ + (β / 2) ‖φ(x) + B y‖²`
used in the `y`-subproblem surrogate (16) (`um-surrogate`). -/
noncomputable def coupledSmoothLag (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) : ℝ :=
  P.f x + ⟪ω, P.φ x + P.B y⟫_ℝ + (β / 2) * ‖P.φ x + P.B y‖ ^ 2

/-- Definitional unfolding of `Problem.coupledSmoothLag`. -/
theorem coupledSmoothLag_def (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) :
    P.coupledSmoothLag β x y ω =
      P.f x + ⟪ω, P.φ x + P.B y⟫_ℝ + (β / 2) * ‖P.φ x + P.B y‖ ^ 2 := rfl

theorem smoothLag_eq_h_add_coupledSmoothLag (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) :
    P.smoothLag β x y ω = P.h y + P.coupledSmoothLag β x y ω := by
  rw [smoothLag_def, coupledSmoothLag_def]
  ring

/-- Feasible set `{(x, y) | φ(x) + B y = 0}` of Problem (1). -/
def FeasibleSet (P : Problem m E Y W) : Set (PiLp 2 E × Y) :=
  {p | P.φ p.1 + P.B p.2 = 0}

@[simp, grind =]
theorem mem_feasibleSet_iff (P : Problem m E Y W) (p : PiLp 2 E × Y) :
    p ∈ P.FeasibleSet ↔ P.φ p.1 + P.B p.2 = 0 := Iff.rfl

/-- Critical point `(x, y, ω)` of the augmented Lagrangian `L_β`: `0 ∈ ∂L_β(x, y, ω)`
(`mADMM.tex:171`, `cond:critical_point`). -/
def IsCriticalPoint (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) : Prop :=
  (0 : (PiLp 2 E × Y × W) →L[ℝ] ℝ) ∈
    VariationalAnalysis.limitingSubdiff
      (fun z : PiLp 2 E × Y × W ↦ P.augLag β z.1 z.2.1 z.2.2) (x, y, ω)

/-- Definitional unfolding of `Problem.IsCriticalPoint`. -/
theorem isCriticalPoint_def (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) :
    P.IsCriticalPoint β x y ω =
      ((0 : (PiLp 2 E × Y × W) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun z : PiLp 2 E × Y × W ↦ P.augLag β z.1 z.2.1 z.2.2) (x, y, ω)) := rfl

end Core

section Adjoint

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Transpose partial Jacobian `∇_{x_i} φ(x) = (D_{x_i} φ(x))^* : W →L[ℝ] E_i` (`mADMM.tex:151`). -/
noncomputable def partialPhiAdj (P : Problem m E Y W) (i : Fin m)
    (x : PiLp 2 E) : W →L[ℝ] E i :=
  (fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate x i xi)) (x.ofLp i)).adjoint

/-- Definitional unfolding of `Problem.partialPhiAdj`. -/
theorem partialPhiAdj_def (P : Problem m E Y W) (i : Fin m)
    (x : PiLp 2 E) :
    P.partialPhiAdj i x =
      (fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate x i xi)) (x.ofLp i)).adjoint := rfl

/-- Definition 1 (`def:epsilon_opt`): `(x, y)` is an `ε`-stationary point of Problem (1) if
there exist `ω ∈ W` and `χ_i ∈ ∂_{x_i} F(x)` such that `‖χ_i + ∇_{x_i} φ(x) ω‖ ≤ ε`,
`‖∇h(y) + B^* ω‖ ≤ ε`, and `‖φ(x) + B y‖ ≤ ε`. -/
def IsEpsStationary [CompleteSpace Y] (P : Problem m E Y W) (ε : ℝ)
    (x : PiLp 2 E) (y : Y) : Prop :=
  ∃ (ω : W) (χ : ∀ i : Fin m, E i),
    (∀ i : Fin m, innerSL ℝ (χ i) ∈ blockLimitingSubdiff P.objectiveF i x) ∧
    (∀ i : Fin m, ‖χ i + P.partialPhiAdj i x ω‖ ≤ ε) ∧
    ‖gradient P.h y + P.B.adjoint ω‖ ≤ ε ∧
    ‖P.φ x + P.B y‖ ≤ ε

/-- Definitional unfolding of `Problem.IsEpsStationary`. -/
theorem isEpsStationary_def [CompleteSpace Y] (P : Problem m E Y W) (ε : ℝ)
    (x : PiLp 2 E) (y : Y) :
    P.IsEpsStationary ε x y =
      ∃ (ω : W) (χ : ∀ i : Fin m, E i),
        (∀ i : Fin m, innerSL ℝ (χ i) ∈ blockLimitingSubdiff P.objectiveF i x) ∧
        (∀ i : Fin m, ‖χ i + P.partialPhiAdj i x ω‖ ≤ ε) ∧
        ‖gradient P.h y + P.B.adjoint ω‖ ≤ ε ∧
        ‖P.φ x + P.B y‖ ≤ ε := rfl

end Adjoint

end Problem

/-- Standing Assumptions `(A1)`–`(A4)` of `mADMM.tex` (Assumption 1, lines 111–120), together with
`C^1` smoothness of `φ` and `h` and a lower bound `ν` for `F(x) + h(y)`. -/
structure StandingAssumptions {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : Problem m E Y W) (L_h σ_B ν : ℝ) : Prop where
  /-- Continuity of `f`. -/
  f_cont : Continuous P.f
  /-- Properness (`g_i ≠ ⊥`) and lower semicontinuity of each `g_i`. -/
  g_ne_bot : ∀ (i : Fin m) (xi : E i), P.g i xi ≠ ⊥
  g_lsc : ∀ i : Fin m, LowerSemicontinuous (P.g i)
  /-- `C^1` smoothness of `φ`. -/
  φ_contDiff : ContDiff ℝ 1 P.φ
  /-- `(A1)`: block-separability of `∂F(x) = ∏_i ∂_{x_i} F(x)`. -/
  subdiff_F_prod : ∀ (x v : PiLp 2 E),
    (∀ i : Fin m, innerSL ℝ (v.ofLp i) ∈ blockLimitingSubdiff P.objectiveF i x) →
    innerSL ℝ v ∈ VariationalAnalysis.limitingSubdiff P.objectiveF x
  /-- `(A2)`: `h` is differentiable with `L_h`-Lipschitz continuous gradient (`L_h > 0`). -/
  L_h_pos : 0 < L_h
  h_diff : Differentiable ℝ P.h
  h_grad_lip : ∀ y₁ y₂ : Y, ‖gradient P.h y₁ - gradient P.h y₂‖ ≤ L_h * ‖y₁ - y₂‖
  /-- `(A3)`: `σ_B = λ_min(B B^*) > 0`, i.e., `σ_B ‖w‖² ≤ ‖B^* w‖²` for all `w`. -/
  σ_B_pos : 0 < σ_B
  B_adjoint_bound : ∀ w : W, σ_B * ‖w‖ ^ 2 ≤ ‖P.B.adjoint w‖ ^ 2
  /-- `(A4)`: `F(x) + h(y) ≥ ν` for all `(x, y)`. -/
  lower_bound : ∀ (x : PiLp 2 E) (y : Y), (ν : EReal) ≤ P.objectiveF x + (P.h y : EReal)

/-- Definition 2 (`def:surrogate-block`): a continuous function `u_i : E_i × Z → ℝ` is a block
surrogate function of `ψ : Z → ℝ` with respect to block `i` (where `projX : Z → PiLp 2 E` and
`replaceX : Z → E_i → Z`) if `u_i((projX z).ofLp i, z) = ψ z` and `u_i(x_i, z) ≥ ψ(replaceX z x_i)`
for all `x_i, z`. -/
structure IsBlockSurrogate {m : ℕ} {E : Fin m → Type*} {Z : Type*}
    [∀ i, TopologicalSpace (E i)] [TopologicalSpace Z]
    {i : Fin m} (projX : Z → PiLp 2 E) (replaceX : Z → E i → Z)
    (ψ : Z → ℝ) (u_i : E i → Z → ℝ) : Prop where
  /-- Joint continuity of `u_i`. -/
  continuous : Continuous (fun p : E i × Z ↦ u_i p.1 p.2)
  /-- Exact value match at the current block `z_i`. -/
  self_eq : ∀ z : Z, u_i ((projX z).ofLp i) z = ψ z
  /-- Global majorization in block `i`. -/
  majorizes : ∀ (xi : E i) (z : Z), ψ (replaceX z xi) ≤ u_i xi z

/-- Block approximation error `e_i(x_i, z) := u_i(x_i, z) - ψ(replaceX z x_i)` from Definition 2
(`def:surrogate-block`). -/
def blockApproxError {Z E_i : Type*} (replaceX : Z → E_i → Z)
    (ψ : Z → ℝ) (u_i : E_i → Z → ℝ) (xi : E_i) (z : Z) : ℝ :=
  u_i xi z - ψ (replaceX z xi)

/-- Definitional unfolding of `blockApproxError`. -/
theorem blockApproxError_def {Z E_i : Type*} (replaceX : Z → E_i → Z)
    (ψ : Z → ℝ) (u_i : E_i → Z → ℝ) (xi : E_i) (z : Z) :
    blockApproxError replaceX ψ u_i xi z = u_i xi z - ψ (replaceX z xi) := rfl

/-- Condition 1 (`condition-C3`): existence of an upper bound error `bar_e_i(x_i, z)` with
`e_i(x_i, z) ≤ bar_e_i(x_i, z)`, `bar_e_i(z_i, z) = 0`, and `∇_{x_i} bar_e_i(z_i, z) = 0`. -/
structure ConditionC3 {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ) where
  /-- Upper bound error function `bar_e_i(x_i, z)`. -/
  barE : E i → PiLp 2 E × Y × W → ℝ
  /-- Majorization of the approximation error `e_i ≤ bar_e_i`. -/
  error_le : ∀ (xi : E i) (z : PiLp 2 E × Y × W),
    blockApproxError (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) u_i xi z ≤ barE xi z
  /-- Zero value at `x_i = z_i`. -/
  barE_self : ∀ z : PiLp 2 E × Y × W, barE (z.1.ofLp i) z = 0
  /-- `C^1` smoothness of `x_i ↦ bar_e_i(x_i, z)` around `z_i`. -/
  barE_contDiff : ∀ z : PiLp 2 E × Y × W, ContDiffAt ℝ 1 (fun xi ↦ barE xi z) (z.1.ofLp i)
  /-- Zero partial gradient `∇_{x_i} bar_e_i(z_i, z) = 0`. -/
  barE_grad_self : ∀ z : PiLp 2 E × Y × W,
    gradient (fun xi ↦ barE xi z) (z.1.ofLp i) = 0

/-- Divergence kernel condition (`condition-Di`): `D_i(u, v) ≥ 0` and
`D_i(x_i^{k+1}, x_i^k) → 0` implies `‖x_i^{k+1} - x_i^k‖ → 0`. -/
structure IsDivergenceKernel {E_i : Type*} [NormedAddCommGroup E_i]
    (D_i : E_i → E_i → ℝ) : Prop where
  nonneg : ∀ u v : E_i, 0 ≤ D_i u v
  tendsto_zero : ∀ u v : ℕ → E_i,
    Tendsto (fun k ↦ D_i (u k) (v k)) atTop (𝓝 0) →
    Tendsto (fun k ↦ ‖u k - v k‖) atTop (𝓝 0)

/-- Condition 2 (`condition-C1`): lower bound `e_i(x_i, z) ≥ η_i(z, β) D_i(x_i, z_i)`. -/
structure ConditionC1 {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ)
    (η_i : PiLp 2 E × Y × W → ℝ → ℝ)
    (D_i : E i → E i → ℝ) : Prop where
  kernel_ok : IsDivergenceKernel D_i
  error_ge : ∀ (xi : E i) (z : PiLp 2 E × Y × W),
    η_i z β * D_i xi (z.1.ofLp i) ≤
      blockApproxError (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
        (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) u_i xi z

/-- Condition 3 (`condition-C2`): strong subgradient convexity of
`t(x_i, z) = u_i(x_i, z) + g_i(x_i)` with respect to `D_i(x_i', x_i)`. -/
structure ConditionC2 {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ)
    (η_i : PiLp 2 E × Y × W → ℝ → ℝ)
    (D_i : E i → E i → ℝ) : Prop where
  kernel_ok : IsDivergenceKernel D_i
  strong_subgrad : ∀ (xi xi' : E i) (z : PiLp 2 E × Y × W) (ξ : E i →L[ℝ] ℝ),
    ξ ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ (u_i w z : EReal) + P.g i w) xi' →
    ((u_i xi' z + ξ (xi - xi') + η_i z β * D_i xi' xi : ℝ) : EReal) + P.g i xi' ≤
      (u_i xi z : EReal) + P.g i xi

/-- Quadratic majorization surrogate `u_{m+1}(y, x̃, ỹ, ω)` for the `y`-block update (16)
(`um-surrogate`). -/
noncomputable def ySurrogate {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β L_h : ℝ)
    (y : Y) (xTilde : PiLp 2 E) (yTilde : Y) (ω : W) : ℝ :=
  P.h yTilde + ⟪gradient P.h yTilde, y - yTilde⟫_ℝ + (L_h / 2) * ‖y - yTilde‖ ^ 2 +
    P.coupledSmoothLag β xTilde y ω

/-- Definitional unfolding of `ySurrogate`. -/
theorem ySurrogate_def {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β L_h : ℝ)
    (y : Y) (xTilde : PiLp 2 E) (yTilde : Y) (ω : W) :
    ySurrogate P β L_h y xTilde yTilde ω =
      P.h yTilde + ⟪gradient P.h yTilde, y - yTilde⟫_ℝ + (L_h / 2) * ‖y - yTilde‖ ^ 2 +
        P.coupledSmoothLag β xTilde y ω := rfl

/-- Trajectory `{(x^k, y^k, ω^k)}_{k ≥ 0}` generated by Algorithm 1 (`alg:mADMM-linear`) for
Problem `P` with penalty `β > 0`, Lipschitz constant `L_h > 0`, and block surrogates `u`. -/
structure MADMMTrajectory {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : Problem m E Y W) (β L_h : ℝ)
    (u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ)
    (x : ℕ → PiLp 2 E) (y : ℕ → Y) (ω : ℕ → W) where
  /-- Positivity of the penalty parameter `β`. -/
  β_pos : 0 < β
  /-- Each `u_i` is a block surrogate of `φ_β` with respect to block `i`. -/
  is_surrogate : ∀ i : Fin m,
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (u i)
  /-- Each `u_i` satisfies Condition 1 (`condition-C3`). -/
  cond_C3 : ∀ i : Fin m, ConditionC3 P β i (u i)
  /-- Cyclic block update (14) (`eq:x_iupdate-2`). -/
  x_update : ∀ (k : ℕ) (i : Fin m) (xi : E i),
    (u i ((x (k + 1)).ofLp i) (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) : EReal) +
      P.g i ((x (k + 1)).ofLp i) ≤
    (u i xi (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) : EReal) + P.g i xi
  /-- Feasibility of `x^k` (`g_i(x_i^k) ≠ ⊤`) for `k ≥ 1`. -/
  x_dom : ∀ (k : ℕ) (i : Fin m), 1 ≤ k → P.g i ((x k).ofLp i) ≠ ⊤
  /-- `y`-block update (17) (`eq:y_update`): global minimizer of `ySurrogate`. -/
  y_update : ∀ (k : ℕ) (y' : Y),
    ySurrogate P β L_h (y (k + 1)) (x (k + 1)) (y k) (ω k) ≤
      ySurrogate P β L_h y' (x (k + 1)) (y k) (ω k)
  /-- Dual multiplier update (15) (`eq:omega_update-2`). -/
  ω_update : ∀ k : ℕ, ω (k + 1) = ω k + β • (P.φ (x (k + 1)) + P.B (y (k + 1)))

/-- Parameter condition (22) (`para_condition_2`) of Proposition 3 (`prop:delta_converge`). -/
structure ParamCondition {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β L_h σ_B μ_B δTilde : ℝ)
    (u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ)
    (η : Fin m → PiLp 2 E × Y × W → ℝ → ℝ)
    (D : ∀ i : Fin m, E i → E i → ℝ)
    (underlineEta : Fin m → ℝ)
    (x : ℕ → PiLp 2 E) (y : ℕ → Y) (ω : ℕ → W) : Prop where
  /-- Coercivity lower bound `μ_B ≥ 0` on `B^* B`: `μ_B ‖v‖² ≤ ‖B v‖²`. -/
  μ_B_nonneg : 0 ≤ μ_B
  B_norm_sq_ge : ∀ v : Y, μ_B * ‖v‖ ^ 2 ≤ ‖P.B v‖ ^ 2
  /-- `δ̃ > 1`. -/
  δTilde_gt_one : 1 < δTilde
  /-- Penalty lower bound `β(L_h + β μ_B) ≥ 6 L_h² (5 + 4 δ̃) / σ_B`. -/
  penalty_bound :
    6 * L_h ^ 2 * (5 + 4 * δTilde) / σ_B ≤ β * (L_h + β * μ_B)
  /-- Positive lower bounds `underlineEta i > 0` on `η_i^k`. -/
  underlineEta_pos : ∀ i : Fin m, 0 < underlineEta i
  η_ge : ∀ (k : ℕ) (i : Fin m),
    underlineEta i ≤ η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β
  /-- Every block satisfies either Condition 2 (`condition-C1`) or Condition 3 (`condition-C2`). -/
  block_cond : ∀ i : Fin m,
    ConditionC1 P β i (u i) (η i) (D i) ∨ ConditionC2 P β i (u i) (η i) (D i)

end Papers.arxiv_2201_07657

end
