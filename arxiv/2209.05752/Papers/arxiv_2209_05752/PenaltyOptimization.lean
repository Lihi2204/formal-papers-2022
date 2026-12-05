module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luobin Lin, Fuquan Chen, Xianhai Huang, "On
   solution of conformal mapping for a lower half plane containing a symmetrical noncircular
   cavity", arXiv:2209.05752, https://arxiv.org/abs/2209.05752v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05752.CavityGeometry
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penalty Optimization Formulation and Nonconvexity

Formalizes the boundary collocation system, constrained feasibility problem, penalty objective
function, Verruijt circular-cavity zero-locus solution, convexity gap, and nonconvexity proofs
for the Zeng-type conformal mapping penalty optimization problem in Lin, Chen, and Huang
(`arXiv:2209.05752v1`).

## Main declarations

* `alphaOf`, `c0Of`, `laurentCoeffs`, `packCoeffs`: Coordinate projections and inverse packing
  between coefficient vectors `C : Fin (n + 2) → ℝ` and `(α, c₀, c)`.
* `sampleX`, `sampleY`, `IsBoundarySolution`, `IsConstrainedFeasible`,
  `IsStrictlyOrderedFeasible`, `varCount`, `eqCount`, `eqCount_ge_varCount_iff`,
  `isBoundarySolution_sampleX_all`: Boundary collocation equations, endpoint axis reduction,
  constrained feasibility predicates, and variable/equation counts.
* `boundaryFitResidual`, `alphaPenalty`, `anglePenalty`, `penaltyFn`: Penalty objective function
  and nonnegativity lemmas.
* `alphaPenalty_eq_zero_iff`, `anglePenalty_eq_zero_iff`, `penaltyFn_eq_zero_iff`,
  `penaltyFn_eq_zero_of_strictlyOrderedFeasible`, `verruijt_penaltyFn_eq_zero`: Exact zero-locus
  characterizations and verification of the Verruijt circular-cavity exact solution.
* `convexityGap`, `not_convexOn_of_convexityGap_neg`, `sortedAnnulusDomain`, `alg1Domain`:
  Convexity gap functional and search domains.
* `penaltyFn_not_convexOn_general`, `penaltyFn_not_convexOn_univ`,
  `penaltyFn_not_convexOn_benchmark`, `penaltyFn_not_convexOn_benchmark_univ`: Unconditional
  nonconvexity theorems on general sorted annulus domains, the full parameter space, and the
  benchmark elliptical cavity (`A = 3, B = 2, H = 5, n = 10, m = 90, Ω = 10^10`).
* `NonconvexityWitness`, `verifyNonconvexityWitness`, `verifyNonconvexityWitness_sound`,
  `alg1Loop_sound`: Candidate-pair verification step and loop soundness for the nonconvexity
  verification algorithm.

## Source correspondence

* Section 2, `\label{eq.6}` (`manu.tex:110`): `sampleX`, `sampleY`, `IsBoundarySolution`,
  `varCount`, `eqCount`, `eqCount_ge_varCount_iff`, `isBoundarySolution_sampleX_all`.
* Section 2, `\label{eq.7}`: `IsConstrainedFeasible`, `IsStrictlyOrderedFeasible`.
* Section 2, `\label{eq.8}`: `boundaryFitResidual`, `alphaPenalty`, `anglePenalty`, `penaltyFn`,
  `penaltyFn_nonneg`, `alphaPenalty_eq_zero_iff`, `anglePenalty_eq_zero_iff`,
  `penaltyFn_eq_zero_iff`, `penaltyFn_eq_zero_of_strictlyOrderedFeasible`.
* Section 2, `\label{eq.9}`: `verruijt_penaltyFn_eq_zero`, `verruijtUniformAngle`,
  `verruijtUniform_penaltyFn_eq_zero`, `verruijtUniform_onCircle`.
* Section 3, `\label{eq.10}`–`\label{eq.11}`: `convexityGap`, `not_convexOn_of_convexityGap_neg`.
* Section 3, `\label{eq.12}`–`\label{eq.13}` & `\label{alg.1}`: `sortedAnnulusDomain`,
  `alg1Domain`, `penaltyFn_not_convexOn_general`, `penaltyFn_not_convexOn_univ`,
  `penaltyFn_not_convexOn_benchmark`, `penaltyFn_not_convexOn_benchmark_univ`,
  `NonconvexityWitness`, `verifyNonconvexityWitness`, `verifyNonconvexityWitness_sound`,
  `alg1Loop_sound`.

## Source formalization notes

* In `arXiv:2209.05752v1`, Section 2, `\label{eq.7}` writes the angle monotonicity constraint as
  `\theta_i < \theta_{i+1}` for `i = 2, 3, 4, ..., m - 2` alongside `\theta_1 = 0` and
  `\theta_m = \pi`, omitting the endpoint links `i = 1` (`\theta_1 < \theta_2`) and `i = m - 1`
  (`\theta_{m-1} < \theta_m`). For any `m ≥ 3`, a configuration with `\theta_1 = 0` and
  `\theta_2 < 0` satisfies all constraints of `\label{eq.7}` while violating angle monotonicity
  and incurring a positive angle penalty in `\label{eq.8}` (formalized in
  `eq7_feasible_not_monotone_counterexample`). The repaired condition `StrictMono θ` is captured in
  `IsStrictlyOrderedFeasible`, which implies `penaltyFn Ω x₀ y₀ C θ = 0` via
  `penaltyFn_eq_zero_of_strictlyOrderedFeasible`.
* In `arXiv:2209.05752v1`, Algorithm 1, Line 1 cites `\label{eq.11}` instead of
  `\label{eq.13}` for the sample points `(x_i^0, y_i^0)`, and Lines 21 and 23 cite `\label{eq.9}`
  instead of `\label{eq.11}` and `\label{eq.10}` for the convex combination and gap `G`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

/-! ### 1. Variable Packing and Boundary Equation System -/

section BoundarySystem

/-- Inner radius parameter `α = C[0]` extracted from the packed coefficient vector
`C : Fin (n + 2) → ℝ`. -/
def alphaOf {n : ℕ} (C : Fin (n + 2) → ℝ) : ℝ :=
  C 0

lemma alphaOf_def {n : ℕ} (C : Fin (n + 2) → ℝ) :
    alphaOf C = C 0 :=
  rfl

/-- Leading Möbius coefficient `c₀ = C[1]` extracted from the packed coefficient vector
`C : Fin (n + 2) → ℝ`. -/
def c0Of {n : ℕ} (C : Fin (n + 2) → ℝ) : ℝ :=
  C 1

lemma c0Of_def {n : ℕ} (C : Fin (n + 2) → ℝ) :
    c0Of C = C 1 :=
  rfl

/-- Laurent coefficients `c_k = C[k + 2]` (`k : Fin n`) extracted from the packed coefficient
vector `C : Fin (n + 2) → ℝ`. -/
def laurentCoeffs {n : ℕ} (C : Fin (n + 2) → ℝ) : Fin n → ℝ :=
  fun k ↦ C ⟨k.1 + 2, by omega⟩

lemma laurentCoeffs_def {n : ℕ} (C : Fin (n + 2) → ℝ) :
    laurentCoeffs C = fun k ↦ C ⟨k.1 + 2, by omega⟩ :=
  rfl

/-- Pack inner radius `α`, leading coefficient `c₀`, and Laurent coefficients `c : Fin n → ℝ` into
a single vector `Fin (n + 2) → ℝ`. -/
def packCoeffs {n : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ) : Fin (n + 2) → ℝ
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => c₀
  | ⟨k + 2, hk⟩ => c ⟨k, by omega⟩

@[simp, grind =]
theorem alphaOf_packCoeffs {n : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ) :
    alphaOf (packCoeffs α c₀ c) = α :=
  rfl

@[simp, grind =]
theorem c0Of_packCoeffs {n : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ) :
    c0Of (packCoeffs α c₀ c) = c₀ :=
  rfl

@[simp, grind =]
theorem laurentCoeffs_packCoeffs {n : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ) :
    laurentCoeffs (packCoeffs α c₀ c) = c :=
  rfl

@[simp, grind =]
theorem packCoeffs_eta {n : ℕ} (C : Fin (n + 2) → ℝ) :
    packCoeffs (alphaOf C) (c0Of C) (laurentCoeffs C) = C := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | k <;> rfl

theorem packCoeffs_add {n : ℕ} (α₁ c₀₁ : ℝ) (c₁ : Fin n → ℝ)
    (α₂ c₀₂ : ℝ) (c₂ : Fin n → ℝ) :
    packCoeffs α₁ c₀₁ c₁ + packCoeffs α₂ c₀₂ c₂ =
      packCoeffs (α₁ + α₂) (c₀₁ + c₀₂) (c₁ + c₂) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | k <;> rfl

theorem packCoeffs_smul {n : ℕ} (r α c₀ : ℝ) (c : Fin n → ℝ) :
    r • packCoeffs α c₀ c = packCoeffs (r * α) (r * c₀) (r • c) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | k <;> rfl

/-- Mapped horizontal boundary coordinate `X_i(C, θ) = x(α, θ_i)` at sample index `i : Fin m`. -/
noncomputable def sampleX {n m : ℕ} (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  innerX (c0Of C) (laurentCoeffs C) (alphaOf C) (θ i)

lemma sampleX_def {n m : ℕ} (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) (i : Fin m) :
    sampleX C θ i = innerX (c0Of C) (laurentCoeffs C) (alphaOf C) (θ i) :=
  rfl

@[simp, grind =]
theorem sampleX_packCoeffs {n m : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ)
    (θ : Fin m → ℝ) (i : Fin m) :
    sampleX (packCoeffs α c₀ c) θ i = innerX c₀ c α (θ i) :=
  rfl

/-- Mapped vertical boundary coordinate `Y_i(C, θ) = y(α, θ_i)` at sample index `i : Fin m`. -/
noncomputable def sampleY {n m : ℕ} (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  innerY (c0Of C) (laurentCoeffs C) (alphaOf C) (θ i)

lemma sampleY_def {n m : ℕ} (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) (i : Fin m) :
    sampleY C θ i = innerY (c0Of C) (laurentCoeffs C) (alphaOf C) (θ i) :=
  rfl

@[simp, grind =]
theorem sampleY_packCoeffs {n m : ℕ} (α c₀ : ℝ) (c : Fin n → ℝ)
    (θ : Fin m → ℝ) (i : Fin m) :
    sampleY (packCoeffs α c₀ c) θ i = innerY c₀ c α (θ i) :=
  rfl

/-- Nonlinear boundary collocation system matching `X_i(C, θ) = x_i^0` at the `m - 2` interior
sample points (`1 ≤ i ≤ m - 2` in 0-based indexing) and `Y_i(C, θ) = y_i^0` at all `m` sample
points. -/
def IsBoundarySolution {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : Prop :=
  (∀ i : Fin (m - 2), sampleX C θ ⟨i.1 + 1, by omega⟩ = x₀ ⟨i.1 + 1, by omega⟩) ∧
    (∀ i : Fin m, sampleY C θ i = y₀ i)

lemma IsBoundarySolution_def {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsBoundarySolution x₀ y₀ C θ =
      ((∀ i : Fin (m - 2), sampleX C θ ⟨i.1 + 1, by omega⟩ = x₀ ⟨i.1 + 1, by omega⟩) ∧
        (∀ i : Fin m, sampleY C θ i = y₀ i)) :=
  rfl

@[simp, grind =]
theorem isBoundarySolution_iff {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsBoundarySolution x₀ y₀ C θ ↔
      (∀ i : Fin (m - 2), sampleX C θ ⟨i.1 + 1, by omega⟩ = x₀ ⟨i.1 + 1, by omega⟩) ∧
        (∀ i : Fin m, sampleY C θ i = y₀ i) :=
  Iff.rfl

/-- Constrained feasibility predicate requiring boundary collocation, `0 < α < 1`, strict
increasing order across the `m - 2` interior angles, and endpoint conditions `θ_0 = 0` and
`θ_{m - 1} = π`. -/
def IsConstrainedFeasible {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : Prop :=
  IsBoundarySolution x₀ y₀ C θ ∧
    alphaOf C ∈ Set.Ioo 0 1 ∧
    (∀ i : Fin (m - 3), θ ⟨i.1 + 1, by omega⟩ < θ ⟨i.1 + 2, by omega⟩) ∧
    θ ⟨0, by omega⟩ = 0 ∧
    θ ⟨m - 1, by omega⟩ = Real.pi

lemma IsConstrainedFeasible_def {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsConstrainedFeasible hm x₀ y₀ C θ =
      (IsBoundarySolution x₀ y₀ C θ ∧
        alphaOf C ∈ Set.Ioo 0 1 ∧
        (∀ i : Fin (m - 3), θ ⟨i.1 + 1, by omega⟩ < θ ⟨i.1 + 2, by omega⟩) ∧
        θ ⟨0, by omega⟩ = 0 ∧
        θ ⟨m - 1, by omega⟩ = Real.pi) :=
  rfl

@[simp, grind =]
theorem isConstrainedFeasible_iff {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsConstrainedFeasible hm x₀ y₀ C θ ↔
      IsBoundarySolution x₀ y₀ C θ ∧
        alphaOf C ∈ Set.Ioo 0 1 ∧
        (∀ i : Fin (m - 3), θ ⟨i.1 + 1, by omega⟩ < θ ⟨i.1 + 2, by omega⟩) ∧
        θ ⟨0, by omega⟩ = 0 ∧
        θ ⟨m - 1, by omega⟩ = Real.pi :=
  Iff.rfl

/-- Strictly ordered constrained feasibility predicate requiring boundary collocation, `0 < α < 1`,
global strict monotonicity `StrictMono θ`, and endpoint conditions `θ_0 = 0` and
`θ_{m - 1} = π`. -/
def IsStrictlyOrderedFeasible {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : Prop :=
  IsBoundarySolution x₀ y₀ C θ ∧
    alphaOf C ∈ Set.Ioo 0 1 ∧
    StrictMono θ ∧
    θ ⟨0, by omega⟩ = 0 ∧
    θ ⟨m - 1, by omega⟩ = Real.pi

lemma IsStrictlyOrderedFeasible_def {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsStrictlyOrderedFeasible hm x₀ y₀ C θ =
      (IsBoundarySolution x₀ y₀ C θ ∧
        alphaOf C ∈ Set.Ioo 0 1 ∧
        StrictMono θ ∧
        θ ⟨0, by omega⟩ = 0 ∧
        θ ⟨m - 1, by omega⟩ = Real.pi) :=
  rfl

@[simp, grind =]
theorem isStrictlyOrderedFeasible_iff {n m : ℕ} (hm : 2 ≤ m) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    IsStrictlyOrderedFeasible hm x₀ y₀ C θ ↔
      IsBoundarySolution x₀ y₀ C θ ∧
        alphaOf C ∈ Set.Ioo 0 1 ∧
        StrictMono θ ∧
        θ ⟨0, by omega⟩ = 0 ∧
        θ ⟨m - 1, by omega⟩ = Real.pi :=
  Iff.rfl

/-- Any strictly ordered feasible configuration is constrained feasible. -/
theorem IsStrictlyOrderedFeasible.to_constrainedFeasible {n m : ℕ} (hm : 2 ≤ m)
    {x₀ y₀ : Fin m → ℝ} {C : Fin (n + 2) → ℝ} {θ : Fin m → ℝ}
    (h : IsStrictlyOrderedFeasible hm x₀ y₀ C θ) :
    IsConstrainedFeasible hm x₀ y₀ C θ := by
  rcases h with ⟨hbs, hα, hstrict, h0, hpi⟩
  refine ⟨hbs, hα, fun i ↦ hstrict ?_, h0, hpi⟩
  change i.1 + 1 < i.1 + 2
  omega

/-- Number of unknown scalar optimization variables `m + n` (`n + 2` mapping coefficients plus
`m - 2` free interior polar angles). -/
def varCount (m n : ℕ) : ℕ :=
  m + n

lemma varCount_def (m n : ℕ) :
    varCount m n = m + n :=
  rfl

/-- Number of nonlinear collocation equations `2 * m - 2` (`m - 2` horizontal equations and `m`
vertical equations). -/
def eqCount (m : ℕ) : ℕ :=
  2 * m - 2

lemma eqCount_def (m : ℕ) :
    eqCount m = 2 * m - 2 :=
  rfl

/-- For `2 ≤ m`, the boundary collocation system has at least as many equations as unknowns
(`varCount m n ≤ eqCount m`) if and only if `n + 2 ≤ m`. -/
theorem eqCount_ge_varCount_iff {m n : ℕ} (hm : 2 ≤ m) :
    varCount m n ≤ eqCount m ↔ n + 2 ≤ m := by
  simp only [varCount_def, eqCount_def]
  omega

/-- The 12 `(n, m)` discretization pairs evaluated in the accuracy and efficiency study
(Table 2 of `arXiv:2209.05752`). -/
def table2Pairs : List (ℕ × ℕ) :=
  [(1, 3), (1, 6), (1, 10), (2, 10), (3, 10), (5, 15),
   (5, 30), (10, 30), (10, 60), (10, 90), (15, 90), (15, 180)]

lemma table2Pairs_def :
    table2Pairs =
      [(1, 3), (1, 6), (1, 10), (2, 10), (3, 10), (5, 15),
       (5, 30), (10, 30), (10, 60), (10, 90), (15, 90), (15, 180)] :=
  rfl

/-- Every `(n, m)` pair in `table2Pairs` satisfies the minimum sample-point bound `n + 2 ≤ m` and
has `varCount m n ≤ eqCount m` (with square determination `4 = 4` for `(1, 3)` and strict
overdetermination for all remaining sets). -/
theorem table2_overdetermined :
    (∀ p ∈ table2Pairs, p.1 + 2 ≤ p.2 ∧ varCount p.2 p.1 ≤ eqCount p.2) ∧
      varCount 3 1 = eqCount 3 ∧
      (∀ p ∈ table2Pairs.tail, varCount p.2 p.1 < eqCount p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [table2Pairs_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [varCount_def, eqCount_def]
  · simp [varCount_def, eqCount_def]
  · intro p hp
    simp only [table2Pairs_def, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [varCount_def, eqCount_def]

/-- When `2 ≤ m`, `θ` takes endpoint values `0` and `π`, and `x₀` vanishes at both symmetry-axis
endpoints, any `IsBoundarySolution` satisfies `X_i(C, θ) = x_i^0` for every index `i : Fin m`. -/
theorem isBoundarySolution_sampleX_all {n m : ℕ} (hm : 2 ≤ m)
    {x₀ y₀ : Fin m → ℝ} {C : Fin (n + 2) → ℝ} {θ : Fin m → ℝ}
    (hbs : IsBoundarySolution x₀ y₀ C θ)
    (hx0 : x₀ ⟨0, by omega⟩ = 0) (hxLast : x₀ ⟨m - 1, by omega⟩ = 0)
    (hθ0 : θ ⟨0, by omega⟩ = 0) (hθLast : θ ⟨m - 1, by omega⟩ = Real.pi) :
    ∀ i : Fin m, sampleX C θ i = x₀ i := by
  intro ⟨i, hi⟩
  rcases i with _ | k
  · rw [sampleX_def, hθ0, innerX_zero, hx0]
  · by_cases hk : k + 1 = m - 1
    · have hfin : (⟨k + 1, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
        ext
        exact hk
      rw [hfin, sampleX_def, hθLast, innerX_pi, hxLast]
    · exact hbs.1 ⟨k, by omega⟩

end BoundarySystem

/-! ### 2. Penalty Function, Zero-Locus Characterization, and Verruijt Exact Solution -/

section PenaltyFunction

/-- Sum of squared boundary coordinate residuals across the `m - 2` interior horizontal nodes and
all `m` vertical nodes. -/
noncomputable def boundaryFitResidual {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin (m - 2), (sampleX C θ ⟨i.1 + 1, by omega⟩ - x₀ ⟨i.1 + 1, by omega⟩) ^ 2) +
    ∑ i : Fin m, (sampleY C θ i - y₀ i) ^ 2

lemma boundaryFitResidual_def {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    boundaryFitResidual x₀ y₀ C θ =
      (∑ i : Fin (m - 2), (sampleX C θ ⟨i.1 + 1, by omega⟩ - x₀ ⟨i.1 + 1, by omega⟩) ^ 2) +
        ∑ i : Fin m, (sampleY C θ i - y₀ i) ^ 2 :=
  rfl

/-- Exterior quadratic penalty enforcing `0 ≤ α ≤ 1` on the inner radius `α = alphaOf C`. -/
def alphaPenalty {n : ℕ} (C : Fin (n + 2) → ℝ) : ℝ :=
  (max 0 (alphaOf C - 1)) ^ 2 + (max 0 (-alphaOf C)) ^ 2

lemma alphaPenalty_def {n : ℕ} (C : Fin (n + 2) → ℝ) :
    alphaPenalty C = (max 0 (alphaOf C - 1)) ^ 2 + (max 0 (-alphaOf C)) ^ 2 :=
  rfl

/-- Exterior quadratic penalty enforcing nondecreasing polar angles `θ_i ≤ θ_{i+1}`. -/
def anglePenalty {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin (m - 1), (max 0 (θ ⟨i.1, by omega⟩ - θ ⟨i.1 + 1, by omega⟩)) ^ 2

lemma anglePenalty_def {m : ℕ} (θ : Fin m → ℝ) :
    anglePenalty θ =
      ∑ i : Fin (m - 1), (max 0 (θ ⟨i.1, by omega⟩ - θ ⟨i.1 + 1, by omega⟩)) ^ 2 :=
  rfl

/-- Total penalty objective `F(C, θ)` scaled by penalty factor `Ω`. -/
noncomputable def penaltyFn {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) : ℝ :=
  Ω * (boundaryFitResidual x₀ y₀ C θ + alphaPenalty C + anglePenalty θ)

lemma penaltyFn_def {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    penaltyFn Ω x₀ y₀ C θ =
      Ω * (boundaryFitResidual x₀ y₀ C θ + alphaPenalty C + anglePenalty θ) :=
  rfl

/-- Nonnegativity of `boundaryFitResidual`. -/
theorem boundaryFitResidual_nonneg {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    0 ≤ boundaryFitResidual x₀ y₀ C θ := by
  rw [boundaryFitResidual_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `alphaPenalty`. -/
theorem alphaPenalty_nonneg {n : ℕ} (C : Fin (n + 2) → ℝ) :
    0 ≤ alphaPenalty C := by
  rw [alphaPenalty_def]
  positivity

/-- Nonnegativity of `anglePenalty`. -/
theorem anglePenalty_nonneg {m : ℕ} (θ : Fin m → ℝ) :
    0 ≤ anglePenalty θ := by
  rw [anglePenalty_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `penaltyFn Ω x₀ y₀ C θ` whenever `0 ≤ Ω`. -/
theorem penaltyFn_nonneg {n m : ℕ} {Ω : ℝ} (hΩ : 0 ≤ Ω) (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    0 ≤ penaltyFn Ω x₀ y₀ C θ := by
  rw [penaltyFn_def]
  exact mul_nonneg hΩ (add_nonneg (add_nonneg (boundaryFitResidual_nonneg x₀ y₀ C θ)
    (alphaPenalty_nonneg C)) (anglePenalty_nonneg θ))

/-- `boundaryFitResidual x₀ y₀ C θ = 0` if and only if `(C, θ)` solves the boundary collocation
equations. -/
@[simp, grind =]
theorem boundaryFitResidual_eq_zero_iff {n m : ℕ} (x₀ y₀ : Fin m → ℝ)
    (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    boundaryFitResidual x₀ y₀ C θ = 0 ↔ IsBoundarySolution x₀ y₀ C θ := by
  rw [boundaryFitResidual_def, isBoundarySolution_iff,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- `alphaPenalty C = 0` if and only if `alphaOf C ∈ [0, 1]`. -/
@[simp, grind =]
theorem alphaPenalty_eq_zero_iff {n : ℕ} (C : Fin (n + 2) → ℝ) :
    alphaPenalty C = 0 ↔ alphaOf C ∈ Set.Icc 0 1 := by
  rw [alphaPenalty_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, max_eq_left_iff,
    sub_nonpos, neg_nonpos, Set.mem_Icc]
  tauto

private lemma monotone_of_adjacent_le {m : ℕ} {θ : Fin m → ℝ}
    (hadj : ∀ i : Fin (m - 1), θ ⟨i.1, by omega⟩ ≤ θ ⟨i.1 + 1, by omega⟩) :
    Monotone θ := by
  have hstep : ∀ d k : ℕ, ∀ hk : k + d < m, θ ⟨k, by omega⟩ ≤ θ ⟨k + d, hk⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk
      exact le_rfl
    | succ d ih =>
      intro k hk
      have hk1 : k + d < m := by omega
      have h1 : θ ⟨k, by omega⟩ ≤ θ ⟨k + d, hk1⟩ := ih k hk1
      have h2 : θ ⟨k + d, hk1⟩ ≤ θ ⟨k + d + 1, hk⟩ := hadj ⟨k + d, by omega⟩
      exact le_trans h1 h2
  intro a b hab
  have hab' : a.1 ≤ b.1 := hab
  have hlt : a.1 + (b.1 - a.1) < m := by omega
  have h := hstep (b.1 - a.1) a.1 hlt
  have hba : (⟨a.1 + (b.1 - a.1), hlt⟩ : Fin m) = b := by
    ext
    dsimp
    omega
  rw [hba] at h
  exact h

/-- `anglePenalty θ = 0` if and only if `θ` is monotone nondecreasing. -/
@[simp, grind =]
theorem anglePenalty_eq_zero_iff {m : ℕ} (θ : Fin m → ℝ) :
    anglePenalty θ = 0 ↔ Monotone θ := by
  rw [anglePenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    max_eq_left_iff, sub_nonpos, forall_true_left]
  refine ⟨monotone_of_adjacent_le, fun hmono i ↦ hmono ?_⟩
  change i.1 ≤ i.1 + 1
  omega

/-- For `0 < Ω`, `penaltyFn Ω x₀ y₀ C θ = 0` if and only if `(C, θ)` satisfies the boundary
collocation equations, `alphaOf C ∈ [0, 1]`, and `Monotone θ`. -/
theorem penaltyFn_eq_zero_iff {n m : ℕ} {Ω : ℝ} (hΩ : 0 < Ω)
    (x₀ y₀ : Fin m → ℝ) (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ) :
    penaltyFn Ω x₀ y₀ C θ = 0 ↔
      IsBoundarySolution x₀ y₀ C θ ∧ alphaOf C ∈ Set.Icc 0 1 ∧ Monotone θ := by
  rw [penaltyFn_def, mul_eq_zero]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  simp only [hΩne, false_or]
  have h12 : 0 ≤ boundaryFitResidual x₀ y₀ C θ + alphaPenalty C :=
    add_nonneg (boundaryFitResidual_nonneg x₀ y₀ C θ) (alphaPenalty_nonneg C)
  rw [add_eq_zero_iff_of_nonneg h12 (anglePenalty_nonneg θ),
    add_eq_zero_iff_of_nonneg (boundaryFitResidual_nonneg x₀ y₀ C θ) (alphaPenalty_nonneg C),
    boundaryFitResidual_eq_zero_iff, alphaPenalty_eq_zero_iff, anglePenalty_eq_zero_iff]
  tauto

/-- Every strictly ordered feasible configuration achieves `penaltyFn Ω x₀ y₀ C θ = 0`. -/
theorem penaltyFn_eq_zero_of_strictlyOrderedFeasible {n m : ℕ} (hm : 2 ≤ m)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ)
    (hfeas : IsStrictlyOrderedFeasible hm x₀ y₀ C θ) :
    penaltyFn Ω x₀ y₀ C θ = 0 := by
  rcases hfeas with ⟨hbs, hα, hstrict, _, _⟩
  rw [penaltyFn_def, (boundaryFitResidual_eq_zero_iff x₀ y₀ C θ).mpr hbs,
    (alphaPenalty_eq_zero_iff C).mpr (Set.Ioo_subset_Icc_self hα),
    (anglePenalty_eq_zero_iff θ).mpr hstrict.monotone]
  ring

/-- Counterexample demonstrating that for any `m ≥ 3`, the literal interior-only monotonicity
condition in `IsConstrainedFeasible` does not enforce `Monotone θ` or `penaltyFn = 0`. -/
theorem eq7_feasible_not_monotone_counterexample {n m : ℕ} (hm : 3 ≤ m)
    {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ (x₀ y₀ : Fin m → ℝ) (C : Fin (n + 2) → ℝ) (θ : Fin m → ℝ),
      IsConstrainedFeasible (by omega : 2 ≤ m) x₀ y₀ C θ ∧
        ¬ Monotone θ ∧ penaltyFn Ω x₀ y₀ C θ ≠ 0 := by
  let θ : Fin m → ℝ := fun i ↦
    if i.1 = 0 then 0
    else if i.1 + 1 = m then Real.pi
    else -1 + (i.1 : ℝ) / (m : ℝ)
  let C : Fin (n + 2) → ℝ := packCoeffs (1 / 2) (-1) 0
  let x₀ : Fin m → ℝ := fun i ↦ sampleX C θ i
  let y₀ : Fin m → ℝ := fun i ↦ sampleY C θ i
  refine ⟨x₀, y₀, C, θ, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp only [C, alphaOf_packCoeffs, Set.mem_Ioo]
      norm_num
    · intro i
      have hi1 : i.1 + 1 ≠ 0 := by omega
      have hi2 : i.1 + 1 + 1 ≠ m := by omega
      have hj1 : i.1 + 2 ≠ 0 := by omega
      simp only [θ, hi1, ↓reduceIte, hi2, hj1]
      split_ifs with hj2
      · have hmpos : (0 : ℝ) < m := by positivity
        have hle : ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmpos]
          exact_mod_cast (by omega : i.1 + 1 ≤ m)
        linarith [Real.pi_pos]
      · have hmpos : (0 : ℝ) < m := by positivity
        have hlt : ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) < ((i.1 + 2 : ℕ) : ℝ) / (m : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hmpos]
          exact_mod_cast (by omega : i.1 + 1 < i.1 + 2)
        linarith
    · simp [θ]
    · have hm1 : m - 1 ≠ 0 := by omega
      have hm2 : m - 1 + 1 = m := by omega
      simp [θ, hm1, hm2]
  · intro hmono
    have h01 : θ ⟨0, by omega⟩ ≤ θ ⟨1, by omega⟩ := hmono (by change 0 ≤ 1; omega)
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have h1m : (1 : ℕ) + 1 ≠ m := by omega
    simp only [θ, ↓reduceIte, h10, h1m, Nat.cast_one] at h01
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hdiv : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) hm3
    linarith
  · intro hpen
    have hmono : Monotone θ := ((penaltyFn_eq_zero_iff hΩ x₀ y₀ C θ).mp hpen).2.2
    have h01 : θ ⟨0, by omega⟩ ≤ θ ⟨1, by omega⟩ := hmono (by change 0 ≤ 1; omega)
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have h1m : (1 : ℕ) + 1 ≠ m := by omega
    simp only [θ, ↓reduceIte, h10, h1m, Nat.cast_one] at h01
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hdiv : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) hm3
    linarith

/-- For any circular cavity sample points generated by `verruijtAlpha D H` and `verruijtC0 D H`
at monotone angles `θ`, the packed Verruijt configuration has zero penalty. -/
theorem verruijt_penaltyFn_eq_zero {n m : ℕ} {D H : ℝ}
    (hD : 0 < D / 2) (hH : D / 2 < H) (Ω : ℝ) {θ : Fin m → ℝ} (hθ : Monotone θ)
    {x₀ y₀ : Fin m → ℝ}
    (hx : ∀ i : Fin m,
      x₀ i = innerX (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) (θ i))
    (hy : ∀ i : Fin m,
      y₀ i = innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) (θ i)) :
    penaltyFn Ω x₀ y₀ (packCoeffs (verruijtAlpha D H) (verruijtC0 D H) (0 : Fin n → ℝ)) θ = 0 := by
  have hbs : IsBoundarySolution x₀ y₀
      (packCoeffs (verruijtAlpha D H) (verruijtC0 D H) (0 : Fin n → ℝ)) θ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [sampleX_packCoeffs, hx ⟨i.1 + 1, by omega⟩]
    · rw [sampleY_packCoeffs, hy i]
  have hα : alphaOf (packCoeffs (verruijtAlpha D H) (verruijtC0 D H) (0 : Fin n → ℝ)) ∈
      Set.Icc 0 1 := by
    rw [alphaOf_packCoeffs]
    exact Set.Ioo_subset_Icc_self (verruijtAlpha_mem_Ioo hD hH)
  rw [penaltyFn_def, (boundaryFitResidual_eq_zero_iff x₀ y₀ _ θ).mpr hbs,
    (alphaPenalty_eq_zero_iff _).mpr hα, (anglePenalty_eq_zero_iff θ).mpr hθ]
  ring

/-- Uniformly spaced initial angles `θ_i = π * i / (m - 1)` (`0 ≤ i < m`) on `[0, π]`. -/
noncomputable def verruijtUniformAngle (m : ℕ) (i : Fin m) : ℝ :=
  Real.pi * (i : ℝ) / ((m : ℝ) - 1)

lemma verruijtUniformAngle_def (m : ℕ) (i : Fin m) :
    verruijtUniformAngle m i = Real.pi * (i : ℝ) / ((m : ℝ) - 1) :=
  rfl

/-- For `2 ≤ m`, `verruijtUniformAngle m` is strictly increasing. -/
theorem verruijtUniformAngle_strictMono {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (verruijtUniformAngle m) := by
  intro i j hij
  simp only [verruijtUniformAngle_def]
  have hden : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [div_lt_div_iff_of_pos_right hden]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) Real.pi_pos

/-- For `2 ≤ m`, `verruijtUniformAngle m` maps index `0` to `0` and index `m - 1` to `π`. -/
theorem verruijtUniformAngle_endpoints {m : ℕ} (hm : 2 ≤ m) :
    verruijtUniformAngle m ⟨0, by omega⟩ = 0 ∧
      verruijtUniformAngle m ⟨m - 1, by omega⟩ = Real.pi := by
  refine ⟨?_, ?_⟩
  · simp [verruijtUniformAngle_def]
  · simp only [verruijtUniformAngle_def]
    have hm1 : (1 : ℕ) ≤ m := by omega
    rw [Nat.cast_sub hm1, Nat.cast_one]
    have hden : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    field_simp

/-- The Verruijt initial configuration with uniform angles is strictly ordered feasible and achieves
zero penalty, and every sample point lies on the circular cavity boundary. -/
theorem verruijtUniform_isStrictlyOrderedFeasible {n m : ℕ} (hm : 2 ≤ m)
    {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H) :
    let θ := verruijtUniformAngle m
    let C : Fin (n + 2) → ℝ := packCoeffs (verruijtAlpha D H) (verruijtC0 D H) 0
    let x₀ : Fin m → ℝ := fun i ↦ innerX (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) (θ i)
    let y₀ : Fin m → ℝ := fun i ↦ innerY (verruijtC0 D H) (0 : Fin n → ℝ) (verruijtAlpha D H) (θ i)
    IsStrictlyOrderedFeasible hm x₀ y₀ C θ ∧
      (∀ Ω : ℝ, penaltyFn Ω x₀ y₀ C θ = 0) ∧
      (∀ i : Fin m, x₀ i ^ 2 + (y₀ i + H) ^ 2 = (D / 2) ^ 2) := by
  intro θ C x₀ y₀
  obtain ⟨h0, hpi⟩ := verruijtUniformAngle_endpoints hm
  have hfeas : IsStrictlyOrderedFeasible hm x₀ y₀ C θ :=
    ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, verruijtAlpha_mem_Ioo hD hH,
      verruijtUniformAngle_strictMono hm, h0, hpi⟩
  refine ⟨hfeas, fun Ω ↦ penaltyFn_eq_zero_of_strictlyOrderedFeasible hm Ω x₀ y₀ C θ hfeas, ?_⟩
  intro i
  exact verruijt_circle_eq hD hH (θ i)

end PenaltyFunction

/-! ### 3. Convexity Gap and Nonconvexity on General and Benchmark Domains -/

section Nonconvexity

/-- Convexity gap `G = λ F(C₁, θ₁) + (1 - λ) F(C₂, θ₂) - F(λ C₁ + (1 - λ) C₂, λ θ₁ + (1 - λ) θ₂)`
along a segment in parameter space. -/
noncomputable def convexityGap {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C₁ : Fin (n + 2) → ℝ) (θ₁ : Fin m → ℝ)
    (C₂ : Fin (n + 2) → ℝ) (θ₂ : Fin m → ℝ) (lam : ℝ) : ℝ :=
  lam * penaltyFn Ω x₀ y₀ C₁ θ₁ + (1 - lam) * penaltyFn Ω x₀ y₀ C₂ θ₂ -
    penaltyFn Ω x₀ y₀ (lam • C₁ + (1 - lam) • C₂) (lam • θ₁ + (1 - lam) • θ₂)

lemma convexityGap_def {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C₁ : Fin (n + 2) → ℝ) (θ₁ : Fin m → ℝ)
    (C₂ : Fin (n + 2) → ℝ) (θ₂ : Fin m → ℝ) (lam : ℝ) :
    convexityGap Ω x₀ y₀ C₁ θ₁ C₂ θ₂ lam =
      lam * penaltyFn Ω x₀ y₀ C₁ θ₁ + (1 - lam) * penaltyFn Ω x₀ y₀ C₂ θ₂ -
        penaltyFn Ω x₀ y₀ (lam • C₁ + (1 - lam) • C₂) (lam • θ₁ + (1 - lam) • θ₂) :=
  rfl

/-- Factoring out the penalty factor `Ω` from `convexityGap`. -/
theorem convexityGap_eq_mul {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (C₁ : Fin (n + 2) → ℝ) (θ₁ : Fin m → ℝ)
    (C₂ : Fin (n + 2) → ℝ) (θ₂ : Fin m → ℝ) (lam : ℝ) :
    convexityGap Ω x₀ y₀ C₁ θ₁ C₂ θ₂ lam =
      Ω * (lam * (boundaryFitResidual x₀ y₀ C₁ θ₁ + alphaPenalty C₁ + anglePenalty θ₁) +
        (1 - lam) * (boundaryFitResidual x₀ y₀ C₂ θ₂ + alphaPenalty C₂ + anglePenalty θ₂) -
        (boundaryFitResidual x₀ y₀ (lam • C₁ + (1 - lam) • C₂) (lam • θ₁ + (1 - lam) • θ₂) +
          alphaPenalty (lam • C₁ + (1 - lam) • C₂) +
          anglePenalty (lam • θ₁ + (1 - lam) • θ₂))) := by
  simp only [convexityGap_def, penaltyFn_def]
  ring

/-- Any pair `(C₁, θ₁), (C₂, θ₂) ∈ S` and weight `λ ∈ (0, 1)` with strictly negative convexity gap
refutes convexity of `(C, θ) ↦ penaltyFn Ω x₀ y₀ C θ` on `S`. -/
theorem not_convexOn_of_convexityGap_neg {n m : ℕ} {Ω : ℝ} {x₀ y₀ : Fin m → ℝ}
    {S : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ))}
    {C₁ : Fin (n + 2) → ℝ} {θ₁ : Fin m → ℝ}
    {C₂ : Fin (n + 2) → ℝ} {θ₂ : Fin m → ℝ} {lam : ℝ}
    (h₁ : (C₁, θ₁) ∈ S) (h₂ : (C₂, θ₂) ∈ S) (hlam : lam ∈ Set.Ioo 0 1)
    (hgap : convexityGap Ω x₀ y₀ C₁ θ₁ C₂ θ₂ lam < 0) :
    ¬ ConvexOn ℝ S (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  intro hconv
  have hle := hconv.2 h₁ h₂ hlam.1.le (sub_nonneg.mpr hlam.2.le) (add_sub_cancel lam 1)
  change penaltyFn Ω x₀ y₀ (lam • C₁ + (1 - lam) • C₂) (lam • θ₁ + (1 - lam) • θ₂) ≤
    lam * penaltyFn Ω x₀ y₀ C₁ θ₁ + (1 - lam) * penaltyFn Ω x₀ y₀ C₂ θ₂ at hle
  rw [convexityGap_def] at hgap
  linarith

/-- Sorted annulus parameter domain `S_sorted(n, m)`: `α ∈ (0, 1)`, monotone angles in `[0, π]`,
and pinned endpoints `θ_0 = 0`, `θ_{m - 1} = π` whenever `2 ≤ m`. -/
def sortedAnnulusDomain (n m : ℕ) : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) :=
  {p | alphaOf p.1 ∈ Set.Ioo 0 1 ∧
    Monotone p.2 ∧
    (∀ i : Fin m, p.2 i ∈ Set.Icc 0 Real.pi) ∧
    (∀ hm : 2 ≤ m, p.2 ⟨0, by omega⟩ = 0 ∧ p.2 ⟨m - 1, by omega⟩ = Real.pi)}

lemma sortedAnnulusDomain_def (n m : ℕ) :
    sortedAnnulusDomain n m =
      {p | alphaOf p.1 ∈ Set.Ioo 0 1 ∧
        Monotone p.2 ∧
        (∀ i : Fin m, p.2 i ∈ Set.Icc 0 Real.pi) ∧
        (∀ hm : 2 ≤ m, p.2 ⟨0, by omega⟩ = 0 ∧ p.2 ⟨m - 1, by omega⟩ = Real.pi)} :=
  rfl

@[simp, grind =]
theorem mem_sortedAnnulusDomain_iff {n m : ℕ}
    (p : (Fin (n + 2) → ℝ) × (Fin m → ℝ)) :
    p ∈ sortedAnnulusDomain n m ↔
      alphaOf p.1 ∈ Set.Ioo 0 1 ∧
        Monotone p.2 ∧
        (∀ i : Fin m, p.2 i ∈ Set.Icc 0 Real.pi) ∧
        (∀ hm : 2 ≤ m, p.2 ⟨0, by omega⟩ = 0 ∧ p.2 ⟨m - 1, by omega⟩ = Real.pi) :=
  Iff.rfl

/-- Candidate sampling domain of the nonconvexity verification algorithm: subset of
`sortedAnnulusDomain n m` additionally requiring `c₀ ∈ (-20, 20)` and `c_k ∈ (-1, 1)` for all
`k : Fin n`. -/
def alg1Domain (n m : ℕ) : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) :=
  {p | p ∈ sortedAnnulusDomain n m ∧
    c0Of p.1 ∈ Set.Ioo (-20) 20 ∧
    ∀ k : Fin n, laurentCoeffs p.1 k ∈ Set.Ioo (-1) 1}

lemma alg1Domain_def (n m : ℕ) :
    alg1Domain n m =
      {p | p ∈ sortedAnnulusDomain n m ∧
        c0Of p.1 ∈ Set.Ioo (-20) 20 ∧
        ∀ k : Fin n, laurentCoeffs p.1 k ∈ Set.Ioo (-1) 1} :=
  rfl

@[simp, grind =]
theorem mem_alg1Domain_iff {n m : ℕ}
    (p : (Fin (n + 2) → ℝ) × (Fin m → ℝ)) :
    p ∈ alg1Domain n m ↔
      p ∈ sortedAnnulusDomain n m ∧
        c0Of p.1 ∈ Set.Ioo (-20) 20 ∧
        ∀ k : Fin n, laurentCoeffs p.1 k ∈ Set.Ioo (-1) 1 :=
  Iff.rfl

/-- `alg1Domain n m` is a subset of `sortedAnnulusDomain n m`. -/
theorem alg1Domain_subset_sortedAnnulusDomain (n m : ℕ) :
    alg1Domain n m ⊆ sortedAnnulusDomain n m :=
  fun _ hp ↦ hp.1

/-- Step-function angle vector `θ_w` taking value `0` on indices `0 ≤ i < m - 1` and `π` at the
crown index `i = m - 1`. -/
noncomputable def witnessAngles (m : ℕ) (i : Fin m) : ℝ :=
  if i.1 + 1 = m then Real.pi else 0

lemma witnessAngles_def (m : ℕ) (i : Fin m) :
    witnessAngles m i = if i.1 + 1 = m then Real.pi else 0 :=
  rfl

private lemma witnessAngles_monotone (m : ℕ) : Monotone (witnessAngles m) := by
  intro i j hij
  simp only [witnessAngles_def]
  split_ifs with hi hj hj
  · exact le_rfl
  · have hlt : i.1 < j.1 ∨ i.1 = j.1 := lt_or_eq_of_le hij
    omega
  · exact Real.pi_nonneg
  · exact le_rfl

private lemma witnessAngles_mem_Icc (m : ℕ) (i : Fin m) :
    witnessAngles m i ∈ Set.Icc 0 Real.pi := by
  simp only [witnessAngles_def]
  split_ifs
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · exact ⟨le_rfl, Real.pi_nonneg⟩

private lemma witnessAngles_endpoints {m : ℕ} (hm : 2 ≤ m) :
    witnessAngles m ⟨0, by omega⟩ = 0 ∧ witnessAngles m ⟨m - 1, by omega⟩ = Real.pi := by
  refine ⟨?_, ?_⟩
  · simp only [witnessAngles_def]
    split_ifs with h
    · omega
    · rfl
  · simp only [witnessAngles_def]
    split_ifs with h
    · rfl
    · omega

private lemma sampleX_witnessAngles {n m : ℕ} (α c₀ : ℝ) (j : Fin m) :
    sampleX (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles m) j = 0 := by
  simp only [sampleX_packCoeffs, witnessAngles_def]
  split_ifs
  · exact innerX_pi c₀ 0 α
  · exact innerX_zero c₀ 0 α

private lemma sampleY_witnessAngles_lt {n m : ℕ} (α c₀ : ℝ) (hα : α ≠ 1) {j : Fin m}
    (hj : j.1 + 1 ≠ m) :
    sampleY (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles m) j =
      c₀ * ((1 + α) / (1 - α)) := by
  simp only [sampleY_packCoeffs, witnessAngles_def, hj, ↓reduceIte]
  rw [innerY_zero _ _ hα]
  simp

private lemma sampleY_witnessAngles_last {n m : ℕ} (α c₀ : ℝ) (hα : α ≠ -1) {j : Fin m}
    (hj : j.1 + 1 = m) :
    sampleY (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles m) j =
      c₀ * ((1 - α) / (1 + α)) := by
  simp only [sampleY_packCoeffs, witnessAngles_def, hj, ↓reduceIte]
  rw [innerY_pi _ _ hα]
  simp

/-- First witness coefficient vector `C₁(t) = (1/3, 3 t, 0, ..., 0)` for the nonconvexity
construction. -/
noncomputable def witnessCoeff1 (n : ℕ) (t : ℝ) : Fin (n + 2) → ℝ :=
  packCoeffs (1 / 3) (3 * t) 0

/-- Second witness coefficient vector `C₂(t) = (1/2, 2 t, 0, ..., 0)` for the nonconvexity
construction. -/
noncomputable def witnessCoeff2 (n : ℕ) (t : ℝ) : Fin (n + 2) → ℝ :=
  packCoeffs (1 / 2) (2 * t) 0

/-- Adaptive sign `t ∈ {-1, 1}` chosen opposite to the linear vertical-sample functional so that
the linear term in `convexityGap` is nonpositive. -/
noncomputable def witnessSign {m : ℕ} (hm : 2 ≤ m) (y₀ : Fin m → ℝ) : ℝ :=
  if (1 / 7 : ℝ) * (∑ i : Fin (m - 1), y₀ ⟨i.1, by omega⟩) -
      (11 / 102 : ℝ) * y₀ ⟨m - 1, by omega⟩ ≤ 0 then 1 else -1

private lemma witnessSign_cases {m : ℕ} (hm : 2 ≤ m) (y₀ : Fin m → ℝ) :
    witnessSign hm y₀ = 1 ∨ witnessSign hm y₀ = -1 := by
  rw [witnessSign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma witnessSign_linear_nonpos {m : ℕ} (hm : 2 ≤ m) (y₀ : Fin m → ℝ) :
    ((1 / 7 : ℝ) * (∑ i : Fin (m - 1), y₀ ⟨i.1, by omega⟩) -
      (11 / 102 : ℝ) * y₀ ⟨m - 1, by omega⟩) * witnessSign hm y₀ ≤ 0 := by
  rw [witnessSign]
  split_ifs with h
  · linarith
  · push Not at h
    linarith

private lemma witnessCoeff1_mem_alg1Domain {n m : ℕ} {t : ℝ} (ht : t = 1 ∨ t = -1) :
    (witnessCoeff1 n t, witnessAngles m) ∈ alg1Domain n m := by
  refine ⟨⟨?_, witnessAngles_monotone m, witnessAngles_mem_Icc m, witnessAngles_endpoints⟩, ?_, ?_⟩
  · simp only [witnessCoeff1, alphaOf_packCoeffs, Set.mem_Ioo]
    norm_num
  · simp only [witnessCoeff1, c0Of_packCoeffs, Set.mem_Ioo]
    rcases ht with rfl | rfl <;> norm_num
  · intro k
    simp only [witnessCoeff1, laurentCoeffs_packCoeffs, Pi.zero_apply, Set.mem_Ioo]
    norm_num

private lemma witnessCoeff2_mem_alg1Domain {n m : ℕ} {t : ℝ} (ht : t = 1 ∨ t = -1) :
    (witnessCoeff2 n t, witnessAngles m) ∈ alg1Domain n m := by
  refine ⟨⟨?_, witnessAngles_monotone m, witnessAngles_mem_Icc m, witnessAngles_endpoints⟩, ?_, ?_⟩
  · simp only [witnessCoeff2, alphaOf_packCoeffs, Set.mem_Ioo]
    norm_num
  · simp only [witnessCoeff2, c0Of_packCoeffs, Set.mem_Ioo]
    rcases ht with rfl | rfl <;> norm_num
  · intro k
    simp only [witnessCoeff2, laurentCoeffs_packCoeffs, Pi.zero_apply, Set.mem_Ioo]
    norm_num

private lemma boundaryFitResidual_witness_succ {n k : ℕ} (x₀ y₀ : Fin (k + 1) → ℝ)
    (α c₀ : ℝ) (hα1 : α ≠ 1) (hα2 : α ≠ -1) :
    boundaryFitResidual x₀ y₀ (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles (k + 1)) =
      (∑ i : Fin (k + 1 - 2), (x₀ ⟨i.1 + 1, by omega⟩) ^ 2) +
        (∑ i : Fin k, (c₀ * ((1 + α) / (1 - α)) - y₀ i.castSucc) ^ 2) +
        (c₀ * ((1 - α) / (1 + α)) - y₀ (Fin.last k)) ^ 2 := by
  rw [boundaryFitResidual_def, Fin.sum_univ_castSucc]
  have hxsum :
      (∑ i : Fin (k + 1 - 2),
        (sampleX (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles (k + 1)) ⟨i.1 + 1, by omega⟩ -
          x₀ ⟨i.1 + 1, by omega⟩) ^ 2) =
        ∑ i : Fin (k + 1 - 2), (x₀ ⟨i.1 + 1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sampleX_witnessAngles]
    ring
  have hysum :
      (∑ i : Fin k,
        (sampleY (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles (k + 1)) i.castSucc -
          y₀ i.castSucc) ^ 2) =
        ∑ i : Fin k, (c₀ * ((1 + α) / (1 - α)) - y₀ i.castSucc) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.castSucc).1 + 1 ≠ k + 1 := by
      change i.1 + 1 ≠ k + 1
      omega
    rw [sampleY_witnessAngles_lt α c₀ hα1 hi]
  have hlast :
      sampleY (packCoeffs α c₀ (0 : Fin n → ℝ)) (witnessAngles (k + 1)) (Fin.last k) =
        c₀ * ((1 - α) / (1 + α)) :=
    sampleY_witnessAngles_last α c₀ hα2 rfl
  rw [hxsum, hysum, hlast]
  ring

private lemma witness_convexityGap_eq {n m : ℕ} (hm : 2 ≤ m) (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (t : ℝ) :
    convexityGap Ω x₀ y₀ (witnessCoeff1 n t) (witnessAngles m)
      (witnessCoeff2 n t) (witnessAngles m) (1 / 2) =
      Ω * ((-(m - 1 : ℝ) * (169 / 196) + 5983 / 20808) * t ^ 2 +
        ((1 / 7 : ℝ) * (∑ i : Fin (m - 1), y₀ ⟨i.1, by omega⟩) -
          (11 / 102 : ℝ) * y₀ ⟨m - 1, by omega⟩) * t) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcombC :
      (1 / 2 : ℝ) • witnessCoeff1 n t + (1 - 1 / 2 : ℝ) • witnessCoeff2 n t =
        packCoeffs (5 / 12) ((5 / 2) * t) 0 := by
    simp only [witnessCoeff1, witnessCoeff2, packCoeffs_smul, packCoeffs_add, smul_zero, add_zero]
    congr 1 <;> ring
  have hcombT :
      (1 / 2 : ℝ) • witnessAngles (k + 1) + (1 - 1 / 2 : ℝ) • witnessAngles (k + 1) =
        witnessAngles (k + 1) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hap1 : alphaPenalty (witnessCoeff1 n t) = 0 := by
    rw [alphaPenalty_eq_zero_iff]
    simp only [witnessCoeff1, alphaOf_packCoeffs, Set.mem_Icc]
    norm_num
  have hap2 : alphaPenalty (witnessCoeff2 n t) = 0 := by
    rw [alphaPenalty_eq_zero_iff]
    simp only [witnessCoeff2, alphaOf_packCoeffs, Set.mem_Icc]
    norm_num
  have hap3 : alphaPenalty (packCoeffs (5 / 12) ((5 / 2) * t) (0 : Fin n → ℝ)) = 0 := by
    rw [alphaPenalty_eq_zero_iff]
    simp only [alphaOf_packCoeffs, Set.mem_Icc]
    norm_num
  have hang : anglePenalty (witnessAngles (k + 1)) = 0 :=
    (anglePenalty_eq_zero_iff _).mpr (witnessAngles_monotone (k + 1))
  rw [convexityGap_eq_mul, hcombC, hcombT, hap1, hap2, hap3, hang, add_zero, add_zero, add_zero,
    add_zero, add_zero, add_zero]
  simp only [witnessCoeff1, witnessCoeff2]
  rw [boundaryFitResidual_witness_succ x₀ y₀ (1 / 3) (3 * t) (by norm_num) (by norm_num),
    boundaryFitResidual_witness_succ x₀ y₀ (1 / 2) (2 * t) (by norm_num) (by norm_num),
    boundaryFitResidual_witness_succ x₀ y₀ (5 / 12) ((5 / 2) * t) (by norm_num) (by norm_num)]
  have hsum_comb :
      (1 / 2 : ℝ) * (∑ i : Fin k, ((3 * t) * ((1 + 1 / 3) / (1 - 1 / 3)) - y₀ i.castSucc) ^ 2) +
        (1 - 1 / 2 : ℝ) *
          (∑ i : Fin k, ((2 * t) * ((1 + 1 / 2) / (1 - 1 / 2)) - y₀ i.castSucc) ^ 2) -
        (∑ i : Fin k, (((5 / 2) * t) * ((1 + 5 / 12) / (1 - 5 / 12)) - y₀ i.castSucc) ^ 2) =
        -(k : ℝ) * (169 / 196) * t ^ 2 + (1 / 7 : ℝ) * (∑ i : Fin k, y₀ i.castSucc) * t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm :
        (∑ i : Fin k,
          ((1 / 2 : ℝ) * ((3 * t) * ((1 + 1 / 3) / (1 - 1 / 3)) - y₀ i.castSucc) ^ 2 +
            (1 - 1 / 2 : ℝ) * ((2 * t) * ((1 + 1 / 2) / (1 - 1 / 2)) - y₀ i.castSucc) ^ 2 -
            (((5 / 2) * t) * ((1 + 5 / 12) / (1 - 5 / 12)) - y₀ i.castSucc) ^ 2)) =
          ∑ i : Fin k, (-(169 / 196 : ℝ) * t ^ 2 + (1 / 7 : ℝ) * y₀ i.castSucc * t) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hlast_comb :
      (1 / 2 : ℝ) * ((3 * t) * ((1 - 1 / 3) / (1 + 1 / 3)) - y₀ (Fin.last k)) ^ 2 +
        (1 - 1 / 2 : ℝ) * ((2 * t) * ((1 - 1 / 2) / (1 + 1 / 2)) - y₀ (Fin.last k)) ^ 2 -
        (((5 / 2) * t) * ((1 - 5 / 12) / (1 + 5 / 12)) - y₀ (Fin.last k)) ^ 2 =
        (5983 / 20808 : ℝ) * t ^ 2 - (11 / 102 : ℝ) * y₀ (Fin.last k) * t := by
    ring
  have hk_cast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by
    push_cast
    ring
  have hysum_idx :
      (∑ i : Fin (k + 1 - 1), y₀ ⟨i.1, by omega⟩) = ∑ i : Fin k, y₀ i.castSucc :=
    rfl
  have hylast_idx : y₀ ⟨k + 1 - 1, by omega⟩ = y₀ (Fin.last k) :=
    rfl
  rw [hk_cast, hysum_idx, hylast_idx]
  congr 1
  linear_combination hsum_comb + hlast_comb

private lemma witness_convexityGap_neg {n m : ℕ} (hm : 2 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
    (x₀ y₀ : Fin m → ℝ) :
    convexityGap Ω x₀ y₀ (witnessCoeff1 n (witnessSign hm y₀)) (witnessAngles m)
      (witnessCoeff2 n (witnessSign hm y₀)) (witnessAngles m) (1 / 2) < 0 := by
  set t : ℝ := witnessSign hm y₀
  rw [witness_convexityGap_eq hm Ω x₀ y₀ t]
  refine mul_neg_of_pos_of_neg hΩ ?_
  have htsq : t ^ 2 = 1 := by
    dsimp [t]
    rcases witnessSign_cases hm y₀ with ht | ht <;> rw [ht] <;> norm_num
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hquad : -(m - 1 : ℝ) * (169 / 196) + 5983 / 20808 < 0 := by
    nlinarith
  have hlin := witnessSign_linear_nonpos hm y₀
  rw [htsq, mul_one]
  linarith

/-- For every `n`, every `m ≥ 2`, every `Ω > 0`, and every sample configuration `(x₀, y₀)`,
`(C, θ) ↦ penaltyFn Ω x₀ y₀ C θ` fails to be convex on `alg1Domain n m`. -/
theorem penaltyFn_not_convexOn_alg1Domain {n m : ℕ} (hm : 2 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
    (x₀ y₀ : Fin m → ℝ) :
    ¬ ConvexOn ℝ (alg1Domain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  have ht := witnessSign_cases hm y₀
  refine not_convexOn_of_convexityGap_neg
    (witnessCoeff1_mem_alg1Domain ht) (witnessCoeff2_mem_alg1Domain ht)
    (by norm_num) (witness_convexityGap_neg hm hΩ x₀ y₀)

/-- Nonconvexity on the general sorted annulus domain: for every `n`, every `m ≥ 2`, every
`Ω > 0`, and every sample configuration `(x₀, y₀)`, `(C, θ) ↦ penaltyFn Ω x₀ y₀ C θ` is not
convex on `sortedAnnulusDomain n m`. -/
theorem penaltyFn_not_convexOn_general {n m : ℕ} (hm : 2 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
    (x₀ y₀ : Fin m → ℝ) :
    ¬ ConvexOn ℝ (sortedAnnulusDomain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  have ht := witnessSign_cases hm y₀
  refine not_convexOn_of_convexityGap_neg
    (alg1Domain_subset_sortedAnnulusDomain n m (witnessCoeff1_mem_alg1Domain ht))
    (alg1Domain_subset_sortedAnnulusDomain n m (witnessCoeff2_mem_alg1Domain ht))
    (by norm_num) (witness_convexityGap_neg hm hΩ x₀ y₀)

/-- Nonconvexity on the unconstrained parameter space: for every `n`, every `m ≥ 2`, every `Ω > 0`,
and every sample configuration `(x₀, y₀)`, `(C, θ) ↦ penaltyFn Ω x₀ y₀ C θ` is not convex on
`Set.univ`. -/
theorem penaltyFn_not_convexOn_univ {n m : ℕ} (hm : 2 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
    (x₀ y₀ : Fin m → ℝ) :
    ¬ ConvexOn ℝ (Set.univ : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)))
      (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) :=
  not_convexOn_of_convexityGap_neg
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (witness_convexityGap_neg hm hΩ x₀ y₀)

private lemma benchmark_witness_convexityGap_neg :
    convexityGap benchOmega (ellipseSampleX benchA benchM) (ellipseSampleY benchB benchH benchM)
      (witnessCoeff1 benchN 1) (witnessAngles benchM)
      (witnessCoeff2 benchN 1) (witnessAngles benchM) (1 / 2) < 0 := by
  have hm : 2 ≤ benchM := by
    change 2 ≤ 90
    decide
  have hΩ : 0 < benchOmega := by
    change (0 : ℝ) < (10 : ℝ) ^ 10
    norm_num
  rw [witness_convexityGap_eq hm benchOmega (ellipseSampleX benchA benchM)
    (ellipseSampleY benchB benchH benchM) 1]
  refine mul_neg_of_pos_of_neg hΩ ?_
  have hsum_nonpos :
      (∑ i : Fin (benchM - 1), ellipseSampleY benchB benchH benchM ⟨i.1, by omega⟩) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ (ellipseSample_benchmark_lowerHalf ⟨i.1, by omega⟩).le
  have hlast_mem :
      ellipseSampleY benchB benchH benchM ⟨benchM - 1, by omega⟩ ∈
        Set.Icc (-benchB - benchH) (benchB - benchH) :=
    ellipseSampleY_mem_Icc (by change (0 : ℝ) ≤ 2; norm_num) benchH benchM ⟨benchM - 1, by omega⟩
  have hlast_lower : (-7 : ℝ) ≤ ellipseSampleY benchB benchH benchM ⟨benchM - 1, by omega⟩ := by
    have hlo : -benchB - benchH ≤ ellipseSampleY benchB benchH benchM ⟨benchM - 1, by omega⟩ :=
      hlast_mem.1
    have hval : (-benchB - benchH : ℝ) = -7 := by
      change -(2 : ℝ) - 5 = -7
      norm_num
    linarith
  have hm_eq : (benchM : ℝ) = 90 := by
    change ((90 : ℕ) : ℝ) = 90
    norm_num
  rw [hm_eq]
  linarith

/-- Nonconvexity on the elliptical cavity benchmark (`A = 3, B = 2, H = 5, n = 10, m = 90,
Ω = 10^10`): the penalty function is not convex on `alg1Domain benchN benchM`. -/
theorem penaltyFn_not_convexOn_benchmark :
    ¬ ConvexOn ℝ (alg1Domain benchN benchM)
      (fun p ↦ penaltyFn benchOmega (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM) p.1 p.2) :=
  not_convexOn_of_convexityGap_neg
    (witnessCoeff1_mem_alg1Domain (Or.inl rfl))
    (witnessCoeff2_mem_alg1Domain (Or.inl rfl))
    (by norm_num)
    benchmark_witness_convexityGap_neg

/-- Nonconvexity on the elliptical cavity benchmark (`A = 3, B = 2, H = 5, n = 10, m = 90,
Ω = 10^10`) over the unconstrained parameter space `Set.univ`. -/
theorem penaltyFn_not_convexOn_benchmark_univ :
    ¬ ConvexOn ℝ (Set.univ : Set ((Fin (benchN + 2) → ℝ) × (Fin benchM → ℝ)))
      (fun p ↦ penaltyFn benchOmega (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM) p.1 p.2) :=
  not_convexOn_of_convexityGap_neg
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) benchmark_witness_convexityGap_neg

end Nonconvexity

/-! ### 4. Candidate-Pair Verification Step and Search Loop -/

section VerificationAlgorithm

/-- Candidate pair `(C₁, θ₁)`, `(C₂, θ₂)` and interpolation weight `λ` tested in one iteration of
the nonconvexity verification procedure. -/
structure NonconvexityWitness (n m : ℕ) where
  /-- First candidate mapping coefficient vector. -/
  C₁ : Fin (n + 2) → ℝ
  /-- First candidate polar angle vector. -/
  θ₁ : Fin m → ℝ
  /-- Second candidate mapping coefficient vector. -/
  C₂ : Fin (n + 2) → ℝ
  /-- Second candidate polar angle vector. -/
  θ₂ : Fin m → ℝ
  /-- Convex combination weight `λ ∈ (0, 1)`. -/
  lam : ℝ

/-- Convexity gap `G` evaluated at a candidate witness `w`. -/
noncomputable def NonconvexityWitness.gap {n m : ℕ} (w : NonconvexityWitness n m)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) : ℝ :=
  convexityGap Ω x₀ y₀ w.C₁ w.θ₁ w.C₂ w.θ₂ w.lam

lemma NonconvexityWitness.gap_def {n m : ℕ} (w : NonconvexityWitness n m)
    (Ω : ℝ) (x₀ y₀ : Fin m → ℝ) :
    w.gap Ω x₀ y₀ = convexityGap Ω x₀ y₀ w.C₁ w.θ₁ w.C₂ w.θ₂ w.lam :=
  rfl

/-- Acceptance predicate for a single candidate-pair trial: both candidates lie in
`alg1Domain n m`, `w.lam ∈ (0, 1)`, and `w.gap Ω x₀ y₀ < 0`. -/
noncomputable def verifyNonconvexityWitness {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (w : NonconvexityWitness n m) : Prop :=
  (w.C₁, w.θ₁) ∈ alg1Domain n m ∧
    (w.C₂, w.θ₂) ∈ alg1Domain n m ∧
    w.lam ∈ Set.Ioo 0 1 ∧
    w.gap Ω x₀ y₀ < 0

lemma verifyNonconvexityWitness_def {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (w : NonconvexityWitness n m) :
    verifyNonconvexityWitness Ω x₀ y₀ w =
      ((w.C₁, w.θ₁) ∈ alg1Domain n m ∧
        (w.C₂, w.θ₂) ∈ alg1Domain n m ∧
        w.lam ∈ Set.Ioo 0 1 ∧
        w.gap Ω x₀ y₀ < 0) :=
  rfl

@[simp, grind =]
theorem verifyNonconvexityWitness_iff {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (w : NonconvexityWitness n m) :
    verifyNonconvexityWitness Ω x₀ y₀ w ↔
      (w.C₁, w.θ₁) ∈ alg1Domain n m ∧
        (w.C₂, w.θ₂) ∈ alg1Domain n m ∧
        w.lam ∈ Set.Ioo 0 1 ∧
        w.gap Ω x₀ y₀ < 0 :=
  Iff.rfl

/-- Soundness of the candidate-pair verification step: any witness passing
`verifyNonconvexityWitness Ω x₀ y₀ w` certifies nonconvexity of `penaltyFn Ω x₀ y₀` on
`alg1Domain n m`, `sortedAnnulusDomain n m`, and `Set.univ`. -/
theorem verifyNonconvexityWitness_sound {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (w : NonconvexityWitness n m) (hw : verifyNonconvexityWitness Ω x₀ y₀ w) :
    ¬ ConvexOn ℝ (alg1Domain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) ∧
      ¬ ConvexOn ℝ (sortedAnnulusDomain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) ∧
      ¬ ConvexOn ℝ (Set.univ : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)))
        (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  rcases hw with ⟨h₁, h₂, hlam, hgap⟩
  rw [NonconvexityWitness.gap_def] at hgap
  refine ⟨not_convexOn_of_convexityGap_neg h₁ h₂ hlam hgap, ?_, ?_⟩
  · exact not_convexOn_of_convexityGap_neg
      (alg1Domain_subset_sortedAnnulusDomain n m h₁)
      (alg1Domain_subset_sortedAnnulusDomain n m h₂) hlam hgap
  · exact not_convexOn_of_convexityGap_neg
      (Set.mem_univ _) (Set.mem_univ _) hlam hgap

/-- Soundness of the iterative verification loop: if a sequence of candidate trials
`trials : ℕ → NonconvexityWitness n m` encounters an accepted witness at some iteration `N`, then
`penaltyFn Ω x₀ y₀` is nonconvex on `alg1Domain n m`, `sortedAnnulusDomain n m`, and
`Set.univ`. -/
theorem alg1Loop_sound {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (trials : ℕ → NonconvexityWitness n m)
    (hN : ∃ N : ℕ, verifyNonconvexityWitness Ω x₀ y₀ (trials N)) :
    ¬ ConvexOn ℝ (alg1Domain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) ∧
      ¬ ConvexOn ℝ (sortedAnnulusDomain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) ∧
      ¬ ConvexOn ℝ (Set.univ : Set ((Fin (n + 2) → ℝ) × (Fin m → ℝ)))
        (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  obtain ⟨N, htrial⟩ := hN
  exact verifyNonconvexityWitness_sound Ω x₀ y₀ (trials N) htrial

/-- First-exit soundness of the iterative verification loop: if `trials` eventually produces an
accepted witness, there is a minimal stopping iteration `N₀` at which the loop terminates with an
accepted witness and certifies nonconvexity. -/
theorem alg1Loop_firstExit_sound {n m : ℕ} (Ω : ℝ) (x₀ y₀ : Fin m → ℝ)
    (trials : ℕ → NonconvexityWitness n m)
    (hN : ∃ N : ℕ, verifyNonconvexityWitness Ω x₀ y₀ (trials N)) :
    ∃ N₀ : ℕ,
      (∀ k < N₀, ¬ verifyNonconvexityWitness Ω x₀ y₀ (trials k)) ∧
      verifyNonconvexityWitness Ω x₀ y₀ (trials N₀) ∧
      ¬ ConvexOn ℝ (alg1Domain n m) (fun p ↦ penaltyFn Ω x₀ y₀ p.1 p.2) := by
  classical
  refine ⟨Nat.find hN, fun k hk ↦ Nat.find_min hN hk, Nat.find_spec hN,
    (verifyNonconvexityWitness_sound Ω x₀ y₀ (trials (Nat.find hN)) (Nat.find_spec hN)).1⟩

/-- Explicit nonconvexity witness for arbitrary `n`, `m ≥ 2`, and vertical boundary coordinates
`y₀`. -/
noncomputable def generalWitness (n m : ℕ) (hm : 2 ≤ m) (y₀ : Fin m → ℝ) :
    NonconvexityWitness n m where
  C₁ := witnessCoeff1 n (witnessSign hm y₀)
  θ₁ := witnessAngles m
  C₂ := witnessCoeff2 n (witnessSign hm y₀)
  θ₂ := witnessAngles m
  lam := 1 / 2

/-- Verification of `generalWitness n m hm y₀` for any `Ω > 0` and any `x₀, y₀`. -/
theorem verifyNonconvexityWitness_generalWitness {n m : ℕ} (hm : 2 ≤ m)
    {Ω : ℝ} (hΩ : 0 < Ω) (x₀ y₀ : Fin m → ℝ) :
    verifyNonconvexityWitness Ω x₀ y₀ (generalWitness n m hm y₀) := by
  have ht := witnessSign_cases hm y₀
  refine ⟨witnessCoeff1_mem_alg1Domain ht, witnessCoeff2_mem_alg1Domain ht, ?_,
    witness_convexityGap_neg hm hΩ x₀ y₀⟩
  dsimp [generalWitness]
  norm_num

/-- Explicit nonconvexity witness on the benchmark elliptical cavity (`n = 10, m = 90`). -/
noncomputable def benchmarkWitness : NonconvexityWitness benchN benchM where
  C₁ := witnessCoeff1 benchN 1
  θ₁ := witnessAngles benchM
  C₂ := witnessCoeff2 benchN 1
  θ₂ := witnessAngles benchM
  lam := 1 / 2

/-- Verification of `benchmarkWitness` on the benchmark elliptical cavity (`A = 3, B = 2, H = 5,
n = 10, m = 90, Ω = 10^10`). -/
theorem verifyNonconvexityWitness_benchmarkWitness :
    verifyNonconvexityWitness benchOmega (ellipseSampleX benchA benchM)
      (ellipseSampleY benchB benchH benchM) benchmarkWitness := by
  refine ⟨witnessCoeff1_mem_alg1Domain (Or.inl rfl),
    witnessCoeff2_mem_alg1Domain (Or.inl rfl), ?_,
    benchmark_witness_convexityGap_neg⟩
  dsimp [benchmarkWitness]
  norm_num

end VerificationAlgorithm

end Papers.arxiv_2209_05752
