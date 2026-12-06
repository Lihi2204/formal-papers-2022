module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Core Definitions for Continuous-Time Finite-State Mean Field Game Planning

This module defines the standing game parameters `(C1)–(C3)`, the relaxed Kolmogorov matrix and
running payoff, the coordinatewise Hamiltonian and `ArgMax` optimality condition, and the weakly
measurable and Young-measure randomized feedback strategy spaces from Sections 2, 3, and 6 of
`PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`).

## Main declarations

- `Papers.arxiv_2204_08736.IsStrictlyPositive`, `Papers.arxiv_2204_08736.simplexOfVec`
- `Papers.arxiv_2204_08736.FiniteStateMFG`, `Papers.arxiv_2204_08736.FiniteStateMFG.relaxedQ`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.relaxedG`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.hamiltonian`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsOptimalControl`
- `Papers.arxiv_2204_08736.IsWeaklyMeasurableStrategy`,
  `Papers.arxiv_2204_08736.timeMeasure`, `Papers.arxiv_2204_08736.timeProb`,
  `Papers.arxiv_2204_08736.YoungStrategy`, `Papers.arxiv_2204_08736.YoungStrategy.kernel`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`):
- `(C1)–(C3)` (`PPMarkovMFG_a_arxiv.tex:271-275`): `FiniteStateMFG`
- `Eqs. (12)–(13)` (`PPMarkovMFG_a_arxiv.tex:226-233`):
  `FiniteStateMFG.hamiltonian`, `FiniteStateMFG.IsOptimalControl`
- `Section 3` and `Section 6`:
  `IsWeaklyMeasurableStrategy`, `FiniteStateMFG.relaxedQ`, `FiniteStateMFG.relaxedG`,
  `timeProb`, `YoungStrategy`, `YoungStrategy.kernel`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. Simplex helpers and positive initial distributions -/

section Simplex

variable {d : ℕ}

/-- A distribution in the standard simplex `Σ^d` has strictly positive coordinates
(`μ_{0,i} > 0` for every `i`). -/
@[nolint defsWithUnderscore]
def IsStrictlyPositive (μ₀ : Convexity.StdSimplex ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, 0 < μ₀.weights i

theorem isStrictlyPositive_def (μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    IsStrictlyPositive μ₀ = ∀ i : Fin d, 0 < μ₀.weights i := by
  rw [IsStrictlyPositive]

@[simp, grind =]
theorem isStrictlyPositive_iff {μ₀ : Convexity.StdSimplex ℝ (Fin d)} :
    IsStrictlyPositive μ₀ ↔ ∀ i : Fin d, 0 < μ₀.weights i := Iff.rfl

/-- Constructs an element of `Convexity.StdSimplex ℝ (Fin d)` from a vector `v : Fin d → ℝ`
with nonnegative coordinates summing to `1`. -/
@[nolint defsWithUnderscore]
def simplexOfVec (v : Fin d → ℝ) (hnonneg : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1) :
    Convexity.StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm v
  nonneg i := by simpa using hnonneg i
  total := by simpa [Finsupp.sum_fintype] using hsum

@[simp]
theorem simplexOfVec_weights_apply (v : Fin d → ℝ) (hnonneg : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) (i : Fin d) :
    (simplexOfVec v hnonneg hsum).weights i = v i := by
  simp [simplexOfVec]

@[simp]
theorem coe_simplexOfVec_weights (v : Fin d → ℝ) (hnonneg : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) :
    (⇑(simplexOfVec v hnonneg hsum).weights : Fin d → ℝ) = v := by
  ext i
  simp

end Simplex

/-! ### 2. Continuous-Time Finite-State Mean Field Game Parameters `(C1)–(C3)` -/

/-- A continuous-time finite-state mean field game over `[0, T]` with state space `Fin d` and
compact metric action space `U`, encoding transition rates `Q`, running payoff `g`, the
row-Kolmogorov property, and standing regularity assumptions `(C1)–(C3)`. -/
structure FiniteStateMFG (T : ℝ) (U : Type*) (d : ℕ)
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] where
  /-- Instantaneous transition rate matrix `Q(t, m, u)`. -/
  Q : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → Matrix (Fin d) (Fin d) ℝ
  /-- Running payoff vector `g(t, m, u)`. -/
  g : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → Fin d → ℝ
  /-- For every `(t, m, u)` with `t ∈ [0, T]`, `Q(t, m, u)` is a row-Kolmogorov matrix. -/
  kolmogorov : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
    (Q t m u)ᵀ.IsKolmogorov
  /-- Continuity of `Q` on `[0, T] × Σ^d × U` (`(C2)`). -/
  continuous_Q :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      Q p.1.1 p.2.1 p.2.2)
  /-- Continuity of `g` on `[0, T] × Σ^d × U` (`(C2)`). -/
  continuous_g :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      g p.1.1 p.2.1 p.2.2)
  /-- Lipschitz continuity of `Q` in `m ∈ Σ^d`, uniformly in `(t, u)` (`(C3)`). -/
  lipschitz_Q : ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u : U,
    ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), ∀ i j : Fin d,
      |Q t m₁ u i j - Q t m₂ u i j| ≤ (L : ℝ) * dist (⇑m₁.weights) (⇑m₂.weights)

attribute [nolint defsWithUnderscore] FiniteStateMFG.Q FiniteStateMFG.g

namespace FiniteStateMFG

section BasicAPI

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U]

/-- Transposed Kolmogorov property `(Q t m u)ᵀ.IsKolmogorov` on `[0, T]`. -/
theorem isKolmogorov_Q (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (u : U) :
    (G.Q t m u)ᵀ.IsKolmogorov :=
  G.kolmogorov t ht m u

/-- Row sums of `G.Q t m u` vanish for `t ∈ [0, T]`. -/
theorem rowSum_Q_eq_zero (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (u : U) (i : Fin d) :
    ∑ j : Fin d, G.Q t m u i j = 0 := by
  simpa using (G.isKolmogorov_Q ht m u).colSum_eq_zero i

/-- Off-diagonal entries of `G.Q t m u` are nonnegative for `t ∈ [0, T]`. -/
theorem Q_nonneg_of_ne (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (u : U) {i j : Fin d} (hij : i ≠ j) :
    0 ≤ G.Q t m u i j :=
  (G.isKolmogorov_Q ht m u).isMetzler j i hij.symm

/-- Entrywise continuity of `G.Q` on `[0, T] × Σ^d × U`. -/
theorem continuous_Q_entry (G : FiniteStateMFG T U d) (i j : Fin d) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      G.Q p.1.1 p.2.1 p.2.2 i j) :=
  G.continuous_Q.matrix_elem i j

/-- Entrywise continuity of `G.g` on `[0, T] × Σ^d × U`. -/
theorem continuous_g_entry (G : FiniteStateMFG T U d) (i : Fin d) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      G.g p.1.1 p.2.1 p.2.2 i) :=
  (continuous_apply i).comp G.continuous_g

/-- Uniform supremum bound on entries of `G.Q` over `[0, T] × Σ^d × U`. -/
theorem exists_bound_Q [Nonempty U] [NeZero d] (G : FiniteStateMFG T U d) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.Q t m u i j| ≤ M := by
  classical
  let K := Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U
  have hK : Nonempty K := ⟨⟨⟨0, le_rfl, hT⟩, Convexity.StdSimplex.single 0, Classical.arbitrary U⟩⟩
  have hcont (i j : Fin d) : Continuous (fun p : K ↦ |G.Q p.1.1 p.2.1 p.2.2 i j|) :=
    continuous_abs.comp (G.continuous_Q_entry i j)
  let b (i j : Fin d) : ℝ := ⨆ p : K, |G.Q p.1.1 p.2.1 p.2.2 i j|
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d, b i j
  refine ⟨max M 0, le_max_right _ _, fun t ht m u i j ↦ ?_⟩
  have hbdd (i' j' : Fin d) : BddAbove (Set.range fun p : K ↦ |G.Q p.1.1 p.2.1 p.2.2 i' j'|) :=
    (isCompact_range (hcont i' j')).bddAbove
  have hle : |G.Q t m u i j| ≤ b i j :=
    le_ciSup (hbdd i j) ⟨⟨t, ht⟩, m, u⟩
  have hnn (i' j' : Fin d) : 0 ≤ b i' j' :=
    (abs_nonneg _).trans (le_ciSup (hbdd i' j') (Classical.arbitrary K))
  have hsum : b i j ≤ M := by
    calc b i j ≤ ∑ j' : Fin d, b i j' :=
          Finset.single_le_sum (fun j' _ ↦ hnn i j') (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin d, ∑ j' : Fin d, b i' j' :=
          Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn i' j')
            (Finset.mem_univ i)
  exact hle.trans (hsum.trans (le_max_left _ _))

/-- Uniform supremum bound on entries of `G.g` over `[0, T] × Σ^d × U`. -/
theorem exists_bound_g [Nonempty U] [NeZero d] (G : FiniteStateMFG T U d) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ i : Fin d, |G.g t m u i| ≤ M := by
  classical
  let K := Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U
  have hK : Nonempty K := ⟨⟨⟨0, le_rfl, hT⟩, Convexity.StdSimplex.single 0, Classical.arbitrary U⟩⟩
  have hcont (i : Fin d) : Continuous (fun p : K ↦ |G.g p.1.1 p.2.1 p.2.2 i|) :=
    continuous_abs.comp (G.continuous_g_entry i)
  let b (i : Fin d) : ℝ := ⨆ p : K, |G.g p.1.1 p.2.1 p.2.2 i|
  let M : ℝ := ∑ i : Fin d, b i
  refine ⟨max M 0, le_max_right _ _, fun t ht m u i ↦ ?_⟩
  have hbdd (i' : Fin d) : BddAbove (Set.range fun p : K ↦ |G.g p.1.1 p.2.1 p.2.2 i'|) :=
    (isCompact_range (hcont i')).bddAbove
  have hle : |G.g t m u i| ≤ b i :=
    le_ciSup (hbdd i) ⟨⟨t, ht⟩, m, u⟩
  have hnn (i' : Fin d) : 0 ≤ b i' :=
    (abs_nonneg _).trans (le_ciSup (hbdd i') (Classical.arbitrary K))
  have hsum : b i ≤ M :=
    Finset.single_le_sum (fun i' _ ↦ hnn i') (Finset.mem_univ i)
  exact hle.trans (hsum.trans (le_max_left _ _))

end BasicAPI

/-! ### 3. Relaxed Transition Matrix, Running Payoff, and Hamiltonian -/

section RelaxedAndHamiltonian

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U]

/-- Relaxed Kolmogorov matrix `𝒬(t, m, ν)` with `(i, j)`-entry `∫ u, Q_{ij}(t, m, u) dν_i(u)`. -/
@[nolint defsWithUnderscore]
def relaxedQ (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ u, G.Q t m u i j ∂(ν i : Measure U)

theorem relaxedQ_def (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedQ t m ν = Matrix.of fun i j ↦ ∫ u, G.Q t m u i j ∂(ν i : Measure U) := by
  rw [relaxedQ]

@[simp]
theorem relaxedQ_apply (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) (i j : Fin d) :
    G.relaxedQ t m ν i j = ∫ u, G.Q t m u i j ∂(ν i : Measure U) := by
  rw [relaxedQ]
  rfl

/-- Relaxed running payoff `g(t, m, ν)` with `i`-th entry `∫ u, g_i(t, m, u) dν_i(u)`. -/
@[nolint defsWithUnderscore]
def relaxedG (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) : Fin d → ℝ :=
  fun i ↦ ∫ u, G.g t m u i ∂(ν i : Measure U)

theorem relaxedG_def (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedG t m ν = fun i ↦ ∫ u, G.g t m u i ∂(ν i : Measure U) := by
  ext i; show G.relaxedG t m ν i = _; rw [relaxedG]

@[simp]
theorem relaxedG_apply (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    G.relaxedG t m ν i = ∫ u, G.g t m u i ∂(ν i : Measure U) := by
  show G.relaxedG t m ν i = _; rw [relaxedG]

/-- Coordinatewise Hamiltonian
`H_i(t, m, φ) = max_{u ∈ U} [∑_j Q_{ij}(t, m, u) φ_j + g_i(t, m, u)]`. -/
@[nolint defsWithUnderscore]
def hamiltonian (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ sSup (Set.range fun u : U ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i)

theorem hamiltonian_def (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) :
    G.hamiltonian t m φ =
      fun i ↦ sSup (Set.range fun u : U ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i) := by
  ext i; show G.hamiltonian t m φ i = _; rw [hamiltonian]

@[simp]
theorem hamiltonian_apply (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (i : Fin d) :
    G.hamiltonian t m φ i =
      sSup (Set.range fun u : U ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i) := by
  show G.hamiltonian t m φ i = _; rw [hamiltonian]

/-- Instantaneous `ArgMax` optimality condition for a randomized control `ν : Fin d → 𝒫(U)`:
`𝒬(t, m, ν) φ + g(t, m, ν) = H(t, m, φ)`. -/
@[nolint defsWithUnderscore]
def IsOptimalControl (G : FiniteStateMFG T U d) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) : Prop :=
  G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν = G.hamiltonian t m φ

theorem isOptimalControl_def (G : FiniteStateMFG T U d) (t : ℝ)
    (m : Convexity.StdSimplex ℝ (Fin d)) (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) :
    G.IsOptimalControl t m φ ν =
      (G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν = G.hamiltonian t m φ) := by
  show G.IsOptimalControl t m φ ν = _; rw [IsOptimalControl]

@[simp]
theorem isOptimalControl_iff (G : FiniteStateMFG T U d) (t : ℝ)
    (m : Convexity.StdSimplex ℝ (Fin d)) (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) :
    G.IsOptimalControl t m φ ν ↔
      G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν = G.hamiltonian t m φ := by
  show G.IsOptimalControl t m φ ν ↔ _; rw [IsOptimalControl]

theorem isOptimalControl_iff_forall (G : FiniteStateMFG T U d) (t : ℝ)
    (m : Convexity.StdSimplex ℝ (Fin d)) (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) :
    G.IsOptimalControl t m φ ν ↔
      ∀ i : Fin d, (G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν) i = G.hamiltonian t m φ i := by
  rw [G.isOptimalControl_iff, funext_iff]

section IntegrationProperties

private theorem continuous_Q_u (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (i j : Fin d) :
    Continuous (fun u : U ↦ G.Q t m u i j) := by
  have hQ := G.continuous_Q_entry i j
  exact hQ.comp
    ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
      (continuous_const.prodMk continuous_id))

private theorem continuous_g_u (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (i : Fin d) :
    Continuous (fun u : U ↦ G.g t m u i) := by
  have hg := G.continuous_g_entry i
  exact hg.comp
    ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
      (continuous_const.prodMk continuous_id))

/-- On compact `U`, the Hamiltonian maximum is attained by a pure control `u ∈ U`. -/
theorem exists_maximizer_hamiltonian [Nonempty U] (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (i : Fin d) :
    ∃ u : U, (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i = G.hamiltonian t m φ i := by
  let f : U → ℝ := fun u ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i
  have hQ (j : Fin d) : Continuous (fun u : U ↦ G.Q t m u i j) := G.continuous_Q_u ht m i j
  have hg : Continuous (fun u : U ↦ G.g t m u i) := G.continuous_g_u ht m i
  have hf : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  refine ⟨u, ?_⟩
  have hbdd : BddAbove (Set.range f) := (isCompact_range hf).bddAbove
  exact le_antisymm (le_ciSup hbdd u) (ciSup_le fun v ↦ hu (Set.mem_univ v))

/-- Pointwise pure-control payoff is bounded above by `G.hamiltonian`. -/
theorem purePayoff_le_hamiltonian (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (i : Fin d) (u : U) :
    (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i ≤ G.hamiltonian t m φ i := by
  let f : U → ℝ := fun u ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i
  have hQ (j : Fin d) : Continuous (fun u : U ↦ G.Q t m u i j) := G.continuous_Q_u ht m i j
  have hg : Continuous (fun u : U ↦ G.g t m u i) := G.continuous_g_u ht m i
  have hf : Continuous f := by dsimp only [f]; fun_prop
  exact le_ciSup (isCompact_range hf).bddAbove u

/-- Shifting `φ` by a constant vector `fun _ ↦ c` leaves `G.hamiltonian t m φ` invariant on
`t ∈ [0, T]`, because each row sum of `G.Q t m u` vanishes. -/
theorem hamiltonian_add_const (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (φ : Fin d → ℝ) (c : ℝ) :
    G.hamiltonian t m (φ + fun _ ↦ c) = G.hamiltonian t m φ := by
  ext i
  simp only [hamiltonian_apply, Pi.add_apply]
  refine congr_arg sSup (congr_arg Set.range (funext fun u ↦ ?_))
  congr 1
  calc ∑ j : Fin d, G.Q t m u i j * (φ j + c)
      = (∑ j : Fin d, G.Q t m u i j * φ j) + (∑ j : Fin d, G.Q t m u i j) * c := by
          simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ∑ j : Fin d, G.Q t m u i j * φ j := by
          rw [G.rowSum_Q_eq_zero ht m u i, zero_mul, add_zero]

variable [BorelSpace U]

private theorem integrable_Q_u (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (μ : ProbabilityMeasure U) (i j : Fin d) :
    Integrable (fun u : U ↦ G.Q t m u i j) (μ : Measure U) :=
  (G.continuous_Q_u ht m i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integrable_g_u (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (μ : ProbabilityMeasure U) (i : Fin d) :
    Integrable (fun u : U ↦ G.g t m u i) (μ : Measure U) :=
  (G.continuous_g_u ht m i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For any `t ∈ [0, T]` and `ν : Fin d → 𝒫(U)`, `G.relaxedQ t m ν` is a row-Kolmogorov matrix. -/
theorem isKolmogorov_relaxedQ (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    (G.relaxedQ t m ν)ᵀ.IsKolmogorov := by
  refine (Matrix.isKolmogorov_iff).2 ⟨fun j i hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.transpose_apply, relaxedQ_apply]
    exact integral_nonneg fun u ↦ G.Q_nonneg_of_ne ht m u hij.symm
  · simp only [Matrix.transpose_apply, relaxedQ_apply]
    rw [← MeasureTheory.integral_finsetSum Finset.univ
      fun j _ ↦ G.integrable_Q_u ht m (ν i) i j]
    simp_rw [G.rowSum_Q_eq_zero ht m _ i, integral_zero]

/-- Relaxed payoff `(𝒬(t, m, ν) φ + g(t, m, ν))_i` equals `∫ u, [Q_{i·}·φ + g_i] dν_i`. -/
theorem relaxedPayoff_apply_eq_integral (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    (G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν) i =
      ∫ u, ((∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i) ∂(ν i : Measure U) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, relaxedQ_apply, relaxedG_apply]
  have hint_prod (j : Fin d) :
      Integrable (fun u : U ↦ G.Q t m u i j * φ j) (ν i : Measure U) :=
    (G.integrable_Q_u ht m (ν i) i j).mul_const (φ j)
  have hint_sum :
      Integrable (fun u : U ↦ ∑ j : Fin d, G.Q t m u i j * φ j) (ν i : Measure U) :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod j
  rw [integral_add hint_sum (G.integrable_g_u ht m (ν i) i),
    MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_prod j]
  simp_rw [integral_mul_const]

/-- For every randomized control `ν : Fin d → 𝒫(U)` and `t ∈ [0, T]`,
`𝒬(t, m, ν) φ + g(t, m, ν) ≤ H(t, m, φ)` coordinatewise. -/
theorem relaxedPayoff_le_hamiltonian (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    (G.relaxedQ t m ν *ᵥ φ + G.relaxedG t m ν) i ≤ G.hamiltonian t m φ i := by
  rw [G.relaxedPayoff_apply_eq_integral ht m φ ν i]
  have hint_sum :
      Integrable (fun u : U ↦ ∑ j : Fin d, G.Q t m u i j * φ j) (ν i : Measure U) :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (G.integrable_Q_u ht m (ν i) i j).mul_const (φ j)
  calc ∫ u, ((∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i) ∂(ν i : Measure U)
      ≤ ∫ _ : U, G.hamiltonian t m φ i ∂(ν i : Measure U) :=
        integral_mono (hint_sum.add (G.integrable_g_u ht m (ν i) i)) (integrable_const _)
          fun u ↦ G.purePayoff_le_hamiltonian ht m φ i u
    _ = G.hamiltonian t m φ i := by simp [measureReal_def]

/-- On `[0, T]`, `IsOptimalControl` holds iff `ν_i`-almost every action `u : U` maximizes the
instantaneous Hamiltonian integrand. -/
theorem isOptimalControl_iff_ae (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d))
    (φ : Fin d → ℝ) (ν : Fin d → ProbabilityMeasure U) :
    G.IsOptimalControl t m φ ν ↔
      ∀ i : Fin d, ∀ᵐ u ∂(ν i : Measure U),
        (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i = G.hamiltonian t m φ i := by
  rw [isOptimalControl_iff_forall]
  refine forall_congr' fun i ↦ ?_
  rw [G.relaxedPayoff_apply_eq_integral ht m φ ν i]
  let f : U → ℝ := fun u ↦ (∑ j : Fin d, G.Q t m u i j * φ j) + G.g t m u i
  have hf_int : Integrable f (ν i : Measure U) :=
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (G.integrable_Q_u ht m (ν i) i j).mul_const (φ j)).add
      (G.integrable_g_u ht m (ν i) i)
  have hle : ∀ u : U, f u ≤ G.hamiltonian t m φ i :=
    fun u ↦ G.purePayoff_le_hamiltonian ht m φ i u
  have hconst :
      ∫ _ : U, G.hamiltonian t m φ i ∂(ν i : Measure U) = G.hamiltonian t m φ i := by
    simp [measureReal_def]
  constructor
  · intro heq
    have hzero :
        ∫ u, (G.hamiltonian t m φ i - f u) ∂(ν i : Measure U) = 0 := by
      rw [integral_sub (integrable_const _) hf_int, hconst, heq, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun u ↦
      sub_nonneg.mpr (hle u)) ((integrable_const _).sub hf_int)).1 hzero
    filter_upwards [hae] with u hu
    exact (sub_eq_zero.mp hu).symm
  · intro hae
    have heq :
        ∫ u, f u ∂(ν i : Measure U) = ∫ _ : U, G.hamiltonian t m φ i ∂(ν i : Measure U) :=
      integral_congr_ae hae
    exact heq.trans hconst

end IntegrationProperties

end RelaxedAndHamiltonian

end FiniteStateMFG

/-! ### 4. Randomized Feedback Strategies and Young Measures (`§3`, `§6`) -/

section Strategies

/-- A randomized feedback strategy `ν : ℝ → Fin d → 𝒫(U)` is weakly measurable if for every
state `i` and every continuous function `ζ ∈ C(U, ℝ)`, the map `t ↦ ∫ u, ζ u dν_i(t)` is
measurable. -/
@[nolint defsWithUnderscore]
def IsWeaklyMeasurableStrategy {U : Type*} {d : ℕ} [TopologicalSpace U] [MeasurableSpace U]
    (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable (fun t ↦ ∫ u, ζ u ∂(ν t i : Measure U))

theorem isWeaklyMeasurableStrategy_def {U : Type*} {d : ℕ}
    [TopologicalSpace U] [MeasurableSpace U] (ν : ℝ → Fin d → ProbabilityMeasure U) :
    IsWeaklyMeasurableStrategy ν =
      ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable (fun t ↦ ∫ u, ζ u ∂(ν t i : Measure U)) := by
  rw [IsWeaklyMeasurableStrategy]

@[simp]
theorem isWeaklyMeasurableStrategy_iff {U : Type*} {d : ℕ}
    [TopologicalSpace U] [MeasurableSpace U] {ν : ℝ → Fin d → ProbabilityMeasure U} :
    IsWeaklyMeasurableStrategy ν ↔
      ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable (fun t ↦ ∫ u, ζ u ∂(ν t i : Measure U)) := Iff.rfl

/-- Normalized uniform measure on `Set.Icc (0 : ℝ) T`, constructed by pulling back
`TauCeti.Probability.uniformMeasure 0 T`. -/
@[nolint defsWithUnderscore]
def timeMeasure (T : ℝ) : Measure (Set.Icc (0 : ℝ) T) :=
  (TauCeti.Probability.uniformMeasure 0 T).comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)

theorem timeMeasure_def (T : ℝ) :
    timeMeasure T =
      (TauCeti.Probability.uniformMeasure 0 T).comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ) := by
  rw [timeMeasure]

theorem isProbabilityMeasure_timeMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (timeMeasure T) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 T) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hT
  constructor
  rw [timeMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe]
  have hae : ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 T), x ∈ Set.Icc (0 : ℝ) T := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact Set.Ioc_subset_Icc_self hx
  have hcompl : (TauCeti.Probability.uniformMeasure 0 T) (Set.Icc (0 : ℝ) T)ᶜ = 0 :=
    ae_iff.mp (by simpa using hae)
  have hcompl' := measure_compl (μ := TauCeti.Probability.uniformMeasure 0 T)
    (measurableSet_Icc (a := (0 : ℝ)) (b := T)) (measure_ne_top _ _)
  rw [hcompl, measure_univ] at hcompl'
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans measure_univ.le)
    (tsub_eq_zero_iff_le.mp hcompl'.symm)

/-- The canonical uniform probability measure on `[0, T]` (`0 < T`) as a `ProbabilityMeasure`. -/
@[nolint defsWithUnderscore]
def timeProb (T : ℝ) (hT : 0 < T) : ProbabilityMeasure (Set.Icc (0 : ℝ) T) :=
  ⟨timeMeasure T, isProbabilityMeasure_timeMeasure hT⟩

@[simp]
theorem toMeasure_timeProb (T : ℝ) (hT : 0 < T) :
    (timeProb T hT : Measure (Set.Icc (0 : ℝ) T)) = timeMeasure T := by
  rw [timeProb]
  rfl

/-- Young-measure representation of randomized feedback strategies on `[0, T]` (`§3`, `§6`):
a tuple `(η_1, …, η_d)` of probability measures on `[0, T] × U` whose first marginals coincide
with the normalized Lebesgue measure `timeProb T hT`. -/
@[ext]
structure YoungStrategy (T : ℝ) (hT : 0 < T) (U : Type*) (d : ℕ)
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] where
  /-- Joint probability measures on `[0, T] × U` corresponding to `(λ/T) ⋆ ν_i`. -/
  measure : Fin d → ProbabilityMeasure (Set.Icc (0 : ℝ) T × U)
  /-- Marginals on `[0, T]` equal the normalized uniform time measure. -/
  fst_eq : ∀ i : Fin d, (measure i).map Prod.fst = timeProb T hT

attribute [nolint defsWithUnderscore] YoungStrategy.measure

@[nolint defsWithUnderscore]
instance instTopologicalSpaceYoungStrategy {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    TopologicalSpace (YoungStrategy T hT U d) :=
  TopologicalSpace.induced YoungStrategy.measure inferInstance

theorem continuous_youngStrategy_measure {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    Continuous (YoungStrategy.measure :
      YoungStrategy T hT U d → Fin d → ProbabilityMeasure (Set.Icc (0 : ℝ) T × U)) :=
  continuous_induced_dom

theorem isEmbedding_youngStrategy_measure {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    Topology.IsEmbedding (YoungStrategy.measure :
      YoungStrategy T hT U d → Fin d → ProbabilityMeasure (Set.Icc (0 : ℝ) T × U)) where
  eq_induced := rfl
  injective a b h := by ext1; exact h

instance instT2SpaceYoungStrategy {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    T2Space (YoungStrategy T hT U d) :=
  (isEmbedding_youngStrategy_measure).t2Space

/-- Disintegration kernel `t ↦ ν_i(t)` extracted from a `YoungStrategy` via `Measure.condKernel`
on `[0, T]` (taking a fixed Dirac measure outside `[0, T]`). -/
@[nolint defsWithUnderscore]
def YoungStrategy.kernel {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    (η : YoungStrategy T hT U d) (t : ℝ) (i : Fin d) : ProbabilityMeasure U := by
  classical
  exact if ht : t ∈ Set.Icc (0 : ℝ) T then
    ((η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel).probabilityMeasure ⟨t, ht⟩
  else
    ⟨Measure.dirac (Classical.arbitrary U), inferInstance⟩

theorem YoungStrategy.kernel_apply_of_mem {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    (η : YoungStrategy T hT U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (i : Fin d) :
    (η.kernel t i : Measure U) =
      (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel ⟨t, ht⟩ := by
  classical
  rw [YoungStrategy.kernel]
  simp [ht, ProbabilityTheory.Kernel.probabilityMeasure_toMeasure]

theorem YoungStrategy.kernel_apply_of_not_mem {T : ℝ} {hT : 0 < T} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    (η : YoungStrategy T hT U d) {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) T) (i : Fin d) :
    (η.kernel t i : Measure U) = Measure.dirac (Classical.arbitrary U) := by
  classical
  show (η.kernel t i : Measure U) = _
  rw [YoungStrategy.kernel]
  simp [ht]

end Strategies

end

end Papers.arxiv_2204_08736

