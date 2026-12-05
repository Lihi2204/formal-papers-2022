module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TournamentMatrix
public import PaperLib.Combinatorics.Digraph.UpsetTournament
public import PaperLib.Combinatorics.Digraph.TournamentRegularity
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import PaperLib.Combinatorics.Digraph.TriangleSupersaturation
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.RobustCriteria

/-!
# Core Definitions and Canonical Carrier Recalls (`arXiv:2210.12371v1`)

Thin spine of definitions for Matt Burnham, *Structure of singular and nonsingular tournament
matrices* (`arXiv:2210.12371v1`, `main.tex`).

All shared combinatorial and matrix carriers (`Matrix.IsTournamentMatrix`, `Matrix.toDigraph`,
`Digraph.cyclicTriangleCount`, `Digraph.IsRegularTournament`, `Digraph.IsAlmostRegularTournament`,
`Digraph.reversePath`, `Digraph.IsUpsetTournament`, `Digraph.rotationalTournament`) are imported
from `PaperLib` and recalled transparently via `public abbrev` inside
`namespace Papers.arxiv_2210_12371`. Paper-specific extremal predicates
(`maxTournamentThreeCycleCount`, `maxSingularThreeCycleCount`, `IsSingularMaximizer`,
`IsTrivialSingularMaximizer`) are defined directly on these canonical carriers.
-/

public section

namespace Papers.arxiv_2210_12371

/-! ### 1. Transparent Recalls of Canonical `PaperLib` Carriers -/

/-- A `(0, 1)`-matrix `M : Matrix V V R` satisfying `M + Mᵀ = J - I` (`main.tex`, lines 103–105),
recalling `Matrix.IsTournamentMatrix`. -/
abbrev IsTournamentMatrix {V R : Type*} [DecidableEq V] [Ring R] (M : Matrix V V R) : Prop :=
  M.IsTournamentMatrix

/-- The digraph associated to a matrix `M : Matrix V V R` with `u → v` iff `M u v = 1`
(`main.tex`, lines 103–105), recalling `Matrix.toDigraph`. -/
abbrev matrixToDigraph {V R : Type*} [One R] (M : Matrix V V R) : Digraph V :=
  M.toDigraph

/-- Number of directed `3`-cycles `C₃(D)` of a finite digraph `D` (`main.tex`, line 105),
recalling `Digraph.cyclicTriangleCount`. -/
noncomputable abbrev threeCycleCount {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  D.cyclicTriangleCount

/-- Regular tournaments (`main.tex`, line 113), recalling `Digraph.IsRegularTournament`. -/
abbrev IsRegularTournament {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsRegularTournament

/-- Almost regular tournaments (`main.tex`, line 113), recalling
`Digraph.IsAlmostRegularTournament`. -/
abbrev IsAlmostRegularTournament {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsAlmostRegularTournament

/-- Reversing consecutive arcs along a list `P` in `D`, recalling `Digraph.reversePath`. -/
abbrev reversePath {V : Type*} (D : Digraph V) (P : List V) : Digraph V :=
  D.reversePath P

/-- Upset tournaments (`main.tex`, line 119), recalling `Digraph.IsUpsetTournament`. -/
abbrev IsUpsetTournament {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsUpsetTournament

/-- Regular circulant (rotational) tournament of odd order `2m + 1`, recalling
`Digraph.rotationalTournament`. -/
abbrev circulantTournament (m : ℕ) : Digraph (Fin (2 * m + 1)) :=
  Digraph.rotationalTournament m

/-! ### 2. Paper-Specific Extremal `3`-Cycle Counts and Singular Maximizers -/

/-- The maximum number of `3`-cycles `max_{M ∈ T_n} C₃(M)` over order-`n` tournaments
(`main.tex`, Section 2). -/
noncomputable def maxTournamentThreeCycleCount (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ D : Digraph (Fin n), D.IsTournament ∧ threeCycleCount D = k}

/-- Definitional unfolding of `maxTournamentThreeCycleCount`. -/
theorem maxTournamentThreeCycleCount_def (n : ℕ) :
    maxTournamentThreeCycleCount n =
      sSup {k : ℕ | ∃ D : Digraph (Fin n), D.IsTournament ∧ threeCycleCount D = k} := by rfl

/-- The maximum number of `3`-cycles `max_{M ∈ S_n} C₃(M)` over order-`n` singular tournament
matrices (`main.tex`, Section 2). -/
noncomputable def maxSingularThreeCycleCount (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ D : Digraph (Fin n),
    D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧ threeCycleCount D = k}

/-- Definitional unfolding of `maxSingularThreeCycleCount`. -/
theorem maxSingularThreeCycleCount_def (n : ℕ) :
    maxSingularThreeCycleCount n =
      sSup {k : ℕ | ∃ D : Digraph (Fin n),
        D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧ threeCycleCount D = k} := by rfl

/-- A singular tournament `D` is a *singular maximizer of `C₃`* if `C₃(D) = max_{N ∈ S_n} C₃(N)`
(`main.tex`, lines 235–236). -/
def IsSingularMaximizer {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧
    threeCycleCount D = maxSingularThreeCycleCount (Fintype.card V)

/-- Definitional unfolding of `IsSingularMaximizer`. -/
theorem isSingularMaximizer_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsSingularMaximizer D = (D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧
      threeCycleCount D = maxSingularThreeCycleCount (Fintype.card V)) := by rfl

/-- Characterization of `IsSingularMaximizer`. -/
@[simp, grind =]
theorem isSingularMaximizer_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} :
    IsSingularMaximizer D ↔ D.IsTournament ∧ (D.adjMatrix ℤ).det = 0 ∧
      threeCycleCount D = maxSingularThreeCycleCount (Fintype.card V) := by exact Iff.rfl

/-- A singular maximizer of `C₃` is *trivial* if it is obtained by adding one vertex to a regular
or almost regular tournament of order `n - 1` (`main.tex`, lines 236–237). -/
def IsTrivialSingularMaximizer {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  IsSingularMaximizer D ∧ ∃ v : V,
    IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
      IsAlmostRegularTournament (D.induce {w : V | w ≠ v})

/-- Definitional unfolding of `IsTrivialSingularMaximizer`. -/
theorem isTrivialSingularMaximizer_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsTrivialSingularMaximizer D = (IsSingularMaximizer D ∧ ∃ v : V,
      IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
        IsAlmostRegularTournament (D.induce {w : V | w ≠ v})) := by rfl

/-- Characterization of `IsTrivialSingularMaximizer`. -/
@[simp, grind =]
theorem isTrivialSingularMaximizer_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} :
    IsTrivialSingularMaximizer D ↔ IsSingularMaximizer D ∧ ∃ v : V,
      IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
        IsAlmostRegularTournament (D.induce {w : V | w ≠ v}) := by exact Iff.rfl

end Papers.arxiv_2210_12371
