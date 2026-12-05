module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Attila Joó, "Matching
   variables to equations in infinite linear equation systems", arXiv:2211.12917 (v1),
   https://arxiv.org/abs/2211.12917. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import PaperLib.Combinatorics.InfiniteMatching.TransfiniteString
public import PaperLib.Combinatorics.InfiniteMatching.Wojciechowski
public import PaperLib.LinearAlgebra.ThinSystem.Basic

/-!
# Definitions, Upstream Recalls, and Saturated Zero-Extension (`arXiv:2211.12917v1`)

Foundational paper-local definitions, Section 2 upstream recalls, and Section 3 Observation 3.1 of
J. Pascal Gollin and Attila Joó, *Matching variables to equations in infinite linear equation
systems* (`arXiv:2211.12917v1`,
`Infinite_thin_linear_equation_systems.tex`):

1. **Section 2 upstream recalls**:
   - `compact_thinLES` (`\label{thm: compact LES}`, Theorem 2.1, Cowen–Emerson compactness),
   - `mu_nonneg_of_coversTop` (Section 2, line 313),
   - `wojciechowski_criterion` (`\label{thm: jerzy}`, Theorem 2.2, Wojciechowski's criterion),
   - `bipartite_cantor_bernstein` (`\label{thm: cantor-bernstein}`, Theorem 2.3, bipartite
     Cantor–Bernstein).
2. **Support bipartite graph $G_A = (J, I, E)$ (`supportBipartiteGraph`)**: top vertices $J$
   (variables / columns), bottom vertices $I$ (equations / rows), edges $(j, i)$ where
   $A_{i, j} \neq 0$, together with neighborhood-support identities, transpose-swap duality, and
   finite/countable degree bounds for row-thin and column-thin matrices.
3. **Observation 3.1**:
   `apply_eq_zero_of_isSaturated_supportBipartiteGraph` and
   `submatrix_id_topRange_eq_zero_of_isSaturated`.
-/

public section

universe u v w w'

namespace Papers.arxiv_2211_12917

open scoped BigOperators Matrix
open Matrix BipartiteGraph

/-! ### 1. Section 2 Upstream Recalls -/

section Section2Recalls

/-- **Theorem 2.1 (`\label{thm: compact LES}`, Cowen–Emerson compactness)**: if every finite
subsystem of a row-thin linear equation system `A x = b` over a field `F` is solvable, then the
whole system is solvable. -/
theorem compact_thinLES {I : Type u} {J : Type v} {F : Type w} [Field F]
    {A : Matrix I J F} (hA : A.IsRowThin) (b : I → F) :
    A.IsThinSolvable b ↔ ∀ S : Finset I, ∃ x : J → F, ∀ i ∈ S, A.thinMulVec x i = b i :=
  hA.isThinSolvable_iff_forall_finset b

/-- **Section 2 observation (line 313)**: if a bipartite graph `G` admits a matching covering the
top part `S`, then `BipartiteGraph.mu f ≥ 0` for every saturated string `f` corresponding to `G`. -/
theorem mu_nonneg_of_coversTop {S : Type u} {T : Type v} (G : BipartiteGraph S T)
    (hM : ∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ)
    {α : Ordinal.{w'}} {f : Set.Iio α → S ⊕ T}
    (hf_inj : Function.Injective f) (hf_sat : G.IsSaturated f) :
    0 ≤ BipartiteGraph.mu f :=
  G.mu_nonneg_of_coversTop_univ hM hf_inj hf_sat

/-- **Theorem 2.2 (`\label{thm: jerzy}`, Wojciechowski's criterion)**: in a bipartite graph
`G = (S, T, E)` where each bottom vertex `t : T` has countable degree, there exists a matching
covering `S` if and only if `BipartiteGraph.mu f ≥ 0` for every saturated string `f` in `G`. -/
theorem wojciechowski_criterion {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    (hdeg : ∀ t : T, (G.botNeighborSet t).Countable) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) ↔
      ∀ (α : Ordinal.{max u v}) (f : Set.Iio α → S ⊕ T),
        Function.Injective f → G.IsSaturated f → 0 ≤ BipartiteGraph.mu f :=
  BipartiteGraph.exists_isMatching_coversTop_univ_iff_forall_mu_nonneg hdeg

/-- **Theorem 2.3 (`\label{thm: cantor-bernstein}`, Bipartite Cantor–Bernstein)**: if a bipartite
graph `G = (S, T, E)` admits a matching `M₁` covering `S` and a matching `M₂` covering `T`, then
`G` admits a perfect matching (contained in `M₁ ∪ M₂`). -/
theorem bipartite_cantor_bernstein {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {M₁ M₂ : Set (S × T)} (hM₁ : G.IsMatching M₁) (hC₁ : CoversTop M₁ Set.univ)
    (hM₂ : G.IsMatching M₂) (hC₂ : CoversBot M₂ Set.univ) :
    ∃ M ⊆ M₁ ∪ M₂, G.IsPerfectMatching M :=
  BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot hM₁ hC₁ hM₂ hC₂

end Section2Recalls

/-! ### 2. Support Bipartite Graph $G_A = (J, I, E)$ -/

section SupportGraph

variable {I : Type u} {J : Type v} {R : Type w} [Zero R]

/-- The support bipartite graph $G_A = (J, I, E)$ of a matrix `A : Matrix I J R`, with top part
`J` (variables / columns) and bottom part `I` (equations / rows), in which `j : J` and `i : I` are
adjacent if and only if `A i j ≠ 0`. -/
@[expose] def supportBipartiteGraph (A : Matrix I J R) : BipartiteGraph J I :=
  BipartiteGraph.ofAdj fun j i ↦ A i j ≠ 0

/-- Definitional expansion of `supportBipartiteGraph`. -/
theorem supportBipartiteGraph_def (A : Matrix I J R) :
    supportBipartiteGraph A = BipartiteGraph.ofAdj fun j i ↦ A i j ≠ 0 := rfl

@[simp, grind =]
theorem supportBipartiteGraph_adj (A : Matrix I J R) (j : J) (i : I) :
    (supportBipartiteGraph A).Adj j i ↔ A i j ≠ 0 := Iff.rfl

@[simp]
theorem supportBipartiteGraph_zero :
    supportBipartiteGraph (0 : Matrix I J R) = BipartiteGraph.emptyGraph J I :=
  BipartiteGraph.ext_adj fun _ _ ↦ by simp

@[simp]
theorem topNeighborSet_supportBipartiteGraph (A : Matrix I J R) (j : J) :
    (supportBipartiteGraph A).topNeighborSet j = Function.support (fun i ↦ A i j) := by
  ext i
  simp

@[simp]
theorem botNeighborSet_supportBipartiteGraph (A : Matrix I J R) (i : I) :
    (supportBipartiteGraph A).botNeighborSet i = Function.support (A i) := by
  ext j
  simp

@[simp]
theorem supportBipartiteGraph_transpose (A : Matrix I J R) :
    supportBipartiteGraph Aᵀ = (supportBipartiteGraph A).swap :=
  BipartiteGraph.ext_adj fun _ _ ↦ Iff.rfl

/-- Every bottom vertex `i : I` in `supportBipartiteGraph A` has finite neighborhood when `A` is
row-thin. -/
theorem finite_botNeighborSet_supportBipartiteGraph {A : Matrix I J R}
    (hA : A.IsRowThin) (i : I) :
    ((supportBipartiteGraph A).botNeighborSet i).Finite := by
  rw [botNeighborSet_supportBipartiteGraph]
  exact (isRowThin_def A).mp hA i

/-- Every bottom vertex `i : I` in `supportBipartiteGraph A` has countable neighborhood when `A` is
row-thin. -/
theorem countable_botNeighborSet_supportBipartiteGraph {A : Matrix I J R}
    (hA : A.IsRowThin) (i : I) :
    ((supportBipartiteGraph A).botNeighborSet i).Countable :=
  (finite_botNeighborSet_supportBipartiteGraph hA i).countable

/-- Every top vertex `j : J` in `supportBipartiteGraph A` has finite neighborhood when `A` is
column-thin. -/
theorem finite_topNeighborSet_supportBipartiteGraph {A : Matrix I J R}
    (hA : A.IsColThin) (j : J) :
    ((supportBipartiteGraph A).topNeighborSet j).Finite := by
  rw [topNeighborSet_supportBipartiteGraph]
  exact (isColThin_def A).mp hA j

/-- Every top vertex `j : J` in `supportBipartiteGraph A` has countable neighborhood when `A` is
column-thin. -/
theorem countable_topNeighborSet_supportBipartiteGraph {A : Matrix I J R}
    (hA : A.IsColThin) (j : J) :
    ((supportBipartiteGraph A).topNeighborSet j).Countable :=
  (finite_topNeighborSet_supportBipartiteGraph hA j).countable

end SupportGraph

/-! ### 3. Observation 3.1: Saturated Zero-Extension Property -/

section SaturatedZeroExtension

variable {I : Type u} {J : Type v} {R : Type w} [Zero R]

/-- **Observation 3.1**: if an ordinal-indexed sequence
`f : Set.Iio α → J ⊕ I` is saturated in `supportBipartiteGraph A`, then `A i j = 0` for every row
index `i ∉ BipartiteGraph.botRange f` and every column index `j ∈ BipartiteGraph.topRange f`. -/
theorem apply_eq_zero_of_isSaturated_supportBipartiteGraph {A : Matrix I J R}
    {α : Ordinal.{w'}} {f : Set.Iio α → J ⊕ I}
    (hf : (supportBipartiteGraph A).IsSaturated f) {i : I} (hi : i ∉ BipartiteGraph.botRange f)
    {j : J} (hj : j ∈ BipartiteGraph.topRange f) :
    A i j = 0 := by
  by_contra hne
  exact hi (hf.topNeighborSet_subset_botRange hj
    ((BipartiteGraph.mem_topNeighborSet _ j i).mpr ((supportBipartiteGraph_adj A j i).mpr hne)))

/-- Submatrix zero-extension reformulation of Observation 3.1: the
column submatrix `A.submatrix id Subtype.val` on `BipartiteGraph.topRange f` vanishes at every row
outside `BipartiteGraph.botRange f`. -/
theorem submatrix_id_topRange_eq_zero_of_isSaturated {A : Matrix I J R}
    {α : Ordinal.{w'}} {f : Set.Iio α → J ⊕ I}
    (hf : (supportBipartiteGraph A).IsSaturated f) (i : I) (j : BipartiteGraph.topRange f)
    (hi : i ∉ BipartiteGraph.botRange f) :
    A.submatrix id Subtype.val i j = 0 :=
  apply_eq_zero_of_isSaturated_supportBipartiteGraph hf hi j.2

end SaturatedZeroExtension

end Papers.arxiv_2211_12917
