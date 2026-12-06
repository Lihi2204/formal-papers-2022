module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, "Bounding the multiplicities
   of eigenvalues of graph matrices in terms of circuit rank using a new approach",
   arXiv:2212.11643v1, https://arxiv.org/abs/2212.11643. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linter.Lint
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Graph Matrix Nullities, Bicycle Space, and Circuit-Rank Bounds (Part 1)

This module formalizes the foundational graph invariants, matrix nullities over $\mathbb{R}$ and
$\mathbb{F}_2$, the binary cut and bicycle spaces, the parity Laplacian $2$-nullity formula, the
edge-disjoint odd-cycle packing invariant $\tau(G)$, and the first part of Section 1 of
Ahmet Batal, *Bounding the multiplicities of eigenvalues of graph matrices in terms of circuit
rank using a new approach* (`arXiv:2212.11643v1`), under standard Lean axioms.

## Main declarations

- **Degree-parity and connected-component invariants**:
  `IsEvenGraph`, `IsOddGraph`, `evenDegCount`, `oddDegCount`, `IsEvenComponent`, `evenCompCount`,
  `notEvenIndicator`, `evenDegCount_add_oddDegCount`, `oddDegCount_eq_zero_iff`,
  `evenDegCount_eq_zero_iff`, `even_oddDegCount`, `evenCompCount_le_card_connectedComponent`,
  `evenCompCount_eq_of_isEvenGraph`, `card_connectedComponent_le_oddDegCount_add_evenCompCount`.
- **Graph matrices, real and binary nullities, and eigenvalue multiplicity**:
  `IsGraphMatrix`, `IsGraphMatrix.isSymm`, `isGraphMatrix_adjMatrix`,
  `isGraphMatrix_neighborhoodMatrix`, `isGraphMatrix_degMatrix`, `isGraphMatrix_lapMatrix`,
  `isGraphMatrix_signlessLapMatrix`, `isGraphMatrix_convexAdjMatrix`, `realNullity`, `realRank`,
  `realRank_add_realNullity`, `eigMultiplicity`, `eigMultiplicity_eq_realNullity_of_isSymm`,
  `IsGraphMatrix.eigMultiplicity_eq_realNullity`, `modTwoMatrix`, `realCastMatrix`, `twoNullity`,
  `twoRank`, `twoRank_add_twoNullity`.
- **Mod-$2$ rank comparison and integer eigenvalue multiplicity domination**:
  `twoRank_modTwoMatrix_le_realRank`, `realNullity_le_twoNullity_modTwoMatrix`,
  `eigMultiplicity_le_twoNullity_of_even`, `eigMultiplicity_le_twoNullity_add_one_of_odd`,
  `IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even`,
  `IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd`.
- **Parity Laplacian, cut space, bicycle space, and $2$-nullity formula**:
  `parityLapMatrix`, `modTwoCoboundary`, `cutSpace`, `mem_range_modTwoCoboundary_iff_exists_cut`,
  `dotProduct_modTwoCoboundary`, `mem_cycleSpace_iff_forall_mem_cutSpace_dotProduct_eq_zero`,
  `mem_cutSpace_iff_forall_mem_cycleSpace_dotProduct_eq_zero`, `bicycleSpace`, `bicycleDim`,
  `bicycleDim_le_cyclomaticNumber`, `cyclomaticNumber_intCast_eq`,
  `parityLapMatrix_mulVecLin_eq_modTwoBoundary_comp_modTwoCoboundary`,
  `finrank_ker_modTwoCoboundary`, `twoNullity_parityLapMatrix`,
  `twoNullity_parityLapMatrix_le_cyclomaticNumber_add_comp`,
  `twoNullity_adjMatrix_eq_of_isEvenGraph`,
  `twoNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph`,
  `realNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph`.
- **Edge-disjoint odd cycles and circuit-rank bounds**:
  `IsDisjointOddCycleSet`, `maxDisjointOddCycles`, `exists_isDisjointOddCycleSet_card_eq`,
  `bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber`,
  `bicycleDim_le_cyclomaticNumber_sub_maxDisjointOddCycles`, `twoNullity_parityLapMatrix_le`,
  `twoNullity_adjMatrix_le_of_isEvenGraph`, `twoNullity_adjMatrix_add_one_le_of_isOddGraph`,
  `realNullity_adjMatrix_le_cyclomaticNumber_add_one_of_connected_isEvenGraph`,
  `realNullity_adjMatrix_le_one_of_connected_isEvenGraph_cyclomaticNumber_eq`.

## Source correspondence

- Introduction (`main.tex` lines 50–103): `IsEvenGraph`, `IsOddGraph`, `evenDegCount`,
  `oddDegCount`, `IsEvenComponent`, `evenCompCount`, `notEvenIndicator`, `IsGraphMatrix`,
  `realNullity`, `realRank`, `eigMultiplicity`, `twoNullity`, `twoRank`, `cutSpace`,
  `bicycleSpace`, `bicycleDim`, `cyclomaticNumber_intCast_eq`, `maxDisjointOddCycles`.
- Section 1, Lemma 1.1 (`main.tex` lines 116–145):
  `twoRank_modTwoMatrix_le_realRank`, `realNullity_le_twoNullity_modTwoMatrix`,
  `eigMultiplicity_le_twoNullity_of_even`, `eigMultiplicity_le_twoNullity_add_one_of_odd`,
  `IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even`,
  `IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd`.
- Section 1, Proposition 1.2 (`main.tex` lines 147–172) and Eqs. (7), (3), (2)
  (`main.tex` lines 169, 77, 66): `parityLapMatrix`, `twoNullity_parityLapMatrix`,
  `twoNullity_parityLapMatrix_le_cyclomaticNumber_add_comp`,
  `twoNullity_adjMatrix_eq_of_isEvenGraph`,
  `twoNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph`,
  `realNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph`.
- Section 1, Lemma 1.3 (`main.tex` lines 175–181):
  `bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber`,
  `bicycleDim_le_cyclomaticNumber_sub_maxDisjointOddCycles`.
- Section 1, Theorem 1.4 (`main.tex` lines 183–196) and Eqs. (8)–(10)
  (`main.tex` lines 186, 193): `twoNullity_parityLapMatrix_le`,
  `twoNullity_adjMatrix_le_of_isEvenGraph`, `twoNullity_adjMatrix_add_one_le_of_isOddGraph`.
- Section 1, Remark 1.5 (`main.tex` lines 198–202):
  `realNullity_adjMatrix_le_cyclomaticNumber_add_one_of_connected_isEvenGraph`,
  `realNullity_adjMatrix_le_one_of_connected_isEvenGraph_cyclomaticNumber_eq`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2212_11643

/-! ### 1. Graph Degree-Parity and Connected-Component Invariants -/

section GraphInvariants

variable {V : Type*}

/-- A finite simple graph `G` is *even* if every vertex of `G` has even degree. -/
@[expose, nolint defsWithUnderscore]
def IsEvenGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v : V, Even (G.degree v)

theorem isEvenGraph_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsEvenGraph G = ∀ v : V, Even (G.degree v) := rfl

@[simp, grind =]
theorem isEvenGraph_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsEvenGraph G ↔ ∀ v : V, Even (G.degree v) := Iff.rfl

/-- A finite simple graph `G` is *odd* if every vertex of `G` has odd degree. -/
@[expose, nolint defsWithUnderscore]
def IsOddGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v : V, Odd (G.degree v)

theorem isOddGraph_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsOddGraph G = ∀ v : V, Odd (G.degree v) := rfl

@[simp, grind =]
theorem isOddGraph_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsOddGraph G ↔ ∀ v : V, Odd (G.degree v) := Iff.rfl

/-- Number $\mathrm{v}_\mathrm{e}(G)$ of even-degree vertices of a finite simple graph `G`. -/
@[expose, nolint defsWithUnderscore]
def evenDegCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V ↦ Even (G.degree v)).card

theorem evenDegCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    evenDegCount G = (Finset.univ.filter fun v : V ↦ Even (G.degree v)).card := rfl

/-- Number $\mathrm{v}_\mathrm{o}(G)$ of odd-degree vertices of a finite simple graph `G`. -/
@[expose, nolint defsWithUnderscore]
def oddDegCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card

theorem oddDegCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    oddDegCount G = (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card := rfl

/-- The counts of even-degree and odd-degree vertices partition the vertex set:
$\mathrm{v}_\mathrm{e}(G) + \mathrm{v}_\mathrm{o}(G) = \mathrm{v}(G)$. -/
theorem evenDegCount_add_oddDegCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    evenDegCount G + oddDegCount G = Fintype.card V := by
  rw [evenDegCount_def, oddDegCount_def]
  have hodd : (Finset.univ.filter fun v : V ↦ Odd (G.degree v)) =
      (Finset.univ.filter fun v : V ↦ ¬Even (G.degree v)) := by
    ext v
    simp [Nat.not_even_iff_odd]
  rw [hodd, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- A finite simple graph has $\mathrm{v}_\mathrm{o}(G) = 0$ if and only if it is even. -/
@[simp]
theorem oddDegCount_eq_zero_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    oddDegCount G = 0 ↔ IsEvenGraph G := by
  rw [oddDegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, isEvenGraph_iff]
  refine ⟨fun h v ↦ Nat.not_odd_iff_even.mp (h (Finset.mem_univ v)),
    fun h v _ ↦ Nat.not_odd_iff_even.mpr (h v)⟩

/-- A finite simple graph has $\mathrm{v}_\mathrm{e}(G) = 0$ if and only if it is odd. -/
@[simp]
theorem evenDegCount_eq_zero_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    evenDegCount G = 0 ↔ IsOddGraph G := by
  rw [evenDegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, isOddGraph_iff]
  refine ⟨fun h v ↦ Nat.not_even_iff_odd.mp (h (Finset.mem_univ v)),
    fun h v _ ↦ Nat.not_even_iff_odd.mpr (h v)⟩

/-- By the handshaking lemma, the number $\mathrm{v}_\mathrm{o}(G)$ of odd-degree vertices is
always even. -/
theorem even_oddDegCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Even (oddDegCount G) :=
  G.even_card_odd_degree_vertices

/-- A connected component `C` of `G` is *even* if every vertex in `C` has even degree in `G`. -/
@[expose, nolint defsWithUnderscore]
def IsEvenComponent {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (C : G.ConnectedComponent) : Prop :=
  ∀ v ∈ C.supp, Even (G.degree v)

theorem isEvenComponent_def {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (C : G.ConnectedComponent) :
    IsEvenComponent C = ∀ v ∈ C.supp, Even (G.degree v) := rfl

@[simp, grind =]
theorem isEvenComponent_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (C : G.ConnectedComponent) :
    IsEvenComponent C ↔ ∀ v ∈ C.supp, Even (G.degree v) := Iff.rfl

/-- Number $\mathrm{c}_\mathrm{e}(G)$ of even connected components of a finite simple graph `G`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def evenCompCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  Nat.card { C : G.ConnectedComponent // IsEvenComponent C }

theorem evenCompCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    evenCompCount G = Nat.card { C : G.ConnectedComponent // IsEvenComponent C } := rfl

/-- The number of even connected components is at most the total number of connected components:
$\mathrm{c}_\mathrm{e}(G) \le \mathrm{c}(G)$. -/
theorem evenCompCount_le_card_connectedComponent (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    evenCompCount G ≤ Nat.card G.ConnectedComponent := by
  classical
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- When `G` is an even graph, every connected component of `G` is even, so
$\mathrm{c}_\mathrm{e}(G) = \mathrm{c}(G)$. -/
theorem evenCompCount_eq_of_isEvenGraph {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : IsEvenGraph G) :
    evenCompCount G = Nat.card G.ConnectedComponent := by
  rw [evenCompCount_def]
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun C ↦ ⟨C, fun v _ ↦ h v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every non-even connected component contains at least one odd-degree vertex, giving
$\mathrm{c}(G) \le \mathrm{v}_\mathrm{o}(G) + \mathrm{c}_\mathrm{e}(G)$. -/
theorem card_connectedComponent_le_oddDegCount_add_evenCompCount (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    Nat.card G.ConnectedComponent ≤ oddDegCount G + evenCompCount G := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hex : ∀ C : { C : G.ConnectedComponent // ¬IsEvenComponent C },
      ∃ v : V, v ∈ C.1.supp ∧ Odd (G.degree v) := by
    intro ⟨C, hC⟩
    rw [isEvenComponent_iff] at hC
    push Not at hC
    obtain ⟨v, hv, hn⟩ := hC
    exact ⟨v, hv, hn⟩
  choose f hf_supp hf_odd using hex
  let φ : { C : G.ConnectedComponent // ¬IsEvenComponent C } →
      (Finset.univ.filter fun v : V ↦ Odd (G.degree v)) :=
    fun C ↦ ⟨f C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_odd C⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ hEq
    have hfEq : f C₁ = f C₂ := congrArg Subtype.val hEq
    have hsupp1 := hf_supp C₁
    have hsupp2 := hfEq ▸ hf_supp C₂
    exact Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex hsupp1 hsupp2)
  have hnot_le : Fintype.card { C : G.ConnectedComponent // ¬IsEvenComponent C } ≤
      oddDegCount G := by
    rw [oddDegCount_def, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hcompl := Fintype.card_subtype_compl (α := G.ConnectedComponent) IsEvenComponent
  have hle_even : Fintype.card { C : G.ConnectedComponent // IsEvenComponent C } ≤
      Fintype.card G.ConnectedComponent := Fintype.card_subtype_le IsEvenComponent
  rw [Nat.card_eq_fintype_card, evenCompCount_def, Nat.card_eq_fintype_card]
  omega

/-- Indicator $i(G) \in \{0, 1\}$ equal to `0` if `G` is an even graph and `1` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def notEvenIndicator (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ := by
  classical exact if IsEvenGraph G then 0 else 1

theorem notEvenIndicator_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    notEvenIndicator G = (by classical exact if IsEvenGraph G then 0 else 1) := rfl

theorem notEvenIndicator_eq_zero_of_isEvenGraph {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : IsEvenGraph G) :
    notEvenIndicator G = 0 := by
  classical
  rw [notEvenIndicator_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

theorem notEvenIndicator_eq_one_of_not_isEvenGraph {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : ¬IsEvenGraph G) :
    notEvenIndicator G = 1 := by
  classical
  rw [notEvenIndicator_def]
  exact ite_eq_right_iff.mpr fun hev ↦ (h hev).elim

@[simp]
theorem notEvenIndicator_eq_zero_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    notEvenIndicator G = 0 ↔ IsEvenGraph G := by
  classical
  by_cases h : IsEvenGraph G
  · simp only [notEvenIndicator_eq_zero_of_isEvenGraph h, h]
  · simp only [notEvenIndicator_eq_one_of_not_isEvenGraph h, h, one_ne_zero]

theorem notEvenIndicator_le_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    notEvenIndicator G ≤ 1 := by
  classical
  rw [notEvenIndicator_def]
  split_ifs <;> omega

end GraphInvariants

/-! ### 2. Graph Matrices, Ranks, Nullities, Mod-2 Reduction, and Lemma 1.1 -/

section GraphMatricesAndNullity

variable {V m n : Type*}

/-- A real square matrix `M` indexed by `V` is a *graph matrix* of `G` if
$M = \mathrm{diag}(d) + t A(G)$ for some diagonal entry vector `d : V → ℝ` and scalar `t : ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsGraphMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (M : Matrix V V ℝ) : Prop :=
  ∃ (d : V → ℝ) (t : ℝ), M = Matrix.diagonal d + t • G.adjMatrix ℝ

theorem isGraphMatrix_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (M : Matrix V V ℝ) :
    IsGraphMatrix G M = ∃ (d : V → ℝ) (t : ℝ), M = Matrix.diagonal d + t • G.adjMatrix ℝ := rfl

@[simp, grind =]
theorem isGraphMatrix_iff (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (M : Matrix V V ℝ) :
    IsGraphMatrix G M ↔ ∃ (d : V → ℝ) (t : ℝ), M = Matrix.diagonal d + t • G.adjMatrix ℝ := Iff.rfl

/-- Every graph matrix of `G` is symmetric. -/
theorem IsGraphMatrix.isSymm {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {M : Matrix V V ℝ} (hM : IsGraphMatrix G M) : M.IsSymm := by
  rcases hM with ⟨d, t, rfl⟩
  exact (Matrix.isSymm_diagonal d).add (G.isSymm_adjMatrix.smul t)

/-- Every graph matrix of `G` is Hermitian over `ℝ`. -/
theorem IsGraphMatrix.isHermitian {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {M : Matrix V V ℝ} (hM : IsGraphMatrix G M) : M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.isSymm

/-- Shifting a graph matrix by a scalar multiple of the identity preserves `IsGraphMatrix`. -/
theorem IsGraphMatrix.sub_smul_one {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {M : Matrix V V ℝ} (hM : IsGraphMatrix G M) (μ : ℝ) :
    IsGraphMatrix G (M - μ • (1 : Matrix V V ℝ)) := by
  rcases hM with ⟨d, t, rfl⟩
  refine ⟨fun v ↦ d v - μ, t, ?_⟩
  ext u v
  by_cases huv : u = v
  · subst huv; simp [sub_eq_add_neg]
  · simp [huv]

/-- The real adjacency matrix $A(G)$ is a graph matrix of `G`. -/
theorem isGraphMatrix_adjMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    IsGraphMatrix G (G.adjMatrix ℝ) :=
  ⟨0, 1, by simp⟩

/-- The closed neighborhood matrix $I + A(G)$ of a simple graph `G`. -/
@[expose, nolint defsWithUnderscore]
def neighborhoodMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [Add R]
    [DecidableEq V] [DecidableRel G.Adj] : Matrix V V R :=
  1 + G.adjMatrix R

theorem neighborhoodMatrix_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [Add R]
    [DecidableEq V] [DecidableRel G.Adj] :
    neighborhoodMatrix G R = 1 + G.adjMatrix R := rfl

/-- The closed neighborhood matrix $I + A(G)$ (and $A(G) + I$) is a graph matrix of `G`. -/
theorem isGraphMatrix_neighborhoodMatrix (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    IsGraphMatrix G (neighborhoodMatrix G ℝ) :=
  ⟨fun _ ↦ 1, 1, by simp [neighborhoodMatrix_def, Matrix.diagonal_one]⟩

theorem isGraphMatrix_adjMatrix_add_one (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    IsGraphMatrix G (G.adjMatrix ℝ + 1) :=
  ⟨fun _ ↦ 1, 1, by simp [Matrix.diagonal_one, add_comm]⟩

/-- The real degree matrix $D(G)$ is a graph matrix of `G`. -/
theorem isGraphMatrix_degMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsGraphMatrix G (G.degMatrix ℝ) :=
  ⟨fun v ↦ (G.degree v : ℝ), 0, by simp [SimpleGraph.degMatrix]⟩

/-- The real Laplacian matrix $L(G) = D(G) - A(G)$ is a graph matrix of `G`. -/
theorem isGraphMatrix_lapMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsGraphMatrix G (G.lapMatrix ℝ) :=
  ⟨fun v ↦ (G.degree v : ℝ), -1, by simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    sub_eq_add_neg]⟩

/-- The real signless Laplacian matrix $Q(G) = D(G) + A(G)$ is a graph matrix of `G`. -/
theorem isGraphMatrix_signlessLapMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsGraphMatrix G (G.signlessLapMatrix ℝ) :=
  ⟨fun v ↦ (G.degree v : ℝ), 1, by simp [SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]⟩

/-- Nikiforov's generalized adjacency matrix $A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ is a
graph matrix of `G` for every $\alpha \in \mathbb{R}$. -/
theorem isGraphMatrix_convexAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α : ℝ) :
    IsGraphMatrix G (G.convexAdjMatrix α) :=
  ⟨fun v ↦ α * (G.degree v : ℝ), 1 - α, by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]⟩

/-- Real nullity $\eta_M = \dim_{\mathbb{R}} \ker(M)$ of a real matrix `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def realNullity (M : Matrix m n ℝ) [Fintype n] : ℕ :=
  Module.finrank ℝ (LinearMap.ker M.mulVecLin)

theorem realNullity_def (M : Matrix m n ℝ) [Fintype n] :
    realNullity M = Module.finrank ℝ (LinearMap.ker M.mulVecLin) := rfl

/-- Real column rank $r_M = \mathrm{rank}_{\mathbb{R}}(M)$ of a real matrix `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def realRank (M : Matrix m n ℝ) [Fintype n] : ℕ :=
  M.rank

theorem realRank_def (M : Matrix m n ℝ) [Fintype n] :
    realRank M = M.rank := rfl

/-- Real rank-nullity identity $r_M + \eta_M = |n|$. -/
theorem realRank_add_realNullity (M : Matrix m n ℝ) [Fintype n] :
    realRank M + realNullity M = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h

/-- Algebraic eigenvalue multiplicity $m_M(\mu)$ of a real scalar $\mu \in \mathbb{R}$ as a root of
the characteristic polynomial $\det(X I - M)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eigMultiplicity [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (μ : ℝ) : ℕ :=
  M.charpoly.rootMultiplicity μ

theorem eigMultiplicity_def [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (μ : ℝ) :
    eigMultiplicity M μ = M.charpoly.rootMultiplicity μ := rfl

/-- For any real symmetric matrix `M`, the algebraic multiplicity `eigMultiplicity M μ` equals the
geometric multiplicity (real nullity) $\eta_{M - \mu I}$. -/
theorem eigMultiplicity_eq_realNullity_of_isSymm [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (μ : ℝ) :
    eigMultiplicity M μ = realNullity (M - μ • 1) := by
  have hHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM
  have hSym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hcount : M.charpoly.roots.count μ =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) μ) := by
    rw [← hSym.card_filter_eigenvalues_eq finrank_euclideanSpace μ,
      hHerm.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
    simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
      Finset.card_def, Finset.filter_val, id_eq]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [eigMultiplicity_def, ← Polynomial.count_roots, hcount, realNullity_def]
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  refine LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)
  ext x
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : M *ᵥ y.ofLp = μ • y.ofLp := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hy
    change M *ᵥ y.ofLp - μ • y.ofLp = 0
    exact sub_eq_zero.mpr hy'
  · intro hx
    refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
    ext v
    have hx' : M *ᵥ x = μ • x := sub_eq_zero.mp hx
    simpa [Matrix.toLpLin_apply] using congrFun hx' v

/-- At $\mu = 0$, the eigenvalue multiplicity of a real symmetric matrix equals its nullity. -/
theorem eigMultiplicity_zero_eq_realNullity_of_isSymm [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    eigMultiplicity M 0 = realNullity M := by
  simpa using eigMultiplicity_eq_realNullity_of_isSymm hM 0

/-- For any graph matrix `M` of `G`, $m_M(G, \mu) = \eta_{M - \mu I}$. -/
theorem IsGraphMatrix.eigMultiplicity_eq_realNullity {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {M : Matrix V V ℝ} (hM : IsGraphMatrix G M) (μ : ℝ) :
    eigMultiplicity M μ = realNullity (M - μ • 1) :=
  eigMultiplicity_eq_realNullity_of_isSymm hM.isSymm μ

/-- For any graph matrix `M` of `G`, $m_M(G, 0) = \eta_M$. -/
theorem IsGraphMatrix.eigMultiplicity_zero_eq_realNullity {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {M : Matrix V V ℝ} (hM : IsGraphMatrix G M) :
    eigMultiplicity M 0 = realNullity M :=
  eigMultiplicity_zero_eq_realNullity_of_isSymm hM.isSymm

/-- Entrywise modulo-$2$ reduction $\overbar{M}$ of an integer matrix `M`. -/
@[expose, nolint defsWithUnderscore] def modTwoMatrix (M : Matrix m n ℤ) : Matrix m n (ZMod 2) :=
  M.map (Int.castRingHom (ZMod 2))

theorem modTwoMatrix_def (M : Matrix m n ℤ) :
    modTwoMatrix M = M.map (Int.castRingHom (ZMod 2)) := rfl

@[simp, grind =]
theorem modTwoMatrix_apply (M : Matrix m n ℤ) (i : m) (j : n) :
    modTwoMatrix M i j = (M i j : ZMod 2) := rfl

@[simp]
theorem modTwoMatrix_zero : modTwoMatrix (0 : Matrix m n ℤ) = 0 := by
  ext; simp

@[simp]
theorem modTwoMatrix_one [DecidableEq n] : modTwoMatrix (1 : Matrix n n ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem modTwoMatrix_add (A B : Matrix m n ℤ) :
    modTwoMatrix (A + B) = modTwoMatrix A + modTwoMatrix B := by
  ext; simp

@[simp]
theorem modTwoMatrix_neg (A : Matrix m n ℤ) :
    modTwoMatrix (-A) = modTwoMatrix A := by
  ext i j
  simp only [modTwoMatrix_apply, Matrix.neg_apply, Int.cast_neg]
  exact CharTwo.neg_eq _

@[simp]
theorem modTwoMatrix_sub (A B : Matrix m n ℤ) :
    modTwoMatrix (A - B) = modTwoMatrix A + modTwoMatrix B := by
  rw [sub_eq_add_neg, modTwoMatrix_add, modTwoMatrix_neg]

@[simp]
theorem modTwoMatrix_smul (k : ℤ) (A : Matrix m n ℤ) :
    modTwoMatrix (k • A) = (k : ZMod 2) • modTwoMatrix A := by
  ext; simp

@[simp]
theorem modTwoMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    modTwoMatrix (G.adjMatrix ℤ) = G.adjMatrix (ZMod 2) := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]

@[simp]
theorem modTwoMatrix_degMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    modTwoMatrix (G.degMatrix ℤ) = G.degMatrix (ZMod 2) := by
  ext u v; by_cases h : u = v <;> simp [SimpleGraph.degMatrix, h]

/-- Entrywise cast of an integer matrix `M` to a real matrix. -/
@[expose, nolint defsWithUnderscore] def realCastMatrix (M : Matrix m n ℤ) : Matrix m n ℝ :=
  M.map (Int.castRingHom ℝ)

theorem realCastMatrix_def (M : Matrix m n ℤ) :
    realCastMatrix M = M.map (Int.castRingHom ℝ) := rfl

@[simp, grind =]
theorem realCastMatrix_apply (M : Matrix m n ℤ) (i : m) (j : n) :
    realCastMatrix M i j = (M i j : ℝ) := rfl

@[simp]
theorem realCastMatrix_zero : realCastMatrix (0 : Matrix m n ℤ) = 0 := by
  ext; simp

@[simp]
theorem realCastMatrix_one [DecidableEq n] : realCastMatrix (1 : Matrix n n ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem realCastMatrix_add (A B : Matrix m n ℤ) :
    realCastMatrix (A + B) = realCastMatrix A + realCastMatrix B := by
  ext; simp

@[simp]
theorem realCastMatrix_sub (A B : Matrix m n ℤ) :
    realCastMatrix (A - B) = realCastMatrix A - realCastMatrix B := by
  ext; simp

@[simp]
theorem realCastMatrix_smul (k : ℤ) (A : Matrix m n ℤ) :
    realCastMatrix (k • A) = (k : ℝ) • realCastMatrix A := by
  ext; simp

theorem isSymm_realCastMatrix {M : Matrix V V ℤ} (hM : M.IsSymm) :
    (realCastMatrix M).IsSymm := by
  ext i j
  simpa [Matrix.transpose_apply] using congrArg (Int.cast (R := ℝ)) (congrFun (congrFun hM i) j)

@[simp]
theorem realCastMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    realCastMatrix (G.adjMatrix ℤ) = G.adjMatrix ℝ := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]

@[simp]
theorem realCastMatrix_degMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    realCastMatrix (G.degMatrix ℤ) = G.degMatrix ℝ := by
  ext u v; by_cases h : u = v <;> simp [SimpleGraph.degMatrix, h]

@[simp]
theorem realCastMatrix_lapMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    realCastMatrix (G.lapMatrix ℤ) = G.lapMatrix ℝ := by
  simp [SimpleGraph.lapMatrix]

@[simp]
theorem realCastMatrix_signlessLapMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    realCastMatrix (G.signlessLapMatrix ℤ) = G.signlessLapMatrix ℝ := by
  simp [SimpleGraph.signlessLapMatrix_def]

/-- Binary ($2$-)nullity $\text{2-}\eta_B = \dim_{\mathbb{F}_2} \ker(B)$ of a matrix over
`ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoNullity (B : Matrix m n (ZMod 2)) [Fintype n] : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin)

theorem twoNullity_def (B : Matrix m n (ZMod 2)) [Fintype n] :
    twoNullity B = Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := rfl

/-- Binary ($2$-)rank $\text{2-}r_B = \mathrm{rank}_{\mathbb{F}_2}(B)$ of a matrix over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoRank (B : Matrix m n (ZMod 2)) [Fintype n] : ℕ :=
  B.rank

theorem twoRank_def (B : Matrix m n (ZMod 2)) [Fintype n] :
    twoRank B = B.rank := rfl

/-- Binary rank-nullity identity $\text{2-}r_B + \text{2-}\eta_B = |n|$. -/
theorem twoRank_add_twoNullity (B : Matrix m n (ZMod 2)) [Fintype n] :
    twoRank B + twoNullity B = Fintype.card n := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h

/-- The $\mathbb{F}_2$-rank of the modulo-$2$ reduction $\overbar{M}$ of an integer matrix is at
most the $\mathbb{R}$-rank of $M$: $\text{2-}r_{\overbar{M}} \le r_M$. -/
theorem twoRank_modTwoMatrix_le_realRank (M : Matrix m n ℤ) [Finite m] [Fintype n] :
    twoRank (modTwoMatrix M) ≤ realRank (realCastMatrix M) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [twoRank_def, realRank_def]
  set k := (modTwoMatrix M).rank
  obtain ⟨r, c, hdet2⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := modTwoMatrix M) (p := k)).mp le_rfl
  have hmap2 : (modTwoMatrix M).submatrix r c =
      (RingHom.mapMatrix (Int.castRingHom (ZMod 2))) (M.submatrix r c) := by
    ext i j; rfl
  have hdetZ : (M.submatrix r c).det ≠ 0 := by
    intro h0
    apply hdet2
    rw [hmap2, ← RingHom.map_det, h0, map_zero]
  have hmapR : (realCastMatrix M).submatrix r c =
      (RingHom.mapMatrix (Int.castRingHom ℝ)) (M.submatrix r c) := by
    ext i j; rfl
  have hdetR : ((realCastMatrix M).submatrix r c).det ≠ 0 := by
    rw [hmapR, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hdetR⟩

/-- The real nullity of an integer matrix is bounded above by the $2$-nullity of its modulo-$2$
reduction: $\eta_M \le \text{2-}\eta_{\overbar{M}}$. -/
theorem realNullity_le_twoNullity_modTwoMatrix (M : Matrix m n ℤ) [Finite m] [Fintype n] :
    realNullity (realCastMatrix M) ≤ twoNullity (modTwoMatrix M) := by
  have h1 := realRank_add_realNullity (realCastMatrix M)
  have h2 := twoRank_add_twoNullity (modTwoMatrix M)
  have hr := twoRank_modTwoMatrix_le_realRank M
  omega

private lemma zmodTwo_intCast_eq_zero_of_even {k : ℤ} (hk : Even k) : (k : ZMod 2) = 0 := by
  rcases hk with ⟨q, rfl⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc ((q + q : ℤ) : ZMod 2)
      = (q : ZMod 2) + (q : ZMod 2) := Int.cast_add q q
    _ = 0 := CharTwo.add_self_eq_zero _

private lemma zmodTwo_intCast_eq_one_of_odd {k : ℤ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  rcases hk with ⟨q, rfl⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  push_cast
  simp [h2]

/-- For any symmetric integer matrix `M` and even integer `k`, the multiplicity of `k` as a real
eigenvalue of `M` is at most $\text{2-}\eta_{\overbar{M}}$. -/
theorem eigMultiplicity_le_twoNullity_of_even [Fintype V] [DecidableEq V]
    {M : Matrix V V ℤ} (hM : M.IsSymm) {k : ℤ} (hk : Even k) :
    eigMultiplicity (realCastMatrix M) (k : ℝ) ≤ twoNullity (modTwoMatrix M) := by
  rw [eigMultiplicity_eq_realNullity_of_isSymm (isSymm_realCastMatrix hM)]
  have hcast : realCastMatrix M - (k : ℝ) • (1 : Matrix V V ℝ) = realCastMatrix (M - k • 1) := by
    rw [realCastMatrix_sub, realCastMatrix_smul, realCastMatrix_one]
  have hmod : modTwoMatrix (M - k • (1 : Matrix V V ℤ)) = modTwoMatrix M := by
    rw [modTwoMatrix_sub, modTwoMatrix_smul, modTwoMatrix_one,
      zmodTwo_intCast_eq_zero_of_even hk, zero_smul, add_zero]
  rw [hcast, ← hmod]
  exact realNullity_le_twoNullity_modTwoMatrix (M - k • 1)

/-- For any symmetric integer matrix `M` and odd integer `k`, the multiplicity of `k` as a real
eigenvalue of `M` is at most $\text{2-}\eta_{\overbar{M} + I}$. -/
theorem eigMultiplicity_le_twoNullity_add_one_of_odd [Fintype V] [DecidableEq V]
    {M : Matrix V V ℤ} (hM : M.IsSymm) {k : ℤ} (hk : Odd k) :
    eigMultiplicity (realCastMatrix M) (k : ℝ) ≤ twoNullity (modTwoMatrix M + 1) := by
  rw [eigMultiplicity_eq_realNullity_of_isSymm (isSymm_realCastMatrix hM)]
  have hcast : realCastMatrix M - (k : ℝ) • (1 : Matrix V V ℝ) = realCastMatrix (M - k • 1) := by
    rw [realCastMatrix_sub, realCastMatrix_smul, realCastMatrix_one]
  have hmod : modTwoMatrix (M - k • (1 : Matrix V V ℤ)) = modTwoMatrix M + 1 := by
    rw [modTwoMatrix_sub, modTwoMatrix_smul, modTwoMatrix_one,
      zmodTwo_intCast_eq_one_of_odd hk, one_smul]
  rw [hcast, ← hmod]
  exact realNullity_le_twoNullity_modTwoMatrix (M - k • 1)

/-- For an integer matrix `M` whose real cast is a graph matrix of `G`, the multiplicity of any
even integer eigenvalue `k` is at most $\text{2-}\eta_{\overbar{M}}$. -/
theorem IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {M : Matrix V V ℤ}
    (hM : IsGraphMatrix G (realCastMatrix M)) {k : ℤ} (hk : Even k) :
    eigMultiplicity (realCastMatrix M) (k : ℝ) ≤ twoNullity (modTwoMatrix M) := by
  have hsymm : M.IsSymm := by
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hM.isSymm i) j)
  exact Papers.arxiv_2212_11643.eigMultiplicity_le_twoNullity_of_even hsymm hk

/-- For an integer matrix `M` whose real cast is a graph matrix of `G`, the multiplicity of any
odd integer eigenvalue `k` is at most $\text{2-}\eta_{\overbar{M} + I}$. -/
theorem IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {M : Matrix V V ℤ}
    (hM : IsGraphMatrix G (realCastMatrix M)) {k : ℤ} (hk : Odd k) :
    eigMultiplicity (realCastMatrix M) (k : ℝ) ≤ twoNullity (modTwoMatrix M + 1) := by
  have hsymm : M.IsSymm := by
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hM.isSymm i) j)
  exact Papers.arxiv_2212_11643.eigMultiplicity_le_twoNullity_add_one_of_odd hsymm hk

end GraphMatricesAndNullity

/-! ### 3. Parity Laplacian, Cut Space, Bicycle Space, and Proposition 1.2 -/

section ParityLaplacianAndBicycle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *parity Laplacian matrix* $P(G) = \overbar{L}(G) = \overbar{Q}(G)$ of a finite simple
graph `G` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def parityLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  G.lapMatrix (ZMod 2)

theorem parityLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    parityLapMatrix G = G.lapMatrix (ZMod 2) := rfl

/-- Over `ZMod 2`, $P(G) = D(G) + A(G)$. -/
theorem parityLapMatrix_eq_degMatrix_add_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    parityLapMatrix G = G.degMatrix (ZMod 2) + G.adjMatrix (ZMod 2) := by
  ext u v
  simp only [parityLapMatrix_def, SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.add_apply,
    sub_eq_add_neg, CharTwo.neg_eq]

/-- $P(G)$ coincides with the modulo-$2$ reduction $\overbar{L}(G)$ of the integer Laplacian. -/
theorem parityLapMatrix_eq_modTwo_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    parityLapMatrix G = modTwoMatrix (G.lapMatrix ℤ) := by
  rw [parityLapMatrix_eq_degMatrix_add_adjMatrix, SimpleGraph.lapMatrix, modTwoMatrix_sub,
    modTwoMatrix_degMatrix, modTwoMatrix_adjMatrix]

/-- $P(G)$ coincides with the modulo-$2$ reduction $\overbar{Q}(G)$ of the integer signless
Laplacian. -/
theorem parityLapMatrix_eq_modTwo_signlessLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    parityLapMatrix G = modTwoMatrix (G.signlessLapMatrix ℤ) := by
  rw [parityLapMatrix_eq_modTwo_lapMatrix, SimpleGraph.lapMatrix,
    SimpleGraph.signlessLapMatrix_def, modTwoMatrix_sub, modTwoMatrix_add]

/-- When `G` is an even graph, $P(G) = A(G)$ over `ZMod 2`. -/
theorem parityLapMatrix_eq_adjMatrix_of_isEvenGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsEvenGraph G) :
    parityLapMatrix G = G.adjMatrix (ZMod 2) := by
  have hdeg : G.degMatrix (ZMod 2) = 0 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, Matrix.zero_apply,
        ZMod.natCast_eq_zero_iff_even]
      exact h u
    · simp [SimpleGraph.degMatrix, huv]
  rw [parityLapMatrix_eq_degMatrix_add_adjMatrix, hdeg, zero_add]

/-- When `G` is an odd graph, $P(G) = A(G) + I$ over `ZMod 2`. -/
theorem parityLapMatrix_eq_adjMatrix_add_one_of_isOddGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsOddGraph G) :
    parityLapMatrix G = G.adjMatrix (ZMod 2) + 1 := by
  have hdeg : G.degMatrix (ZMod 2) = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        ZMod.natCast_eq_one_iff_odd]
      exact h u
    · simp [SimpleGraph.degMatrix, huv]
  rw [parityLapMatrix_eq_degMatrix_add_adjMatrix, hdeg, add_comm]

/-- Binary ($\mathbb{F}_2$) incidence coboundary map $\delta : \mathbb{F}_2^V \to \mathbb{F}_2^E$
sending a vertex function `x` to $e \mapsto \sum_{v \in e} x(v)$. -/
@[expose, nolint defsWithUnderscore] def modTwoCoboundary (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → ZMod 2) →ₗ[ZMod 2] (G.edgeFinset → ZMod 2) where
  toFun x e := ∑ v : V, if v ∈ e.1 then x v else 0
  map_add' x y := by
    ext e
    simp only [Pi.add_apply, apply_ite₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  map_smul' c x := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

theorem modTwoCoboundary_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2) :
    modTwoCoboundary G x = fun e ↦ ∑ v : V, if v ∈ e.1 then x v else 0 := rfl

@[simp, grind =]
theorem modTwoCoboundary_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod 2)
    (e : G.edgeFinset) :
    modTwoCoboundary G x e = ∑ v : V, if v ∈ e.1 then x v else 0 := rfl

/-- On an edge $e = \{u, w\} \in E(G)$, $(\delta x)(e) = x(u) + x(w)$. -/
theorem modTwoCoboundary_apply_mk {G : SimpleGraph V} [DecidableRel G.Adj] (x : V → ZMod 2)
    {u w : V} (huw : G.Adj u w) :
    modTwoCoboundary G x ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr huw⟩ = x u + x w := by
  rw [modTwoCoboundary_apply]
  have hsub : ∀ v : V,
      (if v ∈ s(u, w) then x v else 0) =
        (if v = u then x u else 0) + (if v = w then x w else 0) := by
    intro v
    simp only [Sym2.mem_iff]
    by_cases hvu : v = u <;> by_cases hvw : v = w
    · exfalso; exact huw.ne (hvu.symm.trans hvw)
    · subst hvu; simp [hvw]
    · subst hvw; simp [hvu]
    · simp [hvu, hvw]
  simp_rw [hsub]
  simp [Finset.sum_add_distrib]

/-- The binary *cut space* $\mathrm{Cut}(G) = \mathrm{im}(\delta) \le \mathbb{F}_2^{E(G)}$ of a
finite simple graph `G`. -/
@[expose, nolint defsWithUnderscore] def cutSpace (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (G.edgeFinset → ZMod 2) :=
  LinearMap.range (modTwoCoboundary G)

theorem cutSpace_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutSpace G = LinearMap.range (modTwoCoboundary G) := rfl

@[simp, grind =]
theorem mem_cutSpace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.edgeFinset → ZMod 2) :
    f ∈ cutSpace G ↔ f ∈ LinearMap.range (modTwoCoboundary G) := Iff.rfl

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit vertex-subset cut characterization: an edge vector `f` belongs to `cutSpace G`
($= \mathrm{im}(\delta)$) if and only if `f` is the indicator of the edge cut
$\{u w \in E(G) \mid u \in S, w \notin S\}$ for some subset $S \subseteq V$. -/
theorem mem_range_modTwoCoboundary_iff_exists_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.edgeFinset → ZMod 2) :
    f ∈ LinearMap.range (modTwoCoboundary G) ↔
      ∃ S : Finset V, ∀ (u w : V) (huw : G.Adj u w),
        f ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr huw⟩ =
          if (u ∈ S ∧ w ∉ S) ∨ (u ∉ S ∧ w ∈ S) then 1 else 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Finset.univ.filter fun v : V ↦ x v = 1, fun u w huw ↦ ?_⟩
    rw [modTwoCoboundary_apply_mk x huw]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmodTwo_eq_zero_or_one (x u) with hu | hu <;>
      rcases zmodTwo_eq_zero_or_one (x w) with hw | hw <;>
      rw [hu, hw] <;> decide
  · rintro ⟨S, hS⟩
    refine ⟨fun v ↦ if v ∈ S then 1 else 0, ?_⟩
    ext ⟨e, he⟩
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u w =>
      have huw : G.Adj u w := he'
      rw [modTwoCoboundary_apply_mk _ huw, hS u w huw]
      by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
        simp only [hu, hw, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_self,
          and_false, false_and, or_self, or_false, false_or, zero_add, add_zero]
      exact CharTwo.add_self_eq_zero 1

/-- Adjointness of `modTwoBoundary` and `modTwoCoboundary` with respect to the standard
$\mathbb{F}_2$-dot product: $f \cdot (\delta x) = (\partial f) \cdot x$. -/
theorem dotProduct_modTwoCoboundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.edgeFinset → ZMod 2) (x : V → ZMod 2) :
    f ⬝ᵥ modTwoCoboundary G x = G.modTwoBoundary f ⬝ᵥ x := by
  simp only [dotProduct, modTwoCoboundary_apply, SimpleGraph.modTwoBoundary_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

private lemma dotProduct_nondegenerate_zmodTwo {α : Type*} [Fintype α] [DecidableEq α]
    {W : Submodule (ZMod 2) (α → ZMod 2)} (v : α → ZMod 2) :
    (∀ w ∈ W, v ⬝ᵥ w = 0) ↔ v ∈ LinearMap.ker (W.subtype.dualMap ∘ₗ
      (dotProductEquiv (ZMod 2) α).toLinearMap) := by
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  rw [LinearMap.ext_iff]
  refine ⟨fun h ⟨w, hw⟩ ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa [dotProductEquiv, dotProduct_comm] using h w hw
  · simpa [dotProductEquiv, dotProduct_comm] using h ⟨w, hw⟩

/-- `G.cycleSpace` is the exact orthogonal complement of `cutSpace G` under `dotProduct`:
$f \in \mathrm{Cycle}(G) \iff \forall g \in \mathrm{Cut}(G),\; f \cdot g = 0$. -/
theorem mem_cycleSpace_iff_forall_mem_cutSpace_dotProduct_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : G.edgeFinset → ZMod 2) :
    f ∈ G.cycleSpace ↔ ∀ g ∈ cutSpace G, f ⬝ᵥ g = 0 := by
  rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
  constructor
  · rintro hf _ ⟨x, rfl⟩
    rw [dotProduct_modTwoCoboundary, hf, zero_dotProduct]
  · intro h
    ext v
    have hv := h (modTwoCoboundary G (Pi.single v 1)) ⟨Pi.single v 1, rfl⟩
    rw [dotProduct_modTwoCoboundary, dotProduct_single_one] at hv
    exact hv

/-- The kernel of `modTwoCoboundary G` consists of functions constant on connected components and
has dimension $\mathrm{c}(G) = \mathrm{Nat.card}\; G.\mathrm{ConnectedComponent}$. -/
theorem finrank_ker_modTwoCoboundary (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank (ZMod 2) (LinearMap.ker (modTwoCoboundary G)) =
      Nat.card G.ConnectedComponent := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker_cob : LinearMap.ker (modTwoCoboundary G) =
      LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) G.connectedComponentMk) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hconst : ∀ {u w : V}, G.Reachable u w → x u = x w := by
        rintro u w ⟨p⟩
        induction p with
        | nil => rfl
        | @cons a b c hab q ih =>
          have he := congrFun hx ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
          rw [modTwoCoboundary_apply_mk x hab, Pi.zero_apply,
            CharTwo.add_eq_zero] at he
          exact he.trans ih
      refine ⟨fun C ↦ Quot.liftOn C x fun _ _ h ↦ hconst h, ?_⟩
      ext v; rfl
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨e, he⟩
      have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u w =>
        have huw : G.Adj u w := he'
        rw [modTwoCoboundary_apply_mk _ huw, Pi.zero_apply]
        have hmk : G.connectedComponentMk u = G.connectedComponentMk w :=
          SimpleGraph.ConnectedComponent.sound huw.reachable
        change y (G.connectedComponentMk u) + y (G.connectedComponentMk w) = 0
        rw [hmk]
        exact CharTwo.add_self_eq_zero _
  have hinj_mk : Function.Injective
      (LinearMap.funLeft (ZMod 2) (ZMod 2) G.connectedComponentMk) := by
    intro y₁ y₂ h
    ext C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact congrFun h v
  rw [hker_cob, LinearMap.finrank_range_of_inj hinj_mk,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- `cutSpace G` is the exact orthogonal complement of `G.cycleSpace` under `dotProduct`:
$g \in \mathrm{Cut}(G) \iff \forall f \in \mathrm{Cycle}(G),\; g \cdot f = 0$. -/
theorem mem_cutSpace_iff_forall_mem_cycleSpace_dotProduct_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G.edgeFinset → ZMod 2) :
    g ∈ cutSpace G ↔ ∀ f ∈ G.cycleSpace, g ⬝ᵥ f = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set φ := G.cycleSpace.subtype.dualMap ∘ₗ (dotProductEquiv (ZMod 2) G.edgeFinset).toLinearMap
  set orth : Submodule (ZMod 2) (G.edgeFinset → ZMod 2) := LinearMap.ker φ
  suffices hEq : cutSpace G = orth by
    rw [hEq]
    exact (dotProduct_nondegenerate_zmodTwo g).symm
  have hle : cutSpace G ≤ orth := by
    intro x hx
    exact (dotProduct_nondegenerate_zmodTwo x).mp fun f hf ↦ by
      rw [dotProduct_comm]
      exact (mem_cycleSpace_iff_forall_mem_cutSpace_dotProduct_eq_zero G f).mp hf x hx
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hsurj : Function.Surjective φ :=
    (LinearMap.dualMap_surjective_of_injective (Submodule.injective_subtype G.cycleSpace)).comp
      (dotProductEquiv (ZMod 2) G.edgeFinset).surjective
  have hrn : Module.finrank (ZMod 2) (LinearMap.range φ) + Module.finrank (ZMod 2) orth =
      Module.finrank (ZMod 2) (G.edgeFinset → ZMod 2) :=
    LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, SimpleGraph.finrank_cycleSpace] at hrn
  have hrn_cob : Module.finrank (ZMod 2) (cutSpace G) +
      Module.finrank (ZMod 2) (LinearMap.ker (modTwoCoboundary G)) =
      Module.finrank (ZMod 2) (V → ZMod 2) :=
    LinearMap.finrank_range_add_finrank_ker (modTwoCoboundary G)
  rw [Module.finrank_fintype_fun_eq_card, finrank_ker_modTwoCoboundary] at hrn_cob
  have hcyc := G.cyclomaticNumber_add_card_verts
  omega

/-- The *bicycle space* $\mathrm{Bicycle}(G) = \mathrm{Cycle}(G) \cap \mathrm{Cut}(G)$ of a finite
simple graph `G`. -/
@[expose, nolint defsWithUnderscore] def bicycleSpace (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (G.edgeFinset → ZMod 2) :=
  G.cycleSpace ⊓ cutSpace G

theorem bicycleSpace_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    bicycleSpace G = G.cycleSpace ⊓ cutSpace G := rfl

@[simp, grind =]
theorem mem_bicycleSpace_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.edgeFinset → ZMod 2) :
    f ∈ bicycleSpace G ↔ f ∈ G.cycleSpace ∧ f ∈ cutSpace G :=
  Submodule.mem_inf

/-- Dimension $\beta(G) = \dim_{\mathbb{F}_2} \mathrm{Bicycle}(G)$ of the bicycle space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bicycleDim (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Module.finrank (ZMod 2) (bicycleSpace G)

theorem bicycleDim_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    bicycleDim G = Module.finrank (ZMod 2) (bicycleSpace G) := rfl

/-- Since $\mathrm{Bicycle}(G) \le \mathrm{Cycle}(G)$, $\beta(G) \le \theta(G)$. -/
theorem bicycleDim_le_cyclomaticNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    bicycleDim G ≤ G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [bicycleDim_def, ← G.finrank_cycleSpace]
  exact Submodule.finrank_mono inf_le_left

omit [DecidableEq V] in
/-- Circuit-rank integer formula $\theta(G) = \mathrm{e}(G) - \mathrm{v}(G) + \mathrm{c}(G)$. -/
theorem cyclomaticNumber_intCast_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cyclomaticNumber : ℤ) =
      (G.edgeFinset.card : ℤ) - Fintype.card V + Nat.card G.ConnectedComponent := by
  have h := G.cyclomaticNumber_add_card_verts
  omega

/-- Factorization of the parity Laplacian over $\mathbb{F}_2$:
$P(G) = \partial \circ \delta$ as linear maps $(V \to \mathbb{F}_2) \to (V \to \mathbb{F}_2)$. -/
theorem parityLapMatrix_mulVecLin_eq_modTwoBoundary_comp_modTwoCoboundary (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (parityLapMatrix G).mulVecLin = G.modTwoBoundary.comp (modTwoCoboundary G) := by
  apply LinearMap.ext
  intro x
  ext v
  simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, parityLapMatrix_def,
    SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.modTwoBoundary_apply]
  have hinc : ∀ e : G.edgeFinset,
      (if v ∈ e.1 then modTwoCoboundary G x e else 0) =
      ∑ u ∈ G.neighborFinset v,
        if e.1 = s(v, u) then (x v - x u) else 0 := by
    rintro ⟨e, he⟩
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he'
      by_cases hv : v ∈ s(a, b)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim, modTwoCoboundary_apply_mk x hab]
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rw [Finset.sum_eq_single b]
          · simp [CharTwo.sub_eq_add]
          · intro u _ hub
            have hne : s(v, b) ≠ s(v, u) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hbv⟩
              · exact hub rfl
              · exact hab.ne hbv.symm
            simp [hne]
          · intro hb
            exact absurd ((G.mem_neighborFinset v b).mpr hab) hb
        · rw [Finset.sum_eq_single a]
          · rw [ite_eq_left_iff.mpr fun h ↦ (h (Sym2.eq_swap (a := a) (b := v))).elim,
              CharTwo.sub_eq_add, add_comm]
          · intro u _ hua
            have hne : s(a, v) ≠ s(v, u) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨hav, _⟩ | ⟨rfl, _⟩
              · exact hab.ne hav
              · exact hua rfl
            simp [hne]
          · intro ha
            exact absurd ((G.mem_neighborFinset v a).mpr hab.symm) ha
      · rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hne : s(a, b) ≠ s(v, u) := fun hEq ↦ hv (hEq ▸ Sym2.mem_mk_left v u)
        simp [hne]
  simp_rw [hinc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  rw [Finset.sum_eq_single ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr huv⟩]
  · simp
  · intro e _ hne
    have hne' : e.1 ≠ s(v, u) := fun h ↦ hne (Subtype.ext h)
    simp [hne']
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact $2$-nullity formula for the parity Laplacian:
$\text{2-}\eta_{P}(G) = \beta(G) + \mathrm{c}(G)$. -/
theorem twoNullity_parityLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    twoNullity (parityLapMatrix G) = bicycleDim G + Nat.card G.ConnectedComponent := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac := parityLapMatrix_mulVecLin_eq_modTwoBoundary_comp_modTwoCoboundary G
  let φ : LinearMap.ker (parityLapMatrix G).mulVecLin →ₗ[ZMod 2] bicycleSpace G :=
    (modTwoCoboundary G).restrict (p := LinearMap.ker (parityLapMatrix G).mulVecLin)
      (q := bicycleSpace G) fun x hx ↦ by
        rw [LinearMap.mem_ker, hfac, LinearMap.comp_apply] at hx
        exact ⟨hx, ⟨x, rfl⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy_cyc, ⟨x, rfl⟩⟩
    have hx_ker : x ∈ LinearMap.ker (parityLapMatrix G).mulVecLin := by
      rw [LinearMap.mem_ker, hfac, LinearMap.comp_apply]
      exact hy_cyc
    exact ⟨⟨x, hx_ker⟩, rfl⟩
  have hker : Module.finrank (ZMod 2) (LinearMap.ker φ) =
      Module.finrank (ZMod 2) (LinearMap.ker (modTwoCoboundary G)) := by
    have hle : LinearMap.ker (modTwoCoboundary G) ≤
        LinearMap.ker (parityLapMatrix G).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hfac, LinearMap.comp_apply, hx, map_zero]
    let ψ : LinearMap.ker φ ≃ₗ[ZMod 2] LinearMap.ker (modTwoCoboundary G) :=
      { toFun := fun z ↦ ⟨z.1.1, by
          have hz := LinearMap.mem_ker.mp z.2
          exact congrArg Subtype.val hz⟩
        invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, by
          rw [LinearMap.mem_ker]
          exact Subtype.ext x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact LinearEquiv.finrank_eq ψ
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, finrank_ker_modTwoCoboundary,
    ← bicycleDim_def, ← twoNullity_def] at hrn
  exact hrn.symm

/-- Circuit-rank upper bound on the $2$-nullity of the parity Laplacian:
$\text{2-}\eta_{P}(G) \le \theta(G) + \mathrm{c}(G)$. -/
theorem twoNullity_parityLapMatrix_le_cyclomaticNumber_add_comp (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    twoNullity (parityLapMatrix G) ≤ G.cyclomaticNumber + Nat.card G.ConnectedComponent := by
  rw [twoNullity_parityLapMatrix]
  exact Nat.add_le_add_right (bicycleDim_le_cyclomaticNumber G) _

/-- For an even graph `G`, $\text{2-}\eta_{A}(G) = \beta(G) + \mathrm{c}(G)$. -/
theorem twoNullity_adjMatrix_eq_of_isEvenGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsEvenGraph G) :
    twoNullity (G.adjMatrix (ZMod 2)) = bicycleDim G + Nat.card G.ConnectedComponent := by
  rw [← parityLapMatrix_eq_adjMatrix_of_isEvenGraph h, twoNullity_parityLapMatrix]

omit [DecidableEq V] in
/-- For an even graph `G`, $\text{2-}\eta_{A}(G) \le \theta(G) + \mathrm{c}(G)$. -/
theorem twoNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsEvenGraph G) :
    twoNullity (G.adjMatrix (ZMod 2)) ≤ G.cyclomaticNumber + Nat.card G.ConnectedComponent := by
  classical
  rw [twoNullity_adjMatrix_eq_of_isEvenGraph h]
  exact Nat.add_le_add_right (bicycleDim_le_cyclomaticNumber G) _

omit [DecidableEq V] in
/-- For any even graph `G`, the real adjacency nullity satisfies
$\eta_A(G) \le \theta(G) + \mathrm{c}(G)$. -/
theorem realNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsEvenGraph G) :
    realNullity (G.adjMatrix ℝ) ≤ G.cyclomaticNumber + Nat.card G.ConnectedComponent := by
  calc realNullity (G.adjMatrix ℝ)
      = realNullity (realCastMatrix (G.adjMatrix ℤ)) := by rw [realCastMatrix_adjMatrix]
    _ ≤ twoNullity (modTwoMatrix (G.adjMatrix ℤ)) :=
        realNullity_le_twoNullity_modTwoMatrix (G.adjMatrix ℤ)
    _ = twoNullity (G.adjMatrix (ZMod 2)) := by rw [modTwoMatrix_adjMatrix]
    _ ≤ G.cyclomaticNumber + Nat.card G.ConnectedComponent :=
        twoNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph h

end ParityLaplacianAndBicycle

/-! ### 4. Disjoint Odd Cycles $\tau(G)$, Lemma 1.3, Theorem 1.4, and Remark 1.5 -/

section DisjointOddCycles

variable {V : Type*}

/-- A finite collection `T` of unoriented simple cycles of `G` is a *set of disjoint odd cycles*
if every cycle in `T` has odd length and distinct cycles in `T` have pairwise disjoint edge sets. -/
@[expose, nolint defsWithUnderscore]
def IsDisjointOddCycleSet (G : SimpleGraph V) (T : Finset (SimpleGraph.SimpleCycle G)) : Prop :=
  (∀ γ ∈ T, Odd γ.length) ∧
    (T : Set (SimpleGraph.SimpleCycle G)).PairwiseDisjoint SimpleGraph.SimpleCycle.edges

theorem isDisjointOddCycleSet_def (G : SimpleGraph V)
    (T : Finset (SimpleGraph.SimpleCycle G)) :
    IsDisjointOddCycleSet G T =
      ((∀ γ ∈ T, Odd γ.length) ∧
        (T : Set (SimpleGraph.SimpleCycle G)).PairwiseDisjoint
          SimpleGraph.SimpleCycle.edges) := rfl

@[simp, grind =]
theorem isDisjointOddCycleSet_iff (G : SimpleGraph V)
    (T : Finset (SimpleGraph.SimpleCycle G)) :
    IsDisjointOddCycleSet G T ↔
      (∀ γ ∈ T, Odd γ.length) ∧
        (T : Set (SimpleGraph.SimpleCycle G)).PairwiseDisjoint
          SimpleGraph.SimpleCycle.edges := Iff.rfl

theorem isDisjointOddCycleSet_empty (G : SimpleGraph V) :
    IsDisjointOddCycleSet G ∅ := by
  simp [IsDisjointOddCycleSet]

/-- Maximum cardinality $\tau(G)$ of a set of pairwise edge-disjoint odd simple cycles in `G`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxDisjointOddCycles (G : SimpleGraph V) [Fintype V] : ℕ := by
  classical exact (G.allSimpleCycles.powerset.filter (IsDisjointOddCycleSet G)).sup Finset.card

theorem maxDisjointOddCycles_def (G : SimpleGraph V) [Fintype V] :
    maxDisjointOddCycles G = (by
      classical
      exact (G.allSimpleCycles.powerset.filter (IsDisjointOddCycleSet G)).sup Finset.card) := rfl

/-- Any finite set of pairwise edge-disjoint odd simple cycles in `G` has cardinality at most
`maxDisjointOddCycles G`. -/
theorem card_le_maxDisjointOddCycles_of_isDisjointOddCycleSet {G : SimpleGraph V} [Fintype V]
    {T : Finset (SimpleGraph.SimpleCycle G)} (hT : IsDisjointOddCycleSet G T) :
    T.card ≤ maxDisjointOddCycles G := by
  classical
  rw [maxDisjointOddCycles_def]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun γ _ ↦ G.mem_allSimpleCycles γ, hT⟩

/-- There exists a set `T` of pairwise edge-disjoint odd simple cycles attaining
$|T| = \tau(G)$. -/
theorem exists_isDisjointOddCycleSet_card_eq (G : SimpleGraph V) [Fintype V] :
    ∃ T : Finset (SimpleGraph.SimpleCycle G),
      IsDisjointOddCycleSet G T ∧ T.card = maxDisjointOddCycles G := by
  classical
  let P := G.allSimpleCycles.powerset.filter (IsDisjointOddCycleSet G)
  have hne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    isDisjointOddCycleSet_empty G⟩⟩
  obtain ⟨T, hTP, hmax⟩ := Finset.exists_mem_eq_sup P hne Finset.card
  rw [maxDisjointOddCycles_def]
  exact ⟨T, (Finset.mem_filter.mp hTP).2, hmax.symm⟩

section WithDecidable

variable [Fintype V] [DecidableEq V]

private lemma dotProduct_toCycleSpace_of_mem_disjointOddCycleSet {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset (SimpleGraph.SimpleCycle G)}
    (hT : IsDisjointOddCycleSet G T) {γ₁ γ₂ : SimpleGraph.SimpleCycle G}
    (h₁ : γ₁ ∈ T) (h₂ : γ₂ ∈ T) :
    (γ₁.toCycleSpace : G.edgeFinset → ZMod 2) ⬝ᵥ
      (γ₂.toCycleSpace : G.edgeFinset → ZMod 2) = if γ₁ = γ₂ then 1 else 0 := by
  by_cases hEq : γ₁ = γ₂
  · subst hEq
    simp only [↓reduceIte, dotProduct, SimpleGraph.SimpleCycle.toCycleSpace_apply]
    have hsq : ∀ e : G.edgeFinset,
        (if e.1 ∈ γ₁.edges then (1 : ZMod 2) else 0) *
          (if e.1 ∈ γ₁.edges then (1 : ZMod 2) else 0) =
          (γ₁.toCycleSpace : G.edgeFinset → ZMod 2) e := by
      intro e
      rw [SimpleGraph.SimpleCycle.toCycleSpace_apply]
      split_ifs <;> simp
    simp_rw [hsq]
    rw [← G.cycleSpaceParity_apply γ₁.toCycleSpace, γ₁.cycleSpaceParity_toCycleSpace,
      ZMod.natCast_eq_one_iff_odd]
    exact hT.1 γ₁ h₁
  · simp only [hEq, ↓reduceIte, dotProduct, SimpleGraph.SimpleCycle.toCycleSpace_apply]
    have hdisj : Disjoint γ₁.edges γ₂.edges := hT.2 h₁ h₂ hEq
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases he₁ : e.1 ∈ γ₁.edges
    · have he₂ : e.1 ∉ γ₂.edges := Finset.disjoint_left.mp hdisj he₁
      simp [he₁, he₂]
    · simp [he₁]

/-- Direct-sum dimension bound inside the cycle space:
$\beta(G) + \tau(G) \le \theta(G)$. -/
theorem bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    bicycleDim G + maxDisjointOddCycles G ≤ G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT, hTcard⟩ := exists_isDisjointOddCycleSet_card_eq G
  let B : Submodule (ZMod 2) G.cycleSpace :=
    (bicycleSpace G).comap G.cycleSpace.subtype
  have hB_dim : Module.finrank (ZMod 2) B = bicycleDim G := by
    have hle_sub : bicycleSpace G ≤ LinearMap.range G.cycleSpace.subtype := by
      rw [Submodule.range_subtype]
      exact inf_le_left
    have hmap : B.map G.cycleSpace.subtype = bicycleSpace G :=
      Submodule.map_comap_eq_self hle_sub
    rw [bicycleDim_def, ← hmap]
    exact (Submodule.equivMapOfInjective G.cycleSpace.subtype
      (Submodule.injective_subtype _) B).finrank_eq
  let v : T → G.cycleSpace := fun γ ↦ γ.1.toCycleSpace
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : (∑ j : T, c j • (v j : G.edgeFinset → ZMod 2)) ⬝ᵥ
        (v i : G.edgeFinset → ZMod 2) = 0 := by
      have hval : ∑ j : T, c j • (v j : G.edgeFinset → ZMod 2) = 0 := by
        simpa using congrArg Subtype.val hc
      rw [hval, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    simp_rw [smul_dotProduct, smul_eq_mul] at hdot
    have hterm : ∀ j : T,
        c j * ((v j : G.edgeFinset → ZMod 2) ⬝ᵥ (v i : G.edgeFinset → ZMod 2)) =
          if j = i then c i else 0 := by
      intro j
      rw [dotProduct_toCycleSpace_of_mem_disjointOddCycleSet hT j.2 i.2]
      by_cases hji : j = i
      · subst hji; simp
      · have hval_ne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
        simp [hji, hval_ne]
    simp_rw [hterm] at hdot
    simpa using hdot
  let S : Submodule (ZMod 2) G.cycleSpace := Submodule.span (ZMod 2) (Set.range v)
  have hS_dim : Module.finrank (ZMod 2) S = maxDisjointOddCycles G := by
    rw [finrank_span_eq_card hv_li, Fintype.card_coe, hTcard]
  have hdisj : B ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxB, hxS⟩
    rw [Submodule.mem_bot]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hxS
    have hcut : ((∑ j : T, c j • v j : G.cycleSpace) : G.edgeFinset → ZMod 2) ∈ cutSpace G :=
      hxB.2
    have hc0 : ∀ i : T, c i = 0 := by
      intro i
      have horth := (mem_cycleSpace_iff_forall_mem_cutSpace_dotProduct_eq_zero G
        (v i : G.edgeFinset → ZMod 2)).mp (v i).2 _ hcut
      rw [dotProduct_comm] at horth
      have hval : ((∑ j : T, c j • v j : G.cycleSpace) : G.edgeFinset → ZMod 2) =
          ∑ j : T, c j • (v j : G.edgeFinset → ZMod 2) := by
        simp
      rw [hval, sum_dotProduct] at horth
      simp_rw [smul_dotProduct, smul_eq_mul] at horth
      have hterm : ∀ j : T,
          c j * ((v j : G.edgeFinset → ZMod 2) ⬝ᵥ (v i : G.edgeFinset → ZMod 2)) =
            if j = i then c i else 0 := by
        intro j
        rw [dotProduct_toCycleSpace_of_mem_disjointOddCycleSet hT j.2 i.2]
        by_cases hji : j = i
        · subst hji; simp
        · have hval_ne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
          simp [hji, hval_ne]
      simp_rw [hterm] at horth
      simpa using horth
    simp [hc0]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq B S
  rw [hdisj, finrank_bot, add_zero, hB_dim, hS_dim] at hsup
  have hle : Module.finrank (ZMod 2) (B ⊔ S : Submodule (ZMod 2) G.cycleSpace) ≤
      Module.finrank (ZMod 2) G.cycleSpace := Submodule.finrank_le _
  rw [G.finrank_cycleSpace] at hle
  omega

omit [DecidableEq V] in
/-- The maximum number of edge-disjoint odd cycles is at most the circuit rank:
$\tau(G) \le \theta(G)$. -/
theorem maxDisjointOddCycles_le_cyclomaticNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDisjointOddCycles G ≤ G.cyclomaticNumber := by
  classical
  have h := bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber G
  omega

/-- Bicycle-space dimension bound: $\beta(G) \le \theta(G) - \tau(G)$. -/
theorem bicycleDim_le_cyclomaticNumber_sub_maxDisjointOddCycles (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    bicycleDim G ≤ G.cyclomaticNumber - maxDisjointOddCycles G := by
  have h := bicycleDim_add_maxDisjointOddCycles_le_cyclomaticNumber G
  omega

/-- Main parity-Laplacian $2$-nullity bound:
$\text{2-}\eta_{P}(G) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem twoNullity_parityLapMatrix_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    twoNullity (parityLapMatrix G) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  rw [twoNullity_parityLapMatrix]
  exact Nat.add_le_add_right (bicycleDim_le_cyclomaticNumber_sub_maxDisjointOddCycles G) _

omit [DecidableEq V] in
/-- For an even graph `G`,
$\text{2-}\eta_{A}(G) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem twoNullity_adjMatrix_le_of_isEvenGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsEvenGraph G) :
    twoNullity (G.adjMatrix (ZMod 2)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  classical
  rw [← parityLapMatrix_eq_adjMatrix_of_isEvenGraph h]
  exact twoNullity_parityLapMatrix_le G

/-- For an odd graph `G`,
$\text{2-}\eta_{A + I}(G) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem twoNullity_adjMatrix_add_one_le_of_isOddGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsOddGraph G) :
    twoNullity (G.adjMatrix (ZMod 2) + 1) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  rw [← parityLapMatrix_eq_adjMatrix_add_one_of_isOddGraph h]
  exact twoNullity_parityLapMatrix_le G

omit [DecidableEq V] in
/-- For any connected even graph `G`, $\eta_A(G) \le \theta(G) + 1$. -/
theorem realNullity_adjMatrix_le_cyclomaticNumber_add_one_of_connected_isEvenGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (heven : IsEvenGraph G) :
    realNullity (G.adjMatrix ℝ) ≤ G.cyclomaticNumber + 1 := by
  have h := realNullity_adjMatrix_le_cyclomaticNumber_add_comp_of_isEvenGraph heven
  rwa [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn] at h

omit [DecidableEq V] in
/-- For any connected even graph `G` satisfying $\theta(G) = \tau(G)$, the real adjacency nullity
satisfies $\eta_A(G) \le 1$. -/
theorem realNullity_adjMatrix_le_one_of_connected_isEvenGraph_cyclomaticNumber_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (heven : IsEvenGraph G)
    (hτ : G.cyclomaticNumber = maxDisjointOddCycles G) :
    realNullity (G.adjMatrix ℝ) ≤ 1 := by
  calc realNullity (G.adjMatrix ℝ)
      = realNullity (realCastMatrix (G.adjMatrix ℤ)) := by rw [realCastMatrix_adjMatrix]
    _ ≤ twoNullity (modTwoMatrix (G.adjMatrix ℤ)) :=
        realNullity_le_twoNullity_modTwoMatrix (G.adjMatrix ℤ)
    _ = twoNullity (G.adjMatrix (ZMod 2)) := by rw [modTwoMatrix_adjMatrix]
    _ ≤ G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent :=
        twoNullity_adjMatrix_le_of_isEvenGraph heven
    _ = 1 := by
        rw [hτ, Nat.sub_self, zero_add, SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]

end WithDecidable

end DisjointOddCycles

end Papers.arxiv_2212_11643
