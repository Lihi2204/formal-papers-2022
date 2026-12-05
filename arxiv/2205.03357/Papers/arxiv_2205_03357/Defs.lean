module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Core Definitions for Resolution of Yan's Conjecture (`arXiv:2205.03357`)

Paper-scoped definitions, `@[simp]` lemmas, and basic structural API for Stijn Cambie and Matteo
Mazzamurro, *Resolution of Yan's conjecture on entropy of graphs* (`arXiv:2205.03357`,
`ResolutionYanArxiv.tex`), reusing canonical carriers from Mathlib
(`SimpleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.deleteIncidenceSet`), TauCeti
(`SimpleGraph.sum`, `⊕g`), and PaperLib (`SimpleGraph.join`, `SimpleGraph.diamondGraph`).

## Main declarations

- `Papers.arxiv_2205_03357.shiftedMulLog`, `deltaShiftedMulLog`: shifted potential
  `f_c(x) = (x + c) * log (x + c)` and unit backward difference `Δ_c(x) = f_c(x) - f_c(x - 1)`.
- `Papers.arxiv_2205_03357.mergeCompVertices`, `edgeSwap`, `degreeList`: graph surgery
  operations and descending degree sequence.
- `Papers.arxiv_2205_03357.firstDegreeEntropy`, `shiftedDegreeLogSum`, `degreeLogSum`: first
  degree-based graph entropy `I(G)`, shifted degree log-sum `h_c(G)`, and unshifted `h(G)`.
- `Papers.arxiv_2205_03357.extremalH1Val`, `extremalHCVal`, `IsExtremalC1`, `IsExtremalCGe2`:
  extremal values and structural characterizations for `c = 1` (using the repaired exception set
  `{3, 5, 6}`) and `c ≥ 2`.
- `Papers.arxiv_2205_03357.lhsBound`, `rhsBound`, `llBound`, `rlBound`: Section 4 and Appendix B
  comparison expressions.
- `Papers.arxiv_2205_03357.extremalEntropyVal`, `IsExtremalEntropyDegreeList`,
  `yanExtremalStarGraph`, `yanExtremalK3Graph`, `yanExtremalDiamondGraph`, `yanExtremalK4Graph`:
  minimum entropy value, extremal degree sequences, and canonical Table 1 graph constructors.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

section PotentialDefs

/-- The shifted entropy potential `f_c(x) = (x + c) * Real.log (x + c)`. -/
@[expose]
noncomputable def shiftedMulLog (c x : ℝ) : ℝ := (x + c) * Real.log (x + c)

/-- Definitional unfolding of `shiftedMulLog`. -/
theorem shiftedMulLog_def (c x : ℝ) :
    shiftedMulLog c x = (x + c) * Real.log (x + c) := rfl

@[simp]
theorem shiftedMulLog_zero_left (x : ℝ) : shiftedMulLog 0 x = x * Real.log x := by
  simp [shiftedMulLog_def]

@[simp]
theorem shiftedMulLog_zero_right (c : ℝ) : shiftedMulLog c 0 = c * Real.log c := by
  simp [shiftedMulLog_def]

/-- Evaluation of `shiftedMulLog 1 0`. -/
theorem shiftedMulLog_one_zero : shiftedMulLog 1 0 = 0 := by
  simp [shiftedMulLog_def]

/-- The unit backward difference `Δ_c(x) = shiftedMulLog c x - shiftedMulLog c (x - 1)`. -/
@[expose]
noncomputable def deltaShiftedMulLog (c x : ℝ) : ℝ :=
  shiftedMulLog c x - shiftedMulLog c (x - 1)

/-- Definitional unfolding of `deltaShiftedMulLog`. -/
theorem deltaShiftedMulLog_def (c x : ℝ) :
    deltaShiftedMulLog c x = shiftedMulLog c x - shiftedMulLog c (x - 1) := rfl

end PotentialDefs

section GraphOperationDefs

variable {V : Type*}

/-- Merge the neighbors of `v` onto `u` while isolating `v`, deleting self-loops if any. -/
@[expose]
def mergeCompVertices (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ≠ v ∧ y ≠ v) ∧
    (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ⟨h.2.1.2, h.2.1.1⟩, ?_⟩
    rcases h.2.2 with hxy | h1 | h2
    · exact Or.inl hxy.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `mergeCompVertices`. -/
theorem mergeCompVertices_def (G : SimpleGraph V) (u v : V) :
    (mergeCompVertices G u v).Adj = fun x y ↦ x ≠ y ∧ (x ≠ v ∧ y ≠ v) ∧
      (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x)) := rfl

@[simp, grind =]
theorem mergeCompVertices_adj (G : SimpleGraph V) (u v x y : V) :
    (mergeCompVertices G u v).Adj x y ↔ x ≠ y ∧ (x ≠ v ∧ y ≠ v) ∧
      (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x)) := Iff.rfl

/-- Decidable adjacency instance for `mergeCompVertices`. -/
instance instDecidableRelMergeCompVerticesAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : DecidableRel (mergeCompVertices G u v).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ (x ≠ v ∧ y ≠ v) ∧ (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x)))
    (mergeCompVertices_adj G u v x y).symm

/-- Single-edge swap on `G`: delete the edge `s(x, w)` and add the edge `s(u, w)`. -/
@[expose]
def edgeSwap (G : SimpleGraph V) (u x w : V) : SimpleGraph V :=
  (G \ SimpleGraph.edge x w) ⊔ SimpleGraph.edge u w

/-- Definitional expansion of `edgeSwap`. -/
theorem edgeSwap_def (G : SimpleGraph V) (u x w : V) :
    edgeSwap G u x w = (G \ SimpleGraph.edge x w) ⊔ SimpleGraph.edge u w := rfl

@[simp, grind =]
theorem edgeSwap_adj (G : SimpleGraph V) (u x w a b : V) :
    (edgeSwap G u x w).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(x, w)) ∨ ((a = u ∧ b = w ∨ a = w ∧ b = u) ∧ a ≠ b) := by
  rw [edgeSwap_def, sup_adj, sdiff_adj, edge_adj, edge_adj]
  constructor
  · rintro (⟨hab, hnot⟩ | h)
    · refine Or.inl ⟨hab, fun heq ↦ hnot ⟨?_, hab.ne⟩⟩
      rw [Sym2.eq_iff] at heq
      exact heq
    · exact Or.inr h
  · rintro (⟨hab, hne⟩ | h)
    · refine Or.inl ⟨hab, fun ⟨heq, _⟩ ↦ hne ?_⟩
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · exact Or.inr h

/-- Decidable adjacency instance for `edgeSwap`. -/
instance instDecidableRelEdgeSwapAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u x w : V) : DecidableRel (edgeSwap G u x w).Adj :=
  fun a b ↦ decidable_of_iff
    ((G.Adj a b ∧ s(a, b) ≠ s(x, w)) ∨ ((a = u ∧ b = w ∨ a = w ∧ b = u) ∧ a ≠ b))
    (edgeSwap_adj G u x w a b).symm

/-- The descending list of vertex degrees of a finite graph `G`. -/
@[expose]
def degreeList (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≥ ·)

/-- Definitional expansion of `degreeList`. -/
theorem degreeList_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    degreeList G = (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≥ ·) := rfl

@[simp]
theorem coe_degreeList (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (degreeList G : Multiset ℕ) = Finset.univ.val.map fun v ↦ G.degree v :=
  Multiset.sort_eq _ _

end GraphOperationDefs

section EntropyDefs

variable {V : Type*}

/-- The first degree-based entropy of a finite simple graph `G`:
`-∑ v, (d(v) / (2m)) * log (d(v) / (2m))`. -/
@[expose]
noncomputable def firstDegreeEntropy (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  -∑ v : V, ((G.degree v : ℝ) / (2 * #G.edgeFinset)) *
    Real.log ((G.degree v : ℝ) / (2 * #G.edgeFinset))

/-- Definitional expansion of `firstDegreeEntropy`. -/
theorem firstDegreeEntropy_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    firstDegreeEntropy G =
      -∑ v : V, ((G.degree v : ℝ) / (2 * #G.edgeFinset)) *
        Real.log ((G.degree v : ℝ) / (2 * #G.edgeFinset)) := rfl

/-- The shifted degree log-sum `h_c(G) = ∑ v, (d(v) + c) * log (d(v) + c)`. -/
@[expose]
noncomputable def shiftedDegreeLogSum (c : ℝ) (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, shiftedMulLog c (G.degree v)

/-- Definitional expansion of `shiftedDegreeLogSum`. -/
theorem shiftedDegreeLogSum_def (c : ℝ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    shiftedDegreeLogSum c G = ∑ v : V, shiftedMulLog c (G.degree v) := rfl

/-- The unshifted degree log-sum `h(G) = h_0(G) = ∑ v, d(v) * log (d(v))`. -/
@[expose]
noncomputable def degreeLogSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  shiftedDegreeLogSum 0 G

/-- Definitional expansion of `degreeLogSum`. -/
theorem degreeLogSum_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    degreeLogSum G = shiftedDegreeLogSum 0 G := rfl

/-- The extremal value of `shiftedDegreeLogSum 1` among graphs with `m` edges. -/
@[expose]
noncomputable def extremalH1Val (m : ℕ) : ℝ :=
  if m = 3 then 3 * shiftedMulLog 1 2
  else if m = 6 then 4 * shiftedMulLog 1 3
  else shiftedMulLog 1 m + (m : ℝ) * shiftedMulLog 1 1

/-- Definitional expansion of `extremalH1Val`. -/
theorem extremalH1Val_def (m : ℕ) :
    extremalH1Val m =
      if m = 3 then 3 * shiftedMulLog 1 2
      else if m = 6 then 4 * shiftedMulLog 1 3
      else shiftedMulLog 1 m + (m : ℝ) * shiftedMulLog 1 1 := rfl

/-- The extremal value of `shiftedDegreeLogSum c` (`c ≥ 2`) among graphs with `n` vertices and
`m` edges (`m < n`). -/
@[expose]
noncomputable def extremalHCVal (c : ℝ) (n m : ℕ) : ℝ :=
  if m = 3 then
    3 * shiftedMulLog c 2 + ((n - 3 : ℕ) : ℝ) * shiftedMulLog c 0
  else
    shiftedMulLog c m + (m : ℝ) * shiftedMulLog c 1 +
      ((n - (m + 1) : ℕ) : ℝ) * shiftedMulLog c 0

/-- Definitional expansion of `extremalHCVal`. -/
theorem extremalHCVal_def (c : ℝ) (n m : ℕ) :
    extremalHCVal c n m =
      if m = 3 then
        3 * shiftedMulLog c 2 + ((n - 3 : ℕ) : ℝ) * shiftedMulLog c 0
      else
        shiftedMulLog c m + (m : ℝ) * shiftedMulLog c 1 +
          ((n - (m + 1) : ℕ) : ℝ) * shiftedMulLog c 0 := rfl

/-- Characterization of graphs of size `m` maximizing `shiftedDegreeLogSum 1`, up to isolated
vertices (`G.induce G.support`). -/
def IsExtremalC1 (m : ℕ) (G : SimpleGraph V) : Prop :=
  if m = 3 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3)))
  else if m = 5 then Nonempty (G.induce G.support ≃g diamondGraph) ∨
    Nonempty (G.induce G.support ≃g starGraph (0 : Fin 6))
  else if m = 6 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 4)))
  else Nonempty (G.induce G.support ≃g
    (starGraph (0 : Fin (m + 1))).induce (starGraph (0 : Fin (m + 1))).support)

/-- Definitional expansion of `IsExtremalC1`. -/
theorem isExtremalC1_def (m : ℕ) (G : SimpleGraph V) :
    IsExtremalC1 m G ↔
      if m = 3 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3)))
      else if m = 5 then Nonempty (G.induce G.support ≃g diamondGraph) ∨
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 6))
      else if m = 6 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 4)))
      else Nonempty (G.induce G.support ≃g
        (starGraph (0 : Fin (m + 1))).induce (starGraph (0 : Fin (m + 1))).support) := Iff.rfl

/-- Characterization of graphs of order `n` and size `m` (`m < n`) maximizing
`shiftedDegreeLogSum c` for `c ≥ 2`. -/
def IsExtremalCGe2 (n m : ℕ) (G : SimpleGraph V) : Prop :=
  if m = 3 then
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3))))
  else
    Nonempty (G ≃g starGraph (0 : Fin (m + 1)) ⊕g (⊥ : SimpleGraph (Fin (n - (m + 1)))))

/-- Definitional expansion of `IsExtremalCGe2`. -/
theorem isExtremalCGe2_def (n m : ℕ) (G : SimpleGraph V) :
    IsExtremalCGe2 n m G ↔
      if m = 3 then
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3))))
      else
        Nonempty (G ≃g starGraph (0 : Fin (m + 1)) ⊕g (⊥ : SimpleGraph (Fin (n - (m + 1))))) :=
  Iff.rfl

end EntropyDefs

section ComputationalBoundDefs

/-- The minimum-degree upper bound `LHS(m, b, c)`. -/
@[expose]
noncomputable def lhsBound (m b c : ℝ) : ℝ :=
  shiftedMulLog c b - shiftedMulLog c 0 + b * deltaShiftedMulLog c ((m + b * (b - 1) / 2) / b)

/-- Definitional unfolding of `lhsBound`. -/
theorem lhsBound_def (m b c : ℝ) :
    lhsBound m b c =
      shiftedMulLog c b - shiftedMulLog c 0 +
        b * deltaShiftedMulLog c ((m + b * (b - 1) / 2) / b) := rfl

/-- The star marginal difference `RHS(m, b, c)`. -/
@[expose]
noncomputable def rhsBound (m b c : ℝ) : ℝ :=
  shiftedMulLog c m - shiftedMulLog c (m - b) + b * (shiftedMulLog c 1 - shiftedMulLog c 0)

/-- Definitional unfolding of `rhsBound`. -/
theorem rhsBound_def (m b c : ℝ) :
    rhsBound m b c =
      shiftedMulLog c m - shiftedMulLog c (m - b) +
        b * (shiftedMulLog c 1 - shiftedMulLog c 0) := rfl

/-- The boundary lower-bound expression `LL(b, c)` at `m = b * (b + 1) / 2`. -/
@[expose]
noncomputable def llBound (b c : ℝ) : ℝ :=
  (b + 1) * shiftedMulLog c b - shiftedMulLog c 0 - b * shiftedMulLog c (b - 1)

/-- Definitional unfolding of `llBound`. -/
theorem llBound_def (b c : ℝ) :
    llBound b c =
      (b + 1) * shiftedMulLog c b - shiftedMulLog c 0 - b * shiftedMulLog c (b - 1) := rfl

/-- The boundary upper-bound expression `RL(b, c)` at `m = b * (b + 1) / 2`. -/
@[expose]
noncomputable def rlBound (b c : ℝ) : ℝ :=
  shiftedMulLog c (b * (b + 1) / 2) - shiftedMulLog c (b * (b - 1) / 2) +
    b * (shiftedMulLog c 1 - shiftedMulLog c 0)

/-- Definitional unfolding of `rlBound`. -/
theorem rlBound_def (b c : ℝ) :
    rlBound b c =
      shiftedMulLog c (b * (b + 1) / 2) - shiftedMulLog c (b * (b - 1) / 2) +
        b * (shiftedMulLog c 1 - shiftedMulLog c 0) := rfl

end ComputationalBoundDefs

section Table1Defs

/-- Minimum first degree-based entropy among connected `(n, m)`-graphs (`n - 1 ≤ m`,
`m + 3 ≤ 2 * n`). -/
@[expose]
noncomputable def extremalEntropyVal (n m : ℕ) : ℝ :=
  Real.log (2 * m) -
    (shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1))) / (2 * m)

/-- Definitional expansion of `extremalEntropyVal`. -/
theorem extremalEntropyVal_def (n m : ℕ) :
    extremalEntropyVal n m =
      Real.log (2 * m) -
        (shiftedMulLog 0 ((n - 1 : ℕ) : ℝ) + extremalH1Val (m - (n - 1))) / (2 * m) := rfl

/-- Characterization of the descending degree lists of connected `(n, m)`-graphs minimizing
`firstDegreeEntropy` when `n - 1 ≤ m` and `m + 3 ≤ 2 * n`. -/
def IsExtremalEntropyDegreeList (n m : ℕ) (l : List ℕ) : Prop :=
  if m = n - 1 then l = (n - 1) :: List.replicate (n - 1) 1
  else if m = n + 2 then l = (n - 1) :: List.replicate 3 3 ++ List.replicate (n - 4) 1
  else if m = n + 4 then
    l = (n - 1) :: 4 :: 4 :: 3 :: 3 :: List.replicate (n - 5) 1 ∨
      l = (n - 1) :: 6 :: List.replicate 5 2 ++ List.replicate (n - 7) 1
  else if m = n + 5 then l = (n - 1) :: List.replicate 4 4 ++ List.replicate (n - 5) 1
  else
    l = (n - 1) :: (m - n + 2) :: List.replicate (m - n + 1) 2 ++ List.replicate (2 * n - m - 3) 1

/-- Definitional expansion of `IsExtremalEntropyDegreeList`. -/
theorem isExtremalEntropyDegreeList_def (n m : ℕ) (l : List ℕ) :
    IsExtremalEntropyDegreeList n m l ↔
      if m = n - 1 then l = (n - 1) :: List.replicate (n - 1) 1
      else if m = n + 2 then l = (n - 1) :: List.replicate 3 3 ++ List.replicate (n - 4) 1
      else if m = n + 4 then
        l = (n - 1) :: 4 :: 4 :: 3 :: 3 :: List.replicate (n - 5) 1 ∨
          l = (n - 1) :: 6 :: List.replicate 5 2 ++ List.replicate (n - 7) 1
      else if m = n + 5 then l = (n - 1) :: List.replicate 4 4 ++ List.replicate (n - 5) 1
      else l = (n - 1) :: (m - n + 2) :: List.replicate (m - n + 1) 2 ++
        List.replicate (2 * n - m - 3) 1 := Iff.rfl

/-- Canonical star-branch `(n, m)`-graph `K_1 ∨ (K_{1, m - (n - 1)} ⊕g ⊥_{2n - m - 3})` on `Fin n`
for `n - 1 ≤ m` and `m + 3 ≤ 2 * n`. -/
@[expose]
def yanExtremalStarGraph (n m : ℕ) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
    (i.val = 1 ∧ 2 ≤ j.val ∧ j.val ≤ m - (n - 1) + 1) ∨
    (j.val = 1 ∧ 2 ≤ i.val ∧ i.val ≤ m - (n - 1) + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `yanExtremalStarGraph`. -/
theorem yanExtremalStarGraph_def (n m : ℕ) :
    (yanExtremalStarGraph n m).Adj = fun i j ↦ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
      (i.val = 1 ∧ 2 ≤ j.val ∧ j.val ≤ m - (n - 1) + 1) ∨
      (j.val = 1 ∧ 2 ≤ i.val ∧ i.val ≤ m - (n - 1) + 1)) := rfl

@[simp, grind =]
theorem yanExtremalStarGraph_adj (n m : ℕ) (i j : Fin n) :
    (yanExtremalStarGraph n m).Adj i j ↔ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
      (i.val = 1 ∧ 2 ≤ j.val ∧ j.val ≤ m - (n - 1) + 1) ∨
      (j.val = 1 ∧ 2 ≤ i.val ∧ i.val ≤ m - (n - 1) + 1)) := Iff.rfl

/-- Decidable adjacency instance for `yanExtremalStarGraph`. -/
instance instDecidableRelYanExtremalStarGraphAdj (n m : ℕ) :
    DecidableRel (yanExtremalStarGraph n m).Adj := fun i j ↦ inferInstanceAs (Decidable
  (i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val = 1 ∧ 2 ≤ j.val ∧ j.val ≤ m - (n - 1) + 1) ∨
    (j.val = 1 ∧ 2 ≤ i.val ∧ i.val ≤ m - (n - 1) + 1))))

/-- Canonical `m = n + 2` extremal graph `K_1 ∨ (K_3 ⊕g ⊥_{n - 4})` on `Fin n` (`5 ≤ n`). -/
@[expose]
def yanExtremalK3Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val < n ∧ j.val < n ∧ i ≠ j ∧
    (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3))
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Definitional expansion of `yanExtremalK3Graph`. -/
theorem yanExtremalK3Graph_def (n : ℕ) : (yanExtremalK3Graph n).Adj = fun i j ↦
    i.val < n ∧ j.val < n ∧ i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3)) := rfl

@[simp, grind =]
theorem yanExtremalK3Graph_adj (n : ℕ) (i j : Fin n) :
    (yanExtremalK3Graph n).Adj i j ↔ i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3)) := by
  simp [yanExtremalK3Graph]

/-- Decidable adjacency instance for `yanExtremalK3Graph`. -/
instance instDecidableRelYanExtremalK3GraphAdj (n : ℕ) :
    DecidableRel (yanExtremalK3Graph n).Adj := fun i j ↦ inferInstanceAs (Decidable
  (i.val < n ∧ j.val < n ∧ i ≠ j ∧
    (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 3 ∧ 1 ≤ j.val ∧ j.val ≤ 3))))

/-- Canonical `m = n + 4` diamond-branch extremal graph `K_1 ∨ (K_4^- ⊕g ⊥_{n - 5})` on `Fin n`
(`7 ≤ n`). -/
@[expose]
def yanExtremalDiamondGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val < n ∧ j.val < n ∧ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
    (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧
      ¬ (i.val = 1 ∧ j.val = 4 ∨ i.val = 4 ∧ j.val = 1)))
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Definitional expansion of `yanExtremalDiamondGraph`. -/
theorem yanExtremalDiamondGraph_def (n : ℕ) :
    (yanExtremalDiamondGraph n).Adj = fun i j ↦ i.val < n ∧ j.val < n ∧ i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧
        ¬ (i.val = 1 ∧ j.val = 4 ∨ i.val = 4 ∧ j.val = 1))) := rfl

@[simp, grind =]
theorem yanExtremalDiamondGraph_adj (n : ℕ) (i j : Fin n) :
    (yanExtremalDiamondGraph n).Adj i j ↔ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
      (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧
        ¬ (i.val = 1 ∧ j.val = 4 ∨ i.val = 4 ∧ j.val = 1))) := by
  simp [yanExtremalDiamondGraph]

/-- Decidable adjacency instance for `yanExtremalDiamondGraph`. -/
instance instDecidableRelYanExtremalDiamondGraphAdj (n : ℕ) :
    DecidableRel (yanExtremalDiamondGraph n).Adj := fun i j ↦ inferInstanceAs (Decidable
  (i.val < n ∧ j.val < n ∧ i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
    (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧
      ¬ (i.val = 1 ∧ j.val = 4 ∨ i.val = 4 ∧ j.val = 1)))))

/-- Canonical `m = n + 5` extremal graph `K_1 ∨ (K_4 ⊕g ⊥_{n - 5})` on `Fin n` (`8 ≤ n`). -/
@[expose]
def yanExtremalK4Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val < n ∧ j.val < n ∧ i ≠ j ∧
    (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4))
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Definitional expansion of `yanExtremalK4Graph`. -/
theorem yanExtremalK4Graph_def (n : ℕ) : (yanExtremalK4Graph n).Adj = fun i j ↦
    i.val < n ∧ j.val < n ∧ i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4)) := rfl

@[simp, grind =]
theorem yanExtremalK4Graph_adj (n : ℕ) (i j : Fin n) :
    (yanExtremalK4Graph n).Adj i j ↔ i ≠ j ∧
      (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4)) := by
  simp [yanExtremalK4Graph]

/-- Decidable adjacency instance for `yanExtremalK4Graph`. -/
instance instDecidableRelYanExtremalK4GraphAdj (n : ℕ) :
    DecidableRel (yanExtremalK4Graph n).Adj := fun i j ↦ inferInstanceAs (Decidable
  (i.val < n ∧ j.val < n ∧ i ≠ j ∧
    (i.val = 0 ∨ j.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ 1 ≤ j.val ∧ j.val ≤ 4))))

/-- Predicate characterizing whether a graph is isomorphic to the canonical Table 1
`(n, m)`-graph(s) for `n - 1 ≤ m` and `m + 3 ≤ 2 * n`. -/
def IsYanExtremalTable1Graph {V : Type*} (n m : ℕ) (G : SimpleGraph V) : Prop :=
  if m = n + 2 then Nonempty (G ≃g yanExtremalK3Graph n)
  else if m = n + 4 then
    Nonempty (G ≃g yanExtremalDiamondGraph n) ∨
      Nonempty (G ≃g yanExtremalStarGraph n m)
  else if m = n + 5 then Nonempty (G ≃g yanExtremalK4Graph n)
  else Nonempty (G ≃g yanExtremalStarGraph n m)

/-- Definitional expansion of `IsYanExtremalTable1Graph`. -/
theorem isYanExtremalTable1Graph_def {V : Type*} (n m : ℕ) (G : SimpleGraph V) :
    IsYanExtremalTable1Graph n m G ↔
      if m = n + 2 then Nonempty (G ≃g yanExtremalK3Graph n)
      else if m = n + 4 then
        Nonempty (G ≃g yanExtremalDiamondGraph n) ∨
          Nonempty (G ≃g yanExtremalStarGraph n m)
      else if m = n + 5 then Nonempty (G ≃g yanExtremalK4Graph n)
      else Nonempty (G ≃g yanExtremalStarGraph n m) := Iff.rfl

end Table1Defs

end Papers.arxiv_2205_03357
