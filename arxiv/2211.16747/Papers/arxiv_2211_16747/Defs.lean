module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Beideman, Karthekeyan
   Chandrasekaran, Weihang Wang, "Approximate minimum cuts and their enumeration",
   arXiv:2211.16747, https://arxiv.org/abs/2211.16747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.Network.MinimumCut.Symmetric
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-!
# Core Cut Definitions for Approximate Minimum Cuts

This module defines graph cuts, cut values, minimum cut values, `α`-approximate minimum cuts,
`(S, T)`-terminal cuts, minimum `(S, T)`-terminal cuts, unique minimum `(S, T)`-terminal cuts,
and source-minimal minimum `(S, T)`-terminal cuts for finite weighted simple graphs, matching
Section 1 and Section 1.1 of Beideman, Chandrasekaran, and Wang (`arXiv:2211.16747`).

The cut value function is built directly on `TauCeti.pairCutCapacity` and terminal cuts reuse
`TauCeti.TerminalCut` (`IsAdmissible`, `IsMinimum`, `smallest`, `largest`), giving immediate
access to symmetry, submodularity, and existence/uniqueness of source-minimal minimum terminal
cuts under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2211_16747.edgeWeight`: restricts an edge-cost function `c : Sym2 V → ℝ` to the
  edges of `G`.
- `Papers.arxiv_2211_16747.cutEdges`: the set `δ(U)` of edges of `G` crossing `(U, Uᶜ)`.
- `Papers.arxiv_2211_16747.cutVal`: the cut value `d(U) = ∑ e ∈ δ(U), c e`.
- `Papers.arxiv_2211_16747.IsCut`: a nonempty proper vertex subset `∅ ≠ U ⊂neq V`.
- `Papers.arxiv_2211_16747.minCutVal`: the minimum cut value `λ = min {d(U) | ∅ ≠ U ⊂neq V}`.
- `Papers.arxiv_2211_16747.IsApproxMinCut`: an `α`-approximate minimum cut (`d(U) ≤ α λ`).
- `Papers.arxiv_2211_16747.IsTerminalCut`, `Papers.arxiv_2211_16747.IsMinTerminalCut`,
  `Papers.arxiv_2211_16747.IsUniqueMinTerminalCut`,
  `Papers.arxiv_2211_16747.IsSourceMinimalMinTerminalCut`,
  `Papers.arxiv_2211_16747.sourceMinimalMinTerminalCut`: terminal cuts and their extremal
  minimum cuts.

## Main results

- `Papers.arxiv_2211_16747.cutVal_eq_sum_cutEdges`: `d(U) = ∑ e ∈ δ(U), c e`.
- `Papers.arxiv_2211_16747.isSymmSubmodular_cutVal`: symmetry and submodularity of `d`.
- `Papers.arxiv_2211_16747.minCutVal_pos`: `λ > 0` for a connected graph with positive costs
  and at least two vertices.
- `Papers.arxiv_2211_16747.existsUnique_isSourceMinimalMinTerminalCut`: existence and
  uniqueness of the source-minimal minimum `(S, T)`-terminal cut (Section 1.1).
-/

public section

open scoped Finset

namespace Papers.arxiv_2211_16747

section CutFunctions

variable {V : Type*}

/-- Restrict an edge-cost function `c : Sym2 V → ℝ` to the actual edges of `G`, assigning `0`
outside `G.edgeSet`. -/
noncomputable def edgeWeight (G : SimpleGraph V) (c : Sym2 V → ℝ) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ G.edgeSet then c e else 0

/-- Evaluation of `edgeWeight` on an edge of `G`. -/
@[simp] theorem edgeWeight_of_mem {G : SimpleGraph V} {c : Sym2 V → ℝ} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : edgeWeight G c e = c e := by
  classical
  unfold edgeWeight
  simp [he]

/-- Evaluation of `edgeWeight` outside `G.edgeSet`. -/
@[simp] theorem edgeWeight_of_notMem {G : SimpleGraph V} {c : Sym2 V → ℝ} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : edgeWeight G c e = 0 := by
  classical
  unfold edgeWeight
  simp [he]

/-- Nonnegativity of `edgeWeight` when `c` is nonnegative on edges of `G`. -/
theorem edgeWeight_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (e : Sym2 V) : 0 ≤ edgeWeight G c e := by
  by_cases he : e ∈ G.edgeSet
  · rw [edgeWeight_of_mem he]; exact hc e he
  · rw [edgeWeight_of_notMem he]

/-- The set `δ(U)` of edges of `G` crossing the cut `(U, V \ U)`. -/
noncomputable def cutEdges [Fintype V] (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ e.Crosses (U : Set V)

/-- Membership characterization for `cutEdges G U`. -/
theorem mem_cutEdges_iff [Fintype V] {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G U ↔ e ∈ G.edgeSet ∧ e.Crosses (U : Set V) := by
  classical
  unfold cutEdges
  simp

/-- Membership of an explicit unordered pair `s(u, v)` in `cutEdges G U`. -/
theorem mk_mem_cutEdges_iff [Fintype V] {G : SimpleGraph V} {U : Finset V} {u v : V} :
    s(u, v) ∈ cutEdges G U ↔ G.Adj u v ∧ ((u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U)) := by
  rw [mem_cutEdges_iff, SimpleGraph.mem_edgeSet, Sym2.crosses_mk_iff]
  simp only [Finset.mem_coe]

/-- Complementing `U` preserves `cutEdges G U`. -/
@[simp] theorem cutEdges_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    cutEdges G Uᶜ = cutEdges G U := by
  ext e
  simp only [mem_cutEdges_iff, Finset.coe_compl, Sym2.crosses_compl]

/-- The empty set has no crossing edges. -/
@[simp] theorem cutEdges_empty [Fintype V] (G : SimpleGraph V) : cutEdges G ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [mk_mem_cutEdges_iff]

/-- The full vertex set has no crossing edges. -/
@[simp] theorem cutEdges_univ [Fintype V] (G : SimpleGraph V) : cutEdges G Finset.univ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [mk_mem_cutEdges_iff]

/-- The cut value `d(U) = ∑ e ∈ δ(U), c(e)` of a vertex subset `U`, defined via
`TauCeti.pairCutCapacity`. -/
noncomputable def cutVal [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (U : Finset V) : ℝ :=
  TauCeti.pairCutCapacity (edgeWeight G c) U

/-- The cut value equals the sum of edge costs over `δ(U)`. -/
theorem cutVal_eq_sum_cutEdges [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (U : Finset V) :
    cutVal G c U = ∑ e ∈ cutEdges G U, c e := by
  classical
  rw [cutVal, TauCeti.pairCutCapacity_def]
  have hfilter :
      (∑ e : Sym2 V, if e.Crosses (U : Set V) then edgeWeight G c e else 0) =
        ∑ e : Sym2 V, if e ∈ G.edgeSet ∧ e.Crosses (U : Set V) then c e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hcross : e.Crosses (U : Set V)
    · by_cases he : e ∈ G.edgeSet
      · simp [hcross, he]
      · simp [hcross, he]
    · simp [hcross]
  rw [hfilter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [mem_cutEdges_iff]

/-- The cut value is symmetric: `d(Uᶜ) = d(U)`. -/
@[simp] theorem cutVal_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (U : Finset V) : cutVal G c Uᶜ = cutVal G c U :=
  TauCeti.pairCutCapacity_compl (edgeWeight G c) U

/-- The empty cut has value `0`. -/
@[simp] theorem cutVal_empty [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    cutVal G c ∅ = 0 := by
  rw [cutVal_eq_sum_cutEdges, cutEdges_empty, Finset.sum_empty]

/-- The full vertex set has cut value `0`. -/
@[simp] theorem cutVal_univ [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    cutVal G c Finset.univ = 0 := by
  rw [cutVal_eq_sum_cutEdges, cutEdges_univ, Finset.sum_empty]

/-- For nonnegative edge costs, `cutVal G c U` is nonnegative. -/
theorem cutVal_nonneg [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (U : Finset V) : 0 ≤ cutVal G c U := by
  rw [cutVal_eq_sum_cutEdges]
  exact Finset.sum_nonneg fun e he ↦ hc e (mem_cutEdges_iff.mp he).1

/-- **Submodularity** of the graph cut function `d` for nonnegative edge costs. -/
theorem isSubmodular_cutVal [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) : TauCeti.IsSubmodular (cutVal G c) :=
  TauCeti.isSubmodular_pairCutCapacity (edgeWeight G c)
    fun _ _ _ ↦ edgeWeight_nonneg hc _

/-- **Symmetric submodularity** of the graph cut function `d` for nonnegative edge costs. -/
theorem isSymmSubmodular_cutVal [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) : TauCeti.IsSymmSubmodular (cutVal G c) :=
  TauCeti.isSymmSubmodular_pairCutCapacity (edgeWeight G c)
    fun _ _ _ ↦ edgeWeight_nonneg hc _

/-- Explicit submodularity inequality `d(A ∪ B) + d(A ∩ B) ≤ d(A) + d(B)`. -/
theorem cutVal_union_add_cutVal_inter_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (A B : Finset V) :
    cutVal G c (A ∪ B) + cutVal G c (A ∩ B) ≤ cutVal G c A + cutVal G c B :=
  (TauCeti.isSubmodular_def _).mp (isSubmodular_cutVal hc) A B

/-- Unit-weight cut value equals the cardinality of `δ(U)`. -/
theorem cutVal_one_eq_card_cutEdges [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    cutVal G (fun _ ↦ 1) U = (#(cutEdges G U) : ℝ) := by
  rw [cutVal_eq_sum_cutEdges, Finset.sum_const, nsmul_eq_mul, mul_one]

end CutFunctions

section CutsAndApprox

variable {V : Type*}

/-- A vertex subset `U` defines a *cut* `(U, V \ U)` when `∅ ≠ U ⊂neq V`. -/
def IsCut [Fintype V] (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ

/-- Characterization of `IsCut U`. -/
theorem isCut_iff [Fintype V] {U : Finset V} :
    IsCut U ↔ U.Nonempty ∧ U ≠ Finset.univ := Iff.rfl

/-- Source side of a cut is nonempty. -/
theorem IsCut.nonempty [Fintype V] {U : Finset V} (hU : IsCut U) : U.Nonempty := hU.1

/-- Source side of a cut is a proper subset of `V`. -/
theorem IsCut.ne_univ [Fintype V] {U : Finset V} (hU : IsCut U) : U ≠ Finset.univ := hU.2

/-- A cut admits an element inside `U` and an element outside `U`. -/
theorem isCut_iff_exists [Fintype V] {U : Finset V} :
    IsCut U ↔ (∃ u, u ∈ U) ∧ ∃ v, v ∉ U := by
  rw [isCut_iff, Finset.nonempty_def, ne_eq, Finset.eq_univ_iff_forall]
  push Not
  rfl

/-- Complementing preserves `IsCut`. -/
theorem IsCut.compl [Fintype V] [DecidableEq V] {U : Finset V} (hU : IsCut U) :
    IsCut Uᶜ := by
  rw [isCut_iff_exists] at hU ⊢
  rcases hU with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact ⟨⟨v, Finset.mem_compl.mpr hv⟩, ⟨u, fun h ↦ Finset.mem_compl.mp h hu⟩⟩

/-- Existence of a cut implies `Nontrivial V`. -/
theorem IsCut.nontrivial [Fintype V] {U : Finset V} (hU : IsCut U) : Nontrivial V := by
  rcases isCut_iff_exists.mp hU with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact ⟨⟨u, v, fun h ↦ hv (h ▸ hu)⟩⟩

/-- Any nontrivial finite vertex type admits at least one cut. -/
theorem exists_isCut_of_nontrivial [Fintype V] [Nontrivial V] : ∃ U : Finset V, IsCut U := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u}, Finset.singleton_nonempty u, fun h ↦ ?_⟩
  have hv : v ∈ ({u} : Finset V) := h ▸ Finset.mem_univ v
  exact huv (Finset.mem_singleton.mp hv).symm

/-- In a connected graph, every cut `(U, V \ U)` is crossed by at least one edge. -/
theorem cutEdges_nonempty_of_connected [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {U : Finset V} (hU : IsCut U) : (cutEdges G U).Nonempty := by
  rcases isCut_iff_exists.mp hU with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ U
    · exact ih hb hv
    · exact ⟨s(a, b), mk_mem_cutEdges_iff.mpr ⟨hab, Or.inl ⟨hu, hb⟩⟩⟩

/-- In a connected graph with positive edge costs, every cut has strictly positive cut value. -/
theorem cutVal_pos_of_connected [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {U : Finset V} (hU : IsCut U) :
    0 < cutVal G c U := by
  rw [cutVal_eq_sum_cutEdges]
  exact Finset.sum_pos (fun e he ↦ hc e (mem_cutEdges_iff.mp he).1)
    (cutEdges_nonempty_of_connected hG hU)

/-- The minimum cut value `λ = min {d(U) : ∅ ≠ U ⊂neq V}` of `G` (taking `0` when no cut exists,
i.e. `|V| ≤ 1`). -/
noncomputable def minCutVal [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun U : Finset V ↦ IsCut U).Nonempty then
    (Finset.univ.filter fun U : Finset V ↦ IsCut U).inf' h (cutVal G c)
  else 0

/-- Every cut has cut value at least `minCutVal G c`. -/
theorem minCutVal_le_cutVal [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {U : Finset V} (hU : IsCut U) : minCutVal G c ≤ cutVal G c U := by
  classical
  unfold minCutVal
  have hmem : U ∈ Finset.univ.filter fun W : Finset V ↦ IsCut W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
  have hne : (Finset.univ.filter fun W : Finset V ↦ IsCut W).Nonempty := ⟨U, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (cutVal G c) hmem

/-- On a nontrivial vertex set, `minCutVal G c` is attained by some cut. -/
theorem exists_isCut_cutVal_eq_minCutVal [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    ∃ U : Finset V, IsCut U ∧ cutVal G c U = minCutVal G c := by
  classical
  obtain ⟨U₀, hU₀⟩ := exists_isCut_of_nontrivial (V := V)
  have hne : (Finset.univ.filter fun W : Finset V ↦ IsCut W).Nonempty :=
    ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₀⟩⟩
  obtain ⟨U, hUmem, hUeq⟩ :=
    Finset.exists_mem_eq_inf' hne (cutVal G c)
  refine ⟨U, (Finset.mem_filter.mp hUmem).2, ?_⟩
  unfold minCutVal
  simp only [hne, ↓reduceDIte, hUeq]

/-- Lower bound criterion for `minCutVal G c`. -/
theorem le_minCutVal_of_forall [Fintype V] [Nontrivial V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {m : ℝ} (hm : ∀ U : Finset V, IsCut U → m ≤ cutVal G c U) : m ≤ minCutVal G c := by
  obtain ⟨U, hU, hval⟩ := exists_isCut_cutVal_eq_minCutVal G c
  exact hval ▸ hm U hU

/-- In a connected graph with at least two vertices and positive edge costs, `λ > 0`. -/
theorem minCutVal_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) : 0 < minCutVal G c := by
  obtain ⟨U, hU, hval⟩ := exists_isCut_cutVal_eq_minCutVal G c
  exact hval ▸ cutVal_pos_of_connected hG hc hU

/-- A cut `(U, V \ U)` is an *`α`-approximate minimum cut* if `∅ ≠ U ⊂neq V` and
`d(U) ≤ α * λ`. -/
def IsApproxMinCut [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (α : ℝ)
    (U : Finset V) : Prop :=
  IsCut U ∧ cutVal G c U ≤ α * minCutVal G c

/-- Characterization of `IsApproxMinCut`. -/
theorem isApproxMinCut_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {α : ℝ}
    {U : Finset V} :
    IsApproxMinCut G c α U ↔ IsCut U ∧ cutVal G c U ≤ α * minCutVal G c := Iff.rfl

/-- An `α`-approximate minimum cut is a cut. -/
theorem IsApproxMinCut.isCut [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {α : ℝ}
    {U : Finset V} (hU : IsApproxMinCut G c α U) : IsCut U := hU.1

/-- An `α`-approximate minimum cut has cut value at most `α * λ`. -/
theorem IsApproxMinCut.cutVal_le [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {α : ℝ}
    {U : Finset V} (hU : IsApproxMinCut G c α U) : cutVal G c U ≤ α * minCutVal G c := hU.2

/-- Complementing preserves `IsApproxMinCut`. -/
theorem IsApproxMinCut.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {α : ℝ} {U : Finset V} (hU : IsApproxMinCut G c α U) : IsApproxMinCut G c α Uᶜ :=
  ⟨hU.1.compl, by simpa only [cutVal_compl] using hU.2⟩

end CutsAndApprox

section TerminalCuts

variable {V : Type*}

/-- For disjoint nonempty terminal sets `S, T ⊆ V`, `U` is an *`(S, T)`-terminal cut* when
`S ⊆ U` and `Disjoint U T` (matching `TauCeti.TerminalCut.IsAdmissible S T U`). -/
def IsTerminalCut (S T U : Finset V) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ TauCeti.TerminalCut.IsAdmissible S T U

/-- Characterization of `IsTerminalCut`. -/
theorem isTerminalCut_iff {S T U : Finset V} :
    IsTerminalCut S T U ↔ S.Nonempty ∧ T.Nonempty ∧ S ⊆ U ∧ Disjoint U T := by
  unfold IsTerminalCut
  rw [TauCeti.TerminalCut.isAdmissible_iff]

/-- Source terminals are nonempty. -/
theorem IsTerminalCut.source_nonempty {S T U : Finset V} (hU : IsTerminalCut S T U) :
    S.Nonempty := hU.1

/-- Sink terminals are nonempty. -/
theorem IsTerminalCut.sink_nonempty {S T U : Finset V} (hU : IsTerminalCut S T U) :
    T.Nonempty := hU.2.1

/-- Every source terminal lies in `U`. -/
theorem IsTerminalCut.subset {S T U : Finset V} (hU : IsTerminalCut S T U) :
    S ⊆ U := hU.2.2.subset

/-- `U` is disjoint from the sink terminals `T`. -/
theorem IsTerminalCut.disjoint {S T U : Finset V} (hU : IsTerminalCut S T U) :
    Disjoint U T := hU.2.2.disjoint

/-- Every `(S, T)`-terminal cut has disjoint terminal sets `S` and `T`. -/
theorem IsTerminalCut.disjoint_terminals {S T U : Finset V} (hU : IsTerminalCut S T U) :
    Disjoint S T :=
  hU.2.2.disjoint.mono_left hU.2.2.subset

/-- Every `(S, T)`-terminal cut is a valid cut `∅ ≠ U ⊂neq V`. -/
theorem IsTerminalCut.isCut [Fintype V] {S T U : Finset V} (hU : IsTerminalCut S T U) :
    IsCut U := by
  rcases isTerminalCut_iff.mp hU with ⟨⟨s, hs⟩, ⟨t, ht⟩, hSU, hUT⟩
  exact isCut_iff_exists.mpr ⟨⟨s, hSU hs⟩, ⟨t, Finset.disjoint_right.mp hUT ht⟩⟩

/-- Complementing an `(S, T)`-terminal cut yields a `(T, S)`-terminal cut. -/
theorem IsTerminalCut.compl [Fintype V] [DecidableEq V] {S T U : Finset V}
    (hU : IsTerminalCut S T U) : IsTerminalCut T S Uᶜ :=
  ⟨hU.2.1, hU.1, hU.2.2.compl⟩

/-- `U` is a *minimum `(S, T)`-terminal cut* if it is an `(S, T)`-terminal cut of minimum
cut value. -/
def IsMinTerminalCut [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (S T U : Finset V) : Prop :=
  IsTerminalCut S T U ∧ ∀ W : Finset V, IsTerminalCut S T W → cutVal G c U ≤ cutVal G c W

/-- Characterization of `IsMinTerminalCut`. -/
theorem isMinTerminalCut_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} :
    IsMinTerminalCut G c S T U ↔
      IsTerminalCut S T U ∧ ∀ W : Finset V, IsTerminalCut S T W → cutVal G c U ≤ cutVal G c W :=
  Iff.rfl

/-- A minimum `(S, T)`-terminal cut is an `(S, T)`-terminal cut. -/
theorem IsMinTerminalCut.terminal [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} (hU : IsMinTerminalCut G c S T U) : IsTerminalCut S T U := hU.1

/-- Minimality inequality of a minimum `(S, T)`-terminal cut. -/
theorem IsMinTerminalCut.le [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U W : Finset V} (hU : IsMinTerminalCut G c S T U) (hW : IsTerminalCut S T W) :
    cutVal G c U ≤ cutVal G c W := hU.2 W hW

/-- Equivalence between `IsMinTerminalCut` and `TauCeti.TerminalCut.IsMinimum` for nonempty
terminal sets. -/
theorem isMinTerminalCut_iff_tauCeti [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} :
    IsMinTerminalCut G c S T U ↔
      S.Nonempty ∧ T.Nonempty ∧ TauCeti.TerminalCut.IsMinimum (cutVal G c) S T U := by
  rw [isMinTerminalCut_iff, isTerminalCut_iff, TauCeti.TerminalCut.isMinimum_iff,
    TauCeti.TerminalCut.isAdmissible_iff]
  constructor
  · rintro ⟨⟨hS, hT, hSU, hUT⟩, hmin⟩
    exact ⟨hS, hT, ⟨hSU, hUT⟩, fun W hW ↦ hmin W ⟨hS, hT, hW⟩⟩
  · rintro ⟨hS, hT, ⟨hSU, hUT⟩, hmin⟩
    exact ⟨⟨hS, hT, hSU, hUT⟩, fun W hW ↦ hmin W hW.2.2⟩

/-- Complementing a minimum `(S, T)`-terminal cut yields a minimum `(T, S)`-terminal cut. -/
theorem IsMinTerminalCut.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} (hU : IsMinTerminalCut G c S T U) : IsMinTerminalCut G c T S Uᶜ := by
  rw [isMinTerminalCut_iff_tauCeti] at hU ⊢
  exact ⟨hU.2.1, hU.1, hU.2.2.compl (cutVal_compl G c)⟩

/-- `U` is the *unique minimum `(S, T)`-terminal cut*. -/
def IsUniqueMinTerminalCut [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (S T U : Finset V) : Prop :=
  IsMinTerminalCut G c S T U ∧ ∀ W : Finset V, IsMinTerminalCut G c S T W → W = U

/-- Characterization of `IsUniqueMinTerminalCut`. -/
theorem isUniqueMinTerminalCut_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} :
    IsUniqueMinTerminalCut G c S T U ↔
      IsMinTerminalCut G c S T U ∧ ∀ W : Finset V, IsMinTerminalCut G c S T W → W = U := Iff.rfl

/-- The unique minimum `(S, T)`-terminal cut is a minimum `(S, T)`-terminal cut. -/
theorem IsUniqueMinTerminalCut.isMin [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} (hU : IsUniqueMinTerminalCut G c S T U) :
    IsMinTerminalCut G c S T U := hU.1

/-- Uniqueness projection of `IsUniqueMinTerminalCut`. -/
theorem IsUniqueMinTerminalCut.unique [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U W : Finset V} (hU : IsUniqueMinTerminalCut G c S T U)
    (hW : IsMinTerminalCut G c S T W) : W = U := hU.2 W hW

/-- Complementing preserves uniqueness of a minimum terminal cut (swapping `S` and `T`). -/
theorem IsUniqueMinTerminalCut.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {S T U : Finset V} (hU : IsUniqueMinTerminalCut G c S T U) :
    IsUniqueMinTerminalCut G c T S Uᶜ := by
  refine ⟨hU.1.compl, fun W hW ↦ ?_⟩
  have hWc : Wᶜ = U := hU.2 Wᶜ hW.compl
  rw [← compl_compl W, hWc]

/-- For disjoint nonempty terminal sets, a minimum `(S, T)`-terminal cut exists. -/
theorem exists_isMinTerminalCut [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) :
    ∃ U : Finset V, IsMinTerminalCut G c S T U := by
  obtain ⟨U, hU⟩ := TauCeti.TerminalCut.exists_minimum (cutVal G c) hST
  exact ⟨U, isMinTerminalCut_iff_tauCeti.mpr ⟨hS, hT, hU⟩⟩

/-- `U` is a *source-minimal minimum `(S, T)`-terminal cut* if it is a minimum `(S, T)`-terminal
cut contained in every minimum `(S, T)`-terminal cut. -/
def IsSourceMinimalMinTerminalCut [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (S T U : Finset V) : Prop :=
  IsMinTerminalCut G c S T U ∧ ∀ W : Finset V, IsMinTerminalCut G c S T W → U ⊆ W

/-- Characterization of `IsSourceMinimalMinTerminalCut`. -/
theorem isSourceMinimalMinTerminalCut_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} :
    IsSourceMinimalMinTerminalCut G c S T U ↔
      IsMinTerminalCut G c S T U ∧ ∀ W : Finset V, IsMinTerminalCut G c S T W → U ⊆ W := Iff.rfl

/-- A source-minimal minimum `(S, T)`-terminal cut is a minimum `(S, T)`-terminal cut. -/
theorem IsSourceMinimalMinTerminalCut.isMin [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {S T U : Finset V} (hU : IsSourceMinimalMinTerminalCut G c S T U) :
    IsMinTerminalCut G c S T U := hU.1

/-- Inclusion minimality of a source-minimal minimum `(S, T)`-terminal cut. -/
theorem IsSourceMinimalMinTerminalCut.subset_of_isMin [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {S T U W : Finset V} (hU : IsSourceMinimalMinTerminalCut G c S T U)
    (hW : IsMinTerminalCut G c S T W) : U ⊆ W := hU.2 W hW

/-- The canonical source-minimal minimum `(S, T)`-terminal cut via `TauCeti.TerminalCut.smallest`.
-/
noncomputable def sourceMinimalMinTerminalCut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S T : Finset V} (hST : Disjoint S T) :
    Finset V :=
  TauCeti.TerminalCut.smallest (isSubmodular_cutVal (G := G) hc) hST

/-- `sourceMinimalMinTerminalCut` satisfies `IsSourceMinimalMinTerminalCut` for disjoint nonempty
terminal sets. -/
theorem isSourceMinimalMinTerminalCut_sourceMinimalMinTerminalCut [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) :
    IsSourceMinimalMinTerminalCut G c S T (sourceMinimalMinTerminalCut G hc hST) := by
  have hleast := TauCeti.TerminalCut.isLeast_smallest (isSubmodular_cutVal hc) hST
  refine ⟨isMinTerminalCut_iff_tauCeti.mpr ⟨hS, hT, hleast.1⟩, fun W hW ↦ ?_⟩
  exact hleast.2 (isMinTerminalCut_iff_tauCeti.mp hW).2.2

/-- **Section 1.1 (Existence and uniqueness of source-minimal minimum terminal cuts).**
For every pair of disjoint nonempty subsets `S, T ⊆ V` in a graph with nonnegative edge costs,
there exists a unique source-minimal minimum `(S, T)`-terminal cut. -/
theorem existsUnique_isSourceMinimalMinTerminalCut [Fintype V] (G : SimpleGraph V)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) :
    ∃! U : Finset V, IsSourceMinimalMinTerminalCut G c S T U := by
  classical
  refine ⟨sourceMinimalMinTerminalCut G hc hST,
    isSourceMinimalMinTerminalCut_sourceMinimalMinTerminalCut G hc hS hT hST,
    fun U hU ↦ Finset.Subset.antisymm (hU.2 _
      (isSourceMinimalMinTerminalCut_sourceMinimalMinTerminalCut G hc hS hT hST).1)
      ((isSourceMinimalMinTerminalCut_sourceMinimalMinTerminalCut G hc hS hT hST).2 U hU.1)⟩

end TerminalCuts

end Papers.arxiv_2211_16747
