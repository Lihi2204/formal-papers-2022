module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Polytopes, and Parity Relaxation

This module defines the red/blue edge-colored complete bipartite multigraph `G_n = (U, V, E)` on
`Fin n` and `Fin n` (with parallel red and blue edges between every pair `(u, v)`), perfect
matchings, exact and parity matching polytopes, vertex labelings, and the labeling relaxation `C_G`
from Sections 1–3 of `arXiv:2211.09106`.

## Main definitions

* `Papers.arxiv_2211_09106.Color`: edge colors `red` and `blue`.
* `Papers.arxiv_2211_09106.Edge`: colored edges `(u, v, c)` of `G_n`.
* `Papers.arxiv_2211_09106.PerfectMatching`: a perfect matching of `G_n` given by a bijection
  `perm : Equiv.Perm (Fin n)` and an edge-color assignment `color : Fin n → Color`.
* `Papers.arxiv_2211_09106.Labeling`: a `{0, 1}`-valued vertex labeling `(u, v)` on `U ∪ V`.
* `Papers.arxiv_2211_09106.exactMatchingPolytope`: `P_{I_{n,k}}`, the convex hull of
  characteristic vectors of perfect matchings with exactly `k` red edges.
* `Papers.arxiv_2211_09106.oddParityMatchingPolytope`: `P_{G_n}`, the convex hull of
  characteristic vectors of perfect matchings with an odd number of red edges.
* `Papers.arxiv_2211_09106.relaxationMatrix`, `relaxationRHS`, `relaxationSlackMatrix`,
  `labelingSlackMatrix`: the linear relaxation `C_G` and its slack matrix `S(P_{G_n}, C_{G_n})`.

## Main results

* `Papers.arxiv_2211_09106.yannakakis_factorization` and `nonnegRank_slackMatrix_le_xc`:
  direct 1:1 recalls of Yannakakis's factorization theorem and Corollary `coro:nrlbxc` from
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`.
* `Papers.arxiv_2211_09106.violationCount_mod_two`: exact mod-2 identity linking violating edges,
  red edges, and labeling weight.
* `Papers.arxiv_2211_09106.claim_parity`: Claim `clm:parity` (`|M ∩ E_L| ≥ 1` for every odd-red
  perfect matching `M` and valid labeling `L`).
* `Papers.arxiv_2211_09106.even_parity_violation_ge_one`: Remark `rmk:even-matching` validity
  for even-red perfect matchings.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset Matrix

/-- Edge color in a red/blue bipartite graph (`parts/preliminaries.tex:4`). -/
inductive Color : Type
  | red
  | blue
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `Color`. -/
instance : Fintype Color where
  elems := {.red, .blue}
  complete c := by cases c <;> simp

/-- A colored edge `(u, v, c)` between `u ∈ U = Fin n` and `v ∈ V = Fin n` in the complete
red/blue bipartite multigraph `G_n` (`parts/preliminaries.tex:4`). -/
@[ext] structure Edge (n : ℕ) : Type where
  /-- Left endpoint in `U = Fin n`. -/
  u : Fin n
  /-- Right endpoint in `V = Fin n`. -/
  v : Fin n
  /-- Color of the edge (`red` or `blue`). -/
  c : Color
  deriving DecidableEq

/-- Equivalence between `Edge n` and `Fin n × Fin n × Color`. -/
def edgeEquiv (n : ℕ) : Edge n ≃ Fin n × Fin n × Color where
  toFun e := (e.u, e.v, e.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward map of `edgeEquiv n`. -/
@[simp] theorem edgeEquiv_apply (n : ℕ) (e : Edge n) :
    edgeEquiv n e = (e.u, e.v, e.c) := by rfl

/-- Inverse map of `edgeEquiv n`. -/
@[simp] theorem edgeEquiv_symm_apply (n : ℕ) (p : Fin n × Fin n × Color) :
    (edgeEquiv n).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- `Fintype` instance on `Edge n`. -/
instance (n : ℕ) : Fintype (Edge n) :=
  Fintype.ofEquiv _ (edgeEquiv n).symm

/-- A perfect matching `M` of `G_n`, represented by the matched bijection
`perm : Equiv.Perm (Fin n)` together with the chosen color `color u` for each edge `(u, perm u)`
(`parts/introduction.tex:25`). -/
@[ext] structure PerfectMatching (n : ℕ) : Type where
  /-- Bijection matching each left vertex `u ∈ U` to a right vertex `perm u ∈ V`. -/
  perm : Equiv.Perm (Fin n)
  /-- Color of the edge incident to `u`. -/
  color : Fin n → Color
  deriving DecidableEq

/-- Equivalence between `PerfectMatching n` and `Equiv.Perm (Fin n) × (Fin n → Color)`. -/
def perfectMatchingEquiv (n : ℕ) :
    PerfectMatching n ≃ Equiv.Perm (Fin n) × (Fin n → Color) where
  toFun M := (M.perm, M.color)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `PerfectMatching n`. -/
noncomputable instance (n : ℕ) : Fintype (PerfectMatching n) :=
  Fintype.ofEquiv _ (perfectMatchingEquiv n).symm

/-- The `u`-th edge `(u, M.perm u, M.color u)` of a perfect matching `M`. -/
def PerfectMatching.edge {n : ℕ} (M : PerfectMatching n) (u : Fin n) : Edge n :=
  ⟨u, M.perm u, M.color u⟩

/-- Left endpoint of `M.edge u`. -/
@[simp] theorem PerfectMatching.edge_u {n : ℕ} (M : PerfectMatching n) (u : Fin n) :
    (M.edge u).u = u := by rfl

/-- Right endpoint of `M.edge u`. -/
@[simp] theorem PerfectMatching.edge_v {n : ℕ} (M : PerfectMatching n) (u : Fin n) :
    (M.edge u).v = M.perm u := by rfl

/-- Color of `M.edge u`. -/
@[simp] theorem PerfectMatching.edge_c {n : ℕ} (M : PerfectMatching n) (u : Fin n) :
    (M.edge u).c = M.color u := by rfl

/-- Membership of a colored edge `e` in the perfect matching `M`. -/
def PerfectMatching.memEdge {n : ℕ} (M : PerfectMatching n) (e : Edge n) : Prop :=
  M.perm e.u = e.v ∧ M.color e.u = e.c

/-- Characterization of edge membership in `M`. -/
theorem PerfectMatching.memEdge_iff {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    M.memEdge e ↔ M.perm e.u = e.v ∧ M.color e.u = e.c := by rfl

/-- Every `M.edge u` belongs to `M`. -/
@[simp] theorem PerfectMatching.memEdge_edge {n : ℕ} (M : PerfectMatching n) (u : Fin n) :
    M.memEdge (M.edge u) := by exact ⟨rfl, rfl⟩

/-- `e` belongs to `M` iff `e = M.edge e.u`. -/
theorem PerfectMatching.memEdge_iff_eq_edge {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    M.memEdge e ↔ e = M.edge e.u := by
  constructor
  · rintro ⟨hv, hc⟩
    exact Edge.ext rfl hv.symm hc.symm
  · intro h
    rw [h]
    exact M.memEdge_edge e.u

/-- Decidability of edge membership in `PerfectMatching n`. -/
instance {n : ℕ} (M : PerfectMatching n) (e : Edge n) : Decidable (M.memEdge e) :=
  inferInstanceAs (Decidable (M.perm e.u = e.v ∧ M.color e.u = e.c))

/-- The finite set of edges belonging to `M`. -/
def PerfectMatching.edgeSet {n : ℕ} (M : PerfectMatching n) : Finset (Edge n) :=
  Finset.univ.image M.edge

/-- An edge `e` lies in `M.edgeSet` iff `M.memEdge e`. -/
theorem PerfectMatching.mem_edgeSet_iff {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    e ∈ M.edgeSet ↔ M.memEdge e := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hv, hc⟩
    refine Finset.mem_image.mpr ⟨e.u, Finset.mem_univ _, ?_⟩
    ext <;> simp [PerfectMatching.edge, hv, hc]

/-- `M.edge` is injective on `Fin n`. -/
theorem PerfectMatching.edge_injective {n : ℕ} (M : PerfectMatching n) :
    Function.Injective M.edge := by
  intro u₁ u₂ h
  rw [← M.edge_u u₁, ← M.edge_u u₂, h]

/-- The characteristic vector `χ^M ∈ ℝ^{Edge n}` of a perfect matching `M`. -/
def PerfectMatching.charVec {n : ℕ} (M : PerfectMatching n) : Edge n → ℝ :=
  fun e ↦ if M.memEdge e then 1 else 0

/-- `M.charVec e` equals `1` if `M.memEdge e` and `0` otherwise. -/
theorem PerfectMatching.charVec_eq_ite {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    M.charVec e = if M.memEdge e then 1 else 0 := by rfl

/-- `M.charVec e` is nonnegative. -/
theorem PerfectMatching.charVec_nonneg {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    0 ≤ M.charVec e := by
  by_cases h : M.memEdge e <;> simp [charVec, h]

/-- `M.charVec e = 0` when `¬ M.memEdge e`. -/
theorem PerfectMatching.charVec_of_not_memEdge {n : ℕ} {M : PerfectMatching n} {e : Edge n}
    (h : ¬ M.memEdge e) : M.charVec e = 0 := by
  simp [charVec, h]

/-- `M.charVec e = 1` when `M.memEdge e`. -/
theorem PerfectMatching.charVec_of_memEdge {n : ℕ} {M : PerfectMatching n} {e : Edge n}
    (h : M.memEdge e) : M.charVec e = 1 := by
  simp [charVec, h]

/-- Characteristic vectors determine their perfect matching uniquely. -/
theorem PerfectMatching.charVec_injective {n : ℕ} :
    Function.Injective (PerfectMatching.charVec (n := n)) := by
  intro M₁ M₂ h
  refine PerfectMatching.ext (Equiv.ext fun u ↦ ?_) (funext fun u ↦ ?_)
  · have hu := congrFun h (M₁.edge u)
    simp only [charVec, memEdge, edge, true_and, ↓reduceIte] at hu
    by_contra hne
    have hne' : M₂.perm u ≠ M₁.perm u := Ne.symm hne
    simp [hne'] at hu
  · have hu := congrFun h (M₁.edge u)
    simp only [charVec, memEdge, edge, true_and, ↓reduceIte] at hu
    by_contra hne
    have hne' : M₂.color u ≠ M₁.color u := Ne.symm hne
    simp [hne'] at hu

/-- Number of red edges in a perfect matching `M`. -/
def PerfectMatching.redCount {n : ℕ} (M : PerfectMatching n) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ M.color u = .red).card

/-- Formula for `M.redCount` as a filtered cardinality. -/
theorem PerfectMatching.redCount_eq_card {n : ℕ} (M : PerfectMatching n) :
    M.redCount = (Finset.univ.filter fun u : Fin n ↦ M.color u = .red).card := by rfl

/-- Predicate that a perfect matching `M` has an odd number of red edges (`M ∈ M_all(G_n)`). -/
def PerfectMatching.IsOddRed {n : ℕ} (M : PerfectMatching n) : Prop :=
  Odd M.redCount

/-- Characterization of `PerfectMatching.IsOddRed`. -/
theorem PerfectMatching.isOddRed_iff {n : ℕ} (M : PerfectMatching n) :
    M.IsOddRed ↔ Odd M.redCount := by rfl

/-- Decidability of `PerfectMatching.IsOddRed`. -/
instance {n : ℕ} (M : PerfectMatching n) : Decidable M.IsOddRed :=
  decidable_of_iff (M.redCount % 2 = 1) (by simp [PerfectMatching.IsOddRed, Nat.odd_iff])

/-- Predicate that a perfect matching `M` has an even number of red edges. -/
def PerfectMatching.IsEvenRed {n : ℕ} (M : PerfectMatching n) : Prop :=
  Even M.redCount

/-- Characterization of `PerfectMatching.IsEvenRed`. -/
theorem PerfectMatching.isEvenRed_iff {n : ℕ} (M : PerfectMatching n) :
    M.IsEvenRed ↔ Even M.redCount := by rfl

/-- Decidability of `PerfectMatching.IsEvenRed`. -/
instance {n : ℕ} (M : PerfectMatching n) : Decidable M.IsEvenRed :=
  decidable_of_iff (M.redCount % 2 = 0) (by simp [PerfectMatching.IsEvenRed, Nat.even_iff])

/-- The set `M_all(G_n)` of all odd-red perfect matchings of `G_n` (`parts/introduction.tex:34`). -/
abbrev OddRedMatching (n : ℕ) : Type :=
  { M : PerfectMatching n // M.IsOddRed }

/-- Exact bipartite matching polytope `P_{I_{n,k}}` (`parts/introduction.tex:25`):
convex hull of characteristic vectors of perfect matchings with exactly `k` red edges. -/
def exactMatchingPolytope (n k : ℕ) : Set (Edge n → ℝ) :=
  convexHull ℝ (Set.range fun M : { M : PerfectMatching n // M.redCount = k } ↦ M.1.charVec)

/-- Convex-hull formula for `exactMatchingPolytope n k`. -/
theorem exactMatchingPolytope_eq_convexHull (n k : ℕ) :
    exactMatchingPolytope n k =
      convexHull ℝ
        (Set.range fun M : { M : PerfectMatching n // M.redCount = k } ↦ M.1.charVec) := by
  rfl

/-- Odd-parity bipartite perfect matching polytope `P_{G_n}` (`parts/introduction.tex:34`):
convex hull of characteristic vectors of odd-red perfect matchings. -/
def oddParityMatchingPolytope (n : ℕ) : Set (Edge n → ℝ) :=
  convexHull ℝ (Set.range fun M : OddRedMatching n ↦ M.1.charVec)

/-- Convex-hull formula for `oddParityMatchingPolytope n`. -/
theorem oddParityMatchingPolytope_eq_convexHull (n : ℕ) :
    oddParityMatchingPolytope n =
      convexHull ℝ (Set.range fun M : OddRedMatching n ↦ M.1.charVec) := by rfl

/-- Even-parity bipartite perfect matching polytope (`parts/introduction.tex:47`):
convex hull of characteristic vectors of even-red perfect matchings. -/
def evenParityMatchingPolytope (n : ℕ) : Set (Edge n → ℝ) :=
  convexHull ℝ (Set.range fun M : { M : PerfectMatching n // M.IsEvenRed } ↦ M.1.charVec)

/-- Convex-hull formula for `evenParityMatchingPolytope n`. -/
theorem evenParityMatchingPolytope_eq_convexHull (n : ℕ) :
    evenParityMatchingPolytope n =
      convexHull ℝ
        (Set.range fun M : { M : PerfectMatching n // M.IsEvenRed } ↦ M.1.charVec) := by
  rfl

/-- A `{0, 1}`-valued vertex labeling `L : U ∪ V → {0, 1}` (`parts/relaxation.tex:12-14`),
encoded via Boolean labels on `U = Fin n` and `V = Fin n` (`true` represents `1`, `false`
represents `0`). -/
@[ext] structure Labeling (n : ℕ) : Type where
  /-- Labels on the left part `U = Fin n`. -/
  u : Fin n → Bool
  /-- Labels on the right part `V = Fin n`. -/
  v : Fin n → Bool
  deriving DecidableEq

/-- Equivalence between `Labeling n` and `(Fin n → Bool) × (Fin n → Bool)`. -/
def labelingEquiv (n : ℕ) : Labeling n ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun L := (L.u, L.v)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Labeling n`. -/
instance (n : ℕ) : Fintype (Labeling n) :=
  Fintype.ofEquiv _ (labelingEquiv n).symm

/-- Number of vertices labeled `1` (`true`) by `L`. -/
def Labeling.onesCount {n : ℕ} (L : Labeling n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ L.u i = true).card +
    (Finset.univ.filter fun j : Fin n ↦ L.v j = true).card

/-- Formula for `L.onesCount` as the sum of left and right `1`-counts. -/
theorem Labeling.onesCount_eq {n : ℕ} (L : Labeling n) :
    L.onesCount = (Finset.univ.filter fun i : Fin n ↦ L.u i = true).card +
      (Finset.univ.filter fun j : Fin n ↦ L.v j = true).card := by rfl

/-- Validity condition `|L⁻¹(1)| ≡ n (mod 2)` defining `L_all(G_n)` (`parts/relaxation.tex:13`). -/
def Labeling.IsOddParityValid {n : ℕ} (L : Labeling n) : Prop :=
  L.onesCount % 2 = n % 2

/-- Characterization of `Labeling.IsOddParityValid`. -/
theorem Labeling.isOddParityValid_iff {n : ℕ} (L : Labeling n) :
    L.IsOddParityValid ↔ L.onesCount % 2 = n % 2 := by rfl

/-- Decidability of `Labeling.IsOddParityValid`. -/
instance {n : ℕ} (L : Labeling n) : Decidable L.IsOddParityValid :=
  inferInstanceAs (Decidable (L.onesCount % 2 = n % 2))

/-- Validity condition `|L⁻¹(1)| ≢ n (mod 2)` for the even-red relaxation
(`parts/relaxation.tex:88-90`, Remark `rmk:even-matching`). -/
def Labeling.IsEvenParityValid {n : ℕ} (L : Labeling n) : Prop :=
  L.onesCount % 2 ≠ n % 2

/-- Characterization of `Labeling.IsEvenParityValid`. -/
theorem Labeling.isEvenParityValid_iff {n : ℕ} (L : Labeling n) :
    L.IsEvenParityValid ↔ L.onesCount % 2 ≠ n % 2 := by rfl

/-- Decidability of `Labeling.IsEvenParityValid`. -/
instance {n : ℕ} (L : Labeling n) : Decidable L.IsEvenParityValid :=
  inferInstanceAs (Decidable (L.onesCount % 2 ≠ n % 2))

/-- The set `L_all(G_n)` of all labelings with `|L⁻¹(1)| ≡ n (mod 2)`
(`parts/relaxation.tex:13`). -/
abbrev ValidLabeling (n : ℕ) : Type :=
  { L : Labeling n // L.IsOddParityValid }

/-- An edge `e = (u, v, c)` violates `L` (`e ∈ E_L`) iff either `L(u) = L(v)` and `c = blue`,
or `L(u) ≠ L(v)` and `c = red` (`parts/relaxation.tex:17-21`). -/
def Labeling.violates {n : ℕ} (L : Labeling n) (e : Edge n) : Prop :=
  (L.u e.u = L.v e.v ∧ e.c = .blue) ∨ (L.u e.u ≠ L.v e.v ∧ e.c = .red)

/-- Characterization of `Labeling.violates`. -/
theorem Labeling.violates_iff {n : ℕ} (L : Labeling n) (e : Edge n) :
    L.violates e ↔ (L.u e.u = L.v e.v ∧ e.c = .blue) ∨ (L.u e.u ≠ L.v e.v ∧ e.c = .red) := by rfl

/-- Decidability of `Labeling.violates`. -/
instance {n : ℕ} (L : Labeling n) (e : Edge n) : Decidable (L.violates e) :=
  inferInstanceAs (Decidable ((L.u e.u = L.v e.v ∧ e.c = .blue) ∨
    (L.u e.u ≠ L.v e.v ∧ e.c = .red)))

/-- An edge `e` is consistent (correct) with respect to `L` iff `¬ L.violates e`. -/
def Labeling.consistent {n : ℕ} (L : Labeling n) (e : Edge n) : Prop :=
  ¬ L.violates e

/-- `L.consistent e` iff `¬ L.violates e`. -/
theorem Labeling.consistent_iff_not_violates {n : ℕ} (L : Labeling n) (e : Edge n) :
    L.consistent e ↔ ¬ L.violates e := by rfl

/-- Decidability of `Labeling.consistent`. -/
instance {n : ℕ} (L : Labeling n) (e : Edge n) : Decidable (L.consistent e) :=
  inferInstanceAs (Decidable (¬ L.violates e))

/-- Characterization of edge consistency in terms of `L.u`, `L.v`, and `e.c`. -/
theorem Labeling.consistent_iff {n : ℕ} (L : Labeling n) (e : Edge n) :
    L.consistent e ↔ (e.c = .red ∧ L.u e.u = L.v e.v) ∨ (e.c = .blue ∧ L.u e.u ≠ L.v e.v) := by
  cases hc : e.c <;> simp [consistent, violates, hc]

/-- The set `E_L` of edges violating `L`. -/
def Labeling.violatingEdges {n : ℕ} (L : Labeling n) : Finset (Edge n) :=
  Finset.univ.filter fun e : Edge n ↦ L.violates e

/-- Membership in `L.violatingEdges`. -/
@[simp] theorem Labeling.mem_violatingEdges_iff {n : ℕ} (L : Labeling n) (e : Edge n) :
    e ∈ L.violatingEdges ↔ L.violates e := by
  simp [violatingEdges]

/-- Number of edges in a perfect matching `M` that violate `L`, i.e., `|M ∩ E_L|`. -/
def violationCount {n : ℕ} (M : PerfectMatching n) (L : Labeling n) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ L.violates (M.edge u)).card

/-- Formula for `violationCount M L` as a filtered cardinality over `Fin n`. -/
theorem violationCount_eq_card {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    violationCount M L = (Finset.univ.filter fun u : Fin n ↦ L.violates (M.edge u)).card := by rfl

/-- `violationCount M L` equals `(M.edgeSet ∩ L.violatingEdges).card`. -/
theorem violationCount_eq_card_inter {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    violationCount M L = (M.edgeSet ∩ L.violatingEdges).card := by
  rw [violationCount]
  refine Finset.card_bij (fun u _ ↦ M.edge u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_inter, PerfectMatching.edgeSet, Labeling.violatingEdges, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), Finset.mem_univ _, hu.2⟩
  · intro u₁ _ u₂ _ h
    exact M.edge_injective h
  · intro e he
    rw [Finset.mem_inter, PerfectMatching.edgeSet, Labeling.violatingEdges,
      Finset.mem_image, Finset.mem_filter] at he
    rcases he.1 with ⟨u, _, rfl⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, he.2.2⟩, rfl⟩

/-- `violationCount M L` is at most `n`. -/
theorem violationCount_le {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    violationCount M L ≤ n := by
  simpa [violationCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun u ↦ L.violates (M.edge u)))

/-- Mod-2 bit identity for a single matching edge:
`1_{violates} ≡ 1_{blue} + L(u) + L(v) (mod 2)`. -/
private theorem violates_zmod2_matching {n : ℕ} (M : PerfectMatching n) (L : Labeling n)
    (u : Fin n) :
    (if L.violates (M.edge u) then (1 : ZMod 2) else 0) =
      (if M.color u = .red then (0 : ZMod 2) else 1) +
        (if L.u u = true then (1 : ZMod 2) else 0) +
        (if L.v (M.perm u) = true then (1 : ZMod 2) else 0) := by
  cases hu : L.u u <;> cases hv : L.v (M.perm u) <;> cases hc : M.color u <;>
    simp only [Labeling.violates, PerfectMatching.edge, hu, hv, hc] <;> decide

/-- Exact mod-2 parity identity (`parts/relaxation.tex:75-78`):
for any perfect matching `M` and labeling `L`,
`(|M ∩ E_L| : ZMod 2) = (n : ZMod 2) + M.redCount + L.onesCount`. -/
theorem violationCount_zmod2 {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    (violationCount M L : ZMod 2) =
      (n : ZMod 2) + (M.redCount : ZMod 2) + (L.onesCount : ZMod 2) := by
  have hviol : (violationCount M L : ZMod 2) =
      ∑ u : Fin n, if L.violates (M.edge u) then (1 : ZMod 2) else 0 := by
    simp [violationCount, Finset.sum_boole]
  have hblue : (∑ u : Fin n, if M.color u = .red then (0 : ZMod 2) else 1) =
      (n : ZMod 2) + (M.redCount : ZMod 2) := by
    have hsplit : ∀ u : Fin n, (if M.color u = .red then (0 : ZMod 2) else 1) =
        1 + (if M.color u = .red then (1 : ZMod 2) else 0) := by
      intro u
      cases M.color u <;> decide
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, PerfectMatching.redCount, Finset.sum_boole]
  have hu : (∑ u : Fin n, if L.u u = true then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter fun i : Fin n ↦ L.u i = true).card : ZMod 2) := by
    simp [Finset.sum_boole]
  have hv : (∑ u : Fin n, if L.v (M.perm u) = true then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter fun j : Fin n ↦ L.v j = true).card : ZMod 2) := by
    rw [Equiv.sum_comp M.perm (fun j ↦ if L.v j = true then (1 : ZMod 2) else 0)]
    simp [Finset.sum_boole]
  rw [hviol]
  simp_rw [violates_zmod2_matching M L, Finset.sum_add_distrib]
  rw [hblue, hu, hv, Labeling.onesCount, Nat.cast_add]
  ring

/-- Mod-2 form of `violationCount_zmod2`:
`violationCount M L % 2 = (n + M.redCount + L.onesCount) % 2`. -/
theorem violationCount_mod_two {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    violationCount M L % 2 = (n + M.redCount + L.onesCount) % 2 := by
  have hz := violationCount_zmod2 M L
  have h1 : (violationCount M L : ZMod 2) = ((n + M.redCount + L.onesCount : ℕ) : ZMod 2) := by
    push_cast
    exact hz
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp h1

/-- **Claim 1 (`clm:parity`, `parts/relaxation.tex:66-79`)**, parity strengthening:
for every `M ∈ M_all(G_n)` and `L ∈ L_all(G_n)`, `|M ∩ E_L|` is odd. -/
theorem odd_violationCount_of_oddRed_of_valid {n : ℕ} {M : PerfectMatching n} {L : Labeling n}
    (hM : M.IsOddRed) (hL : L.IsOddParityValid) : Odd (violationCount M L) := by
  rw [Nat.odd_iff, violationCount_mod_two]
  have hM' : M.redCount % 2 = 1 := Nat.odd_iff.mp hM
  have hL' : L.onesCount % 2 = n % 2 := hL
  omega

/-- **Claim 1 (`clm:parity`, `parts/relaxation.tex:66-68`)**:
for every `M ∈ M_all(G_n)` and `L ∈ L_all(G_n)`, `|M ∩ E_L| ≥ 1`. -/
theorem claim_parity {n : ℕ} (M : OddRedMatching n) (L : ValidLabeling n) :
    1 ≤ violationCount M.1 L.1 := by
  have hodd := odd_violationCount_of_oddRed_of_valid M.2 L.2
  have hpos : violationCount M.1 L.1 ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact (Nat.not_odd_zero) hodd
  omega

/-- **Remark `rmk:even-matching` (`parts/relaxation.tex:88-90`)**:
for every even-red perfect matching `M` and labeling `L` with `|L⁻¹(1)| ≢ n (mod 2)`,
`|M ∩ E_L|` is odd and hence at least `1`. -/
theorem even_parity_violation_ge_one {n : ℕ} {M : PerfectMatching n} {L : Labeling n}
    (hM : M.IsEvenRed) (hL : L.IsEvenParityValid) : 1 ≤ violationCount M L := by
  have hmod := violationCount_mod_two M L
  have hM' : M.redCount % 2 = 0 := Nat.even_iff.mp hM
  have hL' : L.onesCount % 2 ≠ n % 2 := hL
  have h1 : violationCount M L % 2 = 1 := by omega
  omega

/-- Sum of `M.charVec` over edges violating `L` equals `violationCount M L`. -/
theorem sum_violating_charVec {n : ℕ} (M : PerfectMatching n) (L : Labeling n) :
    ∑ e ∈ L.violatingEdges, M.charVec e = (violationCount M L : ℝ) := by
  rw [violationCount_eq_card_inter]
  have hcongr : ∑ e ∈ L.violatingEdges, M.charVec e =
      ∑ e ∈ L.violatingEdges, if e ∈ M.edgeSet then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [PerfectMatching.charVec, PerfectMatching.mem_edgeSet_iff]
  rw [hcongr, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- Sum of `M.charVec` over all edges incident to left vertex `u` equals `1`. -/
theorem sum_left_incident_charVec {n : ℕ} (M : PerfectMatching n) (u : Fin n) :
    ∑ e : Edge n, (if e.u = u then M.charVec e else 0) = 1 := by
  have h : ∀ e : Edge n, (if e.u = u then M.charVec e else 0) =
      if e = M.edge u then (1 : ℝ) else 0 := by
    intro e
    by_cases h1 : e = M.edge u
    · subst h1
      simp [PerfectMatching.charVec, PerfectMatching.memEdge, PerfectMatching.edge]
    · by_cases h2 : e.u = u
      · simp only [h2, ↓reduceIte, PerfectMatching.charVec, h1]
        have hnot : ¬ M.memEdge e := by
          intro hm
          apply h1
          refine Edge.ext h2 ?_ ?_
          · rw [← hm.1, h2]; rfl
          · rw [← hm.2, h2]; rfl
        simp [hnot]
      · simp [h2, h1]
  simp_rw [h]
  simp

/-- Sum of `M.charVec` over all edges incident to right vertex `v` equals `1`. -/
theorem sum_right_incident_charVec {n : ℕ} (M : PerfectMatching n) (v : Fin n) :
    ∑ e : Edge n, (if e.v = v then M.charVec e else 0) = 1 := by
  let u₀ := M.perm.symm v
  have h : ∀ e : Edge n, (if e.v = v then M.charVec e else 0) =
      if e = M.edge u₀ then (1 : ℝ) else 0 := by
    intro e
    by_cases h1 : e = M.edge u₀
    · subst h1
      simp [u₀, PerfectMatching.charVec, PerfectMatching.memEdge, PerfectMatching.edge]
    · by_cases h2 : e.v = v
      · simp only [h2, ↓reduceIte, PerfectMatching.charVec, h1]
        have hnot : ¬ M.memEdge e := by
          intro hm
          apply h1
          have hu : e.u = u₀ := by
            apply M.perm.injective
            simp [u₀, hm.1, h2]
          refine Edge.ext hu ?_ ?_
          · rw [h2]; simp [u₀, PerfectMatching.edge]
          · rw [← hm.2, hu]; rfl
        simp [hnot]
      · simp [h2, h1]
  simp_rw [h]
  simp

/-- Index type for all linear inequalities in the relaxation `C_G` (`parts/relaxation.tex:82-86`):
left/right degree upper and lower bounds, edge nonnegativity bounds, and vertex-labeling
inequalities. -/
inductive RelaxationRow (n : ℕ) : Type
  | leftDegLe (u : Fin n)
  | leftDegGe (u : Fin n)
  | rightDegLe (v : Fin n)
  | rightDegGe (v : Fin n)
  | nonneg (e : Edge n)
  | labeling (L : ValidLabeling n)
  deriving DecidableEq

/-- `Fintype` instance on `RelaxationRow n`. -/
instance (n : ℕ) : Fintype (RelaxationRow n) :=
  Fintype.ofEquiv
    ((((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ Edge n) ⊕ ValidLabeling n)
    { toFun
        | .inl (.inl (.inl (.inl u))) => .leftDegLe u
        | .inl (.inl (.inl (.inr u))) => .leftDegGe u
        | .inl (.inl (.inr (.inl v))) => .rightDegLe v
        | .inl (.inl (.inr (.inr v))) => .rightDegGe v
        | .inl (.inr e) => .nonneg e
        | .inr L => .labeling L
      invFun
        | .leftDegLe u => .inl (.inl (.inl (.inl u)))
        | .leftDegGe u => .inl (.inl (.inl (.inr u)))
        | .rightDegLe v => .inl (.inl (.inr (.inl v)))
        | .rightDegGe v => .inl (.inl (.inr (.inr v)))
        | .nonneg e => .inl (.inr e)
        | .labeling L => .inr L
      left_inv x := by rcases x with (((x | x) | (x | x)) | x) | x <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Constraint matrix `A` for the relaxation `C_G` written as `A *ᵥ x ≤ b`
(`parts/relaxation.tex:82-86`). -/
def relaxationMatrix (n : ℕ) : Matrix (RelaxationRow n) (Edge n) ℝ :=
  Matrix.of fun row e ↦
    match row with
    | .leftDegLe u => if e.u = u then 1 else 0
    | .leftDegGe u => if e.u = u then -1 else 0
    | .rightDegLe v => if e.v = v then 1 else 0
    | .rightDegGe v => if e.v = v then -1 else 0
    | .nonneg e' => if e = e' then -1 else 0
    | .labeling L => if L.1.violates e then -1 else 0

/-- Right-hand side vector `b` for the relaxation `C_G` written as `A *ᵥ x ≤ b`
(`parts/relaxation.tex:82-86`). -/
def relaxationRHS (n : ℕ) : RelaxationRow n → ℝ
  | .leftDegLe _ => 1
  | .leftDegGe _ => -1
  | .rightDegLe _ => 1
  | .rightDegGe _ => -1
  | .nonneg _ => 0
  | .labeling _ => -1

/-- The relaxation polytope `{ x | A *ᵥ x ≤ b }` defined by `C_G`. -/
def relaxationPolytope (n : ℕ) : Set (Edge n → ℝ) :=
  { x | relaxationMatrix n *ᵥ x ≤ relaxationRHS n }

/-- Every odd-red perfect matching characteristic vector satisfies `C_G`
(`parts/relaxation.tex:93`). -/
theorem charVec_mem_relaxationPolytope {n : ℕ} (M : OddRedMatching n) :
    M.1.charVec ∈ relaxationPolytope n := by
  intro row
  cases row with
  | leftDegLe u =>
    change ∑ e : Edge n, (if e.u = u then (1 : ℝ) else 0) * M.1.charVec e ≤ 1
    have hsum : (∑ e : Edge n, (if e.u = u then (1 : ℝ) else 0) * M.1.charVec e) = 1 := by
      simpa [ite_mul] using sum_left_incident_charVec M.1 u
    linarith
  | leftDegGe u =>
    change ∑ e : Edge n, (if e.u = u then (-1 : ℝ) else 0) * M.1.charVec e ≤ -1
    have hsum : (∑ e : Edge n, (if e.u = u then (-1 : ℝ) else 0) * M.1.charVec e) = -1 := by
      have : ∀ e : Edge n, (if e.u = u then (-1 : ℝ) else 0) * M.1.charVec e =
          -(if e.u = u then M.1.charVec e else 0) := by
        intro e; split_ifs <;> ring
      simp_rw [this, Finset.sum_neg_distrib, sum_left_incident_charVec]
    linarith
  | rightDegLe v =>
    change ∑ e : Edge n, (if e.v = v then (1 : ℝ) else 0) * M.1.charVec e ≤ 1
    have hsum : (∑ e : Edge n, (if e.v = v then (1 : ℝ) else 0) * M.1.charVec e) = 1 := by
      simpa [ite_mul] using sum_right_incident_charVec M.1 v
    linarith
  | rightDegGe v =>
    change ∑ e : Edge n, (if e.v = v then (-1 : ℝ) else 0) * M.1.charVec e ≤ -1
    have hsum : (∑ e : Edge n, (if e.v = v then (-1 : ℝ) else 0) * M.1.charVec e) = -1 := by
      have : ∀ e : Edge n, (if e.v = v then (-1 : ℝ) else 0) * M.1.charVec e =
          -(if e.v = v then M.1.charVec e else 0) := by
        intro e; split_ifs <;> ring
      simp_rw [this, Finset.sum_neg_distrib, sum_right_incident_charVec]
    linarith
  | nonneg e' =>
    change ∑ e : Edge n, (if e = e' then (-1 : ℝ) else 0) * M.1.charVec e ≤ 0
    have hsum : (∑ e : Edge n, (if e = e' then (-1 : ℝ) else 0) * M.1.charVec e) =
        -M.1.charVec e' := by
      simp [ite_mul]
    rw [hsum]
    have h0 : 0 ≤ M.1.charVec e' := by
      simp only [PerfectMatching.charVec]; split_ifs <;> norm_num
    linarith
  | labeling L =>
    change ∑ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e ≤ -1
    have hsum : (∑ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e) =
        -(violationCount M.1 L.1 : ℝ) := by
      have : ∀ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e =
          -(if e ∈ L.1.violatingEdges then M.1.charVec e else 0) := by
        intro e
        simp only [Labeling.violatingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> ring
      simp_rw [this, Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      rw [sum_violating_charVec]
    rw [hsum]
    have h1 : (1 : ℝ) ≤ (violationCount M.1 L.1 : ℝ) := by exact_mod_cast claim_parity M L
    linarith

/-- The odd-parity matching polytope `P_{G_n}` is contained in `relaxationPolytope n`. -/
theorem oddParityMatchingPolytope_subset_relaxation (n : ℕ) :
    oddParityMatchingPolytope n ⊆ relaxationPolytope n :=
  convexHull_range_subset_setOf_mulVec_le (fun M ↦ charVec_mem_relaxationPolytope M)

/-- The slack matrix `S(P_{G_n}, C_{G_n})` indexed by `OddRedMatching n` (rows) and
`RelaxationRow n` (columns), matching the row-by-vertex convention of `parts/preliminaries.tex:9`.
-/
def relaxationSlackMatrix (n : ℕ) : Matrix (OddRedMatching n) (RelaxationRow n) ℝ :=
  ((relaxationMatrix n).slackMatrix (relaxationRHS n) fun M : OddRedMatching n ↦ M.1.charVec)ᵀ

/-- The labeling submatrix of `S(P_{G_n}, C_{G_n})` indexed by `OddRedMatching n × ValidLabeling n`.
Its `(M, L)` entry is `|M ∩ E_L| - 1`. -/
def labelingSlackMatrix (n : ℕ) : Matrix (OddRedMatching n) (ValidLabeling n) ℝ :=
  Matrix.of fun M L ↦ (violationCount M.1 L.1 : ℝ) - 1

/-- Entry formula for `labelingSlackMatrix n`. -/
@[simp] theorem labelingSlackMatrix_apply (n : ℕ) (M : OddRedMatching n) (L : ValidLabeling n) :
    labelingSlackMatrix n M L = (violationCount M.1 L.1 : ℝ) - 1 := by rfl

/-- Every entry of `labelingSlackMatrix n` equals the corresponding labeling column of
`relaxationSlackMatrix n`. -/
theorem labelingSlackMatrix_eq_submatrix (n : ℕ) :
    labelingSlackMatrix n = (relaxationSlackMatrix n).submatrix id RelaxationRow.labeling := by
  ext M L
  simp only [labelingSlackMatrix, relaxationSlackMatrix, Matrix.submatrix_apply,
    Matrix.transpose_apply, Matrix.slackMatrix_apply, Matrix.of_apply, id_eq, relaxationRHS]
  change (violationCount M.1 L.1 : ℝ) - 1 =
    -1 - ∑ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e
  have hsum : (∑ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e) =
      -(violationCount M.1 L.1 : ℝ) := by
    have : ∀ e : Edge n, (if L.1.violates e then (-1 : ℝ) else 0) * M.1.charVec e =
        -(if e ∈ L.1.violatingEdges then M.1.charVec e else 0) := by
      intro e
      simp only [Labeling.violatingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [this, Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [sum_violating_charVec]
  rw [hsum]
  ring

/-- The labeling slack matrix has nonnegative rank at most that of the full relaxation slack matrix.
-/
theorem nonnegRank_labelingSlackMatrix_le (n : ℕ) :
    (labelingSlackMatrix n).nonnegRank ≤ (relaxationSlackMatrix n).nonnegRank := by
  rw [labelingSlackMatrix_eq_submatrix]
  exact Matrix.nonnegRank_submatrix_le _ id RelaxationRow.labeling

/-- Every entry of `labelingSlackMatrix n` is nonnegative and at most `n - 1`. -/
theorem labelingSlackMatrix_bounds {n : ℕ} (M : OddRedMatching n) (L : ValidLabeling n) :
    0 ≤ labelingSlackMatrix n M L ∧ labelingSlackMatrix n M L ≤ (n : ℝ) - 1 := by
  simp only [labelingSlackMatrix, Matrix.of_apply]
  have h1 : (1 : ℝ) ≤ (violationCount M.1 L.1 : ℝ) := by exact_mod_cast claim_parity M L
  have h2 : (violationCount M.1 L.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast violationCount_le M.1 L.1
  constructor <;> linarith

/-- **Yannakakis's Factorization Theorem** (`parts/preliminaries.tex:13-15`, recall from
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`):
for a nontrivial polytope `P = {x | A *ᵥ x ≤ b} = conv(range V)` with finitely many inequalities
and vertices, `xc(P) = rank₊(S(P, C))`. -/
theorem yannakakis_factorization {ι μ ν : Type*} [Fintype ι] [Finite μ] [Finite ν]
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : P = { x | A *ᵥ x ≤ b }) (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) :
    extensionComplexity P = (A.slackMatrix b V)ᵀ.nonnegRank := by
  rw [Matrix.nonnegRank_transpose]
  exact extensionComplexity_eq_nonnegRank_slackMatrix hA hV hP

/-- **Corollary 1 (`coro:nrlbxc`, `parts/preliminaries.tex:19-21`)**, recall from
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`:
if `P = conv(range V)` is nontrivial and feasible with respect to `A *ᵥ x ≤ b`, then
`rank₊(S(P, C)) ≤ xc(P)`. -/
theorem nonnegRank_slackMatrix_le_xc {ι μ ν : Type*} [Fintype ι] [Finite ν]
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) :
    (A.slackMatrix b V)ᵀ.nonnegRank ≤ extensionComplexity P := by
  rw [Matrix.nonnegRank_transpose]
  exact nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le hA hV hP

/-- For `n ≥ 2`, `oddParityMatchingPolytope n` is nontrivial (contains at least two distinct
odd-red perfect matchings). -/
theorem oddParityMatchingPolytope_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    (oddParityMatchingPolytope n).Nontrivial := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let M₁ : PerfectMatching n := ⟨Equiv.refl (Fin n), fun u ↦ if u = i0 then .red else .blue⟩
  let M₂ : PerfectMatching n := ⟨Equiv.refl (Fin n), fun u ↦ if u = i1 then .red else .blue⟩
  have hM₁ : M₁.IsOddRed := by
    change Odd
      (Finset.univ.filter fun u : Fin n ↦ (if u = i0 then Color.red else Color.blue) = .red).card
    have hf : (Finset.univ.filter fun u : Fin n ↦
        (if u = i0 then Color.red else Color.blue) = .red) = {i0} := by
      ext u; by_cases h : u = i0 <;> simp [h]
    rw [hf, Finset.card_singleton]
    exact odd_one
  have hM₂ : M₂.IsOddRed := by
    change Odd
      (Finset.univ.filter fun u : Fin n ↦ (if u = i1 then Color.red else Color.blue) = .red).card
    have hf : (Finset.univ.filter fun u : Fin n ↦
        (if u = i1 then Color.red else Color.blue) = .red) = {i1} := by
      ext u; by_cases h : u = i1 <;> simp [h]
    rw [hf, Finset.card_singleton]
    exact odd_one
  refine ⟨M₁.charVec, subset_convexHull ℝ _ ⟨⟨M₁, hM₁⟩, rfl⟩,
    M₂.charVec, subset_convexHull ℝ _ ⟨⟨M₂, hM₂⟩, rfl⟩, fun h ↦ ?_⟩
  have heq := PerfectMatching.charVec_injective h
  have hc := congrFun (congrArg PerfectMatching.color heq) i0
  simp [M₁, M₂, h01] at hc

/-- For `n ≥ 2`, the nonnegative rank of `relaxationSlackMatrix n` (and hence of
`labelingSlackMatrix n`) lower-bounds `extensionComplexity (oddParityMatchingPolytope n)`. -/
theorem nonnegRank_relaxationSlackMatrix_le_xc {n : ℕ} (hn : 2 ≤ n) :
    (relaxationSlackMatrix n).nonnegRank ≤ extensionComplexity (oddParityMatchingPolytope n) :=
  nonnegRank_slackMatrix_le_xc (fun _ hx ↦ oddParityMatchingPolytope_subset_relaxation n hx)
    rfl (oddParityMatchingPolytope_nontrivial hn)

end Papers.arxiv_2211_09106
