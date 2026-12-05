module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2202_01660.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Section 4 Foundations: Treewidth Minor Lemmas, Cost Decomposition, and Remark 1

This module establishes the shared graph-theoretic and cost-decomposition machinery for
Section 4 (`sec:opt`) of `arXiv:2202.01660` (`main.tex:387-492`):

* **Treewidth graph lemmas** (`main.tex:489-491`):
  `exists_degree_le_treewidth` (every nonempty finite graph `G` has a vertex of degree at most
  `G.treewidth`), `isMinor_of_elimVertex_le_two`, and `treewidth_elimVertex_le`.
* **Cost decomposition for `Δ_i ≤ 1`** (`main.tex:418-419`): `uncondCost`, `edgeCost`,
  `hasDepEdge`, `undirNeighbors`, `totalDissat_eq_sum_uncond_add_edge`, and their
  polynomial-time (`ComputableInPolyTime`) certificates.
* **Remark 1 (`rem:N(y)=3`, `main.tex:469-473`)**: `remark1Profile` and
  `remark1_degree_three_not_inDegree_one`, proving that eliminating a vertex of degree `3` can
  produce a reduced cost function unrealizable by any profile with `Δ_i ≤ 1`.
-/

public section

namespace Papers.arxiv_2202_01660

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Treewidth and graph minor lemmas (`main.tex:489-491`) -/

/-- Every nonempty finite simple graph `G` has a vertex of degree at most `G.treewidth`
(Bodlaender 1998, as cited at `main.tex:491`; proved directly from `PaperLib` chordal completion
duality and Dirac's simplicial vertex theorem). -/
theorem exists_degree_le_treewidth {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, G.degree v ≤ G.treewidth := by
  classical
  obtain ⟨G', hle, hch, hcl⟩ :=
    (SimpleGraph.treewidth_le_iff_exists_isChordal_supergraph (G := G) (k := G.treewidth)).mp
      le_rfl
  obtain ⟨v, hv⟩ := hch.exists_isSimplicial
  refine ⟨v, ?_⟩
  let s : Finset V := insert v (G'.neighborFinset v)
  have hs_cl : G'.IsClique (s : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.coe_neighborFinset, SimpleGraph.isClique_insert]
    exact ⟨SimpleGraph.isSimplicial_iff.mp hv, fun w hw _ => hw⟩
  have hcard_le : s.card ≤ G.treewidth + 1 := hs_cl.card_le_cliqueNum.trans hcl
  have hnotmem : v ∉ G'.neighborFinset v := G'.notMem_neighborFinset_self v
  have hs_card : s.card = G'.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_le : G.degree v ≤ G'.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw => by
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hle hw
  omega

/-- Eliminating a vertex `y` from `G` and optionally adding an edge between two neighbors
`f x₀, f z₀` of `y` produces a minor of `G` (`main.tex:491`). -/
theorem isMinor_of_elimVertex_le_two {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : W → V} (hf : Function.Injective f)
    {y : V} (hy : ∀ w : W, f w ≠ y)
    (hedge :
      (∀ u v : W, H.Adj u v → G.Adj (f u) (f v)) ∨
      ∃ x₀ z₀ : W, x₀ ≠ z₀ ∧ G.Adj (f x₀) y ∧ G.Adj (f z₀) y ∧
        ∀ u v : W, H.Adj u v →
          G.Adj (f u) (f v) ∨ (u = x₀ ∧ v = z₀) ∨ (u = z₀ ∧ v = x₀)) :
    SimpleGraph.IsMinor H G := by
  classical
  rcases hedge with hsub | ⟨x₀, z₀, _hxz, hxy, hzy, hcase⟩
  · exact SimpleGraph.IsMinor.of_injective_of_adj hf fun u v hadj => hsub u v hadj
  · let B : W → Set V := fun w => if w = x₀ then {f x₀, y} else {f w}
    refine (SimpleGraph.isMinor_iff H G).mpr ⟨B, (SimpleGraph.isMinorModel_iff H G B).mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = x₀
      · exact ⟨f x₀, by simp [B, hw]⟩
      · exact ⟨f w, by simp [B, hw]⟩
    · intro w
      by_cases hw : w = x₀
      · have hBw : B w = {f x₀, y} := by simp [B, hw]
        rw [hBw]
        refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨⟨f x₀, by simp⟩⟩⟩
        have hstep : (G.induce ({f x₀, y} : Set V)).Adj ⟨f x₀, by simp⟩ ⟨y, by simp⟩ := hxy
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons hstep.symm SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.nil⟩
      · have hBw : B w = {f w} := by simp [B, hw]
        rw [hBw]
        refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, ⟨⟨f w, rfl⟩⟩⟩
        simp only [Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact ⟨SimpleGraph.Walk.nil⟩
    · intro u v huv
      rw [Set.disjoint_left]
      intro a hau hav
      by_cases hu : u = x₀ <;> by_cases hv : v = x₀
      · exact huv (hu.trans hv.symm)
      · simp only [B, hu, hv, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hau hav
        rcases hau with rfl | rfl
        · exact hv (hf hav.symm)
        · exact hy v hav.symm
      · simp only [B, hu, hv, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hau hav
        rcases hav with rfl | rfl
        · exact hu (hf hau.symm)
        · exact hy u hau.symm
      · simp only [B, hu, hv, ↓reduceIte, Set.mem_singleton_iff] at hau hav
        exact huv (hf (hau.symm.trans hav))
    · intro u v hadj
      rcases hcase u v hadj with hG | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨f u, ?_, f v, ?_, hG⟩
        · by_cases hu : u = x₀ <;> simp [B, hu]
        · by_cases hv : v = x₀ <;> simp [B, hv]
      · rw [hu, hv]
        refine ⟨y, by simp [B], f z₀, ?_, hzy.symm⟩
        by_cases hz : z₀ = x₀ <;> simp [B, hz]
      · rw [hu, hv]
        refine ⟨f z₀, ?_, y, by simp [B], hzy⟩
        by_cases hz : z₀ = x₀ <;> simp [B, hz]

/-- Treewidth does not increase under eliminating a vertex `y` and optionally connecting two of
its neighbors (`main.tex:491`). -/
theorem treewidth_elimVertex_le {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : W → V} (hf : Function.Injective f)
    {y : V} (hy : ∀ w : W, f w ≠ y)
    (hedge :
      (∀ u v : W, H.Adj u v → G.Adj (f u) (f v)) ∨
      ∃ x₀ z₀ : W, x₀ ≠ z₀ ∧ G.Adj (f x₀) y ∧ G.Adj (f z₀) y ∧
        ∀ u v : W, H.Adj u v →
          G.Adj (f u) (f v) ∨ (u = x₀ ∧ v = z₀) ∨ (u = z₀ ∧ v = x₀)) :
    H.treewidth ≤ G.treewidth :=
  (isMinor_of_elimVertex_le_two hf hy hedge).treewidth_le

/-! ### Cost decomposition and global neighborhoods for `Δ_i ≤ 1` (`main.tex:418-419`) -/

/-- Unconditional dissatisfaction count `c(y_b)` (`main.tex:419`): number of voters who cast an
unconditional ballot on issue `y` and are dissatisfied with outcome `b`. -/
def uncondCost (P : Profile) (y : ℕ) (b : Bool) : ℕ :=
  P.ballots.countP fun v =>
    let ib := v.getD y default
    ib.preds.isEmpty && !ib.approved.contains ([], b)

/-- Conditional edge dissatisfaction count `c(x_a, y_b)` (`main.tex:418`): number of voters
whose ballot on issue `y` depends solely on `x` (`preds = [x]`) and who are dissatisfied with
`(x = a, y = b)`. -/
def edgeCost (P : Profile) (x y : ℕ) (a b : Bool) : ℕ :=
  P.ballots.countP fun v =>
    let ib := v.getD y default
    (ib.preds == [x]) && !ib.approved.contains ([a], b)

/-- `uncondCost` is at most `P.numVoters`. -/
theorem uncondCost_le_numVoters (P : Profile) (y : ℕ) (b : Bool) :
    uncondCost P y b ≤ P.numVoters :=
  List.countP_le_length

/-- `edgeCost` is at most `P.numVoters`. -/
theorem edgeCost_le_numVoters (P : Profile) (x y : ℕ) (a b : Bool) :
    edgeCost P x y a b ≤ P.numVoters :=
  List.countP_le_length

/-- If `(x, y)` is not a directed edge of the global dependency graph, then `edgeCost = 0`. -/
theorem edgeCost_eq_zero_of_not_globalDepAdj {P : Profile} (hP : P.WellFormed)
    {x y : Fin P.numIssues} (hno : ¬P.globalDepAdj x y) (a b : Bool) :
    edgeCost P x.val y.val a b = 0 := by
  unfold edgeCost
  rw [List.countP_eq_zero]
  intro v hv htrue
  simp only [Bool.and_eq_true, beq_iff_eq] at htrue
  have hy : y.val < v.length := by rw [hP.ballot_length hv]; exact y.isLt
  rw [List.getD_eq_getElem _ _ hy] at htrue
  apply hno
  rw [Profile.globalDepAdj_iff]
  refine ⟨v, hv, hy, ?_⟩
  rw [htrue.1]
  exact List.mem_singleton_self _

/-- In a well-formed profile, `edgeCost P y y a b = 0` (no self-loops). -/
theorem edgeCost_self_eq_zero {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (a b : Bool) :
    edgeCost P y.val y.val a b = 0 := by
  refine edgeCost_eq_zero_of_not_globalDepAdj hP ?_ a b
  rw [Profile.globalDepAdj_iff]
  rintro ⟨v, hv, hy, hmem⟩
  exact hP.preds_ne hv hy hmem rfl

/-- Boolean test for whether directed edge `(u, v)` appears in the global dependency graph. -/
def hasDepEdge (P : Profile) (u v : ℕ) : Bool :=
  P.ballots.any fun b => (b.getD v default).preds.contains u

/-- `hasDepEdge` agrees with `Profile.globalDepAdj` on well-formed profiles. -/
theorem hasDepEdge_eq_true_iff {P : Profile} (hP : P.WellFormed) (u v : Fin P.numIssues) :
    hasDepEdge P u.val v.val = true ↔ P.globalDepAdj u v := by
  rw [Profile.globalDepAdj_iff]
  unfold hasDepEdge
  simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hmem⟩
    have hv : v.val < b.length := by rw [hP.ballot_length hb]; exact v.isLt
    rw [List.getD_eq_getElem _ _ hv] at hmem
    exact ⟨b, hb, hv, hmem⟩
  · rintro ⟨b, hb, hv, hmem⟩
    refine ⟨b, hb, ?_⟩
    rw [List.getD_eq_getElem _ _ hv]
    exact hmem

/-- Ordered duplicate-free list of neighbors `N(y)` of issue `y` in the global dependency graph
(`main.tex:404`). -/
def undirNeighbors (P : Profile) (y : ℕ) : List ℕ :=
  (List.range P.numIssues).filter fun u => !(u == y) && (hasDepEdge P u y || hasDepEdge P y u)

/-- `undirNeighbors P y` is duplicate-free. -/
theorem undirNeighbors_nodup (P : Profile) (y : ℕ) : (undirNeighbors P y).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Membership in `undirNeighbors P y` characterizes adjacency to `y` in `P.globalUndirGraph`. -/
theorem mem_undirNeighbors_iff {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (u : ℕ) :
    u ∈ undirNeighbors P y.val ↔
      ∃ hu : u < P.numIssues, P.globalUndirGraph.Adj y ⟨u, hu⟩ := by
  unfold undirNeighbors
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨hu, hne, h1 | h2⟩
    · refine ⟨hu, (P.globalUndirGraph_adj_iff hP y ⟨u, hu⟩).mpr
        (Or.inr ((hasDepEdge_eq_true_iff hP ⟨u, hu⟩ y).mp h1))⟩
    · refine ⟨hu, (P.globalUndirGraph_adj_iff hP y ⟨u, hu⟩).mpr
        (Or.inl ((hasDepEdge_eq_true_iff hP y ⟨u, hu⟩).mp h2))⟩
  · rintro ⟨hu, hadj⟩
    have hne : u ≠ y.val := fun h => hadj.ne (Fin.ext h.symm)
    refine ⟨hu, hne, ?_⟩
    rcases (P.globalUndirGraph_adj_iff hP y ⟨u, hu⟩).mp hadj with h1 | h2
    · exact Or.inr ((hasDepEdge_eq_true_iff hP y ⟨u, hu⟩).mpr h1)
    · exact Or.inl ((hasDepEdge_eq_true_iff hP ⟨u, hu⟩ y).mpr h2)

/-- The length of `undirNeighbors P y` equals `P.globalUndirGraph.degree y`. -/
theorem length_undirNeighbors_eq_degree {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) [DecidableRel P.globalUndirGraph.Adj] :
    (undirNeighbors P y.val).length = P.globalUndirGraph.degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnodup := undirNeighbors_nodup P y.val
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun u hu => ⟨u, ((mem_undirNeighbors_iff hP y u).mp
      (List.mem_toFinset.mp hu)).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    exact ((mem_undirNeighbors_iff hP y u).mp (List.mem_toFinset.mp hu)).2
  · intro u₁ _ u₂ _ h
    exact congrArg Fin.val h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    exact ⟨v.val, List.mem_toFinset.mpr ((mem_undirNeighbors_iff hP y v.val).mpr ⟨v.isLt, hv⟩),
      rfl⟩

/-- Helper rewriting `List.countP` as a finite sum over `Fin l.length`. -/
theorem countP_eq_sum_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ∑ i : Fin l.length, if p l[i] then 1 else 0 := by
  rw [List.countP_eq_length_filter]
  have h1 : (l.filter p).length = (l.map fun a => if p a = true then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      · simp only [↓reduceIte, List.length_cons, ih, Nat.add_comm]
  rw [h1, ← Fin.sum_univ_fun_getElem l (fun a => if p a = true then 1 else 0)]
  rfl

/-- `uncondCost` as a finite sum over voters. -/
theorem uncondCost_eq_sum (P : Profile) (y : ℕ) (b : Bool) :
    uncondCost P y b =
      ∑ i : Fin P.numVoters,
        if (P.ballots[i].getD y default).preds.isEmpty &&
            !(P.ballots[i].getD y default).approved.contains ([], b) then 1 else 0 := by
  unfold uncondCost
  rw [countP_eq_sum_fin]
  rfl

/-- `edgeCost` as a finite sum over voters. -/
theorem edgeCost_eq_sum (P : Profile) (x y : ℕ) (a b : Bool) :
    edgeCost P x y a b =
      ∑ i : Fin P.numVoters,
        if ((P.ballots[i].getD y default).preds == [x]) &&
            !(P.ballots[i].getD y default).approved.contains ([a], b) then 1 else 0 := by
  unfold edgeCost
  rw [countP_eq_sum_fin]
  rfl

/-- **Cost decomposition (`main.tex:418-419`)**: when `P` is well-formed and every voter has
maximum in-degree at most `1`, the total dissatisfaction of any assignment `s` decomposes into
the sum of unconditional costs `c(y_{s_y})` and pairwise edge costs `c(x_{s_x}, y_{s_y})`. -/
theorem totalDissat_eq_sum_uncond_add_edge {P : Profile}
    (hP : P.WellFormed) (hdeg : P.InDegreeLe 1) (s : ℕ → Bool) :
    P.totalDissat s =
      (∑ y : Fin P.numIssues, uncondCost P y.val (s y.val)) +
      ∑ x : Fin P.numIssues, ∑ y : Fin P.numIssues,
        edgeCost P x.val y.val (s x.val) (s y.val) := by
  rw [P.totalDissat_eq_sum]
  have hvoter : ∀ i : Fin P.numVoters,
      voterDissat P.ballots[i] s =
        ∑ y : Fin P.numIssues,
          ((if (P.ballots[i].getD y.val default).preds.isEmpty &&
              !(P.ballots[i].getD y.val default).approved.contains ([], s y.val)
            then 1 else 0) +
           ∑ x : Fin P.numIssues,
            if ((P.ballots[i].getD y.val default).preds == [x.val]) &&
                !(P.ballots[i].getD y.val default).approved.contains ([s x.val], s y.val)
            then 1 else 0) := by
    intro i
    have hbi := List.getElem_mem i.isLt
    have hlen : P.ballots[i].length = P.numIssues := hP.ballot_length hbi
    rw [voterDissat_eq_sum]
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun j _ => ?_
    simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ j.isLt]
    let ib := P.ballots[i][j]
    have hdeg_ib : ib.preds.length ≤ 1 := hdeg.preds_length_le hbi (List.getElem_mem j.isLt)
    change (if ib.isDissatisfied s j.val = true then 1 else 0) =
      (if ib.preds.isEmpty && !ib.approved.contains ([], s j.val) then 1 else 0) +
      ∑ x : Fin P.numIssues,
        if (ib.preds == [x.val]) && !ib.approved.contains ([s x.val], s j.val) then 1 else 0
    rw [ib.isDissatisfied_eq_not_contains]
    cases hp : ib.preds with
    | nil =>
      simp
    | cons u rest =>
      have hrest : rest = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hp] at hdeg_ib; simpa using hdeg_ib)
      subst hrest
      have hu_lt : u < P.numIssues :=
        hP.preds_lt hbi j.isLt (by change u ∈ ib.preds; rw [hp]; exact List.mem_cons_self ..)
      have hsum_single :
          (∑ x : Fin P.numIssues,
            if (([u] : List ℕ) == [x.val]) && !ib.approved.contains ([s x.val], s j.val)
            then 1 else 0) =
          if !ib.approved.contains ([s u], s j.val) then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨u, hu_lt⟩]
        · simp
        · intro x _ hne
          have hnev : u ≠ x.val := fun h => hne (Fin.ext h.symm)
          simp [hnev]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [List.map_cons, List.map_nil, List.isEmpty_cons, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsum_single]
  simp_rw [hvoter, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold uncondCost
    rw [countP_eq_sum_fin]
    rfl
  · calc
      ∑ i : Fin P.numVoters, ∑ y : Fin P.numIssues, ∑ x : Fin P.numIssues,
          (if ((P.ballots[i].getD y.val default).preds == [x.val]) &&
              !(P.ballots[i].getD y.val default).approved.contains ([s x.val], s y.val)
            then 1 else 0)
        = ∑ y : Fin P.numIssues, ∑ i : Fin P.numVoters, ∑ x : Fin P.numIssues,
          (if ((P.ballots[i].getD y.val default).preds == [x.val]) &&
              !(P.ballots[i].getD y.val default).approved.contains ([s x.val], s y.val)
            then 1 else 0) := Finset.sum_comm
      _ = ∑ y : Fin P.numIssues, ∑ x : Fin P.numIssues, ∑ i : Fin P.numVoters,
          (if ((P.ballots[i].getD y.val default).preds == [x.val]) &&
              !(P.ballots[i].getD y.val default).approved.contains ([s x.val], s y.val)
            then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin P.numIssues, ∑ y : Fin P.numIssues, ∑ i : Fin P.numVoters,
          (if ((P.ballots[i].getD y.val default).preds == [x.val]) &&
              !(P.ballots[i].getD y.val default).approved.contains ([s x.val], s y.val)
            then 1 else 0) := Finset.sum_comm
      _ = ∑ x : Fin P.numIssues, ∑ y : Fin P.numIssues,
          edgeCost P x.val y.val (s x.val) (s y.val) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          unfold edgeCost
          rw [countP_eq_sum_fin]
          rfl

/-! ### Polynomial-time computability of cost and neighborhood primitives -/

/-- `uncondCost P y b` is computable in polynomial time (in unary). -/
@[fun_prop]
theorem computableInPolyTime_uncondCost (b : Bool) :
    ComputableInPolyTime (fun p : Profile × ℕ => uncondCost p.1 p.2 b)
      (encPair encProfile encUnary) encUnary := by
  unfold uncondCost
  fun_prop

/-- `edgeCost P x y a b` is computable in polynomial time (in unary). -/
@[fun_prop]
theorem computableInPolyTime_edgeCost (a b : Bool) :
    ComputableInPolyTime (fun p : (Profile × ℕ) × ℕ => edgeCost p.1.1 p.1.2 p.2 a b)
      (encPair (encPair encProfile encUnary) encUnary) encUnary := by
  unfold edgeCost
  fun_prop

/-- `hasDepEdge P u v` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hasDepEdge :
    ComputableInPolyTime (fun p : (Profile × ℕ) × ℕ => hasDepEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encProfile encUnary) encUnary) encBool := by
  unfold hasDepEdge
  fun_prop

/-- `undirNeighbors P y` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_undirNeighbors :
    ComputableInPolyTime (fun p : Profile × ℕ => undirNeighbors p.1 p.2)
      (encPair encProfile encUnary) (encList encUnary) := by
  let encQ := encPair (encPair encProfile encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.1) encQ encProfile := by
    fun_prop
  have hY : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.2) encQ encUnary := by
    fun_prop
  have hU : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.2) encQ encUnary := by
    fun_prop
  have hne : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => !(q.2 == q.1.2)) encQ encBool :=
    bool_not.comp (unary_beq' hU hY)
  have h1 : ComputableInPolyTime
      (fun q : (Profile × ℕ) × ℕ => hasDepEdge q.1.1 q.2 q.1.2) encQ encBool :=
    computableInPolyTime_hasDepEdge.comp ((hP.prod hU).prod hY)
  have h2 : ComputableInPolyTime
      (fun q : (Profile × ℕ) × ℕ => hasDepEdge q.1.1 q.1.2 q.2) encQ encBool :=
    computableInPolyTime_hasDepEdge.comp ((hP.prod hY).prod hU)
  have htest : ComputableInPolyTime
      (fun q : (Profile × ℕ) × ℕ =>
        !(q.2 == q.1.2) && (hasDepEdge q.1.1 q.2 q.1.2 || hasDepEdge q.1.1 q.1.2 q.2))
      encQ encBool := by
    fun_prop
  unfold undirNeighbors
  exact filterWithInput
    (range.comp (computableInPolyTime_profile_numIssues.comp (fst encProfile encUnary))) htest

/-! ### Remark 1 (`rem:N(y)=3`, `main.tex:469-473`) -/

/-- Unconditional always-satisfied issue ballot `{d_j, d̄_j}`. -/
def alwaysSatBallot : IssueBallot :=
  ⟨[], [([], false), ([], true)]⟩

/-- `alwaysSatBallot` has no predecessors. -/
theorem alwaysSatBallot_preds : alwaysSatBallot.preds = [] := by rfl

/-- `alwaysSatBallot` approves both truth values unconditionally. -/
theorem alwaysSatBallot_approved :
    alwaysSatBallot.approved = [([], false), ([], true)] := by rfl

/-- `alwaysSatBallot` is never dissatisfied. -/
theorem alwaysSatBallot_isDissatisfied (s : ℕ → Bool) (j : ℕ) :
    alwaysSatBallot.isDissatisfied s j = false := by
  rw [IssueBallot.isDissatisfied_eq_not_contains]
  cases s j <;> rfl

/-- The 4-issue, 5-voter profile witnessing Remark 1 (`main.tex:469-473`): every voter has
in-degree `≤ 1`, issue `3` (`y`) has `|N(y)| = 3` (neighbors `0, 1, 2`), and eliminating `y`
produces the reduced cost `c*(x, z, w) = min(2, x + z + w)`. -/
def remark1Profile : Profile where
  numIssues := 4
  ballots :=
    [ [alwaysSatBallot, alwaysSatBallot, alwaysSatBallot, ⟨[], [([], false)]⟩],
      [alwaysSatBallot, alwaysSatBallot, alwaysSatBallot, ⟨[], [([], false)]⟩],
      [alwaysSatBallot, alwaysSatBallot, alwaysSatBallot,
        ⟨[0], [([false], false), ([false], true), ([true], true)]⟩],
      [alwaysSatBallot, alwaysSatBallot, alwaysSatBallot,
        ⟨[1], [([false], false), ([false], true), ([true], true)]⟩],
      [alwaysSatBallot, alwaysSatBallot, alwaysSatBallot,
        ⟨[2], [([false], false), ([false], true), ([true], true)]⟩] ]

/-- **Remark 1 (`rem:N(y)=3`, `main.tex:469-473`)**: `remark1Profile` is well-formed with
`Δ_i ≤ 1` and `|N(3)| = 3`, yet NO 3-issue well-formed profile `P'` with `Δ_i ≤ 1` can match
the eliminated cost `min_{y ∈ Bool} remark1Profile.totalDissat (x, z, w, y)` (even up to an
arbitrary additive constant `C : ℤ`), because every sum of unary and pairwise Boolean cost
functions has vanishing 3-cube alternating sum whereas `min(2, x + z + w)` has alternating sum
`1 ≠ 0`. -/
theorem remark1_degree_three_not_inDegree_one :
    remark1Profile.WellFormed ∧
    remark1Profile.InDegreeLe 1 ∧
    (undirNeighbors remark1Profile 3).length = 3 ∧
    ¬∃ (P' : Profile) (C : ℤ),
        P'.numIssues = 3 ∧ P'.WellFormed ∧ P'.InDegreeLe 1 ∧
        ∀ x z w : Bool,
          (P'.totalDissat (fun j => [x, z, w].getD j false) : ℤ) + C =
            (min (remark1Profile.totalDissat (fun j => [x, z, w, false].getD j false))
                 (remark1Profile.totalDissat (fun j => [x, z, w, true].getD j false)) : ℤ) := by
  have hwf : remark1Profile.WellFormed := by
    rw [Profile.wellFormed_iff]
    intro b hb
    simp only [remark1Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨rfl, fun j hj => ?_⟩
      have hj' : j < 4 := hj
      interval_cases j <;> (dsimp [remark1Profile, alwaysSatBallot]; decide)
  have hdeg1 : remark1Profile.InDegreeLe 1 := by
    rw [Profile.inDegreeLe_iff]
    intro b hb ib hib
    simp only [remark1Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hib
      rcases hib with rfl | rfl | rfl | rfl <;> decide
  have hdeg3 : (undirNeighbors remark1Profile 3).length = 3 := by decide
  refine ⟨hwf, hdeg1, hdeg3, ?_⟩
  rintro ⟨P', C, hnum', hwf', hdeg1', hmatch⟩
  let altSum (g : Bool → Bool → Bool → ℤ) : ℤ :=
    g false false false - g false false true - g false true false + g false true true
    - g true false false + g true false true + g true true false - g true true true
  have hrem_val : ∀ x z w y : Bool,
      remark1Profile.totalDissat (fun j => [x, z, w, y].getD j false) =
        if y then 2 else (if x then 1 else 0) + (if z then 1 else 0) + (if w then 1 else 0) := by
    intro x z w y
    rw [Profile.totalDissat_eq_listSum]
    simp only [remark1Profile, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    simp only [voterDissat_eq_sum, IssueBallot.isDissatisfied_eq_not_contains]
    cases x <;> cases z <;> cases w <;> cases y <;> decide
  have hrhs_vals :
      altSum (fun x z w =>
        (min (remark1Profile.totalDissat (fun j => [x, z, w, false].getD j false))
             (remark1Profile.totalDissat (fun j => [x, z, w, true].getD j false)) : ℤ)) = 1 := by
    simp only [altSum, hrem_val]
    norm_num
  have hmatch_alt :
      altSum (fun x z w => (P'.totalDissat (fun j => [x, z, w].getD j false) : ℤ)) = 1 := by
    have hconst : altSum (fun x z w =>
        (P'.totalDissat (fun j => [x, z, w].getD j false) : ℤ) + C) =
        altSum (fun x z w => (P'.totalDissat (fun j => [x, z, w].getD j false) : ℤ)) := by
      dsimp only [altSum]; ring
    rw [← hconst]
    simpa only [hmatch] using hrhs_vals
  have hvoter_zero : ∀ b ∈ P'.ballots,
      altSum (fun x z w => (voterDissat b (fun j => [x, z, w].getD j false) : ℤ)) = 0 := by
    intro b hb
    have hblen : b.length = 3 := (hwf'.ballot_length hb).trans hnum'
    have hib_zero : ∀ (j : ℕ) (hj : j < b.length),
        altSum (fun x z w =>
          (if b[j].isDissatisfied (fun k => [x, z, w].getD k false) j
            then (1 : ℤ) else 0)) = 0 := by
      intro j hj
      have hj3 : j < 3 := hblen ▸ hj
      have hdeg_j : b[j].preds.length ≤ 1 := hdeg1'.preds_length_le hb (List.getElem_mem hj)
      have hcongr_j : ∀ x z w : Bool,
          b[j].isDissatisfied (fun k => [x, z, w].getD k false) j =
            !b[j].approved.contains (b[j].preds.map (fun k => [x, z, w].getD k false),
              [x, z, w].getD j false) :=
        fun x z w => b[j].isDissatisfied_eq_not_contains _ j
      simp_rw [hcongr_j]
      cases hp : b[j].preds with
      | nil =>
        interval_cases j <;> dsimp only [altSum] <;> simp
      | cons u rest =>
        have hrest : rest = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hp] at hdeg_j; simpa using hdeg_j)
        subst hrest
        have hu3 : u < 3 :=
          hnum' ▸ hwf'.preds_lt hb hj (by rw [hp]; exact List.mem_cons_self ..)
        interval_cases j <;> interval_cases u <;> dsimp only [altSum] <;> simp <;> ring
    have hvd_sum : ∀ x z w : Bool,
        (voterDissat b (fun k => [x, z, w].getD k false) : ℤ) =
          (if (b[0]'(by omega)).isDissatisfied (fun k => [x, z, w].getD k false) 0
            then (1 : ℤ) else 0) +
          (if (b[1]'(by omega)).isDissatisfied (fun k => [x, z, w].getD k false) 1
            then (1 : ℤ) else 0) +
          (if (b[2]'(by omega)).isDissatisfied (fun k => [x, z, w].getD k false) 2
            then (1 : ℤ) else 0) := by
      intro x z w
      rw [voterDissat_eq_sum]
      have heq :
          (∑ j : Fin b.length,
            if b[j].isDissatisfied (fun k => [x, z, w].getD k false) j.val then 1 else 0) =
          ∑ j : Fin 3,
            if (b[j.val]'(by omega)).isDissatisfied (fun k => [x, z, w].getD k false) j.val
            then 1 else 0 :=
        Finset.sum_equiv (finCongr hblen) (by simp) fun j _ => rfl
      rw [heq, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_add,
        apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero]
    have h0 := hib_zero 0 (by omega)
    have h1 := hib_zero 1 (by omega)
    have h2 := hib_zero 2 (by omega)
    simp_rw [hvd_sum]
    dsimp only [altSum] at h0 h1 h2 ⊢
    linarith
  have hP'_zero :
      altSum (fun x z w => (P'.totalDissat (fun j => [x, z, w].getD j false) : ℤ)) = 0 := by
    suffices ∀ bs : List (List IssueBallot),
        (∀ b ∈ bs,
          altSum (fun x z w => (voterDissat b (fun j => [x, z, w].getD j false) : ℤ)) = 0) →
        altSum (fun x z w =>
          ((bs.map fun b => voterDissat b (fun j => [x, z, w].getD j false)).sum : ℤ)) = 0 by
      simpa only [Profile.totalDissat_eq_listSum] using this P'.ballots hvoter_zero
    intro bs
    induction bs with
    | nil => intro _; dsimp only [altSum]; simp
    | cons b bs ih =>
      intro h
      have h1 := h b (List.mem_cons_self ..)
      have h2 := ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      dsimp only [altSum] at h1 h2 ⊢
      linarith
  linarith

end Papers.arxiv_2202_01660
