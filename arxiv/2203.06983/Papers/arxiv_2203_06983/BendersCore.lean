module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06983.CompactFormulation
public import Papers.arxiv_2203_06983.ResourceFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Benders' Decomposition for the Robust MRCPSP (Core)

Formalizes Section 4.1–4.3 (`\section{A Benders' decomposition approach}`, compiled equations
`(21)`–`(38)`) of Matthew Bold and Marc Goerigk, *A faster exact method for solving the robust
multi-mode resource-constrained project scheduling problem* (`arXiv:2203.06983`), in Lean with
standard axioms:

1. **Directed path arcs and transitive closure expansion**: arc lists `pathArcList`, finset arcs
   `pathArcFinset`, flow telescoping (`sum_out_sub_sum_in_pathArcFinset`), and expansion back to
   paths in `extNetwork` (`exists_directedPath_expand_of_transClosure`).
2. **Master problem**: single-level (`Γ = 0`) repaired compact relaxation (`BendersCut`,
   `BendersMasterSolution`, `bendersCutRHS`, `IsBendersMasterBase`, `IsBendersMasterFeasible`,
   `bendersMasterOpt`, `IsBendersMasterOptimal`) and master soundness.
3. **Longest-path subproblem**: unit-flow formulation on `T(E ∪ X)` (`BendersSubproblemSolution`,
   `IsBendersSubproblemFeasible`, `bendersSubproblemObj`, `bendersSubproblemOpt`,
   `IsBendersSubproblemOptimal`), path-flow decomposition, exact equivalence with
   `worstCaseMakespan`, and attainment.
4. **Optimality cuts**: cut evaluation and validity (`IsCriticalPathCut`, `bendersCut_valid`,
   `isCriticalPathCut_of_subproblemOptimal`).

The master-lifting, master-attainment, nominal-equivalence, and Benders' decomposition loop
convergence proofs live in `Papers.arxiv_2203_06983.Benders`.

## Main declarations

- `Papers.arxiv_2203_06983.pathArcList`, `Papers.arxiv_2203_06983.pathArcFinset`,
  `Papers.arxiv_2203_06983.sum_pathArcFinset_fst`,
  `Papers.arxiv_2203_06983.sum_out_sub_sum_in_pathArcFinset`,
  `Papers.arxiv_2203_06983.exists_directedPath_expand_of_transClosure`
- `Papers.arxiv_2203_06983.BendersCut`, `Papers.arxiv_2203_06983.BendersMasterSolution`,
  `Papers.arxiv_2203_06983.bendersCutRHS`, `Papers.arxiv_2203_06983.IsBendersMasterBase`,
  `Papers.arxiv_2203_06983.IsBendersMasterFeasible`,
  `Papers.arxiv_2203_06983.bendersMasterOpt`, `Papers.arxiv_2203_06983.IsBendersMasterOptimal`
- `Papers.arxiv_2203_06983.modeOfMaster`, `Papers.arxiv_2203_06983.digraphOfMaster`,
  `Papers.arxiv_2203_06983.selectionOfMaster`,
  `Papers.arxiv_2203_06983.isNonRenewableFeasible_modeOfMaster`,
  `Papers.arxiv_2203_06983.isSufficientSelection_of_isBendersMasterBase`,
  `Papers.arxiv_2203_06983.makespan_nominal_le_of_isBendersMasterBase`
- `Papers.arxiv_2203_06983.BendersSubproblemSolution`,
  `Papers.arxiv_2203_06983.IsBendersSubproblemFeasible`,
  `Papers.arxiv_2203_06983.bendersSubproblemObj`,
  `Papers.arxiv_2203_06983.bendersSubproblemOpt`,
  `Papers.arxiv_2203_06983.IsBendersSubproblemOptimal`,
  `Papers.arxiv_2203_06983.exists_directedPath_of_isBendersSubproblemFeasible`,
  `Papers.arxiv_2203_06983.bendersSubproblemOpt_eq_worstCaseMakespan`,
  `Papers.arxiv_2203_06983.exists_optimal_bendersSubproblem`
- `Papers.arxiv_2203_06983.IsCriticalPathCut`,
  `Papers.arxiv_2203_06983.isCriticalPathCut_of_subproblemOptimal`,
  `Papers.arxiv_2203_06983.bendersCut_valid`

## Source correspondence

- `paper.tex`, Section 4: master (Eqs. (21)–(27), `paper.tex:170-178`), subproblem
  (Eqs. (28)–(37), `paper.tex:223-234`), and optimality cut (Eq. (38), `paper.tex:243-246`).

## Formalization Notes

- Section 4.1 (Eq. (26), `paper.tex:176`) incorporates the two Section 3 adjustments:
  `=` in Eq. (11) (`paper.tex:142`, repaired as `≥` in `y_trans`) and the omitted outer
  sum `\sum_{i \in V}` in Eq. (16) (`paper.tex:147`, repaired in `nonrenewable`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06983

section PathArcs

/-- Ordered list of directed arcs along a vertex list. -/
def pathArcList {V : Type*} : List V → List (V × V)
  | [] => [] | [_] => [] | u :: v :: rest => (u, v) :: pathArcList (v :: rest)

private lemma pathArcList_concat {V : Type*} :
    ∀ (l : List V) (hl : l ≠ []) (w : V),
      pathArcList (l ++ [w]) = pathArcList l ++ [(l.getLast hl, w)]
  | [], hl, _ => (hl rfl).elim
  | [_], _, _ => rfl
  | a :: b :: rest, _, w => by
    have ih := pathArcList_concat (b :: rest) (List.cons_ne_nil b rest) w
    change (a, b) :: pathArcList ((b :: rest) ++ [w]) =
      (a, b) :: pathArcList (b :: rest) ++ [((a :: b :: rest).getLast _, w)]
    rw [ih, List.cons_append]; congr 2

private lemma mem_pathArcList_mem_vertices {V : Type*} :
    ∀ {l : List V} {p : V × V}, p ∈ pathArcList l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp [pathArcList] at hp
  | [_], _, hp => by simp [pathArcList] at hp
  | u :: _ :: _, _, hp => by
    rw [pathArcList, List.mem_cons] at hp; rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_pathArcList_mem_vertices hp'
      exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

private lemma adj_of_mem_pathArcList {V : Type*} {G : Digraph V} :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ {p : V × V}, p ∈ pathArcList l → G.Adj p.1 p.2
  | [], _, _, hp => by simp [pathArcList] at hp
  | [_], _, _, hp => by simp [pathArcList] at hp
  | _ :: _ :: _, hc, _, hp => by
    rw [pathArcList, List.mem_cons] at hp; have hpair := List.isChain_cons_cons.mp hc
    rcases hp with rfl | hp'; · exact hpair.1
    · exact adj_of_mem_pathArcList hpair.2 hp'

/-- The finite set of directed arcs `(u, v)` traversed by a simple directed path `P`. -/
def pathArcFinset {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) : Finset (V × V) := (pathArcList P.vertices).toFinset

lemma pathArcFinset_def {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) : pathArcFinset P = (pathArcList P.vertices).toFinset := by rfl

@[simp] theorem pathArcFinset_nil {V : Type*} [DecidableEq V] (G : Digraph V) (u : V) :
    pathArcFinset (DirectedPath.nil G u) = ∅ := by
  have h : (DirectedPath.nil G u).vertices = [u] := rfl
  simp [pathArcFinset_def, h, pathArcList]

@[simp] theorem pathArcFinset_snoc {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) (w : V) (hvw : G.Adj v w) (hw : w ∉ P.vertices) :
    pathArcFinset (P.snoc w hvw hw) = insert (v, w) (pathArcFinset P) := by
  rw [pathArcFinset_def, DirectedPath.vertices_snoc, pathArcList_concat P.vertices P.nonempty w,
    P.getLast_eq]; ext p; simp [pathArcFinset_def]

/-- Every arc in `pathArcFinset P` is an adjacency of `G`. -/
theorem adj_of_mem_pathArcFinset {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) {p : V × V} (hp : p ∈ pathArcFinset P) : G.Adj p.1 p.2 :=
  adj_of_mem_pathArcList P.isChain (List.mem_toFinset.mp (pathArcFinset_def P ▸ hp))

/-- Whenever `u ≠ v`, `pathArcFinset P` is nonempty. -/
theorem pathArcFinset_nonempty_of_ne {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) (huv : u ≠ v) : (pathArcFinset P).Nonempty := by
  have hmem : ∃ w, (u, w) ∈ pathArcList P.vertices := by
    cases h : P.vertices with
    | nil => exact (P.nonempty h).elim
    | cons a rest => cases rest with
      | nil =>
        have ha : a = u := by simpa [h] using P.head_eq
        have hb : a = v := by simpa [h] using P.getLast_eq
        exact (huv (ha.symm.trans hb)).elim
      | cons b _ =>
        have ha : a = u := by simpa [h] using P.head_eq
        exact ⟨b, by rw [pathArcList, ha]; exact List.mem_cons_self⟩
  obtain ⟨w, hw⟩ := hmem
  exact ⟨(u, w), by rw [pathArcFinset_def]; exact List.mem_toFinset.mpr hw⟩

private lemma sum_pathArcFinset_fst_aux {V : Type*} [DecidableEq V] (g : V → ℝ) :
    ∀ (l : List V), l.Nodup →
      ∑ p ∈ (pathArcList l).toFinset, g p.1 = ∑ i ∈ l.dropLast.toFinset, g i := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro _; simp [pathArcList]
  | append_singleton l' w ih =>
    intro hnd; rcases eq_or_ne l' [] with rfl | hl'; · simp [pathArcList]
    have hnd_app := List.nodup_append.mp hnd; let v := l'.getLast hl'
    have hvw_not : (v, w) ∉ (pathArcList l').toFinset := by
      rw [List.mem_toFinset]; intro hm
      exact hnd_app.2.2 w (mem_pathArcList_mem_vertices hm).2 w (List.mem_singleton_self w) rfl
    have hv_not : v ∉ l'.dropLast.toFinset := by
      rw [List.mem_toFinset]
      have hnd' : (l'.dropLast ++ [v]).Nodup := by
        rw [List.dropLast_append_getLast hl']; exact hnd_app.1
      intro hv; exact (List.nodup_append.mp hnd').2.2 v hv v (List.mem_singleton_self v) rfl
    have hdrop : (l' ++ [w]).dropLast.toFinset = insert v l'.dropLast.toFinset := by
      rw [List.dropLast_concat]; conv_lhs => rw [← List.dropLast_append_getLast hl']
      ext x; simp [v]
    have harc : (pathArcList (l' ++ [w])).toFinset = insert (v, w) (pathArcList l').toFinset := by
      rw [pathArcList_concat l' hl' w]; ext p; simp [v]
    rw [harc, hdrop, Finset.sum_insert hvw_not, Finset.sum_insert hv_not, ih hnd_app.1]

/-- Summing a vertex function over arc tails in `pathArcFinset P` equals summing over
`P.tailVertices`. -/
theorem sum_pathArcFinset_fst {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) (g : V → ℝ) :
    ∑ p ∈ pathArcFinset P, g p.1 = ∑ i ∈ P.tailVertices, g i := by
  rw [pathArcFinset_def, DirectedPath.tailVertices_def]
  exact sum_pathArcFinset_fst_aux g P.vertices P.nodup

private lemma sum_insert_pair_out {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (V × V)) {v w : V} (hnot : (v, w) ∉ A) (x : V) :
    (∑ y : V, if (x, y) ∈ insert (v, w) A then (1 : ℝ) else 0) =
      (∑ y : V, if (x, y) ∈ A then 1 else 0) + if x = v then 1 else 0 := by
  have hs : ∀ y : V, (if (x, y) ∈ insert (v, w) A then (1 : ℝ) else 0) =
      (if (x, y) ∈ A then 1 else 0) + if x = v ∧ y = w then 1 else 0 := fun y ↦ by
    by_cases h1 : (x, y) = (v, w)
    · have hp : x = v ∧ y = w := Prod.ext_iff.mp h1
      have hmem : (x, y) ∈ insert (v, w) A := Finset.mem_insert.mpr (Or.inl h1)
      have hnot' : (x, y) ∉ A := fun hm ↦ hnot (h1 ▸ hm)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot' h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hp).elim, zero_add]
    · simp [h1, show ¬ (x = v ∧ y = w) from fun ⟨a, b⟩ ↦ h1 (Prod.ext a b)]
  rw [Finset.sum_congr rfl fun y _ ↦ hs y, Finset.sum_add_distrib]
  congr 1; by_cases hxv : x = v <;> simp [hxv]

private lemma sum_insert_pair_in {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (V × V)) {v w : V} (hnot : (v, w) ∉ A) (x : V) :
    (∑ y : V, if (y, x) ∈ insert (v, w) A then (1 : ℝ) else 0) =
      (∑ y : V, if (y, x) ∈ A then 1 else 0) + if x = w then 1 else 0 := by
  have hs : ∀ y : V, (if (y, x) ∈ insert (v, w) A then (1 : ℝ) else 0) =
      (if (y, x) ∈ A then 1 else 0) + if y = v ∧ x = w then 1 else 0 := fun y ↦ by
    by_cases h1 : (y, x) = (v, w)
    · have hp : y = v ∧ x = w := Prod.ext_iff.mp h1
      have hmem : (y, x) ∈ insert (v, w) A := Finset.mem_insert.mpr (Or.inl h1)
      have hnot' : (y, x) ∉ A := fun hm ↦ hnot (h1 ▸ hm)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot' h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hp).elim, zero_add]
    · simp [h1, show ¬ (y = v ∧ x = w) from fun ⟨a, b⟩ ↦ h1 (Prod.ext a b)]
  rw [Finset.sum_congr rfl fun y _ ↦ hs y, Finset.sum_add_distrib]
  congr 1; by_cases hxw : x = w <;> simp [hxw]

private lemma sum_out_sub_sum_in_pathArcFinset_aux {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (l : List V) (hl : l ≠ []), l.Nodup → ∀ x : V,
      (∑ y : V, if (x, y) ∈ (pathArcList l).toFinset then (1 : ℝ) else 0) -
          (∑ y : V, if (y, x) ∈ (pathArcList l).toFinset then (1 : ℝ) else 0) =
        (if x = l.head hl then 1 else 0) - (if x = l.getLast hl then 1 else 0) := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro hl; exact (hl rfl).elim
  | append_singleton l' w ih =>
    intro hl hnd x; rcases eq_or_ne l' [] with rfl | hl'
    · simp only [List.nil_append, pathArcList, List.toFinset_nil, Finset.notMem_empty, ite_false,
        Finset.sum_const_zero, sub_self, List.head_singleton, List.getLast_singleton]
      exact (sub_self _).symm
    · have hnd_app := List.nodup_append.mp hnd; have ih' := ih hl' hnd_app.1 x
      have hvw_not : (l'.getLast hl', w) ∉ (pathArcList l').toFinset := by
        rw [List.mem_toFinset]; intro hm
        exact hnd_app.2.2 w (mem_pathArcList_mem_vertices hm).2 w (List.mem_singleton_self w) rfl
      have harc : (pathArcList (l' ++ [w])).toFinset =
          insert (l'.getLast hl', w) (pathArcList l').toFinset := by
        rw [pathArcList_concat l' hl' w]; ext p; simp
      rw [harc, sum_insert_pair_out _ hvw_not, sum_insert_pair_in _ hvw_not,
        List.head_append_of_ne_nil hl', List.getLast_concat]
      change _ - _ = _; linarith

/-- Flow balance of the unit arc indicator of a directed path `P` at every vertex `x`. -/
theorem sum_out_sub_sum_in_pathArcFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {u v : V} (P : DirectedPath G u v) (x : V) :
    (∑ y : V, if (x, y) ∈ pathArcFinset P then (1 : ℝ) else 0) -
        (∑ y : V, if (y, x) ∈ pathArcFinset P then (1 : ℝ) else 0) =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  rw [pathArcFinset_def]
  have h := sum_out_sub_sum_in_pathArcFinset_aux P.vertices P.nonempty P.nodup x
  rwa [P.head_eq, P.getLast_eq] at h

/-- Lift a `DirectedPath` along a spanning subdigraph inclusion `G₁ ≤ G₂`. -/
def directedPathMapOfLe {V : Type*} {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {u v : V}
    (P : DirectedPath G₁ u v) : DirectedPath G₂ u v :=
  ⟨P.vertices, P.nonempty, P.head_eq, P.getLast_eq, P.isChain.imp fun _ _ h ↦ hle h, P.nodup⟩

private lemma append_transGen_of_isAcyclic {V : Type*} {G : Digraph V} (hG : G.IsAcyclic) :
    ∀ {a b : V}, Relation.TransGen G.Adj a b → ∀ {u : V} (Q : DirectedPath G u a),
      ∃ Q' : DirectedPath G u b, ∀ x ∈ Q.vertices, x ∈ Q'.vertices := by
  intro a b hab; induction hab with
  | single hadj =>
    intro u Q
    exact ⟨Q.snoc _ hadj (fun hm ↦ hG _ (.tail' (Q.reflTransGen_to_target hm) hadj)),
      fun x hx ↦ by simp [hx]⟩
  | @tail c b _ hcb ih =>
    intro u Q; obtain ⟨Q₁, hQ₁⟩ := ih Q
    exact ⟨Q₁.snoc b hcb (fun hm ↦ hG b (.tail' (Q₁.reflTransGen_to_target hm) hcb)),
      fun x hx ↦ by simp [hQ₁ x hx]⟩

/-- Expand a `DirectedPath` in `transClosureDigraph G` (for acyclic `G`) to a `DirectedPath` in
`G` visiting every vertex of the original path. -/
theorem exists_directedPath_expand_of_transClosure {V : Type*} [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {u v : V}
    (P : DirectedPath (transClosureDigraph G) u v) :
    ∃ Q : DirectedPath G u v, P.tailVertices ⊆ Q.tailVertices := by
  have hexp : ∀ (l : List V) (hl : l ≠ []), l.IsChain (transClosureDigraph G).Adj →
      ∃ Q : DirectedPath G (l.head hl) (l.getLast hl), ∀ x ∈ l, x ∈ Q.vertices := by
    intro l; induction l using List.reverseRecOn with
    | nil => intro hl; exact (hl rfl).elim
    | append_singleton l' w ih =>
      intro hl hchain; rcases eq_or_ne l' [] with rfl | hl'
      · refine ⟨⟨[w], List.cons_ne_nil w [], rfl, rfl, List.isChain_singleton w,
          List.nodup_singleton w⟩, fun x hx ↦ ?_⟩
        simpa using hx
      · have hc := List.isChain_append.mp hchain; obtain ⟨Q₁, hQ₁⟩ := ih hl' hc.1
        have hvw : (transClosureDigraph G).Adj (l'.getLast hl') w := hc.2.2 _
          (by rw [List.getLast?_eq_some_getLast hl']; exact Option.mem_some_iff.mpr rfl) w
          (Option.mem_some_iff.mpr rfl)
        obtain ⟨Q₂, hQ₂⟩ := append_transGen_of_isAcyclic hG hvw Q₁
        refine ⟨⟨Q₂.vertices, Q₂.nonempty, Q₂.head_eq.trans (List.head_append_of_ne_nil hl').symm,
          Q₂.getLast_eq.trans (List.getLast_concat (l := l') (a := w)).symm, Q₂.isChain, Q₂.nodup⟩,
          fun x hx ↦ ?_⟩
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hQ₂ x (hQ₁ x hx')
        · obtain rfl := List.mem_singleton.mp hx'
          have hmem : Q₂.vertices.getLast Q₂.nonempty ∈ Q₂.vertices :=
            List.getLast_mem Q₂.nonempty
          rwa [Q₂.getLast_eq] at hmem
  obtain ⟨Q, hQ⟩ := hexp P.vertices P.nonempty P.isChain
  let Q' : DirectedPath G u v := ⟨Q.vertices, Q.nonempty, Q.head_eq.trans P.head_eq,
    Q.getLast_eq.trans P.getLast_eq, Q.isChain, Q.nodup⟩
  refine ⟨Q', fun x hx ↦ ?_⟩
  have hxv : x ≠ v := fun h ↦ P.target_notMem_tailVertices (h ▸ hx)
  have hsplitP : P.vertices = P.vertices.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast P.nonempty]; rw [P.getLast_eq]
  have hxP : x ∈ P.vertices := by
    rw [hsplitP, List.mem_append]; exact Or.inl (List.mem_toFinset.mp
      (by simpa [DirectedPath.tailVertices_def] using hx))
  have hxQ : x ∈ Q'.vertices := hQ x hxP
  have hsplitQ : Q'.vertices = Q'.vertices.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast Q'.nonempty]; rw [Q'.getLast_eq]
  rw [hsplitQ, List.mem_append, List.mem_singleton] at hxQ
  rcases hxQ with h | h; · rwa [DirectedPath.tailVertices_def, List.mem_toFinset]
  · exact (hxv h).elim

end PathArcs

section Formulation

/-- An optimality cut generated from an iteration of Benders' decomposition. -/
@[ext] structure BendersCut (inst : MRCPSPInstance) where
  /-- Worst-case makespan `V^{*t}` computed by the subproblem. -/
  vStar : ℝ
  /-- Lower bound `LB` at the time the cut is generated. -/
  lbPrev : ℝ
  /-- Mode selection `m^{*t}` from the master problem. -/
  mStar : ModeSelection inst
  /-- Directed arcs `(i, j)` along the critical path `π^{*t}` in `T(E ∪ X)`. -/
  piArcs : Finset (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))

/-- Decision variables `(eta, S, y, f, x)` for the Benders' decomposition master problem. -/
@[ext] structure BendersMasterSolution (inst : MRCPSPInstance) where
  /-- Epigraph objective variable `η` bounding nominal makespan and all optimality cuts. -/
  eta : ℝ
  /-- Nominal start time `S_i` of each activity `i`. -/
  S : Fin (inst.numActivities + 2) → ℝ
  /-- Transitive precedence indicator `y_{ij}` between activities `i` and `j`. -/
  y : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ
  /-- Flow `f_{ijk}` of renewable resource `k` transferred from `i` to `j`. -/
  f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Fin inst.numRenewable → ℝ
  /-- Binary mode indicator `x_{im}` selecting mode `m` for activity `i`. -/
  x : ∀ i, Fin (inst.numModes i) → ℝ

/-- Right-hand side `λ(x, y, V^{*ℓ})` of the strengthened Benders optimality cut evaluated at `sol`.
-/
noncomputable def bendersCutRHS (inst : MRCPSPInstance) (c : BendersCut inst)
    (sol : BendersMasterSolution inst) : ℝ :=
  (c.vStar - c.lbPrev) * ∑ p ∈ c.piArcs,
      ((1 / 3 : ℝ) * (sol.y p.1 p.2 + sol.x p.1 (c.mStar p.1) + sol.x p.2 (c.mStar p.2)) -
        (3 - sol.y p.1 p.2 - sol.x p.1 (c.mStar p.1) - sol.x p.2 (c.mStar p.2))) -
    (c.vStar - c.lbPrev) * ((c.piArcs.card : ℝ) - 1) + c.lbPrev

lemma bendersCutRHS_def (inst : MRCPSPInstance) (c : BendersCut inst)
    (sol : BendersMasterSolution inst) :
    bendersCutRHS inst c sol = (c.vStar - c.lbPrev) * ∑ p ∈ c.piArcs,
        ((1 / 3 : ℝ) * (sol.y p.1 p.2 + sol.x p.1 (c.mStar p.1) + sol.x p.2 (c.mStar p.2)) -
          (3 - sol.y p.1 p.2 - sol.x p.1 (c.mStar p.1) - sol.x p.2 (c.mStar p.2))) -
      (c.vStar - c.lbPrev) * ((c.piArcs.card : ℝ) - 1) + c.lbPrev := by rfl

/-- Base constraints (without optimality cuts) of the Benders' decomposition master problem. -/
structure IsBendersMasterBase (inst : MRCPSPInstance)
    (sol : BendersMasterSolution inst) : Prop where
  /-- Epigraph variable `η` bounds the nominal sink start time `S_{n+1}`. -/
  eta_ge_S_sink : sol.S inst.sink ≤ sol.eta
  /-- Dummy source starts at time `0`. -/
  S_source : sol.S inst.source = 0
  /-- Big-M nominal precedence constraints `S_j - S_i ≥ dBar_{im} x_{im} - N (1 - y_{ij})`. -/
  bigM_nom : ∀ i j (m : Fin (inst.numModes i)),
    inst.dBar i m * sol.x i m - bigN inst * (1 - sol.y i j) ≤ sol.S j - sol.S i
  /-- Original precedence arcs of `inst.E` are active in `sol.y`. -/
  y_E : ∀ i j, inst.E.Adj i j → sol.y i j = 1
  /-- Sink self-arc indicator is fixed to `1`. -/
  y_sink_sink : sol.y inst.sink inst.sink = 1
  /-- Two-index antisymmetry cuts `y_{ij} + y_{ji} ≤ 1` for `i < j`. -/
  y_antisym : ∀ i j, i < j → sol.y i j + sol.y j i ≤ 1
  /-- Repaired three-index transitivity cuts `y_{ip} + y_{pj} - 1 ≤ y_{ij}`. -/
  y_trans : ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i p + sol.y p j - 1 ≤ sol.y i j
  /-- Renewable resource flow capacity constraints bounded by `flowCapP * y`. -/
  f_cap : ∀ i j k, i ≠ inst.sink → j ≠ inst.source → sol.f i j k ≤ flowCapP inst i j k * sol.y i j
  /-- Renewable resource inflow conservation at every non-source activity. -/
  f_in : ∀ j k, j ≠ inst.source →
    ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k = ∑ m, inst.r j m k * sol.x j m
  /-- Renewable resource outflow conservation at every non-sink activity. -/
  f_out : ∀ i k, i ≠ inst.sink →
    ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k = ∑ m, inst.r i m k * sol.x i m
  /-- Each activity is assigned exactly one processing mode. -/
  x_sum : ∀ i, ∑ m, sol.x i m = 1
  /-- Repaired total non-renewable resource availability constraints. -/
  nonrenewable : ∀ k, ∑ i, ∑ m, inst.r' i m k * sol.x i m ≤ inst.R' k
  /-- Nominal start times are nonnegative. -/
  S_nonneg : ∀ i, 0 ≤ sol.S i
  /-- Precedence variables `y_{ij}` are binary in `{0, 1}`. -/
  y_binary : ∀ i j, sol.y i j = 0 ∨ sol.y i j = 1
  /-- Resource flows `f_{ijk}` are nonnegative. -/
  f_nonneg : ∀ i j k, 0 ≤ sol.f i j k
  /-- Mode variables `x_{im}` are binary in `{0, 1}`. -/
  x_binary : ∀ i m, sol.x i m = 0 ∨ sol.x i m = 1

/-- Full feasibility predicate for the Benders' master problem given accumulated `cuts`. -/
@[expose] def IsBendersMasterFeasible (inst : MRCPSPInstance) (cuts : List (BendersCut inst))
    (sol : BendersMasterSolution inst) : Prop :=
  IsBendersMasterBase inst sol ∧ ∀ c ∈ cuts, bendersCutRHS inst c sol ≤ sol.eta

lemma isBendersMasterFeasible_def (inst : MRCPSPInstance) (cuts : List (BendersCut inst))
    (sol : BendersMasterSolution inst) : IsBendersMasterFeasible inst cuts sol =
      (IsBendersMasterBase inst sol ∧ ∀ c ∈ cuts, bendersCutRHS inst c sol ≤ sol.eta) := by rfl

@[grind =] theorem isBendersMasterFeasible_iff (inst : MRCPSPInstance)
    (cuts : List (BendersCut inst)) (sol : BendersMasterSolution inst) :
    IsBendersMasterFeasible inst cuts sol ↔
      IsBendersMasterBase inst sol ∧ ∀ c ∈ cuts, bendersCutRHS inst c sol ≤ sol.eta := .rfl

/-- Optimal objective value of the Benders' master problem with accumulated `cuts`. -/
noncomputable def bendersMasterOpt (inst : MRCPSPInstance) (cuts : List (BendersCut inst)) : ℝ :=
  sInf {t : ℝ | ∃ sol, IsBendersMasterFeasible inst cuts sol ∧ sol.eta = t}

lemma bendersMasterOpt_def (inst : MRCPSPInstance) (cuts : List (BendersCut inst)) :
    bendersMasterOpt inst cuts =
      sInf {t : ℝ | ∃ sol, IsBendersMasterFeasible inst cuts sol ∧ sol.eta = t} := by rfl

/-- Optimality predicate for a master solution `sol` relative to `cuts`. -/
@[expose] def IsBendersMasterOptimal (inst : MRCPSPInstance) (cuts : List (BendersCut inst))
    (sol : BendersMasterSolution inst) : Prop :=
  IsBendersMasterFeasible inst cuts sol ∧
    ∀ sol', IsBendersMasterFeasible inst cuts sol' → sol.eta ≤ sol'.eta

lemma isBendersMasterOptimal_def (inst : MRCPSPInstance) (cuts : List (BendersCut inst))
    (sol : BendersMasterSolution inst) : IsBendersMasterOptimal inst cuts sol =
      (IsBendersMasterFeasible inst cuts sol ∧
        ∀ sol', IsBendersMasterFeasible inst cuts sol' → sol.eta ≤ sol'.eta) := by rfl

@[grind =] theorem isBendersMasterOptimal_iff (inst : MRCPSPInstance)
    (cuts : List (BendersCut inst)) (sol : BendersMasterSolution inst) :
    IsBendersMasterOptimal inst cuts sol ↔
      IsBendersMasterFeasible inst cuts sol ∧
        ∀ sol', IsBendersMasterFeasible inst cuts sol' → sol.eta ≤ sol'.eta := .rfl

/-- Any optimal master solution attains `bendersMasterOpt inst cuts`. -/
theorem IsBendersMasterOptimal.eta_eq {inst : MRCPSPInstance} {cuts : List (BendersCut inst)}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterOptimal inst cuts sol) :
    sol.eta = bendersMasterOpt inst cuts := by
  rw [bendersMasterOpt_def]; apply le_antisymm
  · exact le_csInf ⟨sol.eta, sol, hsol.1, rfl⟩ fun _ ⟨sol', hsol', h⟩ ↦ h ▸ hsol.2 sol' hsol'
  · exact csInf_le ⟨0, fun _ ⟨sol', hsol', h⟩ ↦
      h ▸ (hsol'.1.S_nonneg inst.sink).trans hsol'.1.eta_ge_S_sink⟩ ⟨sol, hsol.1, rfl⟩

end Formulation

section MasterSoundness

/-- Precedence digraph extracted from a Benders master solution `sol`. -/
@[expose] def digraphOfMaster (inst : MRCPSPInstance) (sol : BendersMasterSolution inst) :
    Digraph (Fin (inst.numActivities + 2)) where
  Adj i j := i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1

lemma digraphOfMaster_def (inst : MRCPSPInstance) (sol : BendersMasterSolution inst) :
    digraphOfMaster inst sol =
      ⟨fun i j ↦ i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1⟩ := by rfl

@[simp, grind =] theorem digraphOfMaster_adj (inst : MRCPSPInstance)
    (sol : BendersMasterSolution inst) (i j : Fin (inst.numActivities + 2)) :
    (digraphOfMaster inst sol).Adj i j ↔
      i ≠ inst.sink ∧ j ≠ inst.source ∧ i ≠ j ∧ sol.y i j = 1 := .rfl

/-- Extra precedence selection `X = E(digraphOfMaster) \ E` extracted from `sol`. -/
def selectionOfMaster (inst : MRCPSPInstance) (sol : BendersMasterSolution inst) :
    Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)) :=
  {p | (digraphOfMaster inst sol).Adj p.1 p.2 ∧ ¬ inst.E.Adj p.1 p.2}

lemma selectionOfMaster_def (inst : MRCPSPInstance) (sol : BendersMasterSolution inst) :
    selectionOfMaster inst sol =
      {p | (digraphOfMaster inst sol).Adj p.1 p.2 ∧ ¬ inst.E.Adj p.1 p.2} := by rfl

/-- Extract the unique `ModeSelection inst` from an `IsBendersMasterBase` solution. -/
noncomputable def modeOfMaster {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) : ModeSelection inst :=
  fun i ↦ (exists_unique_binary_mode inst ⟨fun _ _ ↦ 0, sol.y, sol.f, sol.x⟩
    hsol.x_binary hsol.x_sum i).choose

/-- The master mode indicator equals `1` at the extracted mode `modeOfMaster hsol i`. -/
theorem x_modeOfMaster_eq_one {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) (i : Fin (inst.numActivities + 2)) :
    sol.x i (modeOfMaster hsol i) = 1 :=
  (exists_unique_binary_mode inst ⟨fun _ _ ↦ 0, sol.y, sol.f, sol.x⟩
    hsol.x_binary hsol.x_sum i).choose_spec.1

/-- Every non-selected mode `m ≠ modeOfMaster hsol i` has master mode indicator `0`. -/
theorem x_eq_zero_of_ne_modeOfMaster {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) {i : Fin (inst.numActivities + 2)}
    {m : Fin (inst.numModes i)} (hm : m ≠ modeOfMaster hsol i) : sol.x i m = 0 :=
  (exists_unique_binary_mode inst ⟨fun _ _ ↦ 0, sol.y, sol.f, sol.x⟩
    hsol.x_binary hsol.x_sum i).choose_spec.2 m hm

private lemma sum_mul_x_master_eq {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) (i : Fin (inst.numActivities + 2))
    (g : Fin (inst.numModes i) → ℝ) : ∑ m, g m * sol.x i m = g (modeOfMaster hsol i) := by
  have hs : ∀ m ∈ (Finset.univ : Finset (Fin (inst.numModes i))),
      m ≠ modeOfMaster hsol i → g m * sol.x i m = 0 := fun m _ hm ↦ by
    rw [x_eq_zero_of_ne_modeOfMaster hsol hm, mul_zero]
  rw [Finset.sum_eq_single (modeOfMaster hsol i) hs (fun h ↦ (h (Finset.mem_univ _)).elim),
    x_modeOfMaster_eq_one hsol i, mul_one]

/-- Any mode selection extracted from `IsBendersMasterBase` is non-renewable feasible. -/
theorem isNonRenewableFeasible_modeOfMaster {inst : MRCPSPInstance}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterBase inst sol) :
    IsNonRenewableFeasible inst (modeOfMaster hsol) := by
  rw [isNonRenewableFeasible_iff]; intro k
  calc ∑ i, inst.r' i (modeOfMaster hsol i) k = ∑ i, ∑ m, inst.r' i m k * sol.x i m :=
        Finset.sum_congr rfl fun i _ ↦ (sum_mul_x_master_eq hsol i (fun m ↦ inst.r' i m k)).symm
    _ ≤ inst.R' k := hsol.nonrenewable k

/-- Base precedences `inst.E` are contained in `digraphOfMaster inst sol`. -/
theorem le_digraphOfMaster {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) : inst.E ≤ digraphOfMaster inst sol := fun i j hij ↦
  ⟨by rintro rfl; exact inst.isSink_of_le_of_isAcyclic le_rfl inst.E_acyclic j hij,
   by rintro rfl; exact inst.isSource_of_le_of_isAcyclic le_rfl inst.E_acyclic i hij,
   inst.E_acyclic.isLoopless.ne_of_adj hij, hsol.y_E i j hij⟩

/-- Every `IsBendersMasterBase` solution induces an acyclic `digraphOfMaster inst sol`. -/
theorem isAcyclic_digraphOfMaster {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) : (digraphOfMaster inst sol).IsAcyclic := by
  let m := modeOfMaster hsol
  have hstep : ∀ {a b : Fin (inst.numActivities + 2)},
      (digraphOfMaster inst sol).Adj a b → sol.S a + inst.dBar a (m a) ≤ sol.S b := by
    intro a b hab
    have hbm := hsol.bigM_nom a b (m a)
    rw [hab.2.2.2, x_modeOfMaster_eq_one hsol a] at hbm; linarith
  have hwalk : ∀ {a b : Fin (inst.numActivities + 2)},
      Relation.TransGen (digraphOfMaster inst sol).Adj a b →
        sol.S a + inst.dBar a (m a) ≤ sol.S b := by
    intro a b hab; induction hab with
    | single hij => exact hstep hij
    | @tail w _ _ hwz ih => linarith [hstep hwz, inst.dBar_nonneg w (m w)]
  intro v hvv; obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hvv
  have htr : Relation.TransGen (digraphOfMaster inst sol).Adj w v := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr
    · exact (hvw.2.2.1 rfl).elim
    · exact htr
  obtain ⟨u, -, huv⟩ := Relation.TransGen.tail'_iff.mp htr
  linarith [hwalk hvv, inst.dBar_pos_nonDummy v huv.2.1 hvw.1 (m v)]

/-- Extending `inst.E` by `selectionOfMaster inst sol` recovers `digraphOfMaster inst sol`. -/
theorem extNetwork_selectionOfMaster {inst : MRCPSPInstance} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterBase inst sol) :
    extNetwork inst (selectionOfMaster inst sol) = digraphOfMaster inst sol := by
  ext i j; rw [extNetwork_adj, selectionOfMaster_def]; constructor
  · rintro (hE | ⟨hG, -⟩); · exact le_digraphOfMaster hsol hE
    · exact hG
  · intro hG; by_cases hE : inst.E.Adj i j; · exact Or.inl hE
    · exact Or.inr ⟨hG, hE⟩

/-- Every `IsBendersMasterBase` solution yields a sufficient selection for `modeOfMaster hsol`. -/
theorem isSufficientSelection_of_isBendersMasterBase {inst : MRCPSPInstance}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterBase inst sol) :
    IsSufficientSelection inst (modeOfMaster hsol) (selectionOfMaster inst sol) := by
  rw [isSufficientSelection_iff]
  have hEG := le_digraphOfMaster hsol; have hacyc := isAcyclic_digraphOfMaster hsol
  have hext := extNetwork_selectionOfMaster hsol
  refine ⟨fun _ hp ↦ hp.2, hext ▸ hacyc, fun F hF ↦ ?_⟩
  rw [hext] at hF
  obtain ⟨hanti, k, hk⟩ := (isForbiddenSet_iff inst (modeOfMaster hsol) _ F).mp hF
  let f' : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ if i = inst.sink ∨ j = inst.source then 0 else sol.f i j k
  have hf' : IsSingleResourceFlow sol.y inst.source inst.sink
      (fun i ↦ inst.r i (modeOfMaster hsol i) k) f' := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [f']; split_ifs; · exact le_rfl
      · exact hsol.f_nonneg i j k
    · dsimp only [f']; split_ifs with hdom; · rfl
      · push Not at hdom; rcases hij with rfl | rfl | hyne
        · exact (hdom.1 rfl).elim
        · exact (hdom.2 rfl).elim
        · have hcap := hsol.f_cap i j k hdom.1 hdom.2
          rw [(hsol.y_binary i j).resolve_right hyne, mul_zero] at hcap
          exact le_antisymm hcap (hsol.f_nonneg i j k)
    · have hc : ∑ i ∈ Finset.univ.erase inst.sink, f' i j =
          ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k := Finset.sum_congr rfl fun i hi ↦ by
        have := (Finset.mem_erase.mp hi).1
        dsimp only [f']; rw [ite_eq_right_iff]; rintro (rfl | rfl) <;> contradiction
      rw [hc, hsol.f_in j k hj]; exact sum_mul_x_master_eq hsol j (fun m ↦ inst.r j m k)
    · have hc : ∑ j ∈ Finset.univ.erase inst.source, f' i j =
          ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k := Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_erase.mp hj).1
        dsimp only [f']; rw [ite_eq_right_iff]; rintro (rfl | rfl) <;> contradiction
      rw [hc, hsol.f_out i k hi]; exact sum_mul_x_master_eq hsol i (fun m ↦ inst.r i m k)
  have hdiag : ∀ i, i ≠ inst.source → i ≠ inst.sink → sol.y i i = 0 := fun i hs1 hs2 ↦ by
    rcases hsol.y_binary i i with h0 | h1; · exact h0
    · exfalso; have hbm := hsol.bigM_nom i i (modeOfMaster hsol i)
      rw [h1, x_modeOfMaster_eq_one hsol i] at hbm
      linarith [inst.dBar_pos_nonDummy i hs1 hs2 (modeOfMaster hsol i)]
  have hbound := no_forbidden_antichain_of_isSingleResourceFlow
    hacyc inst.source_ne_sink
    (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.source_reach hi))
    (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.reach_sink hi))
    hf' (fun i j hy hi hj hij ↦ Relation.TransGen.single ⟨hi, hj, hij, hy⟩)
    hdiag (hF.source_notMem hEG) (hF.sink_notMem hEG) hanti
  rw [inst.r_source_eq] at hbound; exact hbound.not_gt hk

/-- Positive-length reachability in `digraphOfMaster inst sol` implies `sol.y i j = 1`. -/
theorem transGen_digraphOfMaster_imp_y_eq_one {inst : MRCPSPInstance}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterBase inst sol)
    {i j : Fin (inst.numActivities + 2)}
    (hij : Relation.TransGen (digraphOfMaster inst sol).Adj i j) : sol.y i j = 1 := by
  have hacyc := isAcyclic_digraphOfMaster hsol; induction hij with
  | single h => exact h.2.2.2
  | @tail p w h₁ h₂ ih =>
    have htr := hsol.y_trans i w p (hacyc.ne_of_transGen (h₁.tail h₂)) h₂.2.2.1.symm
      (hacyc.ne_of_transGen h₁)
    rw [ih, h₂.2.2.2] at htr; rcases hsol.y_binary i w with h0 | h1; · linarith
    · exact h1

/-- Nominal makespan of `(modeOfMaster hsol, selectionOfMaster inst sol)` is bounded by
`sol.S inst.sink`. -/
theorem makespan_nominal_le_of_isBendersMasterBase {inst : MRCPSPInstance}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterBase inst sol) :
    makespan inst (selectionOfMaster inst sol) (fun i ↦ inst.dBar i (modeOfMaster hsol i)) ≤
      sol.S inst.sink := by
  have hS : IsScheduleFeasible inst (selectionOfMaster inst sol)
      (fun i ↦ inst.dBar i (modeOfMaster hsol i)) sol.S := by
    refine ⟨hsol.S_source, fun p hp ↦ ?_, hsol.S_nonneg⟩
    rw [extNetwork_selectionOfMaster hsol] at hp
    have hbm := hsol.bigM_nom p.1 p.2 (modeOfMaster hsol p.1)
    rw [hp.2.2.2, x_modeOfMaster_eq_one hsol p.1] at hbm; linarith
  exact makespan_le_of_isScheduleFeasible hS

end MasterSoundness

section Subproblem

/-- Decision variables `(alpha, w, xi)` for the Benders' decomposition longest-path subproblem. -/
@[ext] structure BendersSubproblemSolution (inst : MRCPSPInstance) where
  /-- Binary arc flow `α_{ij}` selecting a critical path from source to sink. -/
  alpha : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ
  /-- Linearization product `w_{ij} = α_{ij} ξ_i`. -/
  w : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ
  /-- Activity duration delay fraction `ξ_i ∈ [0, 1]`. -/
  xi : Fin (inst.numActivities + 2) → ℝ

/-- Feasibility predicate for the longest-path subproblem on `T_arcs = T(E ∪ X)`. -/
structure IsBendersSubproblemFeasible (inst : MRCPSPInstance)
    (T_arcs : Digraph (Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) : Prop where
  /-- Exactly one arc enters the dummy sink `n + 1`. -/
  alpha_sink_in :
    ∑ i ∈ @Finset.filter _ (fun i ↦ T_arcs.Adj i inst.sink) (Classical.decPred _) Finset.univ,
      sol.alpha i inst.sink = 1
  /-- Exactly one arc leaves the dummy source `0`. -/
  alpha_source_out :
    ∑ j ∈ @Finset.filter _ (fun j ↦ T_arcs.Adj inst.source j) (Classical.decPred _) Finset.univ,
      sol.alpha inst.source j = 1
  /-- Unit flow conservation at every non-dummy activity. -/
  alpha_flow_cons : ∀ i, i ≠ inst.source → i ≠ inst.sink →
    (∑ j ∈ @Finset.filter _ (fun j ↦ T_arcs.Adj i j) (Classical.decPred _) Finset.univ,
      sol.alpha i j) -
    (∑ j ∈ @Finset.filter _ (fun j ↦ T_arcs.Adj j i) (Classical.decPred _) Finset.univ,
      sol.alpha j i) = 0
  /-- Linearization upper bound `w_{ij} ≤ ξ_i`. -/
  w_le_xi : ∀ i j, T_arcs.Adj i j → sol.w i j ≤ sol.xi i
  /-- Linearization upper bound `w_{ij} ≤ α_{ij}`. -/
  w_le_alpha : ∀ i j, T_arcs.Adj i j → sol.w i j ≤ sol.alpha i j
  /-- Total delay budget `∑ ξ_i ≤ Γ`. -/
  xi_sum_le : ∑ i, sol.xi i ≤ (inst.gamma : ℝ)
  /-- Arc flow variables `α_{ij}` are binary in `{0, 1}`. -/
  alpha_binary : ∀ i j, T_arcs.Adj i j → sol.alpha i j = 0 ∨ sol.alpha i j = 1
  /-- Linearization variables `w_{ij}` are nonnegative. -/
  w_nonneg : ∀ i j, T_arcs.Adj i j → 0 ≤ sol.w i j
  /-- Delay variables `ξ_i` lie in `[0, 1]`. -/
  xi_bounds : ∀ i, 0 ≤ sol.xi i ∧ sol.xi i ≤ 1

/-- Objective value of a Benders' subproblem solution `sol` under `m` on `T_arcs`. -/
noncomputable def bendersSubproblemObj (inst : MRCPSPInstance) (m : ModeSelection inst)
    (T_arcs : Digraph (Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) : ℝ := by
  classical
  exact ∑ i : Fin (inst.numActivities + 2), ∑ j : Fin (inst.numActivities + 2),
    if T_arcs.Adj i j then
      inst.dBar i (m i) * sol.alpha i j + inst.dHat i (m i) * sol.w i j
    else 0

lemma bendersSubproblemObj_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (T_arcs : Digraph (Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) :
    bendersSubproblemObj inst m T_arcs sol =
      @Finset.sum (Fin (inst.numActivities + 2)) ℝ _ Finset.univ fun i ↦
        @Finset.sum (Fin (inst.numActivities + 2)) ℝ _ Finset.univ fun j ↦
          @ite ℝ (T_arcs.Adj i j) (Classical.dec _)
            (inst.dBar i (m i) * sol.alpha i j + inst.dHat i (m i) * sol.w i j) 0 := by rfl

/-- Optimal objective value of the Benders' subproblem for `(m, X)`. -/
noncomputable def bendersSubproblemOpt (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) : ℝ :=
  sSup {t : ℝ | ∃ sol,
    IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol ∧
    bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol = t}

lemma bendersSubproblemOpt_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    bendersSubproblemOpt inst m X = sSup {t : ℝ | ∃ sol,
      IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol ∧
      bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol = t} := by rfl

/-- Active arcs `π^{*t} = {(i, j) ∈ T_arcs : α_{ij} = 1}` extracted from `sol`. -/
noncomputable def subproblemPathArcs (inst : MRCPSPInstance)
    (T_arcs : Digraph (Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) :
    Finset (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)) := by
  classical
  exact Finset.univ.filter fun p ↦ T_arcs.Adj p.1 p.2 ∧ sol.alpha p.1 p.2 = 1

/-- Optimality predicate for a subproblem solution `sol` under `(m, X)`. -/
def IsBendersSubproblemOptimal (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) : Prop :=
  IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol ∧
    ∀ sol', IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol' →
      bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol' ≤
        bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol

lemma isBendersSubproblemOptimal_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (sol : BendersSubproblemSolution inst) : IsBendersSubproblemOptimal inst m X sol =
      (IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol ∧
        ∀ sol', IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol' →
          bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol' ≤
            bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol) := by rfl

private lemma flow_zero_of_isAcyclic_conservation {V : Type*} [Fintype V]
    {T_arcs : Digraph V} (hT : T_arcs.IsAcyclic) {β : V → V → ℝ}
    (hnonneg : ∀ i j, 0 ≤ β i j) (hsupp : ∀ i j, ¬ T_arcs.Adj i j → β i j = 0)
    (hcons : ∀ v, ∑ j : V, β v j = ∑ i : V, β i v) : ∀ i j, β i j = 0 := fun i j ↦ by
  have hz : ∀ v j : V, β v j = 0 := fun v ↦ by
    induction v using (transGen_wf hT).induction with | h v ih =>
      have hin : ∑ i : V, β i v = 0 := Finset.sum_eq_zero fun i _ ↦ by
        by_cases hiv : T_arcs.Adj i v; · exact ih i (.single hiv) v
        · exact hsupp i v hiv
      exact fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnonneg v w).mp
        ((hcons v).trans hin) j (Finset.mem_univ j)
  exact hz i j

private lemma exists_path_along_unit_flow (inst : MRCPSPInstance)
    {T_arcs : Digraph (Fin (inst.numActivities + 2))} (hT : T_arcs.IsAcyclic)
    {α : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ}
    (hbin : ∀ i j, α i j = 0 ∨ α i j = 1) (hsupp : ∀ i j, α i j = 1 → T_arcs.Adj i j)
    (hsrc : ∑ j, α inst.source j = 1)
    (hcons : ∀ i, i ≠ inst.source → i ≠ inst.sink → ∑ j, α i j = ∑ j, α j i) :
    ∃ P : DirectedPath T_arcs inst.source inst.sink, ∀ p ∈ pathArcFinset P, α p.1 p.2 = 1 := by
  classical
  have hα_nonneg : ∀ i j, 0 ≤ α i j := fun i j ↦ by rcases hbin i j with h0 | h1 <;> linarith
  have hstep : ∀ k : ℕ, ∀ {v : Fin (inst.numActivities + 2)}
      (P : DirectedPath T_arcs inst.source v), (∀ p ∈ pathArcFinset P, α p.1 p.2 = 1) →
      (v ≠ inst.sink → ∃ w, α v w = 1) → k + P.vertices.length = inst.numActivities + 3 →
      ∃ Q : DirectedPath T_arcs inst.source inst.sink, ∀ p ∈ pathArcFinset Q, α p.1 p.2 = 1 := by
    intro k; induction k with
    | zero =>
      intro v P hP hex hlen; by_cases hv : v = inst.sink; · subst hv; exact ⟨P, hP⟩
      · obtain ⟨w, hw⟩ := hex hv; have hvw := hsupp v w hw
        have hl := (P.snoc w hvw fun hm ↦
          hT w (.tail' (P.reflTransGen_to_target hm) hvw)).nodup.length_le_card
        simp only [DirectedPath.vertices_snoc, List.length_append, List.length_singleton,
          Fintype.card_fin] at hl; omega
    | succ k ih =>
      intro v P hP hex hlen; by_cases hv : v = inst.sink; · subst hv; exact ⟨P, hP⟩
      · obtain ⟨w, hw⟩ := hex hv; have hvw := hsupp v w hw
        have hw_not : w ∉ P.vertices :=
          fun hm ↦ hT w (.tail' (P.reflTransGen_to_target hm) hvw)
        have hQ : ∀ p ∈ pathArcFinset (P.snoc w hvw hw_not), α p.1 p.2 = 1 := fun p hp ↦ by
          rw [pathArcFinset_snoc, Finset.mem_insert] at hp; rcases hp with rfl | hp'
          · exact hw
          · exact hP p hp'
        refine ih (P.snoc w hvw hw_not) hQ (fun hws ↦ ?_) (by
          simp only [DirectedPath.vertices_snoc, List.length_append, List.length_singleton]; omega)
        have hw_src : w ≠ inst.source := by
          rintro rfl
          have hm : inst.source ∈ P.vertices := by
            have := List.head_mem P.nonempty; rwa [P.head_eq] at this
          exact hT inst.source (.tail' (P.reflTransGen_to_target hm) hvw)
        have hge1 : 1 ≤ ∑ z, α z w := by
          linarith [Finset.single_le_sum (f := fun z ↦ α z w) (fun z _ ↦ hα_nonneg z w)
            (Finset.mem_univ v)]
        rw [← hcons w hw_src hws] at hge1
        by_contra hnone; push Not at hnone
        linarith [Finset.sum_eq_zero (s := Finset.univ)
          (fun z _ ↦ (hbin w z).resolve_right (hnone z))]
  refine hstep (inst.numActivities + 2) (DirectedPath.nil T_arcs inst.source)
    (fun _ h ↦ by simp at h) (fun _ ↦ ?_) (by
      have h : (DirectedPath.nil T_arcs inst.source).vertices = [inst.source] := rfl
      simp [h])
  by_contra hnone; push Not at hnone
  linarith [Finset.sum_eq_zero (s := Finset.univ)
    (fun w _ ↦ (hbin inst.source w).resolve_right (hnone w))]

/-- **Subproblem path-decomposition theorem**: every feasible subproblem solution on an acyclic
superdigraph `T_arcs` of `inst.E` concentrates `α` on a single `source → sink` `DirectedPath P`. -/
theorem exists_directedPath_of_isBendersSubproblemFeasible (inst : MRCPSPInstance)
    (m : ModeSelection inst) {T_arcs : Digraph (Fin (inst.numActivities + 2))}
    (hEG : inst.E ≤ T_arcs) (hT : T_arcs.IsAcyclic)
    {sol : BendersSubproblemSolution inst} (hsol : IsBendersSubproblemFeasible inst T_arcs sol) :
    ∃ P : DirectedPath T_arcs inst.source inst.sink,
      (∀ i j, T_arcs.Adj i j → (sol.alpha i j = 1 ↔ (i, j) ∈ pathArcFinset P)) ∧
      subproblemPathArcs inst T_arcs sol = pathArcFinset P ∧
      bendersSubproblemObj inst m T_arcs sol ≤
        ∑ i ∈ P.tailVertices, (inst.dBar i (m i) + sol.xi i * inst.dHat i (m i)) := by
  classical
  let α : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ if T_arcs.Adj i j then sol.alpha i j else 0
  have hα_bin : ∀ i j, α i j = 0 ∨ α i j = 1 := fun i j ↦ by
    dsimp only [α]; split_ifs with h; · exact hsol.alpha_binary i j h
    · exact Or.inl rfl
  have hα_supp : ∀ i j, α i j = 1 → T_arcs.Adj i j := fun i j hij ↦ by
    dsimp only [α] at hij; split_ifs at hij with h; · exact h
    · norm_num at hij
  have hα_src_out : ∑ j, α inst.source j = 1 := by
    simpa [α, Finset.sum_filter] using hsol.alpha_source_out
  have hα_snk_in : ∑ i, α i inst.sink = 1 := by
    simpa [α, Finset.sum_filter] using hsol.alpha_sink_in
  have hα_src_in : ∑ i, α i inst.source = 0 := Finset.sum_eq_zero fun i _ ↦ by
    dsimp only [α]
    exact ite_eq_right_iff.mpr fun h ↦ (inst.isSource_of_le_of_isAcyclic hEG hT i h).elim
  have hα_snk_out : ∑ j, α inst.sink j = 0 := Finset.sum_eq_zero fun j _ ↦ by
    dsimp only [α]
    exact ite_eq_right_iff.mpr fun h ↦ (inst.isSink_of_le_of_isAcyclic hEG hT j h).elim
  have hα_cons : ∀ i, i ≠ inst.source → i ≠ inst.sink → ∑ j, α i j = ∑ j, α j i :=
    fun i h1 h2 ↦ by
      have hc := hsol.alpha_flow_cons i h1 h2; simp only [Finset.sum_filter] at hc
      change (∑ j, α i j) - (∑ j, α j i) = 0 at hc; linarith
  obtain ⟨P, hP⟩ := exists_path_along_unit_flow inst hT hα_bin hα_supp hα_src_out hα_cons
  let β : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ α i j - if (i, j) ∈ pathArcFinset P then 1 else 0
  have hβ0 : ∀ i j, β i j = 0 := flow_zero_of_isAcyclic_conservation hT
    (fun i j ↦ by
      dsimp only [β]; split_ifs with hp
      · rw [hP (i, j) hp, sub_self]
      · rcases hα_bin i j with h0 | h1 <;> linarith)
    (fun i j hn ↦ by
      have hp : (i, j) ∉ pathArcFinset P := fun hm ↦ hn (adj_of_mem_pathArcFinset P hm)
      dsimp only [β, α]; simp [hn, hp])
    (fun v ↦ by
      have hbal := sum_out_sub_sum_in_pathArcFinset P v
      dsimp only [β]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      by_cases hvs : v = inst.source
      · subst hvs; simp only [ite_true, inst.source_ne_sink, ite_false, sub_zero] at hbal; linarith
      · by_cases hvk : v = inst.sink
        · subst hvk
          simp only [ite_true, inst.sink_ne_source, ite_false, zero_sub] at hbal; linarith
        · simp only [hvs, hvk, ite_false, sub_zero] at hbal; linarith [hα_cons v hvs hvk])
  have hα_eq : ∀ i j, α i j = if (i, j) ∈ pathArcFinset P then 1 else 0 := fun i j ↦ by
    have := hβ0 i j; dsimp only [β] at this; linarith
  have hiff : ∀ i j, T_arcs.Adj i j → (sol.alpha i j = 1 ↔ (i, j) ∈ pathArcFinset P) := by
    intro i j hij; have h1 := hα_eq i j; dsimp only [α] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim] at h1; rw [h1]
    split_ifs with hp <;> simp [hp]
  have hsub_eq : subproblemPathArcs inst T_arcs sol = pathArcFinset P := by
    ext p; rw [subproblemPathArcs, Finset.mem_filter]; constructor
    · rintro ⟨-, hadj, ha1⟩; exact (hiff p.1 p.2 hadj).mp ha1
    · intro hp; have hadj := adj_of_mem_pathArcFinset P hp
      exact ⟨Finset.mem_univ p, hadj, (hiff p.1 p.2 hadj).mpr hp⟩
  have hobj_le : bendersSubproblemObj inst m T_arcs sol ≤
      ∑ i ∈ P.tailVertices, (inst.dBar i (m i) + sol.xi i * inst.dHat i (m i)) := by
    rw [bendersSubproblemObj_def]
    have hterm : ∀ i j : Fin (inst.numActivities + 2),
        (if T_arcs.Adj i j then
            inst.dBar i (m i) * sol.alpha i j + inst.dHat i (m i) * sol.w i j else 0) ≤
          if (i, j) ∈ pathArcFinset P then
            inst.dBar i (m i) + sol.xi i * inst.dHat i (m i) else 0 := fun i j ↦ by
      by_cases hadj : T_arcs.Adj i j
      · have halpha : sol.alpha i j = if (i, j) ∈ pathArcFinset P then 1 else 0 := by
          have := hα_eq i j; dsimp only [α] at this; simpa [hadj] using this
        by_cases hp : (i, j) ∈ pathArcFinset P
        · simp only [hadj, ite_true, hp]
          rw [halpha, ite_eq_left_iff.mpr fun h ↦ (h hp).elim, mul_one]
          nlinarith [hsol.w_le_xi i j hadj, inst.dHat_nonneg i (m i)]
        · have ha0 : sol.alpha i j = 0 := by
            rw [halpha]; exact ite_eq_right_iff.mpr fun h ↦ (hp h).elim
          have hw0 : sol.w i j = 0 :=
            le_antisymm ((hsol.w_le_alpha i j hadj).trans_eq ha0) (hsol.w_nonneg i j hadj)
          simp [hadj, hp, ha0, hw0]
      · have hp : (i, j) ∉ pathArcFinset P := fun h ↦ hadj (adj_of_mem_pathArcFinset P h)
        simp [hadj, hp]
    calc ∑ i, ∑ j, _ ≤ ∑ i, ∑ j, (if (i, j) ∈ pathArcFinset P then
          inst.dBar i (m i) + sol.xi i * inst.dHat i (m i) else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = ∑ p ∈ pathArcFinset P, (inst.dBar p.1 (m p.1) + sol.xi p.1 * inst.dHat p.1 (m p.1)) := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; simp
      _ = ∑ i ∈ P.tailVertices, (inst.dBar i (m i) + sol.xi i * inst.dHat i (m i)) :=
          sum_pathArcFinset_fst P (fun i ↦ inst.dBar i (m i) + sol.xi i * inst.dHat i (m i))
  exact ⟨P, hiff, hsub_eq, hobj_le⟩

private noncomputable def subproblemSolOfPath (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (P : DirectedPath G inst.source inst.sink)
    (D : Finset (Fin (inst.numActivities + 2))) : BendersSubproblemSolution inst where
  alpha i j := if (i, j) ∈ pathArcFinset P then 1 else 0
  w i j := if (i, j) ∈ pathArcFinset P ∧ i ∈ D then 1 else 0
  xi i := if i ∈ D then 1 else 0

private lemma subproblemSolOfPath_feasible (inst : MRCPSPInstance)
    {T_arcs : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ T_arcs)
    (hT : T_arcs.IsAcyclic) (P : DirectedPath T_arcs inst.source inst.sink)
    {D : Finset (Fin (inst.numActivities + 2))} (hDcard : D.card ≤ inst.gamma) :
    IsBendersSubproblemFeasible inst T_arcs (subproblemSolOfPath inst P D) := by
  classical
  have hcons := sum_out_sub_sum_in_pathArcFinset P
  have hco : ∀ x,
      (∑ j, if T_arcs.Adj x j then (subproblemSolOfPath inst P D).alpha x j else 0) =
        ∑ j, if (x, j) ∈ pathArcFinset P then (1 : ℝ) else 0 := fun x ↦
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [subproblemSolOfPath]
      by_cases hp : (x, j) ∈ pathArcFinset P
      · simp [hp, adj_of_mem_pathArcFinset P hp]
      · simp [hp]
  have hci : ∀ x,
      (∑ i, if T_arcs.Adj i x then (subproblemSolOfPath inst P D).alpha i x else 0) =
        ∑ i, if (i, x) ∈ pathArcFinset P then (1 : ℝ) else 0 := fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [subproblemSolOfPath]
      by_cases hp : (i, x) ∈ pathArcFinset P
      · simp [hp, adj_of_mem_pathArcFinset P hp]
      · simp [hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz : ∑ y, (if (inst.sink, y) ∈ pathArcFinset P then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun hp ↦
        (inst.isSink_of_le_of_isAcyclic hEG hT y (adj_of_mem_pathArcFinset P hp)).elim
    have hsnk := hcons inst.sink
    simp only [inst.sink_ne_source, ite_false, ite_true, zero_sub] at hsnk
    rw [Finset.sum_filter (f := fun x ↦ (subproblemSolOfPath inst P D).alpha x inst.sink), hci]
    linarith
  · have hz : ∑ y, (if (y, inst.source) ∈ pathArcFinset P then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun hp ↦
        (inst.isSource_of_le_of_isAcyclic hEG hT y (adj_of_mem_pathArcFinset P hp)).elim
    have hsrc := hcons inst.source
    simp only [inst.source_ne_sink, ite_true, ite_false, sub_zero] at hsrc
    rw [Finset.sum_filter (f := fun y ↦ (subproblemSolOfPath inst P D).alpha inst.source y), hco]
    linarith
  · intro i hi1 hi2; have hi := hcons i; simp only [hi1, hi2, ite_false, sub_zero] at hi
    rw [Finset.sum_filter (f := fun j ↦ (subproblemSolOfPath inst P D).alpha i j),
      Finset.sum_filter (f := fun j ↦ (subproblemSolOfPath inst P D).alpha j i), hco, hci, hi]
  · intro i j _; dsimp only [subproblemSolOfPath]
    by_cases hp : (i, j) ∈ pathArcFinset P <;> by_cases hiD : i ∈ D <;> simp [hp, hiD]
  · intro i j _; dsimp only [subproblemSolOfPath]
    by_cases hp : (i, j) ∈ pathArcFinset P <;> by_cases hiD : i ∈ D <;> simp [hp, hiD]
  · dsimp only [subproblemSolOfPath]
    calc ∑ i, (if i ∈ D then (1 : ℝ) else 0) = (D.card : ℝ) := by simp
      _ ≤ (inst.gamma : ℝ) := by exact_mod_cast hDcard
  · intro i j _; dsimp only [subproblemSolOfPath]; split_ifs <;> simp
  · intro i j _; dsimp only [subproblemSolOfPath]; split_ifs <;> norm_num
  · intro i; dsimp only [subproblemSolOfPath]; split_ifs <;> norm_num

private lemma bendersSubproblemObj_subproblemSolOfPath (inst : MRCPSPInstance)
    (m : ModeSelection inst) {T_arcs : Digraph (Fin (inst.numActivities + 2))}
    (P : DirectedPath T_arcs inst.source inst.sink)
    {D : Finset (Fin (inst.numActivities + 2))} (hDS : D ⊆ P.tailVertices) :
    bendersSubproblemObj inst m T_arcs (subproblemSolOfPath inst P D) =
      ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) := by
  classical
  rw [bendersSubproblemObj_def]
  let f : Fin (inst.numActivities + 2) → ℝ :=
    fun i ↦ inst.dBar i (m i) + if i ∈ D then inst.dHat i (m i) else 0
  have hcongr : ∀ i j, (@ite ℝ (T_arcs.Adj i j) (Classical.dec _)
        (inst.dBar i (m i) * (subproblemSolOfPath inst P D).alpha i j +
          inst.dHat i (m i) * (subproblemSolOfPath inst P D).w i j) 0) =
      if (i, j) ∈ pathArcFinset P then f i else 0 := fun i j ↦ by
    dsimp only [subproblemSolOfPath, f]
    by_cases hp : (i, j) ∈ pathArcFinset P
    · have hadj := adj_of_mem_pathArcFinset P hp; by_cases hiD : i ∈ D <;> simp [hp, hadj, hiD]
    · by_cases hadj : T_arcs.Adj i j <;> simp [hp, hadj]
  calc ∑ i, ∑ j, _ = ∑ i, ∑ j, (if (i, j) ∈ pathArcFinset P then f i else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcongr i j
    _ = ∑ p ∈ pathArcFinset P, f p.1 := by rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; simp
    _ = ∑ i ∈ P.tailVertices, f i := sum_pathArcFinset_fst P f
    _ = ∑ i ∈ P.tailVertices, inst.dBar i (m i) +
        ∑ i ∈ P.tailVertices, (if i ∈ D then inst.dHat i (m i) else 0) := Finset.sum_add_distrib
    _ = ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) := by
        congr 1; rw [← Finset.sum_filter]; congr 1; ext i; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hDS h, h⟩⟩

/-- **Subproblem optimality and equivalence (`IsGreatest` form)** on any acyclic extended
network `extNetwork inst X`. -/
theorem isGreatest_bendersSubproblemObj (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    IsGreatest {t : ℝ | ∃ sol,
        IsBendersSubproblemFeasible inst (transClosureDigraph (extNetwork inst X)) sol ∧
        bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol = t}
      (worstCaseMakespan inst m X) := by
  let G := extNetwork inst X; let T_arcs := transClosureDigraph G
  have hEG : inst.E ≤ T_arcs := (le_extNetwork inst X).trans (le_transClosureDigraph G)
  have hT : T_arcs.IsAcyclic := (isAcyclic_transClosureDigraph_iff G).mpr hacyc
  obtain ⟨⟨P, D, hDS, hDcard, hmk⟩, _⟩ := worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc
  let P_T : DirectedPath T_arcs inst.source inst.sink :=
    directedPathMapOfLe (le_transClosureDigraph G) P
  refine ⟨⟨subproblemSolOfPath inst P_T D, subproblemSolOfPath_feasible inst hEG hT P_T hDcard,
    ?_⟩, ?_⟩
  · rw [bendersSubproblemObj_subproblemSolOfPath inst m P_T hDS, hmk]; rfl
  · rintro t ⟨sol, hsol, rfl⟩
    obtain ⟨P', -, -, hle_P'⟩ :=
      exists_directedPath_of_isBendersSubproblemFeasible inst m hEG hT hsol
    obtain ⟨Q, hPQ⟩ := exists_directedPath_expand_of_transClosure hacyc P'
    let d : Fin (inst.numActivities + 2) → ℝ :=
      fun i ↦ inst.dBar i (m i) + sol.xi i * inst.dHat i (m i)
    have hd_mem : d ∈ uncertaintySet inst m := ⟨sol.xi, hsol.xi_bounds, hsol.xi_sum_le, fun _ ↦ rfl⟩
    have hd_nonneg := nonneg_of_mem_uncertaintySet inst m hd_mem
    have hsum_PQ : ∑ i ∈ P'.tailVertices, d i ≤ ∑ i ∈ Q.tailVertices, d i :=
      Finset.sum_le_sum_of_subset_of_nonneg hPQ fun i _ _ ↦ hd_nonneg i
    have hQ_le : ∑ i ∈ Q.tailVertices, d i ≤ makespan inst X d :=
      (makespan_eq_isGreatest_path_sum inst hacyc hd_nonneg).2 ⟨Q, rfl⟩
    exact hle_P'.trans
      (hsum_PQ.trans (hQ_le.trans (makespan_le_worstCaseMakespan inst m hacyc hd_mem)))

/-- **Equivalence of the subproblem with worst-case makespan**. -/
theorem bendersSubproblemOpt_eq_worstCaseMakespan (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    bendersSubproblemOpt inst m X = worstCaseMakespan inst m X := by
  rw [bendersSubproblemOpt_def]; exact (isGreatest_bendersSubproblemObj inst m hacyc).csSup_eq

/-- **Attainment of the subproblem optimum** for any mode selection `m` and acyclic `X`. -/
theorem exists_optimal_bendersSubproblem (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    ∃ sol : BendersSubproblemSolution inst, IsBendersSubproblemOptimal inst m X sol ∧
      bendersSubproblemObj inst m (transClosureDigraph (extNetwork inst X)) sol =
        worstCaseMakespan inst m X := by
  obtain ⟨⟨sol, hfeas, hobj⟩, hle⟩ := isGreatest_bendersSubproblemObj inst m hacyc
  refine ⟨sol, ⟨hfeas, fun sol' hfeas' ↦ ?_⟩, hobj⟩; rw [hobj]; exact hle ⟨sol', hfeas', rfl⟩

end Subproblem

section OptimalityCuts

/-- A Benders optimality cut `c` is a critical-path cut generated from a path `P` and delay
vector `ξ ∈ [0, 1]^V` (`∑ ξ ≤ Γ`) on the transitive closure of an acyclic extended network
`(m_star, X_star)`. -/
def IsCriticalPathCut (inst : MRCPSPInstance) (c : BendersCut inst) : Prop :=
  c.lbPrev ≤ robustMRCPSPOpt inst ∧ c.lbPrev ≤ c.vStar ∧
  ∃ (X_star : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (_ : (extNetwork inst X_star).IsAcyclic)
    (P : DirectedPath (transClosureDigraph (extNetwork inst X_star)) inst.source inst.sink)
    (ξ : Fin (inst.numActivities + 2) → ℝ),
      (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧ ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧ c.piArcs = pathArcFinset P ∧
      c.vStar ≤ ∑ i ∈ P.tailVertices, (inst.dBar i (c.mStar i) + ξ i * inst.dHat i (c.mStar i))

lemma isCriticalPathCut_def (inst : MRCPSPInstance) (c : BendersCut inst) :
    IsCriticalPathCut inst c = (c.lbPrev ≤ robustMRCPSPOpt inst ∧ c.lbPrev ≤ c.vStar ∧
      ∃ (X_star : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
        (_ : (extNetwork inst X_star).IsAcyclic)
        (P : DirectedPath (transClosureDigraph (extNetwork inst X_star)) inst.source inst.sink)
        (ξ : Fin (inst.numActivities + 2) → ℝ),
          (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧ ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
          c.piArcs = pathArcFinset P ∧
          c.vStar ≤ ∑ i ∈ P.tailVertices,
            (inst.dBar i (c.mStar i) + ξ i * inst.dHat i (c.mStar i))) := by rfl

/-- The arc set `c.piArcs` of any critical-path cut is nonempty. -/
theorem IsCriticalPathCut.pi_arcs_nonempty {inst : MRCPSPInstance} {c : BendersCut inst}
    (hc : IsCriticalPathCut inst c) : c.piArcs.Nonempty := by
  obtain ⟨-, -, _, _, P, _, -, -, hpi, -⟩ := hc
  rw [hpi]; exact pathArcFinset_nonempty_of_ne P inst.source_ne_sink

/-- When `sol` agrees with `c.mStar` and activates every arc of `c.piArcs`, `bendersCutRHS`
equals `c.vStar`. -/
theorem bendersCutRHS_eq_of_agree {inst : MRCPSPInstance} {c : BendersCut inst}
    {sol : BendersMasterSolution inst}
    (hagree : ∀ p ∈ c.piArcs,
      sol.y p.1 p.2 = 1 ∧ sol.x p.1 (c.mStar p.1) = 1 ∧ sol.x p.2 (c.mStar p.2) = 1) :
    bendersCutRHS inst c sol = c.vStar := by
  rw [bendersCutRHS_def]
  have hsum : ∑ p ∈ c.piArcs,
      ((1 / 3 : ℝ) * (sol.y p.1 p.2 + sol.x p.1 (c.mStar p.1) + sol.x p.2 (c.mStar p.2)) -
        (3 - sol.y p.1 p.2 - sol.x p.1 (c.mStar p.1) - sol.x p.2 (c.mStar p.2))) =
      (c.piArcs.card : ℝ) := by
    calc ∑ p ∈ c.piArcs, _ = ∑ _ ∈ c.piArcs, (1 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ by
            obtain ⟨hy, hx1, hx2⟩ := hagree p hp; rw [hy, hx1, hx2]; ring
      _ = (c.piArcs.card : ℝ) := by simp
  rw [hsum]; ring

/-- When `c.lbPrev ≤ c.vStar` and at least one arc or endpoint mode of `c.piArcs` differs in
a binary master solution `sol`, `bendersCutRHS` does not exceed `c.lbPrev`. -/
theorem bendersCutRHS_le_LB_of_disagree {inst : MRCPSPInstance} {c : BendersCut inst}
    (hlb : c.lbPrev ≤ c.vStar) {sol : BendersMasterSolution inst}
    (hbin : ∀ p ∈ c.piArcs, (sol.y p.1 p.2 = 0 ∨ sol.y p.1 p.2 = 1) ∧
      (sol.x p.1 (c.mStar p.1) = 0 ∨ sol.x p.1 (c.mStar p.1) = 1) ∧
      (sol.x p.2 (c.mStar p.2) = 0 ∨ sol.x p.2 (c.mStar p.2) = 1))
    (hdis : ∃ p ∈ c.piArcs,
      ¬ (sol.y p.1 p.2 = 1 ∧ sol.x p.1 (c.mStar p.1) = 1 ∧ sol.x p.2 (c.mStar p.2) = 1)) :
    bendersCutRHS inst c sol ≤ c.lbPrev - (1 / 3 : ℝ) * (c.vStar - c.lbPrev) := by
  rw [bendersCutRHS_def]
  let term : (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)) → ℝ := fun p ↦
    (1 / 3 : ℝ) * (sol.y p.1 p.2 + sol.x p.1 (c.mStar p.1) + sol.x p.2 (c.mStar p.2)) -
      (3 - sol.y p.1 p.2 - sol.x p.1 (c.mStar p.1) - sol.x p.2 (c.mStar p.2))
  have hle_one : ∀ p ∈ c.piArcs, term p ≤ 1 := fun p hp ↦ by
    obtain ⟨hy, hx1, hx2⟩ := hbin p hp; dsimp only [term]
    rcases hy with h | h <;> rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;>
      rw [h, h1, h2] <;> norm_num
  obtain ⟨p₀, hp₀, hp₀_dis⟩ := hdis
  have hp₀_le : term p₀ ≤ -(1 / 3 : ℝ) := by
    obtain ⟨hy, hx1, hx2⟩ := hbin p₀ hp₀; dsimp only [term]
    rcases hy with h | h <;> rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · rw [h, h1, h2]; norm_num
    · exact (hp₀_dis ⟨h, h1, h2⟩).elim
  have hsum_le : ∑ p ∈ c.piArcs, term p ≤ (c.piArcs.card : ℝ) - 1 - (1 / 3 : ℝ) := by
    rw [← Finset.add_sum_erase c.piArcs term hp₀]
    have he : ∑ p ∈ c.piArcs.erase p₀, term p ≤ ∑ _ ∈ c.piArcs.erase p₀, (1 : ℝ) :=
      Finset.sum_le_sum fun p hp ↦ hle_one p (Finset.mem_of_mem_erase hp)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hp₀,
      Nat.cast_sub (Finset.card_pos.mpr ⟨p₀, hp₀⟩), Nat.cast_one] at he
    linarith
  have hfactor : (c.vStar - c.lbPrev) * ∑ p ∈ c.piArcs, term p ≤
      (c.vStar - c.lbPrev) * ((c.piArcs.card : ℝ) - 1 - (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hlb)
  change (c.vStar - c.lbPrev) * ∑ p ∈ c.piArcs, term p -
      (c.vStar - c.lbPrev) * ((c.piArcs.card : ℝ) - 1) + c.lbPrev ≤
    c.lbPrev - (1 / 3 : ℝ) * (c.vStar - c.lbPrev)
  linarith

/-- Any optimal subproblem solution produces a `BendersCut` satisfying `IsCriticalPathCut`. -/
theorem isCriticalPathCut_of_subproblemOptimal {inst : MRCPSPInstance}
    {m_star : ModeSelection inst} (hm : IsNonRenewableFeasible inst m_star)
    {X_star : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m_star X_star) {lb : ℝ} (hlb : lb ≤ robustMRCPSPOpt inst)
    {subSol : BendersSubproblemSolution inst}
    (hsub : IsBendersSubproblemOptimal inst m_star X_star subSol) :
    let T_arcs := transClosureDigraph (extNetwork inst X_star)
    let V_star := bendersSubproblemObj inst m_star T_arcs subSol
    IsCriticalPathCut inst ⟨V_star, lb, m_star, subproblemPathArcs inst T_arcs subSol⟩ := by
  let G := extNetwork inst X_star; let T_arcs := transClosureDigraph G; have hacyc := hX.isAcyclic
  have hEG : inst.E ≤ T_arcs := (le_extNetwork inst X_star).trans (le_transClosureDigraph G)
  have hT : T_arcs.IsAcyclic := (isAcyclic_transClosureDigraph_iff G).mpr hacyc
  have hV_eq : bendersSubproblemObj inst m_star T_arcs subSol =
      worstCaseMakespan inst m_star X_star := by
    rw [← bendersSubproblemOpt_eq_worstCaseMakespan inst m_star hacyc, bendersSubproblemOpt_def]
    exact le_antisymm (le_csSup (isGreatest_bendersSubproblemObj inst m_star hacyc).bddAbove
      ⟨subSol, hsub.1, rfl⟩)
      (csSup_le ⟨_, subSol, hsub.1, rfl⟩ fun _ ⟨s', hs', h⟩ ↦ h ▸ hsub.2 s' hs')
  have hrob_le : robustMRCPSPOpt inst ≤ bendersSubproblemObj inst m_star T_arcs subSol := by
    rw [hV_eq, robustMRCPSPOpt_def]
    refine csInf_le ⟨0, ?_⟩ ⟨m_star, X_star, hm, hX, rfl⟩
    rintro _ ⟨m', X', _, hX', rfl⟩; exact worstCaseMakespan_nonneg inst m' hX'.isAcyclic
  obtain ⟨P, -, hsub_eq, hobj_le⟩ :=
    exists_directedPath_of_isBendersSubproblemFeasible inst m_star hEG hT hsub.1
  exact ⟨hlb, hlb.trans hrob_le, X_star, hacyc, P, subSol.xi, hsub.1.xi_bounds,
    hsub.1.xi_sum_le, hsub_eq, hobj_le⟩

/-- **Validity of the optimality cut**: for any critical-path cut `c`, feasible `(m, X)`, and
representing master solution `sol`, `bendersCutRHS inst c sol ≤ worstCaseMakespan inst m X`. -/
theorem bendersCut_valid {inst : MRCPSPInstance} {c : BendersCut inst}
    (hc : IsCriticalPathCut inst c) {m : ModeSelection inst} (hm : IsNonRenewableFeasible inst m)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) {sol : BendersMasterSolution inst}
    (hy_bin : ∀ p ∈ c.piArcs, sol.y p.1 p.2 = 0 ∨ sol.y p.1 p.2 = 1)
    (hx_bin : ∀ i m', sol.x i m' = 0 ∨ sol.x i m' = 1)
    (hxm : ∀ i m', sol.x i m' = 1 ↔ m' = m i)
    (hy_imp : ∀ p ∈ c.piArcs,
      sol.y p.1 p.2 = 1 → Relation.TransGen (extNetwork inst X).Adj p.1 p.2) :
    bendersCutRHS inst c sol ≤ worstCaseMakespan inst m X := by
  have hrob_le : robustMRCPSPOpt inst ≤ worstCaseMakespan inst m X := by
    rw [robustMRCPSPOpt_def]
    refine csInf_le ⟨0, ?_⟩ ⟨m, X, hm, hX, rfl⟩
    rintro _ ⟨m', X', _, hX', rfl⟩; exact worstCaseMakespan_nonneg inst m' hX'.isAcyclic
  by_cases hagree : ∀ p ∈ c.piArcs,
      sol.y p.1 p.2 = 1 ∧ sol.x p.1 (c.mStar p.1) = 1 ∧ sol.x p.2 (c.mStar p.2) = 1
  · rw [bendersCutRHS_eq_of_agree hagree]
    obtain ⟨-, -, _, _, P, ξ, hξ01, hξsum, hpi, hV⟩ := hc
    let P_T : DirectedPath (transClosureDigraph (extNetwork inst X)) inst.source inst.sink :=
      { vertices := P.vertices, nonempty := P.nonempty, head_eq := P.head_eq,
        getLast_eq := P.getLast_eq, nodup := P.nodup
        isChain := by
          obtain ⟨l, hl⟩ : ∃ l, l = P.vertices := ⟨P.vertices, rfl⟩
          have hsub : ∀ p ∈ pathArcList l,
              (transClosureDigraph (extNetwork inst X)).Adj p.1 p.2 := fun p hp ↦
            hy_imp p (hpi ▸ List.mem_toFinset.mpr (hl ▸ hp))
              (hagree p (hpi ▸ List.mem_toFinset.mpr (hl ▸ hp))).1
          rw [← hl]
          clear hl P hpi hV hξ01 hξsum hagree hy_imp hrob_le hxm hx_bin hy_bin hX hm
          induction l with
          | nil => exact List.isChain_nil
          | cons a t ih => cases t with
            | nil => exact List.isChain_singleton a
            | cons b r =>
              refine List.isChain_cons_cons.mpr ⟨hsub (a, b) (by simp [pathArcList]), ih ?_⟩
              intro p hp; exact hsub p (by simp [pathArcList, hp]) }
    obtain ⟨Q, hPQ⟩ := exists_directedPath_expand_of_transClosure hX.isAcyclic P_T
    have hm_tail : ∀ i ∈ P.tailVertices, c.mStar i = m i := fun i hi ↦ by
      have hex : ∃ p ∈ pathArcFinset P, p.1 = i := by
        by_contra hnone; push Not at hnone
        have h1 := sum_pathArcFinset_fst P (fun v ↦ if v = i then (1 : ℝ) else 0)
        have hlhs : ∑ p ∈ pathArcFinset P, (if p.1 = i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun heq ↦ (hnone p hp heq).elim
        have hrhs : ∑ v ∈ P.tailVertices, (if v = i then (1 : ℝ) else 0) = 1 := by simp [hi]
        linarith
      obtain ⟨p, hp, rfl⟩ := hex; exact (hxm p.1 (c.mStar p.1)).mp (hagree p (hpi ▸ hp)).2.1
    let d : Fin (inst.numActivities + 2) → ℝ := fun i ↦ inst.dBar i (m i) + ξ i * inst.dHat i (m i)
    have hd_mem : d ∈ uncertaintySet inst m := ⟨ξ, hξ01, hξsum, fun _ ↦ rfl⟩
    have hd_nonneg := nonneg_of_mem_uncertaintySet inst m hd_mem
    have hsum_eq :
        ∑ i ∈ P.tailVertices, (inst.dBar i (c.mStar i) + ξ i * inst.dHat i (c.mStar i)) =
          ∑ i ∈ P.tailVertices, d i :=
      Finset.sum_congr rfl fun i hi ↦ by dsimp only [d]; rw [hm_tail i hi]
    have hsum_PQ : ∑ i ∈ P.tailVertices, d i ≤ ∑ i ∈ Q.tailVertices, d i :=
      Finset.sum_le_sum_of_subset_of_nonneg hPQ fun i _ _ ↦ hd_nonneg i
    have hQ_le : ∑ i ∈ Q.tailVertices, d i ≤ makespan inst X d :=
      (makespan_eq_isGreatest_path_sum inst hX.isAcyclic hd_nonneg).2 ⟨Q, rfl⟩
    exact hV.trans (hsum_eq ▸ hsum_PQ.trans (hQ_le.trans
      (makespan_le_worstCaseMakespan inst m hX.isAcyclic hd_mem)))
  · push Not at hagree; obtain ⟨p, hp, h⟩ := hagree
    have hle := bendersCutRHS_le_LB_of_disagree hc.2.1
      (fun q hq ↦ ⟨hy_bin q hq, hx_bin q.1 _, hx_bin q.2 _⟩)
      ⟨p, hp, fun ⟨hy, hx1, hx2⟩ ↦ h hy hx1 hx2⟩
    linarith [sub_nonneg.mpr hc.2.1, hc.1]

end OptimalityCuts

end Papers.arxiv_2203_06983
