module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.GreedyAnd
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjunctive `α`-Density Greedy Algorithm (`GreedyOr-α`, `arXiv:2210.10583`)

This module implements and verifies **Algorithm 3 (`GreedyOr-α`, `main.tex:615-654`)** and
**Theorem 7b (`thr:alphatime`, `main.tex:658-666`)** on `Cslib.DataStructure.AVLTree`
(`CslibFrontier`), proving exact per-step greedy optimality and
`O(p log(|L| + 1) + |V| + |E|)` running time (`greedyOrAlpha_spec`,
`greedyOrAlpha_time_of_activeLabels`).
-/

public section

namespace Papers.arxiv_2210_10583

open Cslib.DataStructure

/-! ### Disjunctive `α`-Density Greedy Algorithm (`GreedyOr-α`, Algorithm 3) -/

section DisjunctiveAlphaGreedy

variable {V L : Type*} [Fintype V] [LinearOrder V] [Fintype L] [LinearOrder L]

/-- Execution state of `GreedyOr-α` (`main.tex:615-654`). -/
structure DisjAlphaState (V L : Type*) where
  /-- Current label prefix `A_i`. -/
  A : Finset L
  /-- Remaining candidate labels `L \ A_i`. -/
  remLabels : Finset L
  /-- Remaining uncovered edges `E \ E_OR(A_i)`. -/
  remEdges : List (V × V)
  /-- Already covered vertices `V_OR(A_i)` (indicator `r_v = 1`). -/
  visVerts : Finset V
  /-- Current covered edge count `m = |E_OR(A_i)|`. -/
  m : ℕ
  /-- Current covered vertex count `n = |V_OR(A_i)|`. -/
  n : ℕ
  /-- Additional edge count `m_ℓ = |E(ℓ) \ E_OR(A_i)|`. -/
  mCnt : L → ℕ
  /-- Additional vertex count `n_ℓ = |V(ℓ) \ V_OR(A_i)|`. -/
  nCnt : L → ℕ
  /-- Balanced AVL tree storing `ScoreKey (m_ℓ - α * n_ℓ, ℓ)` for all `ℓ ∈ remLabels`. -/
  tree : AVLTree (ScoreKey L)
  /-- Best prefix seen among `A_0, ..., A_i`. -/
  bestA : Finset L
  /-- Best `α`-density seen among `A_0, ..., A_i`. -/
  bestScore : ℚ
  /-- Accumulated elementary work counter. -/
  work : ℕ

/-- Decrement `mCnt ℓ` by `1` and update the AVL tree if `ℓ ∈ remLabels`. -/
@[expose] def disjAlphaDecM (α : ℚ) (st : DisjAlphaState V L) (ℓ : L) : DisjAlphaState V L :=
  let oldScore := ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ)
  let m' := st.mCnt ℓ - 1
  let newScore := ratAlphaDensity α m' (st.nCnt ℓ)
  let mCnt' := Function.update st.mCnt ℓ m'
  if ℓ ∈ st.remLabels then
    let upd := avlReplace ⟨oldScore, ℓ⟩ ⟨newScore, ℓ⟩ st.tree
    { st with mCnt := mCnt', tree := upd.1, work := st.work + upd.2 + 1 }
  else
    { st with mCnt := mCnt', work := st.work + 1 }

/-- Decrement `nCnt ℓ` by `1` and update the AVL tree if `ℓ ∈ remLabels`. -/
@[expose] def disjAlphaDecN (α : ℚ) (st : DisjAlphaState V L) (ℓ : L) : DisjAlphaState V L :=
  let oldScore := ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ)
  let n' := st.nCnt ℓ - 1
  let newScore := ratAlphaDensity α (st.mCnt ℓ) n'
  let nCnt' := Function.update st.nCnt ℓ n'
  if ℓ ∈ st.remLabels then
    let upd := avlReplace ⟨oldScore, ℓ⟩ ⟨newScore, ℓ⟩ st.tree
    { st with nCnt := nCnt', tree := upd.1, work := st.work + upd.2 + 1 }
  else
    { st with nCnt := nCnt', work := st.work + 1 }

/-- Mark vertex `v` as visited (`r_v ← 1`), incrementing `n` and decrementing `n_ℓ` for all
`ℓ ∈ S_v` (`main.tex:634-644`). -/
@[expose] def disjAlphaVisitVertex (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) (st : DisjAlphaState V L) (v : V) : DisjAlphaState V L :=
  if v ∈ st.visVerts then
    { st with work := st.work + 1 }
  else
    let ls := (G.incidentLabels v).sort (· ≤ ·)
    let st' := ls.foldl (disjAlphaDecN α) st
    { st' with visVerts := insert v st'.visVerts, n := st'.n + 1, work := st'.work + 1 }

/-- Process one newly covered edge `e = (u, v)` (`main.tex:629-649`). -/
@[expose] def disjAlphaAddEdge (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) (st : DisjAlphaState V L) (e : V × V) : DisjAlphaState V L :=
  let ls := (G.lab s(e.1, e.2)).sort (· ≤ ·)
  let st1 := ls.foldl (disjAlphaDecM α) st
  let st2 := { st1 with m := st1.m + 1, work := st1.work + 1 }
  let st3 := disjAlphaVisitVertex G α st2 e.1
  disjAlphaVisitVertex G α st3 e.2

/-- One iteration of Algorithm 3 (`GreedyOr-α`, `main.tex:626-652`). -/
@[expose] def disjAlphaStep (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) (st : DisjAlphaState V L) : DisjAlphaState V L :=
  let minVis := AVLTree.minimumVisits st.tree
  match AVLTree.minimum st.tree with
  | none => { st with work := st.work + minVis + 1 }
  | some bestKey =>
      let k := bestKey.label
      let eraseVis := AVLTree.eraseVisits bestKey st.tree
      let t1 := AVLTree.erase bestKey st.tree
      let A' := insert k st.A
      let remL' := st.remLabels.erase k
      let newScore := ratAlphaDensity α (st.m + st.mCnt k) (st.n + st.nCnt k)
      let add := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
      let keep := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
      let st0 : DisjAlphaState V L :=
        { st with
            A := A', remLabels := remL', remEdges := keep, tree := t1,
            bestA := if st.bestScore < newScore then A' else st.bestA,
            bestScore := max st.bestScore newScore,
            work := st.work + minVis + eraseVis + 1 }
      add.foldl (disjAlphaAddEdge G α) st0

/-- Initial state of `GreedyOr-α` (`main.tex:618-625`). -/
@[expose] def disjAlphaInit (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) : DisjAlphaState V L :=
  let edges := G.sortedEdges
  let mCnt : L → ℕ := fun ℓ ↦ (G.edgesOfLabel ℓ).card
  let nCnt : L → ℕ := fun ℓ ↦ (G.verticesOfLabel ℓ).card
  let allL := (Finset.univ : Finset L).sort (· ≤ ·)
  let initTree := buildScoreTree (fun ℓ ↦ ratAlphaDensity α (mCnt ℓ) (nCnt ℓ)) allL
  { A := ∅, remLabels := Finset.univ, remEdges := edges, visVerts := ∅,
    m := 0, n := 0, mCnt := mCnt, nCnt := nCnt, tree := initTree.1,
    bestA := ∅, bestScore := 0,
    work := Fintype.card V + edges.length + Fintype.card L + initTree.2 }

/-- Run `steps` iterations of `disjAlphaStep`. -/
@[expose] def disjAlphaLoop (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ) :
    ℕ → DisjAlphaState V L → DisjAlphaState V L
  | 0, st => st
  | n + 1, st => disjAlphaLoop G α n (disjAlphaStep G α st)

/-- **Algorithm 3 (`GreedyOr-α`, `main.tex:615-654`)**: executable disjunctive `α`-density
greedy search returning the best prefix label set `A_i` and its total work count. -/
@[expose] def greedyOrAlpha (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) : Finset L × ℕ :=
  let st := disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)
  (st.bestA, st.work)

/-- Micro-step invariant for `DisjAlphaState` tracking covered edges `E_cov`. -/
private def DisjAlphaMicroInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ)
    (E_cov : Finset (Sym2 V)) (st : DisjAlphaState V L) : Prop :=
  E_cov ⊆ G.graph.edgeFinset ∧
  st.m = E_cov.card ∧
  st.visVerts = incidentVertices E_cov ∧
  st.n = st.visVerts.card ∧
  (∀ ℓ, st.mCnt ℓ = (G.edgesOfLabel ℓ \ E_cov).card) ∧
  (∀ ℓ, st.nCnt ℓ = (G.verticesOfLabel ℓ \ st.visVerts).card) ∧
  st.tree.Valid ∧
  AVLTree.elements st.tree =
    st.remLabels.image (fun ℓ ↦ (⟨ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L))

/-- Outer-loop invariant for `DisjAlphaState`. -/
private def DisjAlphaInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ)
    (st : DisjAlphaState V L) : Prop :=
  let logL := Nat.log 2 (Fintype.card L + 1)
  st.remLabels = Finset.univ \ st.A ∧
  (∀ p ∈ st.remEdges, p.1 < p.2 ∧ G.graph.Adj p.1 p.2) ∧
  (st.remEdges.map fun p ↦ s(p.1, p.2)).Nodup ∧
  edgeListSet st.remEdges = G.graph.edgeFinset \ G.inducedEdges indOr st.A ∧
  DisjAlphaMicroInv G α (G.inducedEdges indOr st.A) st ∧
  st.bestScore = ratAlphaDensity α (G.inducedEdges indOr st.bestA).card
    (G.inducedVertices indOr st.bestA).card ∧
  0 ≤ st.bestScore ∧
  ratAlphaDensity α (G.inducedEdges indOr st.A).card
    (G.inducedVertices indOr st.A).card ≤ st.bestScore ∧
  st.work ≤ Fintype.card V + G.graph.edgeFinset.card +
    Fintype.card L * (2 * logL + 2) +
    (4 * logL + 2) * st.A.card +
    3 * (G.inducedEdges indOr st.A).card +
    (4 * logL + 2) * (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
    (4 * logL + 2) * (∑ v ∈ st.visVerts, (G.incidentLabels v).card)

/-- `disjAlphaVisitVertex` preserves the `nCnt`/AVL invariants and visits `S_v` only on a newly
visited vertex `v`. -/
private lemma disjAlphaVisitVertex_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) {st : DisjAlphaState V L} (v : V)
    (hV : st.tree.Valid)
    (hEl : AVLTree.elements st.tree =
      st.remLabels.image (fun ℓ ↦ (⟨ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L)))
    (hn : st.n = st.visVerts.card)
    (hnCnt : ∀ ℓ, st.nCnt ℓ = (G.verticesOfLabel ℓ \ st.visVerts).card) :
    let st' := disjAlphaVisitVertex G α st v
    st'.A = st.A ∧ st'.remLabels = st.remLabels ∧ st'.remEdges = st.remEdges ∧
      st'.m = st.m ∧ st'.mCnt = st.mCnt ∧ st'.bestA = st.bestA ∧ st'.bestScore = st.bestScore ∧
      st'.visVerts = insert v st.visVerts ∧
      st'.n = st'.visVerts.card ∧
      (∀ ℓ, st'.nCnt ℓ = (G.verticesOfLabel ℓ \ st'.visVerts).card) ∧
      st'.tree.Valid ∧
      AVLTree.elements st'.tree =
        st'.remLabels.image
          (fun ℓ ↦ (⟨ratAlphaDensity α (st'.mCnt ℓ) (st'.nCnt ℓ), ℓ⟩ : ScoreKey L)) ∧
      st'.work ≤ st.work + 1 +
        (if v ∈ st.visVerts then 0
         else (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.incidentLabels v).card) := by
  unfold disjAlphaVisitVertex
  split_ifs with hv
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (Finset.insert_eq_of_mem hv).symm,
      hn, hnCnt, hV, hEl, by dsimp only; omega⟩
  · have hfold : ∀ (ls : List L) (done : Finset L) (cur : DisjAlphaState V L),
        ls.Nodup →
        (∀ ℓ ∈ ls, ℓ ∈ G.incidentLabels v) →
        (∀ ℓ ∈ ls, ℓ ∉ done) →
        cur.A = st.A → cur.remLabels = st.remLabels → cur.remEdges = st.remEdges →
        cur.visVerts = st.visVerts → cur.m = st.m → cur.n = st.n → cur.mCnt = st.mCnt →
        cur.bestA = st.bestA → cur.bestScore = st.bestScore →
        (∀ ℓ, cur.nCnt ℓ =
          (G.verticesOfLabel ℓ \ (if ℓ ∈ done then insert v st.visVerts else st.visVerts)).card) →
        cur.tree.Valid →
        AVLTree.elements cur.tree =
          cur.remLabels.image
            (fun ℓ ↦ (⟨ratAlphaDensity α (cur.mCnt ℓ) (cur.nCnt ℓ), ℓ⟩ : ScoreKey L)) →
        let res := ls.foldl (disjAlphaDecN α) cur
        res.A = st.A ∧ res.remLabels = st.remLabels ∧ res.remEdges = st.remEdges ∧
          res.visVerts = st.visVerts ∧ res.m = st.m ∧ res.n = st.n ∧ res.mCnt = st.mCnt ∧
          res.bestA = st.bestA ∧ res.bestScore = st.bestScore ∧
          (∀ ℓ, res.nCnt ℓ = (G.verticesOfLabel ℓ \
            (if ℓ ∈ done ∪ ls.toFinset then insert v st.visVerts else st.visVerts)).card) ∧
          res.tree.Valid ∧
          AVLTree.elements res.tree =
            res.remLabels.image
              (fun ℓ ↦ (⟨ratAlphaDensity α (res.mCnt ℓ) (res.nCnt ℓ), ℓ⟩ : ScoreKey L)) ∧
          res.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) * ls.length := by
      intro ls
      induction ls with
      | nil =>
        intro done cur _ _ _ hA hR hE hVis hm' hn' hmC hBA hBS hnC hV' hEl'
        dsimp only [List.foldl_nil]
        refine ⟨hA, hR, hE, hVis, hm', hn', hmC, hBA, hBS, ?_, hV', hEl', by simp⟩
        intro ℓ; simpa using hnC ℓ
      | cons ℓ rest ih =>
        intro done cur hnd hinc hnot hA hR hE hVis hm' hn' hmC hBA hBS hnC hV' hEl'
        obtain ⟨hℓ_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
        have hℓ_not_done : ℓ ∉ done := hnot ℓ (List.mem_cons_self ..)
        have hv_in_Vℓ : v ∈ G.verticesOfLabel ℓ :=
          G.mem_incidentLabels_iff.mp (hinc ℓ (List.mem_cons_self ..))
        have hn_dec : cur.nCnt ℓ - 1 = (G.verticesOfLabel ℓ \ insert v st.visVerts).card := by
          have hnℓ := hnC ℓ; simp only [hℓ_not_done, ↓reduceIte] at hnℓ
          have hsd : G.verticesOfLabel ℓ \ insert v st.visVerts =
              (G.verticesOfLabel ℓ \ st.visVerts).erase v := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hnℓ, hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hv_in_Vℓ, hv⟩)]
        let cur1 := disjAlphaDecN α cur ℓ
        have hcur1_tree : cur1.tree.Valid ∧
            AVLTree.elements cur1.tree =
              cur1.remLabels.image
                (fun k ↦ (⟨ratAlphaDensity α (cur1.mCnt k) (cur1.nCnt k), k⟩ : ScoreKey L)) ∧
            cur1.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) := by
          by_cases hmem : ℓ ∈ cur.remLabels
          · simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte]
            have hcard : (AVLTree.elements cur.tree).card ≤ Fintype.card L := by
              rw [hEl']; exact (Finset.card_image_le).trans (Finset.card_le_univ _)
            obtain ⟨hV1, hEl1, hVis1⟩ := avlReplace_spec hV' hcard
            refine ⟨hV1, ?_, by omega⟩
            rw [hEl1, hEl']
            simpa only [Function.update_self] using image_scoreKey_update cur.remLabels
              (fun k ↦ ratAlphaDensity α (cur.mCnt k) (cur.nCnt k))
              (fun k ↦ ratAlphaDensity α (cur.mCnt k)
                (Function.update cur.nCnt ℓ (cur.nCnt ℓ - 1) k))
              ℓ hmem (fun k _ hne ↦ by simp [Function.update_of_ne hne])
          · simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte]
            refine ⟨hV', ?_, by omega⟩
            rw [hEl']
            refine Finset.image_congr fun k hk ↦ ?_
            have hne : k ≠ ℓ := fun heq ↦ hmem (heq ▸ hk)
            simp [Function.update_of_ne hne]
        have hrec := ih (insert ℓ done) cur1 hnd_rest
          (fun x hx ↦ hinc x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun heq ↦ hℓ_not_rest (heq ▸ hx), hnot x (List.mem_cons_of_mem _ hx)⟩)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hA)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hR)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hE)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hVis)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hm')
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hn')
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hmC)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hBA)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte] <;> exact hBS)
          (fun k ↦ by
            have hupd : cur1.nCnt k = Function.update cur.nCnt ℓ (cur.nCnt ℓ - 1) k := by
              by_cases hmem : ℓ ∈ cur.remLabels <;>
                simp only [cur1, disjAlphaDecN, hmem, ↓reduceIte]
            rw [hupd]
            by_cases hkℓ : k = ℓ
            · subst hkℓ; simp [hn_dec]
            · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
              simp only [Function.update_of_ne hkℓ, hmem_k]
              exact hnC k)
          hcur1_tree.1 hcur1_tree.2.1
        have hunion : insert ℓ done ∪ rest.toFinset = done ∪ (ℓ :: rest).toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
        rw [hunion] at hrec
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rnC, rV, rEl, rW⟩ := hrec
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rnC, rV, rEl, ?_⟩
        simp only [List.foldl_cons, List.length_cons]
        have hmul : (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (rest.length + 1) =
            (4 * Nat.log 2 (Fintype.card L + 1) + 2) * rest.length +
              (4 * Nat.log 2 (Fintype.card L + 1) + 2) := Nat.mul_succ _ _
        have := hcur1_tree.2.2
        change (rest.foldl (disjAlphaDecN α) cur1).work ≤ _
        omega
    have hmain := hfold ((G.incidentLabels v).sort (· ≤ ·)) ∅ st
      (Finset.sort_nodup _ _) (fun ℓ hℓ ↦ (Finset.mem_sort _).mp hℓ)
      (fun _ _ ↦ Finset.notMem_empty _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun ℓ ↦ by simpa using hnCnt ℓ) hV hEl
    obtain ⟨rA, rR, rE, rVis, rm, rn, rmC, rBA, rBS, rnC, rV, rEl, rW⟩ := hmain
    have htoFin : ∅ ∪ ((G.incidentLabels v).sort (· ≤ ·)).toFinset = G.incidentLabels v := by
      rw [Finset.empty_union, Finset.sort_toFinset]
    rw [htoFin] at rnC
    rw [Finset.length_sort] at rW
    dsimp only
    refine ⟨rA, rR, rE, rm, rmC, rBA, rBS, by simp [rVis],
      by rw [rVis, Finset.card_insert_of_notMem hv, rn, hn], ?_, rV, rEl, by omega⟩
    intro ℓ
    rw [rnC ℓ, rVis]
    split_ifs with hℓ
    · rfl
    · have hv_not : v ∉ G.verticesOfLabel ℓ := fun h ↦ hℓ (G.mem_incidentLabels_iff.mpr h)
      congr 1; ext w; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hw, hnv⟩ ↦ ⟨hw, fun h ↦ h.elim (fun heq ↦ hv_not (heq ▸ hw)) hnv⟩,
        fun ⟨hw, hnv⟩ ↦ ⟨hw, fun h ↦ hnv (Or.inr h)⟩⟩

/-- Processing one newly covered edge `e = (u, v)` updates `DisjAlphaMicroInv` from `E_cov` to
`insert s(u, v) E_cov`. -/
private lemma disjAlphaAddEdge_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ)
    {E_cov : Finset (Sym2 V)} {st : DisjAlphaState V L}
    (hinv : DisjAlphaMicroInv G α E_cov st) {p : V × V}
    (hp_edge : s(p.1, p.2) ∈ G.graph.edgeFinset) (hp_not : s(p.1, p.2) ∉ E_cov) :
    let st' := disjAlphaAddEdge G α st p
    st'.A = st.A ∧ st'.remLabels = st.remLabels ∧ st'.remEdges = st.remEdges ∧
      st'.bestA = st.bestA ∧ st'.bestScore = st.bestScore ∧
      DisjAlphaMicroInv G α (insert s(p.1, p.2) E_cov) st' ∧
      st'.work ≤ st.work + 3 +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.lab s(p.1, p.2)).card +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ v ∈ (st'.visVerts \ st.visVerts), (G.incidentLabels v).card) := by
  set u := p.1
  set v := p.2
  have hfold : ∀ (ls : List L) (done : Finset L) (cur : DisjAlphaState V L),
      ls.Nodup →
      (∀ ℓ ∈ ls, ℓ ∈ G.lab s(u, v)) →
      (∀ ℓ ∈ ls, ℓ ∉ done) →
      cur.A = st.A → cur.remLabels = st.remLabels → cur.remEdges = st.remEdges →
      cur.visVerts = st.visVerts → cur.m = st.m → cur.n = st.n → cur.nCnt = st.nCnt →
      cur.bestA = st.bestA → cur.bestScore = st.bestScore →
      (∀ ℓ, cur.mCnt ℓ =
        (G.edgesOfLabel ℓ \ (if ℓ ∈ done then insert s(u, v) E_cov else E_cov)).card) →
      cur.tree.Valid →
      AVLTree.elements cur.tree =
        cur.remLabels.image
          (fun ℓ ↦ (⟨ratAlphaDensity α (cur.mCnt ℓ) (cur.nCnt ℓ), ℓ⟩ : ScoreKey L)) →
      let res := ls.foldl (disjAlphaDecM α) cur
      res.A = st.A ∧ res.remLabels = st.remLabels ∧ res.remEdges = st.remEdges ∧
        res.visVerts = st.visVerts ∧ res.m = st.m ∧ res.n = st.n ∧ res.nCnt = st.nCnt ∧
        res.bestA = st.bestA ∧ res.bestScore = st.bestScore ∧
        (∀ ℓ, res.mCnt ℓ = (G.edgesOfLabel ℓ \
          (if ℓ ∈ done ∪ ls.toFinset then insert s(u, v) E_cov else E_cov)).card) ∧
        res.tree.Valid ∧
        AVLTree.elements res.tree =
          res.remLabels.image
            (fun ℓ ↦ (⟨ratAlphaDensity α (res.mCnt ℓ) (res.nCnt ℓ), ℓ⟩ : ScoreKey L)) ∧
        res.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) * ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro done cur _ _ _ hA hR hE hVis hm hn hnC hBA hBS hmC hV hEl
      dsimp only [List.foldl_nil]
      refine ⟨hA, hR, hE, hVis, hm, hn, hnC, hBA, hBS, ?_, hV, hEl, by simp⟩
      intro ℓ; simpa using hmC ℓ
    | cons ℓ rest ih =>
      intro done cur hnd hlab hnot hA hR hE hVis hm hn hnC hBA hBS hmC hV hEl
      obtain ⟨hℓ_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hℓ_not_done : ℓ ∉ done := hnot ℓ (List.mem_cons_self ..)
      have he_in : s(u, v) ∈ G.edgesOfLabel ℓ :=
        Finset.mem_filter.mpr ⟨hp_edge, hlab ℓ (List.mem_cons_self ..)⟩
      have hm_dec : cur.mCnt ℓ - 1 = (G.edgesOfLabel ℓ \ insert s(u, v) E_cov).card := by
        have hmℓ := hmC ℓ; simp only [hℓ_not_done, ↓reduceIte] at hmℓ
        have hsd : G.edgesOfLabel ℓ \ insert s(u, v) E_cov =
            (G.edgesOfLabel ℓ \ E_cov).erase s(u, v) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hmℓ, hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨he_in, hp_not⟩)]
      let cur1 := disjAlphaDecM α cur ℓ
      have hcur1_tree : cur1.tree.Valid ∧
          AVLTree.elements cur1.tree =
            cur1.remLabels.image
              (fun k ↦ (⟨ratAlphaDensity α (cur1.mCnt k) (cur1.nCnt k), k⟩ : ScoreKey L)) ∧
          cur1.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) := by
        by_cases hmem : ℓ ∈ cur.remLabels
        · simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte]
          have hcard : (AVLTree.elements cur.tree).card ≤ Fintype.card L := by
            rw [hEl]; exact (Finset.card_image_le).trans (Finset.card_le_univ _)
          obtain ⟨hV1, hEl1, hVis1⟩ := avlReplace_spec hV hcard
          refine ⟨hV1, ?_, by omega⟩
          rw [hEl1, hEl]
          simpa only [Function.update_self] using image_scoreKey_update cur.remLabels
            (fun k ↦ ratAlphaDensity α (cur.mCnt k) (cur.nCnt k))
            (fun k ↦ ratAlphaDensity α (Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k)
              (cur.nCnt k))
            ℓ hmem (fun k _ hne ↦ by simp [Function.update_of_ne hne])
        · simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte]
          refine ⟨hV, ?_, by omega⟩
          rw [hEl]
          refine Finset.image_congr fun k hk ↦ ?_
          have hne : k ≠ ℓ := fun heq ↦ hmem (heq ▸ hk)
          simp [Function.update_of_ne hne]
      have hrec := ih (insert ℓ done) cur1 hnd_rest
        (fun x hx ↦ hlab x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hℓ_not_rest (heq ▸ hx), hnot x (List.mem_cons_of_mem _ hx)⟩)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hA)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hR)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hE)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hVis)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hm)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hn)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hnC)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hBA)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte] <;> exact hBS)
        (fun k ↦ by
          have hupd : cur1.mCnt k = Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k := by
            by_cases hmem : ℓ ∈ cur.remLabels <;>
              simp only [cur1, disjAlphaDecM, hmem, ↓reduceIte]
          rw [hupd]
          by_cases hkℓ : k = ℓ
          · subst hkℓ; simp [hm_dec]
          · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
            simp only [Function.update_of_ne hkℓ, hmem_k]
            exact hmC k)
        hcur1_tree.1 hcur1_tree.2.1
      have hunion : insert ℓ done ∪ rest.toFinset = done ∪ (ℓ :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      rw [hunion] at hrec
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rmC, rV, rEl, rW⟩ := hrec
      refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rmC, rV, rEl, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have hmul : (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (rest.length + 1) =
          (4 * Nat.log 2 (Fintype.card L + 1) + 2) * rest.length +
            (4 * Nat.log 2 (Fintype.card L + 1) + 2) := Nat.mul_succ _ _
      have := hcur1_tree.2.2
      change (rest.foldl (disjAlphaDecM α) cur1).work ≤ _
      omega
  have h1 := hfold ((G.lab s(u, v)).sort (· ≤ ·)) ∅ st (Finset.sort_nodup _ _)
    (fun ℓ hℓ ↦ (Finset.mem_sort _).mp hℓ) (fun _ _ ↦ Finset.notMem_empty _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun ℓ ↦ by simpa using hinv.2.2.2.2.1 ℓ)
    hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
  obtain ⟨rA, rR, rE, rVis, rm, rn, rnC, rBA, rBS, rmC, rV, rEl, rW⟩ := h1
  have htoFin : ∅ ∪ ((G.lab s(u, v)).sort (· ≤ ·)).toFinset = G.lab s(u, v) := by
    rw [Finset.empty_union, Finset.sort_toFinset]
  rw [htoFin] at rmC
  rw [Finset.length_sort] at rW
  let st1 := ((G.lab s(u, v)).sort (· ≤ ·)).foldl (disjAlphaDecM α) st
  let st2 : DisjAlphaState V L := { st1 with m := st1.m + 1, work := st1.work + 1 }
  have h2 := disjAlphaVisitVertex_spec G α (st := st2) u rV rEl
    (by rw [rn, rVis]; exact hinv.2.2.2.1)
    (fun ℓ ↦ by change st1.nCnt ℓ = _; rw [rnC, rVis]; exact hinv.2.2.2.2.2.1 ℓ)
  obtain ⟨h2A, h2R, h2E, h2m, h2mC, h2BA, h2BS, h2Vis, h2n, h2nC, h2V, h2El, h2W⟩ := h2
  let st3 := disjAlphaVisitVertex G α st2 u
  have h3 := disjAlphaVisitVertex_spec G α (st := st3) v h2V h2El h2n h2nC
  obtain ⟨h3A, h3R, h3E, h3m, h3mC, h3BA, h3BS, h3Vis, h3n, h3nC, h3V, h3El, h3W⟩ := h3
  have hvis_eq : (disjAlphaVisitVertex G α st3 v).visVerts =
      incidentVertices (insert s(u, v) E_cov) := by
    rw [h3Vis, h2Vis]
    change insert v (insert u st1.visVerts) = _
    rw [rVis, hinv.2.2.1]
    ext w
    simp only [Finset.mem_insert, mem_incidentVertices]
    constructor
    · rintro (rfl | rfl | ⟨e, he, hwe⟩)
      · exact ⟨s(u, v), Or.inl rfl, by simp⟩
      · exact ⟨s(u, v), Or.inl rfl, by simp⟩
      · exact ⟨e, Or.inr he, hwe⟩
    · rintro ⟨e, rfl | he, hwe⟩
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp
      · exact Or.inr (Or.inr ⟨e, he, hwe⟩)
  have hmCnt_eq : ∀ ℓ, (disjAlphaVisitVertex G α st3 v).mCnt ℓ =
      (G.edgesOfLabel ℓ \ insert s(u, v) E_cov).card := fun ℓ ↦ by
    rw [h3mC, h2mC]
    change st1.mCnt ℓ = _
    rw [rmC ℓ]
    split_ifs with hℓ
    · rfl
    · have hnot : s(u, v) ∉ G.edgesOfLabel ℓ := fun h ↦ hℓ (Finset.mem_filter.mp h).2
      congr 1; ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨he, hne⟩ ↦ ⟨he, fun h ↦ h.elim (fun heq ↦ hnot (heq ▸ he)) hne⟩,
        fun ⟨he, hne⟩ ↦ ⟨he, fun h ↦ hne (Or.inr h)⟩⟩
  -- Bound the vertex-visit work by `∑ w ∈ (st'.visVerts \ st.visVerts), |S_w|`:
  have hsum_vis :
      (if u ∈ st2.visVerts then 0
       else (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.incidentLabels u).card) +
      (if v ∈ st3.visVerts then 0
       else (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.incidentLabels v).card) =
      (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
        (∑ w ∈ ((disjAlphaVisitVertex G α st3 v).visVerts \ st.visVerts),
          (G.incidentLabels w).card) := by
    have hst2V : st2.visVerts = st.visVerts := rVis
    have hst3V : st3.visVerts = insert u st.visVerts := by rw [h2Vis, hst2V]
    have hst4V : (disjAlphaVisitVertex G α st3 v).visVerts = insert v (insert u st.visVerts) := by
      rw [h3Vis, hst3V]
    rw [hst2V, hst3V, hst4V]
    by_cases hu : u ∈ st.visVerts <;> by_cases hv : v ∈ insert u st.visVerts
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = ∅ := by
        rw [Finset.insert_eq_of_mem hv, Finset.insert_eq_of_mem hu, Finset.sdiff_self]
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_empty, add_zero, mul_zero]
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {v} := by
        rw [Finset.insert_eq_of_mem hu]; ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | h, hn⟩
          · rfl
          · exact absurd h hn
        · rintro rfl; exact ⟨Or.inl rfl, fun h ↦ hv (Finset.mem_insert_of_mem h)⟩
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_singleton, zero_add]
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {u} := by
        rw [Finset.insert_eq_of_mem hv]; ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | h, hn⟩
          · rfl
          · exact absurd h hn
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_singleton, add_zero]
    · have huv : v ≠ u := fun hEq ↦ hv (Finset.mem_insert.mpr (Or.inl hEq))
      have hv_not : v ∉ st.visVerts := fun h ↦ hv (Finset.mem_insert_of_mem h)
      have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {v, u} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | h, hn⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h hn
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv_not⟩
          · exact ⟨Or.inr (Or.inl rfl), hu⟩
      rw [hdiff, Finset.sum_pair huv]
      simp only [hu, hv, ↓reduceIte, Nat.mul_add]
      ring
  dsimp only [disjAlphaAddEdge]
  refine ⟨h3A.trans (h2A.trans rA), h3R.trans (h2R.trans rR), h3E.trans (h2E.trans rE),
    h3BA.trans (h2BA.trans rBA), h3BS.trans (h2BS.trans rBS),
    ⟨Finset.insert_subset hp_edge hinv.1, ?_, hvis_eq, h3n, hmCnt_eq, h3nC, h3V, h3El⟩, ?_⟩
  · rw [h3m, h2m]; change st1.m + 1 = _; rw [rm, hinv.2.1, Finset.card_insert_of_notMem hp_not]
  · change (disjAlphaVisitVertex G α st3 v).work ≤
        st.work + 3 + (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.lab s(u, v)).card +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ w ∈ ((disjAlphaVisitVertex G α st3 v).visVerts \ st.visVerts),
            (G.incidentLabels w).card)
    have hst2W : st2.work = st1.work + 1 := rfl
    have hst1W : st1.work ≤ st.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
        (G.lab s(u, v)).card := rW
    have hst3V : (disjAlphaVisitVertex G α st3 v).work ≤ st3.work + 1 +
        (if v ∈ st3.visVerts then 0
         else (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.incidentLabels v).card) := h3W
    have hst2V : st3.work ≤ st2.work + 1 +
        (if u ∈ st2.visVerts then 0
         else (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.incidentLabels u).card) := h2W
    omega

/-- Folding `disjAlphaAddEdge` over a duplicate-free list of disjoint edges updates
`DisjAlphaMicroInv` and accounts for total edge-label and newly-visited-vertex work. -/
private lemma disjAlphaAddEdges_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ)
    (ds : List (V × V)) (E_cur : Finset (Sym2 V)) (cur : DisjAlphaState V L)
    (hnd : (ds.map fun p ↦ s(p.1, p.2)).Nodup)
    (hmem : ∀ p ∈ ds, s(p.1, p.2) ∈ G.graph.edgeFinset)
    (hdisj : Disjoint (edgeListSet ds) E_cur)
    (hM : DisjAlphaMicroInv G α E_cur cur) :
    let res := ds.foldl (disjAlphaAddEdge G α) cur
    res.A = cur.A ∧ res.remLabels = cur.remLabels ∧ res.remEdges = cur.remEdges ∧
      res.bestA = cur.bestA ∧ res.bestScore = cur.bestScore ∧
      cur.visVerts ⊆ res.visVerts ∧
      DisjAlphaMicroInv G α (E_cur ∪ edgeListSet ds) res ∧
      res.work ≤ cur.work + 3 * ds.length +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ e ∈ edgeListSet ds, (G.lab e).card) +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ v ∈ (res.visVerts \ cur.visVerts), (G.incidentLabels v).card) := by
  induction ds generalizing E_cur cur with
  | nil => simp [edgeListSet_nil, hM]
  | cons d rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hd_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hd_not_cur : s(d.1, d.2) ∉ E_cur :=
      Finset.disjoint_left.mp hdisj (by simp [edgeListSet_cons])
    have h1 := disjAlphaAddEdge_spec G α hM (hmem d (List.mem_cons_self ..)) hd_not_cur
    obtain ⟨h1A, h1R, h1E, h1BA, h1BS, h1M, h1W⟩ := h1
    have hdisj_rest : Disjoint (edgeListSet rest) (insert s(d.1, d.2) E_cur) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_insert.mp he2 with rfl | heE
      · exact hd_not (List.mem_toFinset.mp he1)
      · exact Finset.disjoint_left.mp hdisj (by
          simp only [edgeListSet_cons, Finset.mem_insert]
          exact Or.inr he1) heE
    have hrec := ih (insert s(d.1, d.2) E_cur) (disjAlphaAddEdge G α cur d)
      hnd_rest (fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp)) hdisj_rest h1M
    obtain ⟨rA, rR, rE, rBA, rBS, rVis_sub, rM, rW⟩ := hrec
    have hcur_sub1 : cur.visVerts ⊆ (disjAlphaAddEdge G α cur d).visVerts := by
      rw [hM.2.2.1, h1M.2.2.1]
      exact incidentVertices_mono (Finset.subset_insert _ _)
    have hunion_eq : insert s(d.1, d.2) E_cur ∪ edgeListSet rest =
        E_cur ∪ edgeListSet (d :: rest) := by
      ext e; simp only [edgeListSet_cons, Finset.mem_insert,
        Finset.mem_union]; tauto
    have hsum_e : ∑ e ∈ edgeListSet (d :: rest), (G.lab e).card =
        (G.lab s(d.1, d.2)).card + ∑ e ∈ edgeListSet rest, (G.lab e).card := by
      have hnot_fin : s(d.1, d.2) ∉ edgeListSet rest := fun h ↦ hd_not (List.mem_toFinset.mp h)
      have hcons : edgeListSet (d :: rest) = insert s(d.1, d.2) (edgeListSet rest) := by
        simp [edgeListSet_cons]
      rw [hcons, Finset.sum_insert hnot_fin]
    have hvis_disj : Disjoint ((disjAlphaAddEdge G α cur d).visVerts \ cur.visVerts)
        ((rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
          (disjAlphaAddEdge G α cur d).visVerts) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
    have hvis_u : ((disjAlphaAddEdge G α cur d).visVerts \ cur.visVerts) ∪
        ((rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
          (disjAlphaAddEdge G α cur d).visVerts) =
        (rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
          cur.visVerts := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨rVis_sub h1, h2⟩
        · exact ⟨h1, fun hc ↦ h2 (hcur_sub1 hc)⟩
      · rintro ⟨hr, hnc⟩
        by_cases h1 : v ∈ (disjAlphaAddEdge G α cur d).visVerts
        · exact Or.inl ⟨h1, hnc⟩
        · exact Or.inr ⟨hr, h1⟩
    have hsum_v :
        ∑ v ∈ ((rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
          cur.visVerts), (G.incidentLabels v).card =
        (∑ v ∈ ((disjAlphaAddEdge G α cur d).visVerts \ cur.visVerts),
          (G.incidentLabels v).card) +
        (∑ v ∈ ((rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
          (disjAlphaAddEdge G α cur d).visVerts), (G.incidentLabels v).card) := by
      rw [← hvis_u, Finset.sum_union hvis_disj]
    rw [hunion_eq] at rM
    refine ⟨rA.trans h1A, rR.trans h1R, rE.trans h1E, rBA.trans h1BA, rBS.trans h1BS,
      hcur_sub1.trans rVis_sub, rM, ?_⟩
    rw [hsum_e, hsum_v, List.length_cons]
    have hm1 : (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
        ((G.lab s(d.1, d.2)).card + ∑ e ∈ edgeListSet rest, (G.lab e).card) =
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.lab s(d.1, d.2)).card +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ e ∈ edgeListSet rest, (G.lab e).card) := Nat.mul_add _ _ _
    have hm2 : (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
        ((∑ v ∈ (disjAlphaAddEdge G α cur d).visVerts \ cur.visVerts,
            (G.incidentLabels v).card) +
         ∑ v ∈ (rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
            (disjAlphaAddEdge G α cur d).visVerts, (G.incidentLabels v).card) =
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ v ∈ (disjAlphaAddEdge G α cur d).visVerts \ cur.visVerts,
            (G.incidentLabels v).card) +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          (∑ v ∈ (rest.foldl (disjAlphaAddEdge G α) (disjAlphaAddEdge G α cur d)).visVerts \
            (disjAlphaAddEdge G α cur d).visVerts, (G.incidentLabels v).card) :=
      Nat.mul_add _ _ _
    omega

/-- Initial state `disjAlphaInit` satisfies `DisjAlphaInv`. -/
private lemma disjAlphaInit_inv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ) :
    DisjAlphaInv G α (disjAlphaInit G α) := by
  unfold DisjAlphaInv disjAlphaInit
  dsimp only
  obtain ⟨hV, hEl, hVis⟩ := buildScoreTree_spec
    (fun ℓ ↦ ratAlphaDensity α (G.edgesOfLabel ℓ).card (G.verticesOfLabel ℓ).card)
    ((Finset.univ : Finset L).sort (· ≤ ·))
  have hLlen : ((Finset.univ : Finset L).sort (· ≤ ·)).length = Fintype.card L := by
    rw [Finset.length_sort, Finset.card_univ]
  rw [hLlen] at hVis
  refine ⟨by simp, fun p hp ↦ G.mem_sortedEdges_iff.mp hp, G.nodup_map_mk_sortedEdges,
    by simp [edgeListSet_eq_toFinset, G.toFinset_map_mk_sortedEdges],
    ⟨G.inducedEdges_subset _ _, by simp, by simp [incidentVertices_empty], by simp,
     fun ℓ ↦ by simp, fun ℓ ↦ by simp, hV, by simpa [Finset.sort_toFinset] using hEl⟩,
    by simp [ratAlphaDensity_eq_sub, EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      incidentVertices_empty],
    le_rfl, by simp [ratAlphaDensity_eq_sub, EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      incidentVertices_empty], ?_⟩
  rw [G.length_sortedEdges]
  simp only [Finset.card_empty, mul_zero, Finset.sum_empty,
    EdgeLabeledGraph.inducedEdges_indOr_empty, add_zero]
  have hmul : Fintype.card L * (2 * Nat.log 2 (Fintype.card L + 1) + 2) =
      Fintype.card L + Fintype.card L * (2 * Nat.log 2 (Fintype.card L + 1) + 1) := by ring
  omega

/-- One step of `GreedyOr-α` preserves `DisjAlphaInv`, shrinks `remLabels` by 1, and picks the
exact label `k ∈ st.remLabels` maximizing `g(E_OR(insert k A); α)`. -/
private lemma disjAlphaStep_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ)
    {st : DisjAlphaState V L} (hinv : DisjAlphaInv G α st) (hne : st.remLabels.Nonempty) :
    let st' := disjAlphaStep G α st
    DisjAlphaInv G α st' ∧
      st'.remLabels.card + 1 = st.remLabels.card ∧
      ∃ k ∈ st.remLabels,
        st'.A = insert k st.A ∧
        ∀ ℓ ∈ st.remLabels,
          ratAlphaDensity α (G.inducedEdges indOr (insert ℓ st.A)).card
            (G.inducedVertices indOr (insert ℓ st.A)).card ≤
          ratAlphaDensity α (G.inducedEdges indOr (insert k st.A)).card
            (G.inducedVertices indOr (insert k st.A)).card := by
  obtain ⟨hremL, hEdgesAdj, hEdgesNd, hEdgesEq, hMicro, hBestEq, hBest0, hBestA, hWork⟩ := hinv
  have hmin := AVLTree.minimum_spec hMicro.2.2.2.2.2.2.1.ordered
  cases hmin_eq : AVLTree.minimum st.tree with
  | none =>
    rw [hmin_eq] at hmin
    exfalso
    obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have : (⟨ratAlphaDensity α (st.mCnt ℓ₀) (st.nCnt ℓ₀), ℓ₀⟩ : ScoreKey L) ∈
        AVLTree.elements st.tree := by
      rw [hMicro.2.2.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ₀
    rw [hmin] at this; exact Finset.notMem_empty _ this
  | some bestKey =>
    rw [hmin_eq] at hmin
    obtain ⟨hmem_t, hle_t⟩ := hmin
    rw [hMicro.2.2.2.2.2.2.2] at hmem_t
    obtain ⟨k, hk_rem, hk_key⟩ := Finset.mem_image.mp hmem_t
    have hk_label : bestKey.label = k := by rw [← hk_key]
    have hk_score : bestKey.score = ratAlphaDensity α (st.mCnt k) (st.nCnt k) := by rw [← hk_key]
    have hk_notA : k ∉ st.A := by
      rw [hremL] at hk_rem; exact (Finset.mem_sdiff.mp hk_rem).2
    -- Relate `m + mCnt ℓ` and `n + nCnt ℓ` to `E_OR(insert ℓ A)` and `V_OR(insert ℓ A)`:
    have hE_or : ∀ ℓ : L, G.inducedEdges indOr (insert ℓ st.A) =
        G.inducedEdges indOr st.A ∪ (G.edgesOfLabel ℓ \ G.inducedEdges indOr st.A) := fun ℓ ↦ by
      ext e
      simp only [EdgeLabeledGraph.mem_inducedEdges, EdgeLabeledGraph.mem_edgesOfLabel,
        Finset.mem_union, Finset.mem_sdiff, indOr_eq_true_iff, Finset.Nonempty, Finset.mem_inter,
        Finset.mem_insert]
      constructor
      · rintro ⟨he, x, rfl | hxA, hxL⟩
        · by_cases h : e ∈ G.graph.edgeFinset ∧ ∃ y, y ∈ st.A ∧ y ∈ G.lab e
          · exact Or.inl h
          · exact Or.inr ⟨⟨he, hxL⟩, h⟩
        · exact Or.inl ⟨he, x, hxA, hxL⟩
      · rintro (⟨he, x, hxA, hxL⟩ | ⟨⟨he, hℓ⟩, _⟩)
        · exact ⟨he, x, Or.inr hxA, hxL⟩
        · exact ⟨he, ℓ, Or.inl rfl, hℓ⟩
    have hcnt_or : ∀ ℓ : L,
        st.m + st.mCnt ℓ = (G.inducedEdges indOr (insert ℓ st.A)).card ∧
        st.n + st.nCnt ℓ = (G.inducedVertices indOr (insert ℓ st.A)).card := fun ℓ ↦ by
      constructor
      · rw [hMicro.2.1, hMicro.2.2.2.2.1 ℓ, hE_or ℓ,
          Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      · rw [hMicro.2.2.2.1, hMicro.2.2.2.2.2.1 ℓ, hMicro.2.2.1]
        have hV_or : G.inducedVertices indOr (insert ℓ st.A) =
            incidentVertices (G.inducedEdges indOr st.A) ∪
              (G.verticesOfLabel ℓ \ incidentVertices (G.inducedEdges indOr st.A)) := by
          rw [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
            EdgeLabeledGraph.verticesOfLabel_eq_incidentVertices]
          have hE_u : G.inducedEdges indOr (insert ℓ st.A) =
              G.inducedEdges indOr st.A ∪ G.edgesOfLabel ℓ := by
            rw [hE_or ℓ, Finset.union_sdiff_self_eq_union]
          rw [hE_u, incidentVertices_union, Finset.union_sdiff_self_eq_union]
        rw [hV_or, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hgreedy : ∀ ℓ ∈ st.remLabels,
        ratAlphaDensity α (G.inducedEdges indOr (insert ℓ st.A)).card
          (G.inducedVertices indOr (insert ℓ st.A)).card ≤
        ratAlphaDensity α (G.inducedEdges indOr (insert k st.A)).card
          (G.inducedVertices indOr (insert k st.A)).card := by
      intro ℓ hℓ
      have hℓ_in : (⟨ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L) ∈
          AVLTree.elements st.tree := by
        rw [hMicro.2.2.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ
      have hle := ScoreKey.score_ge_of_le (hle_t _ hℓ_in)
      rw [hk_score] at hle
      rw [← (hcnt_or ℓ).1, ← (hcnt_or ℓ).2, ← (hcnt_or k).1, ← (hcnt_or k).2]
      simp only [ratAlphaDensity_eq_sub] at hle ⊢
      push_cast
      linarith
    -- Partition `st.remEdges` into `add` (with label `k`) and `keep` (without label `k`):
    set add := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
    set keep := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
    have hadd_nd : (add.map fun p ↦ s(p.1, p.2)).Nodup :=
      hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
    have hkeep_nd : (keep.map fun p ↦ s(p.1, p.2)).Nodup :=
      hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
    have hadd_set : edgeListSet add = G.edgesOfLabel k \ G.inducedEdges indOr st.A := by
      ext e
      simp only [mem_edgeListSet, add, EdgeLabeledGraph.mem_edgesOfLabel,
        List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩
        have hmem : s(p.1, p.2) ∈ G.graph.edgeFinset \ G.inducedEdges indOr st.A := by
          rw [← hEdgesEq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
        obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hmem
        exact ⟨⟨he, hkp⟩, hnot⟩
      · rintro ⟨⟨he, hkp⟩, hnot⟩
        have hmem : e ∈ edgeListSet st.remEdges := by
          rw [hEdgesEq]; exact Finset.mem_sdiff.mpr ⟨he, hnot⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        exact ⟨p, ⟨hp, hkp⟩, rfl⟩
    have hkeep_set : edgeListSet keep =
        G.graph.edgeFinset \ G.inducedEdges indOr (insert k st.A) := by
      ext e
      simp only [mem_edgeListSet, keep, List.mem_filter,
        decide_eq_true_eq, Finset.mem_sdiff, hE_or k, Finset.mem_union,
        EdgeLabeledGraph.mem_edgesOfLabel]
      constructor
      · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩
        have hmem : s(p.1, p.2) ∈ G.graph.edgeFinset \ G.inducedEdges indOr st.A := by
          rw [← hEdgesEq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
        obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hmem
        exact ⟨he, fun h ↦ h.elim (fun h1 ↦ hnot h1) (fun h2 ↦ hkp h2.1.2)⟩
      · rintro ⟨he, hnot⟩
        have hnotA : e ∉ G.inducedEdges indOr st.A := fun h ↦ hnot (Or.inl h)
        have hmem : e ∈ edgeListSet st.remEdges := by
          rw [hEdgesEq]; exact Finset.mem_sdiff.mpr ⟨he, hnotA⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        exact ⟨p, ⟨hp, fun hk' ↦ hnot (Or.inr ⟨⟨he, hk'⟩, hnotA⟩)⟩, rfl⟩
    -- Prepare `st0` after erasing `bestKey`:
    let t1 := AVLTree.erase bestKey st.tree
    have htree_card : (AVLTree.elements st.tree).card ≤ Fintype.card L := by
      rw [hMicro.2.2.2.2.2.2.2]; exact (Finset.card_image_le).trans (Finset.card_le_univ _)
    have ht1_V : t1.Valid := AVLTree.valid_erase hMicro.2.2.2.2.2.2.1 bestKey
    have ht1_El : AVLTree.elements t1 =
        (st.remLabels.erase k).image
          (fun ℓ ↦ (⟨ratAlphaDensity α (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L)) := by
      rw [AVLTree.elements_erase hMicro.2.2.2.2.2.2.1.ordered bestKey, hMicro.2.2.2.2.2.2.2]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, ℓ, hℓ, rfl⟩
        exact ⟨ℓ, ⟨fun hEq ↦ hne (by rw [← hk_key, hEq]), hℓ⟩, rfl⟩
      · rintro ⟨ℓ, ⟨hne, hℓ⟩, rfl⟩
        exact ⟨fun hEq ↦ hne (hk_label ▸ congrArg ScoreKey.label hEq), ℓ, hℓ, rfl⟩
    have hminVis : AVLTree.minimumVisits st.tree ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
      (AVLTree.minimumVisits_le_cachedHeight hMicro.2.2.2.2.2.2.1.heightConsistent).trans
        (hMicro.2.2.2.2.2.2.1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right htree_card 1))))
    have heraseVis : AVLTree.eraseVisits bestKey st.tree ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
      (AVLTree.eraseVisits_le_cachedHeight hMicro.2.2.2.2.2.2.1.heightConsistent bestKey).trans
        (hMicro.2.2.2.2.2.2.1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right htree_card 1))))
    let newScore := ratAlphaDensity α (st.m + st.mCnt k) (st.n + st.nCnt k)
    let st0 : DisjAlphaState V L :=
      { st with
          A := insert k st.A, remLabels := st.remLabels.erase k, remEdges := keep, tree := t1,
          bestA := if st.bestScore < newScore then insert k st.A else st.bestA,
          bestScore := max st.bestScore newScore,
          work := st.work + AVLTree.minimumVisits st.tree +
            AVLTree.eraseVisits bestKey st.tree + 1 }
    have hst0_micro : DisjAlphaMicroInv G α (G.inducedEdges indOr st.A) st0 :=
      ⟨hMicro.1, hMicro.2.1, hMicro.2.2.1, hMicro.2.2.2.1, hMicro.2.2.2.2.1, hMicro.2.2.2.2.2.1,
        ht1_V, ht1_El⟩
    have hdisj_add : Disjoint (edgeListSet add) (G.inducedEdges indOr st.A) := by
      rw [hadd_set]; exact Finset.sdiff_disjoint
    have hfd := disjAlphaAddEdges_spec G α add (G.inducedEdges indOr st.A) st0 hadd_nd
      (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (hEdgesAdj p (List.mem_filter.mp hp).1).2)
      hdisj_add hst0_micro
    obtain ⟨fA, fR, fE, fBA, fBS, fVis_sub, fM, fW⟩ := hfd
    rw [hadd_set, ← hE_or k] at fM
    have hstep_eq : disjAlphaStep G α st = add.foldl (disjAlphaAddEdge G α) st0 := by
      unfold disjAlphaStep; rw [hmin_eq]; simp only [hk_label]; rfl
    rw [hstep_eq]
    have hA_card : (insert k st.A).card = st.A.card + 1 := Finset.card_insert_of_notMem hk_notA
    have hrem_card : (st.remLabels.erase k).card + 1 = st.remLabels.card :=
      Finset.card_erase_add_one hk_rem
    have hadd_len : add.length = (edgeListSet add).card := by
      rw [edgeListSet_eq_toFinset, List.toFinset_card_of_nodup hadd_nd, List.length_map]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [fR]; exact hrem_card,
      k, hk_rem, fA, hgreedy⟩
    · rw [fR, fA]; dsimp only [st0]; rw [hremL]
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    · rw [fE]; exact fun p hp ↦ hEdgesAdj p (List.mem_filter.mp hp).1
    · rw [fE]; exact hkeep_nd
    · rw [fE, fA]; exact hkeep_set
    · rw [fA]; exact fM
    · rw [fBA, fBS]; dsimp only [st0]
      split_ifs with hlt
      · rw [max_eq_right (le_of_lt hlt)]
        simp only [newScore, (hcnt_or k).1, (hcnt_or k).2]
      · rw [max_eq_left (le_of_not_gt hlt)]; exact hBestEq
    · rw [fBS]; exact le_trans hBest0 (le_max_left _ _)
    · rw [fBS, fA]; dsimp only [st0]
      rw [← (hcnt_or k).1, ← (hcnt_or k).2]
      exact le_max_right _ _
    · rw [fA]
      have hcard_u : (G.inducedEdges indOr (insert k st.A)).card =
          (G.inducedEdges indOr st.A).card + (edgeListSet add).card := by
        rw [hE_or k, ← hadd_set, Finset.card_union_of_disjoint hdisj_add.symm]
      have hsum_e : ∑ e ∈ G.inducedEdges indOr (insert k st.A), (G.lab e).card =
          (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
          (∑ e ∈ edgeListSet add, (G.lab e).card) := by
        rw [hE_or k, ← hadd_set, Finset.sum_union hdisj_add.symm]
      have hsum_v :
          ∑ v ∈ (add.foldl (disjAlphaAddEdge G α) st0).visVerts, (G.incidentLabels v).card =
          (∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
          (∑ v ∈ ((add.foldl (disjAlphaAddEdge G α) st0).visVerts \ st.visVerts),
            (G.incidentLabels v).card) := by
        have hdisj_v : Disjoint st.visVerts
            ((add.foldl (disjAlphaAddEdge G α) st0).visVerts \ st.visVerts) :=
          Finset.disjoint_sdiff
        rw [← Finset.sum_union hdisj_v, Finset.union_sdiff_of_subset fVis_sub]
      rw [hA_card, hcard_u, hsum_e, hsum_v]
      set logL := Nat.log 2 (Fintype.card L + 1)
      have hmul1 : (4 * logL + 2) * (st.A.card + 1) =
          (4 * logL + 2) * st.A.card + (4 * logL + 2) := Nat.mul_succ _ _
      have hmul2 : (4 * logL + 2) *
          ((∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
           ∑ e ∈ edgeListSet add, (G.lab e).card) =
          (4 * logL + 2) * (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
          (4 * logL + 2) * (∑ e ∈ edgeListSet add, (G.lab e).card) := Nat.mul_add _ _ _
      have hmul3 : (4 * logL + 2) *
          ((∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
           ∑ v ∈ ((add.foldl (disjAlphaAddEdge G α) st0).visVerts \ st.visVerts),
             (G.incidentLabels v).card) =
          (4 * logL + 2) * (∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
          (4 * logL + 2) *
            (∑ v ∈ ((add.foldl (disjAlphaAddEdge G α) st0).visVerts \ st.visVerts),
              (G.incidentLabels v).card) := Nat.mul_add _ _ _
      have hst0V : st0.visVerts = st.visVerts := rfl
      rw [hst0V] at fW
      have hst0W : st0.work = st.work + AVLTree.minimumVisits st.tree +
          AVLTree.eraseVisits bestKey st.tree + 1 := rfl
      omega

/-- **Theorem 7b (`thr:alphatime`, `main.tex:658-666`, unconditional form)**: `GreedyOr-α` returns
a label subset with `α`-density at least `0` (`∅`) and every singleton `{ℓ}`, in
`O((p + |L|) log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyOrAlpha_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ) :
    let res := greedyOrAlpha G α
    let logL := Nat.log 2 (Fintype.card L + 1)
    0 ≤ G.inducedAlphaDensity indOr res.1 (α : ℝ) ∧
      (∀ ℓ : L, G.inducedAlphaDensity indOr {ℓ} (α : ℝ) ≤
        G.inducedAlphaDensity indOr res.1 (α : ℝ)) ∧
      res.2 ≤ Fintype.card V + 4 * G.graph.edgeFinset.card +
        (6 * logL + 4) * Fintype.card L + (12 * logL + 6) * G.edgeLabelPairs := by
  have hloop : ∀ (n : ℕ) (st : DisjAlphaState V L),
      DisjAlphaInv G α st → st.remLabels.card = n →
      let fin := disjAlphaLoop G α n st
      DisjAlphaInv G α fin ∧ fin.remLabels = ∅ ∧ st.bestScore ≤ fin.bestScore := by
    intro n
    induction n with
    | zero =>
      intro st hinv hcard
      exact ⟨hinv, Finset.card_eq_zero.mp hcard, le_rfl⟩
    | succ m ih =>
      intro st hinv hcard
      have hne : st.remLabels.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨hinv1, hcard1, _, _, _⟩ := disjAlphaStep_spec G α hinv hne
      have hbest_le : st.bestScore ≤ (disjAlphaStep G α st).bestScore := by
        unfold disjAlphaStep
        cases AVLTree.minimum st.tree with
        | none => exact le_rfl
        | some bestKey =>
          have hfold_bs : ∀ (ds : List (V × V)) (cur : DisjAlphaState V L),
              (ds.foldl (disjAlphaAddEdge G α) cur).bestScore = cur.bestScore := fun ds ↦ by
            induction ds with
            | nil => intro cur; rfl
            | cons d rest ihd =>
              intro cur
              rw [List.foldl_cons, ihd]
              have hdecN : ∀ (ls : List L) (c : DisjAlphaState V L),
                  (ls.foldl (disjAlphaDecN α) c).bestScore = c.bestScore := fun ls ↦ by
                induction ls with
                | nil => intro c; rfl
                | cons ℓ rs ihr =>
                  intro c; rw [List.foldl_cons, ihr]; unfold disjAlphaDecN; split_ifs <;> rfl
              have hdecM : ∀ (ls : List L) (c : DisjAlphaState V L),
                  (ls.foldl (disjAlphaDecM α) c).bestScore = c.bestScore := fun ls ↦ by
                induction ls with
                | nil => intro c; rfl
                | cons ℓ rs ihr =>
                  intro c; rw [List.foldl_cons, ihr]; unfold disjAlphaDecM; split_ifs <;> rfl
              have hvis : ∀ (c : DisjAlphaState V L) (w : V),
                  (disjAlphaVisitVertex G α c w).bestScore = c.bestScore := fun c w ↦ by
                unfold disjAlphaVisitVertex; split_ifs
                · rfl
                · exact hdecN _ _
              unfold disjAlphaAddEdge
              rw [hvis, hvis]
              exact hdecM _ _
          rw [hfold_bs]
          exact le_max_left _ _
      obtain ⟨hfin, hemp, hle⟩ := ih (disjAlphaStep G α st) hinv1 (by omega)
      exact ⟨hfin, hemp, le_trans hbest_le hle⟩
  have hinit := disjAlphaInit_inv G α
  have hinit_card : (disjAlphaInit G α).remLabels.card = Fintype.card L := by
    simp [disjAlphaInit]
  obtain ⟨hfin, hemp, _⟩ := hloop (Fintype.card L) (disjAlphaInit G α) hinit hinit_card
  have hsing : ∀ ℓ : L,
      ratAlphaDensity α (G.inducedEdges indOr {ℓ}).card (G.inducedVertices indOr {ℓ}).card ≤
        (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).bestScore := by
    intro ℓ
    have hLpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨ℓ⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hLpos)
    have hne : (disjAlphaInit G α).remLabels.Nonempty := ⟨ℓ, by simp [disjAlphaInit]⟩
    obtain ⟨hinv1, hcard1, k, _, hkA, hgreedy⟩ := disjAlphaStep_spec G α hinit hne
    obtain ⟨_, _, hle_fin⟩ := hloop m (disjAlphaStep G α (disjAlphaInit G α)) hinv1 (by omega)
    rw [hm, disjAlphaLoop]
    have h1 := hgreedy ℓ (by simp [disjAlphaInit])
    have h2 : ratAlphaDensity α (G.inducedEdges indOr (insert k ∅)).card
        (G.inducedVertices indOr (insert k ∅)).card ≤
        (disjAlphaStep G α (disjAlphaInit G α)).bestScore := by
      have := hinv1.2.2.2.2.2.2.2.1
      rwa [hkA] at this
    exact (h1.trans h2).trans hle_fin
  obtain ⟨hremL, _, _, _, _, hBestEq, hBest0, _, hWork⟩ := hfin
  have hA_le : (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).A.card ≤ Fintype.card L :=
    Finset.card_le_univ _
  have hE_le : (G.inducedEdges indOr
      (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).A).card ≤
      G.graph.edgeFinset.card := Finset.card_le_card (G.inducedEdges_subset _ _)
  have hp_le : ∑ e ∈ G.inducedEdges indOr
      (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).A, (G.lab e).card ≤
      G.edgeLabelPairs := Finset.sum_le_sum_of_subset (G.inducedEdges_subset _ _)
  have hv_le : ∑ v ∈ (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).visVerts,
      (G.incidentLabels v).card ≤ 2 * G.edgeLabelPairs :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans G.sum_card_incidentLabels_le
  refine ⟨?_, fun ℓ ↦ ?_, ?_⟩
  · have h : (0 : ℝ) ≤
        (ratAlphaDensity α (G.inducedEdges indOr
          (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).bestA).card
          (G.inducedVertices indOr
            (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hBest0)
    simpa only [greedyOrAlpha, EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratAlphaDensity_cast] using h
  · have h : (ratAlphaDensity α (G.inducedEdges indOr {ℓ}).card
        (G.inducedVertices indOr {ℓ}).card : ℝ) ≤
        (ratAlphaDensity α (G.inducedEdges indOr
          (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).bestA).card
          (G.inducedVertices indOr
            (disjAlphaLoop G α (Fintype.card L) (disjAlphaInit G α)).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hsing ℓ)
    simpa only [greedyOrAlpha, EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratAlphaDensity_cast] using h
  · set logL := Nat.log 2 (Fintype.card L + 1)
    have h1 := Nat.mul_le_mul_left (4 * logL + 2) hA_le
    have h2 := Nat.mul_le_mul_left (4 * logL + 2) hp_le
    have h3 := Nat.mul_le_mul_left (4 * logL + 2) hv_le
    have hL_sum : Fintype.card L * (2 * logL + 2) + (4 * logL + 2) * Fintype.card L =
        (6 * logL + 4) * Fintype.card L := by ring
    have hp_sum : (4 * logL + 2) * G.edgeLabelPairs + (4 * logL + 2) * (2 * G.edgeLabelPairs) =
        (12 * logL + 6) * G.edgeLabelPairs := by ring
    dsimp only [greedyOrAlpha]
    omega

/-- **Theorem 7b (`thr:alphatime`, `main.tex:658-666`)**: when every label appears on at least one
edge (`|L| ≤ p`), `GreedyOr-α` runs in `O(p log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyOrAlpha_time_of_activeLabels (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) (hactive : ∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty) :
    (greedyOrAlpha G α).2 ≤
      18 * (G.edgeLabelPairs * (Nat.log 2 (Fintype.card L + 1) + 1) +
        Fintype.card V + G.graph.edgeFinset.card) := by
  have hwork := (greedyOrAlpha_spec G α).2.2
  have hLp := G.card_labels_le_edgeLabelPairs hactive
  set logL := Nat.log 2 (Fintype.card L + 1)
  have h1 : (6 * logL + 4) * Fintype.card L ≤ (6 * logL + 4) * G.edgeLabelPairs :=
    Nat.mul_le_mul_left _ hLp
  have h2 : (6 * logL + 4) * G.edgeLabelPairs + (12 * logL + 6) * G.edgeLabelPairs =
      (18 * logL + 10) * G.edgeLabelPairs := by ring
  have h3 : (18 * logL + 10) * G.edgeLabelPairs ≤ 18 * (G.edgeLabelPairs * (logL + 1)) := by
    have : 18 * (G.edgeLabelPairs * (logL + 1)) = (18 * logL + 18) * G.edgeLabelPairs := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  omega

end DisjunctiveAlphaGreedy

end Papers.arxiv_2210_10583
