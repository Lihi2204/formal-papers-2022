module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06267.Defs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Phase 1: Growing Cores, Core Invariants, and Literal-Attachment Counterexample

This module formalizes Phase 1 of Section 7 (`main.tex:425-513`) of *Approximate Max-Flow
Min-Multicut Theorem for Graphs of Bounded Treewidth* (`arXiv:2211.06267`):

* **Shadow-domain repair of Phase 1 (`phase1Cores`)**: in iteration `k ∈ {1, ..., r}`, uncovered
  bags are processed top-down in non-decreasing level order; each unvisited uncovered bag `B`
  grows a core `R = B_{SD_≤(B, k)}(Uncov_{< k}(B), a)` inside its shadow-domain
  `V[T_B] \ ⋃ {R'.verts | R' strict ancestor of B, rank(R') ≤ k}` and marks uncovered bags whose
  uncovered vertices intersect `R` as visited.
* **Lemmas 7, 8, 9, 10 (`main.tex:462-513`)**: complete vertex coverage (`mem_some_core`),
  center-bag containment and uniqueness (`center_subset_bag`, `centerBag_injective`), same-rank
  disjointness (`cores_disjoint_of_same_rank`), iteration bound `1 ≤ rank ≤ r`
  (`rank_pos_and_le`), exact shadow-domain ball identity (`verts_eq_ball_shadowDomain`), and the
  exit-distance lower bound (`exit_shadowDomain_walkLength_gt`).
* **Public counterexample (`literal_phase1_same_rank_overlap_counterexample`)**: on an explicit
  11-vertex, 6-bag width-3 graph, the literal attachment rule of `main.tex:443-456` produces two
  distinct rank-3 cores in Iteration 3 sharing a vertex, witnessing why the shadow-domain repair is
  needed to make `lemma::coresDisjointRank` (`main.tex:470-473`) hold.
-/

public section

namespace Papers.arxiv_2211_06267

open SimpleGraph

section CoreStructure

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- A core constructed in Phase 1 (`main.tex:426-475`), recording its center-bag `centerBag`, its
center vertex set `center ⊆ W.bag centerBag`, its vertex set `verts`, and its iteration `rank`. -/
@[ext]
structure Core (W : WidthDecomposition G r) where
  /-- The unique bag containing `center`. -/
  centerBag : Fin (W.numBags + 1)
  /-- The center `Y` from which the core ball was grown. -/
  center : Finset V
  /-- The vertices belonging to the core `R`. -/
  verts : Finset V
  /-- The Phase-1 iteration number (`1 ≤ rank ≤ r`) in which the core was created. -/
  rank : ℕ

/-- The union of vertex sets of all cores in a list `cores`. -/
noncomputable def coveredVerts {W : WidthDecomposition G r} (cores : List (Core W)) : Finset V := by
  classical
  exact cores.foldl (fun acc R ↦ acc ∪ R.verts) ∅

/-- Membership in `coveredVerts cores`: a vertex is covered iff it belongs to some core in
`cores`. -/
theorem mem_coveredVerts_iff {W : WidthDecomposition G r} {cores : List (Core W)} {v : V} :
    v ∈ coveredVerts cores ↔ ∃ R ∈ cores, v ∈ R.verts := by
  classical
  have haux : ∀ (l : List (Core W)) (init : Finset V),
      v ∈ l.foldl (fun acc R ↦ acc ∪ R.verts) init ↔ v ∈ init ∨ ∃ R ∈ l, v ∈ R.verts := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons R tl ih =>
      intro init
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨R', hR', hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨R, Or.inl rfl, h⟩
        · exact Or.inr ⟨R', Or.inr hR', hv⟩
      · rintro (h | ⟨R', rfl | hR', hv⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨R', hR', hv⟩
  simpa [coveredVerts] using haux cores ∅

/-- Shadow-domain vertex set `SD_≤(B, k)` of a bag `B` at rank `k` relative to a collection
`cores`: all vertices in `V[T_B]` not contained in any strict-ancestor core of `B` having rank at
most `k` (`main.tex:681-682`, including same-rank strict ancestors processed earlier top-down). -/
def shadowDomainVerts {W : WidthDecomposition G r} (cores : List (Core W))
    (B : Fin (W.numBags + 1)) (k : ℕ) : Set V :=
  {v : V | v ∈ W.subtreeVerts B ∧
    ∀ R' ∈ cores, W.IsStrictAncestor R'.centerBag B → R'.rank ≤ k → v ∉ R'.verts}

/-- Membership characterization for `shadowDomainVerts`. -/
theorem mem_shadowDomainVerts_iff {W : WidthDecomposition G r} {cores : List (Core W)}
    {B : Fin (W.numBags + 1)} {k : ℕ} {v : V} :
    v ∈ shadowDomainVerts cores B k ↔
      v ∈ W.subtreeVerts B ∧
        ∀ R' ∈ cores, W.IsStrictAncestor R'.centerBag B → R'.rank ≤ k → v ∉ R'.verts := by
  rfl

/-- The list of all bag indices `0, ..., W.numBags` sorted in non-decreasing order of `W.level`. -/
def bagsInLevelOrder (W : WidthDecomposition G r) : List (Fin (W.numBags + 1)) :=
  (List.finRange (W.numBags + 1)).mergeSort (fun i j ↦ decide (W.level i ≤ W.level j))

/-- `bagsInLevelOrder W` is a permutation of `List.finRange (W.numBags + 1)`. -/
theorem bagsInLevelOrder_perm (W : WidthDecomposition G r) :
    (bagsInLevelOrder W).Perm (List.finRange (W.numBags + 1)) :=
  List.mergeSort_perm _ _

/-- Every bag index appears in `bagsInLevelOrder W`. -/
theorem mem_bagsInLevelOrder (W : WidthDecomposition G r) (B : Fin (W.numBags + 1)) :
    B ∈ bagsInLevelOrder W :=
  (bagsInLevelOrder_perm W).mem_iff.mpr (List.mem_finRange B)

/-- `bagsInLevelOrder W` has no duplicate bags. -/
theorem nodup_bagsInLevelOrder (W : WidthDecomposition G r) :
    (bagsInLevelOrder W).Nodup :=
  (bagsInLevelOrder_perm W).nodup_iff.mpr (List.nodup_finRange _)

/-- `bagsInLevelOrder W` is sorted in non-decreasing order of `W.level`. -/
theorem pairwise_bagsInLevelOrder (W : WidthDecomposition G r) :
    (bagsInLevelOrder W).Pairwise (fun i j ↦ W.level i ≤ W.level j) := by
  have hpw := List.pairwise_mergeSort (l := List.finRange (W.numBags + 1))
    (le := fun i j ↦ decide (W.level i ≤ W.level j))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
  exact hpw.imp fun h ↦ of_decide_eq_true h

end CoreStructure

section Phase1Algorithm

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Single step of Phase 1 inside iteration `k`, processing bag `B` given previously constructed
cores `prevCores` (from iterations `< k`) and current-iteration state `(iterCores, covIter)`. -/
private noncomputable def phase1Step (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (k : ℕ) (prevCores : List (Core W))
    (st : List (Core W) × Finset V) (B : Fin (W.numBags + 1)) : List (Core W) × Finset V := by
  classical
  let covPrev := coveredVerts prevCores
  let uncovB := W.bag B \ covPrev
  exact if uncovB.Nonempty ∧ Disjoint uncovB st.2 then
    let sd := shadowDomainVerts (prevCores ++ st.1) B k
    let R : Core W := ⟨B, uncovB, ball (restrictGraph G sd) l uncovB a, k⟩
    (st.1 ++ [R], st.2 ∪ R.verts)
  else
    st

/-- One full iteration `k` of Phase 1 across all bags in `bagsInLevelOrder W`. -/
private noncomputable def phase1Iter (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (k : ℕ) (prevCores : List (Core W)) : List (Core W) :=
  ((bagsInLevelOrder W).foldl (phase1Step W l a k prevCores) ([], ∅)).1

/-- Cumulative list of cores produced after the first `m` iterations of Phase 1. -/
noncomputable def phase1AfterIter (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) :
    ℕ → List (Core W)
  | 0 => []
  | m + 1 =>
    let prev := phase1AfterIter W l a m
    prev ++ phase1Iter W l a (m + 1) prev

/-- The full collection of cores produced by Phase 1 in at most `r` iterations
(`main.tex:426-513`). -/
noncomputable def phase1Cores (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) :
    List (Core W) :=
  phase1AfterIter W l a r

/-- Loop invariant for `foldl (phase1Step W l a k prevCores)` over a suffix `rem` of
`bagsInLevelOrder W`. -/
private structure IterInv (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (k : ℕ) (prevCores : List (Core W))
    (done : List (Fin (W.numBags + 1))) (st : List (Core W) × Finset V) : Prop where
  cov_eq : st.2 = coveredVerts st.1
  rank_eq : ∀ R ∈ st.1, R.rank = k
  bag_in_done : ∀ R ∈ st.1, R.centerBag ∈ done
  nodup_bags : (st.1.map Core.centerBag).Nodup
  center_eq : ∀ R ∈ st.1, R.center = (by classical exact W.bag R.centerBag \ coveredVerts prevCores)
  center_nonempty : ∀ R ∈ st.1, R.center.Nonempty
  verts_eq : ∀ R ∈ st.1,
    R.verts = ball (restrictGraph G (shadowDomainVerts (prevCores ++ st.1) R.centerBag k)) l
      R.center a
  verts_subset_sd : ∀ R ∈ st.1,
    (R.verts : Set V) ⊆ shadowDomainVerts (prevCores ++ st.1) R.centerBag k
  done_progress : ∀ B ∈ done,
    (by classical exact (W.bag B \ coveredVerts prevCores).Nonempty) →
    ∃ v ∈ (by classical exact W.bag B \ coveredVerts prevCores), v ∈ st.2

/-- Key preservation lemma for one step `phase1Step` along a level-sorted bag list. -/
private theorem phase1Step_inv {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) {k : ℕ}
    {prevCores : List (Core W)}
    {done : List (Fin (W.numBags + 1))} {B : Fin (W.numBags + 1)}
    (hB_not_done : B ∉ done)
    (hlevel_done : ∀ D ∈ done, W.level D ≤ W.level B)
    {st : List (Core W) × Finset V}
    (hinv : IterInv W l a k prevCores done st) :
    IterInv W l a k prevCores (done ++ [B]) (phase1Step W l a k prevCores st B) := by
  classical
  set covPrev := coveredVerts prevCores
  set uncovB := W.bag B \ covPrev
  unfold phase1Step
  dsimp only
  by_cases hcond : uncovB.Nonempty ∧ Disjoint uncovB st.2
  · have hcond' : (W.bag B \ coveredVerts prevCores).Nonempty ∧
        Disjoint (W.bag B \ coveredVerts prevCores) st.2 := hcond
    simp only [hcond', and_self, ↓reduceIte]
    set sd := shadowDomainVerts (prevCores ++ st.1) B k
    set R : Core W := ⟨B, uncovB, ball (restrictGraph G sd) l uncovB a, k⟩
    have huncov_sub_sd : (uncovB : Set V) ⊆ sd := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_sdiff] at hv
      refine ⟨W.bag_subset_subtreeVerts B hv.1, ?_⟩
      intro R' hR' _ _ hvR'
      rw [List.mem_append] at hR'
      rcases hR' with hR' | hR'
      · exact hv.2 (mem_coveredVerts_iff.mpr ⟨R', hR', hvR'⟩)
      · exact Finset.disjoint_left.mp hcond.2 (Finset.mem_sdiff.mpr hv)
          (hinv.cov_eq ▸ mem_coveredVerts_iff.mpr ⟨R', hR', hvR'⟩)
    have hR_sub_sd : (R.verts : Set V) ⊆ sd :=
      ball_restrictGraph_subset huncov_sub_sd a
    have huncov_sub_R : uncovB ⊆ R.verts :=
      subset_ball_of_nonneg (hl.restrictGraph sd) uncovB ha
    -- Adding `R` does not change `shadowDomainVerts` of any `R' ∈ st.1` (since `B` cannot be a
    -- strict ancestor of `R'.centerBag`, as `level R'.centerBag ≤ level B`), nor of `R` itself.
    have hsd_eq_old : ∀ R' ∈ st.1,
        shadowDomainVerts (prevCores ++ (st.1 ++ [R])) R'.centerBag k =
          shadowDomainVerts (prevCores ++ st.1) R'.centerBag k := by
      intro R' hR'
      ext v
      simp only [mem_shadowDomainVerts_iff, List.mem_append, List.mem_singleton]
      refine and_congr_right fun _ ↦ ⟨fun h Q hQ hanc hrk ↦ ?_, fun h Q hQ hanc hrk ↦ ?_⟩
      · rcases hQ with hQ | hQ
        · exact h Q (Or.inl hQ) hanc hrk
        · exact h Q (Or.inr (Or.inl hQ)) hanc hrk
      · rcases hQ with hQ | (hQ | rfl)
        · exact h Q (Or.inl hQ) hanc hrk
        · exact h Q (Or.inr hQ) hanc hrk
        · exfalso
          have hRB : R.centerBag = B := rfl
          rw [hRB] at hanc
          have hlt := hanc.level_lt
          have hle := hlevel_done R'.centerBag (hinv.bag_in_done R' hR')
          omega
    have hsd_eq_new : shadowDomainVerts (prevCores ++ (st.1 ++ [R])) B k = sd := by
      ext v
      simp only [sd, mem_shadowDomainVerts_iff, List.mem_append, List.mem_singleton]
      refine and_congr_right fun _ ↦ ⟨fun h Q hQ hanc hrk ↦ ?_, fun h Q hQ hanc hrk ↦ ?_⟩
      · rcases hQ with hQ | hQ
        · exact h Q (Or.inl hQ) hanc hrk
        · exact h Q (Or.inr (Or.inl hQ)) hanc hrk
      · rcases hQ with hQ | (hQ | rfl)
        · exact h Q (Or.inl hQ) hanc hrk
        · exact h Q (Or.inr hQ) hanc hrk
        · have hRB : R.centerBag = B := rfl
          rw [hRB] at hanc
          exact (hanc.ne rfl).elim
    refine
      { cov_eq := ?_
        rank_eq := ?_
        bag_in_done := ?_
        nodup_bags := ?_
        center_eq := ?_
        center_nonempty := ?_
        verts_eq := ?_
        verts_subset_sd := ?_
        done_progress := ?_ }
    · ext v
      simp only [Finset.mem_union, hinv.cov_eq, mem_coveredVerts_iff, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro (⟨Q, hQ, hv⟩ | hv)
        · exact ⟨Q, Or.inl hQ, hv⟩
        · exact ⟨R, Or.inr rfl, hv⟩
      · rintro ⟨Q, hQ | rfl, hv⟩
        · exact Or.inl ⟨Q, hQ, hv⟩
        · exact Or.inr hv
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with hQ | rfl
      · exact hinv.rank_eq Q hQ
      · rfl
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ ⊢
      rcases hQ with hQ | rfl
      · exact Or.inl (hinv.bag_in_done Q hQ)
      · exact Or.inr rfl
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hinv.nodup_bags, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      rw [List.mem_map] at hx
      obtain ⟨Q, hQ, hQB⟩ := hx
      exact hB_not_done (hQB ▸ hinv.bag_in_done Q hQ)
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with hQ | rfl
      · exact hinv.center_eq Q hQ
      · rfl
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with hQ | rfl
      · exact hinv.center_nonempty Q hQ
      · exact hcond.1
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with hQ | rfl
      · rw [hsd_eq_old Q hQ]; exact hinv.verts_eq Q hQ
      · rw [hsd_eq_new]
    · intro Q hQ
      rw [List.mem_append, List.mem_singleton] at hQ
      rcases hQ with hQ | rfl
      · rw [hsd_eq_old Q hQ]; exact hinv.verts_subset_sd Q hQ
      · rw [hsd_eq_new]; exact hR_sub_sd
    · intro D hD hD_ne
      rw [List.mem_append, List.mem_singleton] at hD
      rcases hD with hD | rfl
      · obtain ⟨v, hvD, hv_st⟩ := hinv.done_progress D hD hD_ne
        exact ⟨v, hvD, Finset.mem_union_left _ hv_st⟩
      · obtain ⟨v, hv⟩ := hcond.1
        exact ⟨v, hv, Finset.mem_union_right _ (huncov_sub_R hv)⟩
  · have hcond' : ¬ ((W.bag B \ coveredVerts prevCores).Nonempty ∧
        Disjoint (W.bag B \ coveredVerts prevCores) st.2) := hcond
    simp only [hcond', ↓reduceIte]
    refine
      { cov_eq := hinv.cov_eq
        rank_eq := hinv.rank_eq
        bag_in_done := fun Q hQ ↦ List.mem_append_left _ (hinv.bag_in_done Q hQ)
        nodup_bags := hinv.nodup_bags
        center_eq := hinv.center_eq
        center_nonempty := hinv.center_nonempty
        verts_eq := hinv.verts_eq
        verts_subset_sd := hinv.verts_subset_sd
        done_progress := ?_ }
    intro D hD hD_ne
    rw [List.mem_append, List.mem_singleton] at hD
    rcases hD with hD | rfl
    · exact hinv.done_progress D hD hD_ne
    · have hndisj : ¬ Disjoint uncovB st.2 := fun hd ↦ hcond ⟨hD_ne, hd⟩
      rw [Finset.not_disjoint_iff] at hndisj
      exact hndisj

/-- Fold induction establishing `IterInv` across a full iteration `phase1Iter`. -/
private theorem phase1Iter_inv {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) {k : ℕ}
    {prevCores : List (Core W)} :
    IterInv W l a k prevCores (bagsInLevelOrder W)
      ((bagsInLevelOrder W).foldl (phase1Step W l a k prevCores) ([], ∅)) := by
  have hfold : ∀ (done rem : List (Fin (W.numBags + 1))) (st : List (Core W) × Finset V),
      (done ++ rem).Nodup →
      (done ++ rem).Pairwise (fun i j ↦ W.level i ≤ W.level j) →
      IterInv W l a k prevCores done st →
      IterInv W l a k prevCores (done ++ rem)
        (rem.foldl (phase1Step W l a k prevCores) st) := by
    intro done rem
    induction rem generalizing done with
    | nil =>
      intro st _ _ hinv
      simpa using hinv
    | cons B tl ih =>
      intro st hnodup hpw hinv
      have hB_not : B ∉ done := by
        rw [List.nodup_append] at hnodup
        intro hmem
        exact hnodup.2.2 B hmem B (List.mem_cons_self ..) rfl
      have hlev : ∀ D ∈ done, W.level D ≤ W.level B := by
        rw [List.pairwise_append] at hpw
        intro D hD
        exact hpw.2.2 D hD B (List.mem_cons_self ..)
      have hinv' := phase1Step_inv hl ha hB_not hlev hinv
      have hassoc : (done ++ [B]) ++ tl = done ++ B :: tl := by simp
      rw [List.foldl_cons, ← hassoc]
      exact ih (done ++ [B]) _ (hassoc ▸ hnodup) (hassoc ▸ hpw) hinv'
  have hinit : IterInv W l a k prevCores [] ([], ∅) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [coveredVerts]
  simpa using hfold [] (bagsInLevelOrder W) ([], ∅) (nodup_bagsInLevelOrder W)
    (pairwise_bagsInLevelOrder W) hinit

/-- Global invariant satisfied by `phase1AfterIter W l a m` for every `m : ℕ`. -/
private structure GlobalInv (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (m : ℕ) (cores : List (Core W)) : Prop where
  rank_bounds : ∀ R ∈ cores, 1 ≤ R.rank ∧ R.rank ≤ m
  nodup_bags : (cores.map Core.centerBag).Nodup
  center_nonempty : ∀ R ∈ cores, R.center.Nonempty
  center_subset_bag : ∀ R ∈ cores, R.center ⊆ W.bag R.centerBag
  center_subset_verts : ∀ R ∈ cores, R.center ⊆ R.verts
  noncenter_lt_rank : ∀ R ∈ cores, ∀ v ∈ W.bag R.centerBag, v ∉ R.center →
    ∃ R' ∈ cores, R'.rank < R.rank ∧ v ∈ R'.verts
  verts_eq_ball : ∀ R ∈ cores,
    R.verts = ball (restrictGraph G (shadowDomainVerts cores R.centerBag R.rank)) l R.center a
  verts_subset_sd : ∀ R ∈ cores,
    (R.verts : Set V) ⊆ shadowDomainVerts cores R.centerBag R.rank
  bag_uncov_card_le : ∀ B : Fin (W.numBags + 1),
    (by classical exact (W.bag B \ coveredVerts cores).card) ≤ (W.bag B).card - m

/-- Induction on `m` proving `GlobalInv` for `phase1AfterIter W l a m`. -/
private theorem phase1AfterIter_inv {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    GlobalInv W l a m (phase1AfterIter W l a m) := by
  classical
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R hR; cases hR
    · simp [phase1AfterIter]
    · intro R hR; cases hR
    · intro R hR; cases hR
    · intro R hR; cases hR
    · intro R hR; cases hR
    · intro R hR; cases hR
    · intro R hR; cases hR
    · intro B; simp [phase1AfterIter, coveredVerts]
  | succ m ih =>
    set prev := phase1AfterIter W l a m
    have hiter := phase1Iter_inv (W := W) (k := m + 1) (prevCores := prev) hl ha
    set st := (bagsInLevelOrder W).foldl (phase1Step W l a (m + 1) prev) ([], ∅)
    set cur := st.1
    change GlobalInv W l a (m + 1) (prev ++ cur)
    have hsd_prev_eq : ∀ R ∈ prev,
        shadowDomainVerts (prev ++ cur) R.centerBag R.rank =
          shadowDomainVerts prev R.centerBag R.rank := by
      intro R hR
      ext v
      simp only [mem_shadowDomainVerts_iff, List.mem_append]
      refine and_congr_right fun _ ↦ ⟨fun h Q hQ hanc hrk ↦ h Q (Or.inl hQ) hanc hrk,
        fun h Q hQ hanc hrk ↦ ?_⟩
      rcases hQ with hQ | hQ
      · exact h Q hQ hanc hrk
      · exfalso
        have h1 := hiter.rank_eq Q hQ
        have h2 := (ih.rank_bounds R hR).2
        omega
    have hprev_bags_cov : ∀ R ∈ prev, W.bag R.centerBag ⊆ coveredVerts prev := by
      intro R hR v hv
      by_cases hvc : v ∈ R.center
      · exact mem_coveredVerts_iff.mpr ⟨R, hR, ih.center_subset_verts R hR hvc⟩
      · obtain ⟨R', hR', _, hv'⟩ := ih.noncenter_lt_rank R hR v hv hvc
        exact mem_coveredVerts_iff.mpr ⟨R', hR', hv'⟩
    refine
      { rank_bounds := ?_
        nodup_bags := ?_
        center_nonempty := ?_
        center_subset_bag := ?_
        center_subset_verts := ?_
        noncenter_lt_rank := ?_
        verts_eq_ball := ?_
        verts_subset_sd := ?_
        bag_uncov_card_le := ?_ }
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · obtain ⟨h1, h2⟩ := ih.rank_bounds R hR
        exact ⟨h1, Nat.le_succ_of_le h2⟩
      · rw [hiter.rank_eq R hR]; exact ⟨by omega, le_rfl⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih.nodup_bags, hiter.nodup_bags, fun B₁ hB₁ B₂ hB₂ hBeq ↦ ?_⟩
      subst hBeq
      rw [List.mem_map] at hB₁ hB₂
      obtain ⟨R₁, hR₁, rfl⟩ := hB₁
      obtain ⟨R₂, hR₂, hbag⟩ := hB₂
      obtain ⟨v, hv⟩ := hiter.center_nonempty R₂ hR₂
      rw [hiter.center_eq R₂ hR₂, Finset.mem_sdiff, hbag] at hv
      exact hv.2 (hprev_bags_cov R₁ hR₁ hv.1)
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · exact ih.center_nonempty R hR
      · exact hiter.center_nonempty R hR
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · exact ih.center_subset_bag R hR
      · rw [hiter.center_eq R hR]; exact Finset.sdiff_subset
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · exact ih.center_subset_verts R hR
      · rw [hiter.verts_eq R hR]
        exact subset_ball_of_nonneg (hl.restrictGraph _) R.center ha
    · intro R hR v hvB hvnot
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · obtain ⟨R', hR', hrk, hv'⟩ := ih.noncenter_lt_rank R hR v hvB hvnot
        exact ⟨R', List.mem_append_left _ hR', hrk, hv'⟩
      · rw [hiter.center_eq R hR, Finset.mem_sdiff] at hvnot
        have hvcov : v ∈ coveredVerts prev := by tauto
        obtain ⟨R', hR', hv'⟩ := mem_coveredVerts_iff.mp hvcov
        refine ⟨R', List.mem_append_left _ hR', ?_, hv'⟩
        rw [hiter.rank_eq R hR]
        exact Nat.lt_succ_of_le (ih.rank_bounds R' hR').2
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · rw [hsd_prev_eq R hR]; exact ih.verts_eq_ball R hR
      · rw [hiter.rank_eq R hR]; exact hiter.verts_eq R hR
    · intro R hR
      rw [List.mem_append] at hR
      rcases hR with hR | hR
      · rw [hsd_prev_eq R hR]; exact ih.verts_subset_sd R hR
      · rw [hiter.rank_eq R hR]; exact hiter.verts_subset_sd R hR
    · intro B
      have hcov_sub : coveredVerts prev ⊆ coveredVerts (prev ++ cur) := by
        intro v hv
        obtain ⟨R, hR, hvR⟩ := mem_coveredVerts_iff.mp hv
        exact mem_coveredVerts_iff.mpr ⟨R, List.mem_append_left _ hR, hvR⟩
      have hsdiff_sub : W.bag B \ coveredVerts (prev ++ cur) ⊆ W.bag B \ coveredVerts prev :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hcov_sub
      by_cases hne : (W.bag B \ coveredVerts prev).Nonempty
      · obtain ⟨v, hv_sdiff, hv_st⟩ := hiter.done_progress B (mem_bagsInLevelOrder W B) hne
        have hv_new : v ∈ coveredVerts (prev ++ cur) := by
          rw [hiter.cov_eq] at hv_st
          obtain ⟨R, hR, hvR⟩ := mem_coveredVerts_iff.mp hv_st
          exact mem_coveredVerts_iff.mpr ⟨R, List.mem_append_right _ hR, hvR⟩
        have hss : W.bag B \ coveredVerts (prev ++ cur) ⊂ W.bag B \ coveredVerts prev := by
          rw [Finset.ssubset_iff_of_subset hsdiff_sub]
          exact ⟨v, hv_sdiff, fun h ↦ (Finset.mem_sdiff.mp h).2 hv_new⟩
        have hlt := Finset.card_lt_card hss
        have hprev_le := ih.bag_uncov_card_le B
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hempty : W.bag B \ coveredVerts (prev ++ cur) = ∅ :=
          Finset.subset_empty.mp (hne ▸ hsdiff_sub)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _

/-! ### Public API for Phase 1 Lemmas 7, 8, 9, 10 and Shadow-Domain Invariants -/

/-- **Lemma 7 (`main.tex:462-464`)**: every vertex `v` of `G` belongs to at least one core in
`phase1Cores W l a`. -/
theorem mem_some_core {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (v : V) :
    ∃ R ∈ phase1Cores W l a, v ∈ R.verts := by
  classical
  have hinv := phase1AfterIter_inv (W := W) hl ha r
  have hle := hinv.bag_uncov_card_le (W.bagOf v)
  have hbag_le := W.card_bag_le (W.bagOf v)
  have h0 : (W.bag (W.bagOf v) \ coveredVerts (phase1Cores W l a)).card = 0 := by
    change (W.bag (W.bagOf v) \ coveredVerts (phase1AfterIter W l a r)).card = 0
    omega
  rw [Finset.card_eq_zero] at h0
  by_contra hno
  have hnotcov : v ∉ coveredVerts (phase1Cores W l a) := by
    rw [mem_coveredVerts_iff]; exact hno
  have hmem : v ∈ W.bag (W.bagOf v) \ coveredVerts (phase1Cores W l a) :=
    Finset.mem_sdiff.mpr ⟨W.mem_bag_bagOf v, hnotcov⟩
  rw [h0] at hmem
  exact Finset.notMem_empty v hmem

/-- **Lemma 8(a) (`main.tex:466-468`)**: the center of every core is a nonempty subset of its
center-bag. -/
theorem center_subset_bag {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    R.center.Nonempty ∧ R.center ⊆ W.bag R.centerBag :=
  let hinv := phase1AfterIter_inv (W := W) hl ha r
  ⟨hinv.center_nonempty R hR, hinv.center_subset_bag R hR⟩

/-- **Lemma 8(b) (`main.tex:466-468`)**: each bag contains the center of at most one core
(`centerBag` is injective on `phase1Cores W l a`, and the list has no duplicate cores). -/
theorem centerBag_injective {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R₁ R₂ : Core W} (hR₁ : R₁ ∈ phase1Cores W l a) (hR₂ : R₂ ∈ phase1Cores W l a)
    (heq : R₁.centerBag = R₂.centerBag) : R₁ = R₂ := by
  have hnodup : ((phase1Cores W l a).map Core.centerBag).Nodup :=
    (phase1AfterIter_inv (W := W) hl ha r).nodup_bags
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR₂
  have hij : i = j := by
    have hfin : (⟨i, by simpa using hi⟩ : Fin ((phase1Cores W l a).map Core.centerBag).length) =
        ⟨j, by simpa using hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by simpa using heq)
    exact Fin.mk.inj hfin
  subst hij; rfl

/-- `phase1Cores W l a` has no duplicate cores. -/
theorem nodup_phase1Cores {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) :
    (phase1Cores W l a).Nodup :=
  List.Nodup.of_map Core.centerBag (phase1AfterIter_inv (W := W) hl ha r).nodup_bags

/-- **Lemma 10 (`lem:numberiterations`, `main.tex:506-513`)**: every core created in Phase 1 has
rank in `{1, ..., r}` (at most `r` iterations). -/
theorem rank_pos_and_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    1 ≤ R.rank ∧ R.rank ≤ r :=
  (phase1AfterIter_inv (W := W) hl ha r).rank_bounds R hR

/-- Every core contains its center. -/
theorem center_subset_verts {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    R.center ⊆ R.verts :=
  (phase1AfterIter_inv (W := W) hl ha r).center_subset_verts R hR

/-- Every core equals the radius-`a` ball around its center inside its shadow-domain. -/
theorem verts_eq_ball_shadowDomain {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    R.verts = ball (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)) l
      R.center a :=
  (phase1AfterIter_inv (W := W) hl ha r).verts_eq_ball R hR

/-- Every vertex of a core lies in its shadow-domain (and hence in `W.subtreeVerts R.centerBag`). -/
theorem verts_subset_shadowDomain {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    (R.verts : Set V) ⊆ shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank :=
  (phase1AfterIter_inv (W := W) hl ha r).verts_subset_sd R hR

/-- Every vertex of a core `R` lies in the subtree `V[T_{centerBag(R)}]`. -/
theorem verts_subset_subtreeVerts {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    R.verts ⊆ W.subtreeVerts R.centerBag := fun _ hv ↦
  (verts_subset_shadowDomain hl ha hR hv).1

/-- Every vertex of a core `R` is at `G`-distance at most `a` from `R.center`. -/
theorem setDist_center_le_of_mem_core {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) {v : V} (hv : v ∈ R.verts) :
    setDist G l R.center v ≤ (a : WithTop ℝ) := by
  rw [verts_eq_ball_shadowDomain hl ha hR, mem_ball_iff] at hv
  exact (setDist_anti_graph (restrictGraph_le G _) hl R.center v).trans hv

/-- Non-center vertices of `R.centerBag` were covered in strictly earlier iterations
(underlying `lem:noncentervertices`, `main.tex:726-741`). -/
theorem exists_lower_rank_core_of_mem_bag_sdiff_center {W : WidthDecomposition G r}
    {l : Sym2 V → ℝ} (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) {v : V}
    (hvB : v ∈ W.bag R.centerBag) (hvnot : v ∉ R.center) :
    ∃ R' ∈ phase1Cores W l a, R'.rank < R.rank ∧ v ∈ R'.verts :=
  (phase1AfterIter_inv (W := W) hl ha r).noncenter_lt_rank R hR v hvB hvnot

/-- **Lemma 9 (`lemma::coresDisjointRank`, `main.tex:470-473`)**: distinct cores constructed in
the same iteration (equal rank) are vertex disjoint. -/
theorem cores_disjoint_of_same_rank {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R₁ R₂ : Core W} (hR₁ : R₁ ∈ phase1Cores W l a) (hR₂ : R₂ ∈ phase1Cores W l a)
    (hrk : R₁.rank = R₂.rank) (hne : R₁ ≠ R₂) :
    Disjoint R₁.verts R₂.verts := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hanc₁ : W.IsAncestor R₁.centerBag (W.bagOf v) :=
    W.mem_subtreeVerts_iff.mp (verts_subset_subtreeVerts hl ha hR₁ hv₁)
  have hanc₂ : W.IsAncestor R₂.centerBag (W.bagOf v) :=
    W.mem_subtreeVerts_iff.mp (verts_subset_subtreeVerts hl ha hR₂ hv₂)
  have hbag_ne : R₁.centerBag ≠ R₂.centerBag := fun heq ↦
    hne (centerBag_injective hl ha hR₁ hR₂ heq)
  rcases W.isAncestor_total_of_common_descendant hanc₁ hanc₂ with h12 | h21
  · have hsd₂ := verts_subset_shadowDomain hl ha hR₂ hv₂
    exact hsd₂.2 R₁ hR₁ (W.isStrictAncestor_iff.mpr ⟨h12, hbag_ne⟩) hrk.le hv₁
  · have hsd₁ := verts_subset_shadowDomain hl ha hR₁ hv₁
    exact hsd₁.2 R₂ hR₂ (W.isStrictAncestor_iff.mpr ⟨h21, hbag_ne.symm⟩) hrk.ge hv₂

/-- **Exit-distance lower bound**: any walk inside the shadow-domain of a core `R` starting at
`y ∈ R.center` and ending at `z ∉ R.verts` has weighted length strictly greater than `a`. -/
theorem exit_shadowDomain_walkLength_gt {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) {y z : V}
    (hy : y ∈ R.center) (hz : z ∉ R.verts)
    (p : (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)).Walk y z) :
    a < walkLength l p := by
  by_contra hle
  push Not at hle
  apply hz
  rw [verts_eq_ball_shadowDomain hl ha hR, mem_ball_iff]
  have h1 : setDist (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)) l
      R.center z ≤ weightedDist _ l y z := setDist_le_of_mem hy z
  have h2 := weightedDist_le_walkLength (hl.restrictGraph _) p
  exact (h1.trans h2).trans (WithTop.coe_le_coe.mpr hle)

end Phase1Algorithm

section LiteralPhase1Counterexample

/-! ### Public Counterexample to Literal Attachment-Based Phase 1 Lemma 9 (`main.tex:443-473`)

On an 11-vertex, 6-bag width-3 graph (`B₀ - B₁ - B₂ - B₃ - B₄ - B₅`), the literal attachment rule
of `main.tex:443-456` attaches `R^{(1)}_5 = {z}` to `A(B₄)` in Iteration 1 and
`R^{(2)}_3 = {v₃, w₄, z}` to `A(B₂)` in Iteration 2. In Iteration 3, bags `B₂` and `B₄` form two
separate uncovered components `T'₁ = {B₂}` and `T'₂ = {B₄}`, and their rank-3 cores
`R^{(3)}_2 = {y₂, v₃, w₄, z}` and `R^{(3)}_4 = {y₄, z}` both contain vertex `z = 10`, refuting
literal `lemma::coresDisjointRank` (`main.tex:470-473`) for the unrevised Phase 1 algorithm. -/

/-- Vertices of the 11-vertex counterexample graph (`0..10`):
* `B₀ = {0}` (`u₀`), `B₁ = {1, 5}` (`u₁, v₁`), `B₂ = {2, 6, 7}` (`u₂, v₂, y₂`),
* `B₃ = {3, 8}` (`u₃, v₃`), `B₄ = {4, 9, 10}` (`u₄, w₄, y₄`? Let `10 = z ∈ B₅` and use `Fin 12`
  so all 12 named vertices are distinct: `0..4 = u₀..u₄`, `5 = v₁`, `6 = v₂`, `7 = y₂`,
  `8 = v₃`, `9 = w₄`, `10 = y₄`, `11 = z`). -/
private def litCeGraph : SimpleGraph (Fin 12) :=
  SimpleGraph.fromEdgeSet
    {s((0 : Fin 12), 1), s(1, 2), s(2, 3), s(3, 4),
     s(5, 6), s(7, 8), s(8, 9), s(9, 11), s(10, 11)}

/-- Explicit 18-case edge enumeration for `litCeGraph` avoiding `12 × 12` `fin_cases` blowup. -/
private theorem litCeGraph_adj_cases {x y : Fin 12} (h : litCeGraph.Adj x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) ∨
    (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) ∨ (x = 7 ∧ y = 8) ∨ (x = 8 ∧ y = 7) ∨
    (x = 8 ∧ y = 9) ∨ (x = 9 ∧ y = 8) ∨ (x = 9 ∧ y = 11) ∨ (x = 11 ∧ y = 9) ∨
    (x = 10 ∧ y = 11) ∨ (x = 11 ∧ y = 10) := by
  simp only [litCeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  rcases h with ⟨hmem, _⟩
  rcases hmem with h | h | h | h | h | h | h | h | h <;>
    rw [Sym2.eq_iff] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- Width-3 decomposition of `litCeGraph` over the 6-bag path `B₀ - B₁ - B₂ - B₃ - B₄ - B₅`. -/
private def litCeWidthDecomp : WidthDecomposition litCeGraph 3 where
  numBags := 5
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := by decide
  parent_lt i hi := by
    have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    change i.val - 1 < i.val
    omega
  bag i := match i.val with
    | 0 => {0}
    | 1 => {1, 5}
    | 2 => {2, 6, 7}
    | 3 => {3, 8}
    | 4 => {4, 9, 10}
    | _ => {11}
  exists_mem_bag v := by
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
  bag_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  card_bag_le i := by
    fin_cases i <;> decide
  edge_in_parent_pair u v huv := by
    rcases litCeGraph_adj_cases huv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      first
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩

/-- Edge lengths on `litCeGraph` for `a = 1/8`: edges `(w₄, z) = (9, 11)` and `(y₄, z) = (10, 11)`
have length `4/5 * a = 1/10`, edge `(y₂, v₃) = (7, 8)` has length `1/80`, and all other edges
have length `0`. -/
private noncomputable def litCeLen : Sym2 (Fin 12) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if (u = 9 ∧ v = 11) ∨ (u = 11 ∧ v = 9) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 10) then
      (1 / 10 : ℝ)
    else if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then (1 / 80 : ℝ)
    else 0,
    fun u v ↦ by
      have h1 : ((u = 9 ∧ v = 11) ∨ (u = 11 ∧ v = 9) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 10)) ↔
        ((v = 9 ∧ u = 11) ∨ (v = 11 ∧ u = 9) ∨ (v = 10 ∧ u = 11) ∨ (v = 11 ∧ u = 10)) := by tauto
      have h2 : ((u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7)) ↔ ((v = 7 ∧ u = 8) ∨ (v = 8 ∧ u = 7)) := by
        tauto
      simp only [h1, h2]⟩

/-- Literal Phase-1 core ball in a component `T'` rooted at `B` with covered set `cov` and
attachment table `A` (`main.tex:449-452`): `ball` of radius `a` around `Uncov(B)` inside the
subgraph induced by `Uncov(V[T'_B]) ∪ A[T'_B]`. -/
noncomputable def literalPhase1CoreBall {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (cov : Finset V) (att : Fin (W.numBags + 1) → Finset V)
    (T' : Finset (Fin (W.numBags + 1))) (B : Fin (W.numBags + 1)) : Finset V := by
  classical
  let T'B := T'.filter (fun D ↦ W.IsAncestor B D)
  let dom : Finset V := (T'B.biUnion W.bag \ cov) ∪ T'B.biUnion att
  exact ball (restrictGraph G (dom : Set V)) l (W.bag B \ cov) a

/-- Helper rewriting `literalPhase1CoreBall` once the induced vertex domain `dom` and center
`center` are identified. -/
private theorem literalPhase1CoreBall_eq_ball {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ}
    (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ)
    (cov : Finset V) (att : Fin (W.numBags + 1) → Finset V)
    (T' : Finset (Fin (W.numBags + 1))) (B : Fin (W.numBags + 1))
    (dom center : Finset V)
    (hdom : ∀ v : V, v ∈ dom ↔
      (∃ D ∈ T', W.IsAncestor B D ∧ v ∈ W.bag D ∧ v ∉ cov) ∨
      (∃ D ∈ T', W.IsAncestor B D ∧ v ∈ att D))
    (hcenter : ∀ v : V, v ∈ center ↔ v ∈ W.bag B ∧ v ∉ cov) :
    literalPhase1CoreBall W l a cov att T' B =
      ball (restrictGraph G (dom : Set V)) l center a := by
  classical
  unfold literalPhase1CoreBall
  dsimp only
  have hdom_eq : (((T'.filter fun D ↦ W.IsAncestor B D).biUnion W.bag \ cov ∪
      (T'.filter fun D ↦ W.IsAncestor B D).biUnion att : Finset V) : Set V) = (dom : Set V) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_filter, hdom]
    constructor
    · rintro (⟨⟨D, ⟨hDT, hanc⟩, hvD⟩, hncov⟩ | ⟨D, ⟨hDT, hanc⟩, hvA⟩)
      · exact Or.inl ⟨D, hDT, hanc, hvD, hncov⟩
      · exact Or.inr ⟨D, hDT, hanc, hvA⟩
    · rintro (⟨D, hDT, hanc, hvD, hncov⟩ | ⟨D, hDT, hanc, hvA⟩)
      · exact Or.inl ⟨⟨D, ⟨hDT, hanc⟩, hvD⟩, hncov⟩
      · exact Or.inr ⟨D, ⟨hDT, hanc⟩, hvA⟩
  have hcenter_eq : (W.bag B \ cov) = center := by
    ext v
    simp only [Finset.mem_sdiff, hcenter]
  exact congr_arg₂ (fun U S ↦ ball (restrictGraph G U) l S a) hdom_eq hcenter_eq

private theorem litCe_bag_cases (D : Fin (litCeWidthDecomp.numBags + 1)) :
    (D = 0 ∧ litCeWidthDecomp.bag D = {0}) ∨
    (D = 1 ∧ litCeWidthDecomp.bag D = {1, 5}) ∨
    (D = 2 ∧ litCeWidthDecomp.bag D = {2, 6, 7}) ∨
    (D = 3 ∧ litCeWidthDecomp.bag D = {3, 8}) ∨
    (D = 4 ∧ litCeWidthDecomp.bag D = {4, 9, 10}) ∨
    (D = 5 ∧ litCeWidthDecomp.bag D = {11}) := by
  have hlt : D.val < 6 := D.isLt
  match h : D.val with
  | 0 => exact Or.inl ⟨Fin.ext h, by dsimp [litCeWidthDecomp]; simp [h]⟩
  | 1 => exact Or.inr (Or.inl ⟨Fin.ext h, by dsimp [litCeWidthDecomp]; simp [h]⟩)
  | 2 => exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h, by dsimp [litCeWidthDecomp]; simp [h]⟩))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h, by dsimp [litCeWidthDecomp]; simp [h]⟩)))
  | 4 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext h,
      by dsimp [litCeWidthDecomp]; simp [h]⟩))))
  | 5 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext h,
      by dsimp [litCeWidthDecomp]; simp [h]⟩))))
  | _ + 6 => omega

private theorem litCe_isAncestor_iff (i j : Fin (litCeWidthDecomp.numBags + 1)) :
    litCeWidthDecomp.IsAncestor i j ↔ i.val ≤ j.val := by
  rw [litCeWidthDecomp.isAncestor_iff]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (litCeWidthDecomp.parent_le _).trans ih
  · intro hle
    refine ⟨j.val - i.val, ?_⟩
    have hsub : ∀ (m : ℕ) (x : Fin (litCeWidthDecomp.numBags + 1)),
        (litCeWidthDecomp.parent^[m] x).val = x.val - m := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ihm =>
        intro x
        rw [Function.iterate_succ_apply']
        change (litCeWidthDecomp.parent^[m] x).val - 1 = x.val - (m + 1)
        rw [ihm x]; omega
    exact Fin.ext (by rw [hsub]; omega)

/-- **Counterexample to literal Lemma 9 (`lemma::coresDisjointRank`, `main.tex:470-473`) for the
unrevised attachment rule (`main.tex:443-456`)**:
on the 12-vertex width-3 graph `litCeGraph` with `a = 1/8`, executing Iterations 1, 2, and 3 of
the literal Phase 1 attachment algorithm yields:
* Iteration 1 (`T₁ = {0..5}`): `R₁₀ = {0,1,2,3,4}` (marks `0..4` visited) and `R₁₅ = {11}`
  (attached to `A(4)`).
* Iteration 2 (`T₂ = {1..4}`): `R₂₁ = {5,6}` (marks `1,2` visited) and `R₂₃ = {8,9,11}` (marks
  `3,4` visited, leaving `10 ∈ B₄` uncovered since `d(8, 10) = 1/5 > 1/8`; attached to `A(2)`).
* Iteration 3 (uncovered bags `{2, 4}`, two components `T'₁ = {2}` and `T'₂ = {4}`):
  `R₃₂ = literalPhase1CoreBall ... {2} 2` and `R₃₄ = literalPhase1CoreBall ... {4} 4` **both
  contain vertex `11`** (`R₃₂ ∩ R₃₄ ≠ ∅`), refuting same-iteration disjointness. -/
theorem literal_phase1_same_rank_overlap_counterexample :
    ∃ (G : SimpleGraph (Fin 12)) (W : WidthDecomposition G 3) (l : Sym2 (Fin 12) → ℝ),
      IsNonnegEdgeWeight G l ∧
      let a : ℝ := 1 / 8
      let att0 : Fin (W.numBags + 1) → Finset (Fin 12) := fun _ ↦ ∅
      let R10 := literalPhase1CoreBall W l a ∅ att0 Finset.univ 0
      let R15 := literalPhase1CoreBall W l a R10 att0 Finset.univ 5
      let cov1 := R10 ∪ R15
      let att1 : Fin (W.numBags + 1) → Finset (Fin 12) :=
        fun i ↦ if i = W.parent 5 then att0 i ∪ R15 else att0 i
      let T2 : Finset (Fin (W.numBags + 1)) := {1, 2, 3, 4}
      let R21 := literalPhase1CoreBall W l a cov1 att1 T2 1
      let R23 := literalPhase1CoreBall W l a (cov1 ∪ R21) att1 T2 3
      let cov2 := cov1 ∪ R21 ∪ R23
      let att2 : Fin (W.numBags + 1) → Finset (Fin 12) :=
        fun i ↦ if i = W.parent 3 then att1 i ∪ R23 else att1 i
      let R32 := literalPhase1CoreBall W l a cov2 att2 {2} 2
      let R34 := literalPhase1CoreBall W l a cov2 att2 {4} 4
      (∀ B : Fin (W.numBags + 1), (W.bag B \ cov1).Nonempty ↔ B ∈ T2) ∧
      (∀ B : Fin (W.numBags + 1), (W.bag B \ cov2).Nonempty ↔ B = 2 ∨ B = 4) ∧
      ¬ Disjoint R32 R34 := by
  have hl : IsNonnegEdgeWeight litCeGraph litCeLen :=
    isNonnegEdgeWeight_iff.mpr fun u v _ ↦ by
      change 0 ≤ if (u = 9 ∧ v = 11) ∨ (u = 11 ∧ v = 9) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 10)
        then (1 / 10 : ℝ)
        else if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then (1 / 80 : ℝ) else 0
      split_ifs <;> norm_num
  refine ⟨litCeGraph, litCeWidthDecomp, litCeLen, hl, ?_⟩
  dsimp only
  let a : ℝ := 1 / 8
  let att0 : Fin (litCeWidthDecomp.numBags + 1) → Finset (Fin 12) := fun _ ↦ ∅
  let R10 := literalPhase1CoreBall litCeWidthDecomp litCeLen a ∅ att0 Finset.univ 0
  let R15 := literalPhase1CoreBall litCeWidthDecomp litCeLen a R10 att0 Finset.univ 5
  let cov1 := R10 ∪ R15
  let att1 : Fin (litCeWidthDecomp.numBags + 1) → Finset (Fin 12) :=
    fun i ↦ if i = litCeWidthDecomp.parent 5 then att0 i ∪ R15 else att0 i
  let T2 : Finset (Fin (litCeWidthDecomp.numBags + 1)) := {1, 2, 3, 4}
  let R21 := literalPhase1CoreBall litCeWidthDecomp litCeLen a cov1 att1 T2 1
  let R23 := literalPhase1CoreBall litCeWidthDecomp litCeLen a (cov1 ∪ R21) att1 T2 3
  let cov2 := cov1 ∪ R21 ∪ R23
  let att2 : Fin (litCeWidthDecomp.numBags + 1) → Finset (Fin 12) :=
    fun i ↦ if i = litCeWidthDecomp.parent 3 then att1 i ∪ R23 else att1 i
  let R32 := literalPhase1CoreBall litCeWidthDecomp litCeLen a cov2 att2 {2} 2
  let R34 := literalPhase1CoreBall litCeWidthDecomp litCeLen a cov2 att2 {4} 4
  have hanc_eq := litCe_isAncestor_iff
  have hadj01 : litCeGraph.Adj 0 1 := by simp [litCeGraph]
  have hadj12 : litCeGraph.Adj 1 2 := by simp [litCeGraph]
  have hadj23 : litCeGraph.Adj 2 3 := by simp [litCeGraph]
  have hadj34 : litCeGraph.Adj 3 4 := by simp [litCeGraph]
  have hadj56 : litCeGraph.Adj 5 6 := by simp [litCeGraph]
  have hadj78 : litCeGraph.Adj 7 8 := by simp [litCeGraph]
  have hadj89 : litCeGraph.Adj 8 9 := by simp [litCeGraph]
  have hadj911 : litCeGraph.Adj 9 11 := by simp [litCeGraph]
  have hadj1011 : litCeGraph.Adj 10 11 := by simp [litCeGraph]
  -- 1. `R10 = {0, 1, 2, 3, 4}`:
  have hR10_ball : R10 = ball (restrictGraph litCeGraph (Finset.univ : Finset (Fin 12)))
      litCeLen {0} a := by
    refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a ∅ att0 Finset.univ 0
      Finset.univ {0} ?_ ?_
    · intro v
      simp only [Finset.mem_univ, Finset.notMem_empty, not_false_eq_true, and_true, true_and,
        att0, and_false, exists_false, or_false, true_iff]
      exact ⟨litCeWidthDecomp.bagOf v, litCeWidthDecomp.isAncestor_zero _,
        litCeWidthDecomp.mem_bag_bagOf v⟩
    · intro v; change v ∈ ({0} : Finset (Fin 12)) ↔ v ∈ ({0} : Finset (Fin 12)) ∧ v ∉ ∅; simp
  have hR10_eq : R10 = {0, 1, 2, 3, 4} := by
    have hres : restrictGraph litCeGraph ((Finset.univ : Finset (Fin 12)) : Set (Fin 12)) =
        litCeGraph := by
      ext u v; simp [restrictGraph_adj]
    rw [hR10_ball, hres]
    ext v
    rw [mem_ball_iff, setDist_singleton, weightedDist_le_coe_iff_exists_walk hl]
    constructor
    · rintro ⟨p, _⟩
      have hcomp : ∀ {x y : Fin 12} (q : litCeGraph.Walk x y),
          x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 12)) → y ∈ ({0, 1, 2, 3, 4} : Finset (Fin 12)) := by
        intro x y q
        induction q with
        | nil => exact id
        | cons hadj _ ihq =>
          intro hx
          apply ihq
          rcases litCeGraph_adj_cases hadj with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals first | decide | exact absurd hx (by decide)
      exact hcomp p (by decide)
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Walk.nil, by norm_num [a]⟩
      · exact ⟨Walk.cons hadj01 Walk.nil, by norm_num [litCeLen, a]⟩
      · exact ⟨Walk.cons hadj01 (Walk.cons hadj12 Walk.nil), by norm_num [litCeLen, a]⟩
      · exact ⟨Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 Walk.nil)),
          by norm_num [litCeLen, a]⟩
      · exact ⟨Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 (Walk.cons hadj34 Walk.nil))),
          by norm_num [litCeLen, a]⟩
  -- 2. `R15 = {11}`:
  have hR15_ball : R15 = ball (restrictGraph litCeGraph (({11} : Finset (Fin 12)) : Set _))
      litCeLen {11} a := by
    refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a R10 att0 Finset.univ 5
      {11} {11} ?_ (fun v ↦ by
        rw [hR10_eq]; change v ∈ ({11} : Finset _) ↔ v ∈ ({11} : Finset _) ∧ _
        simp only [Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro rfl; exact ⟨rfl, by decide⟩
        · rintro ⟨rfl, _⟩; rfl)
    intro v
    simp only [Finset.mem_univ, true_and, hanc_eq, att0, Finset.notMem_empty, and_false,
      exists_false, or_false, hR10_eq]
    constructor
    · intro hv; rw [Finset.mem_singleton] at hv; subst hv
      exact ⟨5, le_rfl, by decide, by decide⟩
    · rintro ⟨D, hD, hvD, _⟩
      have hlt : D.val < 6 := D.isLt
      have hge : 5 ≤ D.val := hD
      have hD5 : D = 5 := Fin.ext (by change D.val = 5; omega)
      subst hD5; exact hvD
  have hR15_eq : R15 = {11} := by
    rw [hR15_ball]
    ext v
    constructor
    · intro hv
      have hsub := ball_restrictGraph_subset (G := litCeGraph) (l := litCeLen)
        (U := (({11} : Finset (Fin 12)) : Set (Fin 12))) (S := {11}) (by simp) a
      simpa using hsub hv
    · intro hv
      rw [Finset.mem_singleton] at hv; subst hv
      rw [mem_ball_iff, setDist_singleton, weightedDist_self (hl.restrictGraph _)]
      exact WithTop.coe_le_coe.mpr (by norm_num [a])
  have hcov1_eq : cov1 = {0, 1, 2, 3, 4, 11} := by
    dsimp only [cov1]; rw [hR10_eq, hR15_eq]; decide
  have hatt1_eq : ∀ D : Fin (litCeWidthDecomp.numBags + 1),
      att1 D = if D = 4 then {11} else ∅ := by
    intro D
    dsimp only [att1, att0]
    have hp5 : litCeWidthDecomp.parent 5 = 4 := by decide
    rw [hp5, hR15_eq]
    split_ifs <;> simp
  -- 3. `R21 = {5, 6}`:
  have hR21_ball : R21 =
      ball (restrictGraph litCeGraph (({5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)) : Set _))
        litCeLen {5} a := by
    refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a cov1 att1 T2 1
      {5, 6, 7, 8, 9, 10, 11} {5} ?_ (fun v ↦ by
        rw [hcov1_eq]; change v ∈ ({5} : Finset _) ↔ v ∈ ({1, 5} : Finset _) ∧ _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
        · rintro ⟨rfl | rfl, hnc⟩
          · exact absurd (by decide) hnc
          · rfl)
    intro v
    simp only [hanc_eq, hcov1_eq, hatt1_eq]
    constructor
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨1, by decide, le_rfl, by decide, by decide⟩
      · exact Or.inl ⟨2, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨2, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨3, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨4, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨4, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨4, by decide, by decide, by decide⟩
    · rintro (⟨D, hDT, _, hvD, hncov⟩ | ⟨D, _, _, hvA⟩)
      · rcases litCe_bag_cases D with
          ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact absurd hDT (by decide)
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl
          · exact absurd (by decide) hncov
          · decide
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact absurd (by decide) hncov
          · decide
          · decide
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl
          · exact absurd (by decide) hncov
          · decide
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact absurd (by decide) hncov
          · decide
          · decide
        · exact absurd hDT (by decide)
      · by_cases hD4 : D = 4
        · subst hD4; simp only [↓reduceIte, Finset.mem_singleton] at hvA; subst hvA; decide
        · simp [hD4] at hvA
  have hR21_eq : R21 = {5, 6} := by
    rw [hR21_ball]
    ext v
    rw [mem_ball_iff, setDist_singleton, weightedDist_le_coe_iff_exists_walk (hl.restrictGraph _)]
    constructor
    · rintro ⟨p, _⟩
      have hcomp : ∀ {x y : Fin 12}
          (q : (restrictGraph litCeGraph
            (({5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)) : Set _)).Walk x y),
          x ∈ ({5, 6} : Finset (Fin 12)) → y ∈ ({5, 6} : Finset (Fin 12)) := by
        intro x y q
        induction q with
        | nil => exact id
        | cons hadj _ ihq =>
          intro hx
          apply ihq
          rcases litCeGraph_adj_cases (restrictGraph_adj.mp hadj).2.2 with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals first | decide | exact absurd hx (by decide)
      exact hcomp p (by decide)
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨Walk.nil, by norm_num [a]⟩
      · exact ⟨Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj56⟩) Walk.nil,
          by norm_num [litCeLen, a]⟩
  -- 4. `R23 = {8, 9, 11}` (`10 ∉ R23` since `d(8, 10) = 1/5 > 1/8`):
  have hcov12_eq : cov1 ∪ R21 = {0, 1, 2, 3, 4, 5, 6, 11} := by
    rw [hcov1_eq, hR21_eq]; decide
  have hR23_ball : R23 =
      ball (restrictGraph litCeGraph (({8, 9, 10, 11} : Finset (Fin 12)) : Set _))
        litCeLen {8} a := by
    refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a (cov1 ∪ R21) att1 T2 3
      {8, 9, 10, 11} {8} ?_ (fun v ↦ by
        rw [hcov12_eq]; change v ∈ ({8} : Finset _) ↔ v ∈ ({3, 8} : Finset _) ∧ _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
        · rintro ⟨rfl | rfl, hnc⟩
          · exact absurd (by decide) hnc
          · rfl)
    intro v
    simp only [hanc_eq, hcov12_eq, hatt1_eq]
    constructor
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨3, by decide, le_rfl, by decide, by decide⟩
      · exact Or.inl ⟨4, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨4, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨4, by decide, by decide, by decide⟩
    · rintro (⟨D, hDT, hD3, hvD, hncov⟩ | ⟨D, _, _, hvA⟩)
      · rcases litCe_bag_cases D with
          ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact absurd hDT (by decide)
        · exact absurd hD3 (by decide)
        · exact absurd hD3 (by decide)
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl
          · exact absurd (by decide) hncov
          · decide
        · rw [hb] at hvD; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact absurd (by decide) hncov
          · decide
          · decide
        · exact absurd hDT (by decide)
      · by_cases hD4 : D = 4
        · subst hD4; simp only [↓reduceIte, Finset.mem_singleton] at hvA; subst hvA; decide
        · simp [hD4] at hvA
  have hR23_eq : R23 = {8, 9, 11} := by
    rw [hR23_ball]
    ext v
    rw [mem_ball_iff, setDist_singleton, weightedDist_le_coe_iff_exists_walk (hl.restrictGraph _)]
    constructor
    · rintro ⟨p, hp⟩
      let ψ : Fin 12 → ℝ := fun x ↦ if x = 11 then 1 / 10 else if x = 10 then 1 / 5 else 0
      have hlip : ∀ ⦃x y : Fin 12⦄,
          (restrictGraph litCeGraph (({8, 9, 10, 11} : Finset (Fin 12)) : Set _)).Adj x y →
          ψ y - ψ x ≤ litCeLen s(x, y) := by
        intro x y hxy
        rcases litCeGraph_adj_cases (restrictGraph_adj.mp hxy).2.2 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals norm_num [litCeLen, ψ]
      have hlb : ∀ {x y : Fin 12}
          (q : (restrictGraph litCeGraph (({8, 9, 10, 11} : Finset (Fin 12)) : Set _)).Walk x y),
          ψ y - ψ x ≤ walkLength litCeLen q := by
        intro x y q
        induction q with
        | nil => simp
        | cons hadj _ ihq => rw [walkLength_cons]; linarith [hlip hadj]
      have hv_dom : v ∈ ({8, 9, 10, 11} : Finset (Fin 12)) := by
        have := mem_of_mem_walk_support_restrictGraph p (by simp) v p.end_mem_support
        simpa using this
      have h10_ne : v ≠ 10 := by
        intro hv10; subst hv10
        have h := hlb p
        norm_num [ψ, a] at h hp
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_dom ⊢
      rcases hv_dom with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (h10_ne rfl).elim
      · exact Or.inr (Or.inr rfl)
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨Walk.nil, by norm_num [a]⟩
      · exact ⟨Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj89⟩) Walk.nil,
          by norm_num [litCeLen, a]⟩
      · exact ⟨Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj89⟩)
          (Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj911⟩) Walk.nil),
          by norm_num [litCeLen, a]⟩
  have hcov2_eq : cov2 = {0, 1, 2, 3, 4, 5, 6, 8, 9, 11} := by
    change cov1 ∪ R21 ∪ R23 = _; rw [hcov12_eq, hR23_eq]; decide
  have hatt2_eq : ∀ D : Fin (litCeWidthDecomp.numBags + 1),
      att2 D = if D = 2 then {8, 9, 11} else if D = 4 then {11} else ∅ := by
    intro D
    dsimp only [att2]
    have hp3 : litCeWidthDecomp.parent 3 = 2 := by decide
    rw [hp3, hatt1_eq, hR23_eq]
    rcases litCe_bag_cases D with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  -- 5. Verify uncovered bags after Iterations 1 and 2, and that `11 ∈ R32 ∩ R34`:
  refine ⟨?_, ?_, ?_⟩
  · intro B
    change (litCeWidthDecomp.bag B \ cov1).Nonempty ↔ B ∈ T2
    rw [hcov1_eq]
    rcases litCe_bag_cases B with
      ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
      (rw [hb]; decide)
  · intro B
    change (litCeWidthDecomp.bag B \ cov2).Nonempty ↔ B = 2 ∨ B = 4
    rw [hcov2_eq]
    rcases litCe_bag_cases B with
      ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
      (rw [hb]; decide)
  · rw [Finset.not_disjoint_iff]
    have hR32_ball : R32 =
        ball (restrictGraph litCeGraph (({7, 8, 9, 11} : Finset (Fin 12)) : Set _))
          litCeLen {7} a := by
      refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a cov2 att2 {2} 2
        {7, 8, 9, 11} {7} ?_ (fun v ↦ by
          rw [hcov2_eq]; change v ∈ ({7} : Finset _) ↔ v ∈ ({2, 6, 7} : Finset _) ∧ _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by decide⟩
          · rintro ⟨rfl | rfl | rfl, hnc⟩
            · exact absurd (by decide) hnc
            · exact absurd (by decide) hnc
            · rfl)
      intro v
      simp only [Finset.mem_singleton, hanc_eq, hcov2_eq, hatt2_eq]
      constructor
      · intro hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨2, rfl, le_rfl, by decide, by decide⟩
        · exact Or.inr ⟨2, rfl, le_rfl, by decide⟩
        · exact Or.inr ⟨2, rfl, le_rfl, by decide⟩
        · exact Or.inr ⟨2, rfl, le_rfl, by decide⟩
      · rintro (⟨D, rfl, _, hvD, hncov⟩ | ⟨D, rfl, _, hvA⟩)
        · change v ∈ ({2, 6, 7} : Finset _) at hvD
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact absurd (by decide) hncov
          · exact absurd (by decide) hncov
          · decide
        · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hvA
          rcases hvA with rfl | rfl | rfl <;> decide
    have hR34_ball : R34 =
        ball (restrictGraph litCeGraph (({10, 11} : Finset (Fin 12)) : Set _))
          litCeLen {10} a := by
      refine literalPhase1CoreBall_eq_ball litCeWidthDecomp litCeLen a cov2 att2 {4} 4
        {10, 11} {10} ?_ (fun v ↦ by
          rw [hcov2_eq]; change v ∈ ({10} : Finset _) ↔ v ∈ ({4, 9, 10} : Finset _) ∧ _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by decide⟩
          · rintro ⟨rfl | rfl | rfl, hnc⟩
            · exact absurd (by decide) hnc
            · exact absurd (by decide) hnc
            · rfl)
      intro v
      simp only [Finset.mem_singleton, hanc_eq, hcov2_eq, hatt2_eq]
      constructor
      · intro hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Or.inl ⟨4, rfl, le_rfl, by decide, by decide⟩
        · exact Or.inr ⟨4, rfl, le_rfl, by decide⟩
      · rintro (⟨D, rfl, _, hvD, hncov⟩ | ⟨D, rfl, _, hvA⟩)
        · change v ∈ ({4, 9, 10} : Finset _) at hvD
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact absurd (by decide) hncov
          · exact absurd (by decide) hncov
          · decide
        · simp only [show ((4 : Fin (litCeWidthDecomp.numBags + 1)) ≠ 2) by decide,
            ↓reduceIte, Finset.mem_singleton] at hvA
          subst hvA; decide
    refine ⟨11, ?_, ?_⟩
    · change (11 : Fin 12) ∈ R32
      rw [hR32_ball, mem_ball_iff, setDist_singleton,
        weightedDist_le_coe_iff_exists_walk (hl.restrictGraph _)]
      refine ⟨Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj78⟩)
        (Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj89⟩)
          (Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj911⟩) Walk.nil)), ?_⟩
      norm_num [litCeLen, a]
    · change (11 : Fin 12) ∈ R34
      rw [hR34_ball, mem_ball_iff, setDist_singleton,
        weightedDist_le_coe_iff_exists_walk (hl.restrictGraph _)]
      refine ⟨Walk.cons (restrictGraph_adj.mpr ⟨by simp, by simp, hadj1011⟩) Walk.nil, ?_⟩
      norm_num [litCeLen, a]

end LiteralPhase1Counterexample

end Papers.arxiv_2211_06267
