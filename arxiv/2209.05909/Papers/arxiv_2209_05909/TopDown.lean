module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Peng, Xuemin Lin, Michael Yu, Wenjie
   Zhang, Lu Qin, "TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs",
   arXiv:2209.05909, https://arxiv.org/abs/2209.05909. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05909.BlockDFS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Top-Down Approach (`TDB` / `TDB++`), BFS Filtering, and Theorem 7

This module formalizes Subsections 5.1, 5.2, 5.4 (Theorem 7), and 5.5 (*Upper Bounds Filtering*)
of Peng, Lin, Yu, Zhang, and Qin, *"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale
Directed Graphs"* (`arXiv:2209.05909`, `main.tex:1230-1326, 1504-1509, 1634-1698`):

## Main definitions

* `Papers.arxiv_2209_05909.topDown`: Algorithm 8 (`alg:top_down`, `main.tex:1272-1311`),
  top-down hop-constrained cycle cover construction (`TDB`) using repaired Algorithm 9
  (`nodeNecessary`).
* `Papers.arxiv_2209_05909.bfsReachable`: finite-horizon forward BFS reachability set up to `d`
  hops.
* `Papers.arxiv_2209_05909.bfsFilter`: Algorithm 11 (`alg:bfs_filter`, `main.tex:1664-1693`),
  BFS upper-bound distance pruning filter.
* `Papers.arxiv_2209_05909.topDownPlusPlus`: `TDB++`, combining Algorithm 8 with Algorithm 11
  (`bfsFilter`) before invoking `nodeNecessary`.

## Main results

* `Papers.arxiv_2209_05909.topDown_isMinimalCover`: **Theorem 7 (`main.tex:1634-1636`)**,
  Algorithm 8 produces a feasible and inclusion-minimal hop-constrained cycle cover.
* `Papers.arxiv_2209_05909.topDown_steps_le` and
  `Papers.arxiv_2209_05909.topDown_steps_le_card`:
  exact `O(k * m * n)` edge-inspection bound (`≤ n * (3 * k + 1) * m`, `main.tex:1609`).
* `Papers.arxiv_2209_05909.topDown_card_covers_all_ge_three_cycles`: unconstrained cycle cover
  specialization (`k = |V|`, `main.tex:1504-1509`) covering all simple cycles of length `≥ 3`.
* `Papers.arxiv_2209_05909.bfsFilter_sound`: soundness of Algorithm 11 (`main.tex:1651, 1694`).
* `Papers.arxiv_2209_05909.bfsFilter_incomplete_example`: concrete 4-vertex witness showing that
  `bfsFilter = false` does not imply constrained-cycle membership (Example 2 motivation,
  `main.tex:1320-1325`).
* `Papers.arxiv_2209_05909.topDownPlusPlus_isMinimalCover` and
  `Papers.arxiv_2209_05909.topDownPlusPlus_steps_le`: correctness, minimality, and `O(k * m * n)`
  bound for `TDB++`.
-/

public section

namespace Papers.arxiv_2209_05909

universe u

variable {V : Type u}

/-! ### Algorithm 8 (`alg:top_down`, `main.tex:1272-1311`) and Theorem 7 -/

/-- Recursive loop of Algorithm 8 (`Top-Down`): maintains the cycle-free induced vertex set `U`,
the remaining cover set `R`, and cumulative edge-inspection steps. -/
private def topDownLoop [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) :
    List V → Finset V → Finset V → ℕ → Finset V × ℕ
  | [], _, R, steps => (R, steps)
  | v :: rest, U, R, steps =>
    let G₀ := G.induceVerts (insert v U)
    let res := nodeNecessary G₀ k v
    match res.1 with
    | none => topDownLoop G k rest (insert v U) (R.erase v) (steps + res.2.steps)
    | some _ => topDownLoop G k rest U R (steps + res.2.steps)

/-- **Algorithm 8 (`Top-Down`, `main.tex:1272-1311`)**: starts with `G₀ = ∅` and `R = V`, tests
each vertex `v` in `verts` via `nodeNecessary` on `G[U ∪ {v}]`, removes `v` from `R` (inserting it
into `U`) when no constrained cycle passes through `v`, and keeps `v ∈ R` otherwise. Returns
`(R, totalSteps)`. -/
def topDown [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (verts : List V) :
    Finset V × ℕ :=
  topDownLoop G k verts ∅ Finset.univ 0

private theorem topDownLoop_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) :
    ∀ (ws : List V) (P U R : Finset V) (steps : ℕ),
      ws.Nodup →
      (∀ v, v ∈ P ↔ v ∉ ws) →
      U ⊆ P →
      R = Finset.univ \ U →
      (∀ c, IsConstrainedCycle (induceVerts G.toDigraph (U : Set V)) k c → False) →
      (∀ w ∈ P ∩ R, ∃ c,
        IsConstrainedCycle (induceVerts G.toDigraph ((insert w U : Finset V) : Set V))
          k c ∧ w ∈ c) →
      let res := topDownLoop G k ws U R steps
      IsMinimalCycleCover G.toDigraph k (res.1 : Set V) ∧
      res.2 ≤ steps + ws.length * ((3 * k + 1) * G.edgeCount) := by
  intro ws
  induction ws with
  | nil =>
    intro P U R steps _ hP hUP hRU hU_free hPR_nec
    have hP_univ : P = Finset.univ := by
      ext v; simp [hP v]
    have hcover : IsHopConstrainedCycleCover G.toDigraph k (R : Set V) := by
      refine isHopConstrainedCycleCover_iff.2 fun c hc => ?_
      by_contra hno
      push Not at hno
      have hcU : ∀ x ∈ c, x ∈ (U : Set V) := by
        intro x hx
        have hxR : x ∉ R := fun h => hno x hx h
        rw [hRU, Finset.mem_sdiff] at hxR
        by_contra hxU
        exact hxR ⟨Finset.mem_univ x, hxU⟩
      exact hU_free c (isConstrainedCycle_induceVerts_iff.2 ⟨hc, hcU⟩)
    have hmin : ∀ w ∈ (R : Set V),
        ¬ IsHopConstrainedCycleCover G.toDigraph k ((R : Set V) \ {w}) := by
      intro w hwR hcov_w
      have hwPR : w ∈ P ∩ R := Finset.mem_inter.2 ⟨hP_univ ▸ Finset.mem_univ w, hwR⟩
      obtain ⟨c, hc_ind, hwc⟩ := hPR_nec w hwPR
      obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc_ind
      obtain ⟨x, hxc, hxR'⟩ := (isHopConstrainedCycleCover_iff.1 hcov_w) c hcG
      have hx_in := hc_sub x hxc
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx_in
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hxR'
      rcases hx_in with rfl | hxU
      · exact hxR'.2 rfl
      · have : x ∉ R := by rw [hRU, Finset.mem_sdiff]; intro h; exact h.2 hxU
        exact this hxR'.1
    refine ⟨isMinimalCycleCover_iff.2 ⟨hcover, hmin⟩, by simp [topDownLoop]⟩
  | cons v rest ih =>
    intro P U R steps hnd hP hUP hRU hU_free hPR_nec
    have hv_not_rest : v ∉ rest := (List.nodup_cons.1 hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.1 hnd).2
    have hv_not_P : v ∉ P := by
      rw [hP]; exact fun h => h (List.mem_cons_self ..)
    have hv_not_U : v ∉ U := fun h => hv_not_P (hUP h)
    have hP' : ∀ x, x ∈ insert v P ↔ x ∉ rest := by
      intro x
      simp only [Finset.mem_insert, hP x, List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨_, hxr⟩)
        · exact hv_not_rest
        · exact hxr
      · intro hxr
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxv, hxr⟩
    set G₀ := G.induceVerts (insert v U)
    have hG₀_dig : G₀.toDigraph = induceVerts G.toDigraph ((insert v U : Finset V) : Set V) :=
      G.toDigraph_induceVerts (insert v U)
    have hstep_le : (nodeNecessary G₀ k v).2.steps ≤ (3 * k + 1) * G.edgeCount := by
      have h1 := nodeNecessary_steps_le G₀ k v
      have h2 := G.edgeCount_induceVerts_le (insert v U)
      exact h1.trans (Nat.mul_le_mul_left _ h2)
    simp only [topDownLoop, List.length_cons]
    cases hres : (nodeNecessary G₀ k v).1 with
    | none =>
      have hU'_sub : insert v U ⊆ insert v P := Finset.insert_subset_insert v hUP
      have hR'_eq : R.erase v = Finset.univ \ insert v U := by
        ext x
        simp only [Finset.mem_erase, hRU, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or]
      have hU'_free : ∀ c, IsConstrainedCycle
          (induceVerts G.toDigraph ((insert v U : Finset V) : Set V)) k c → False := by
        intro c hc
        by_cases hvc : v ∈ c
        · have hcomp := nodeNecessary_complete G₀ k v ⟨c, hG₀_dig ▸ hc, hvc⟩
          rw [hres] at hcomp
          simp at hcomp
        · obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
          have hcU : ∀ x ∈ c, x ∈ (U : Set V) := by
            intro x hx
            have hmem := hc_sub x hx
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
            rcases hmem with rfl | hxU
            · exact (hvc hx).elim
            · exact hxU
          exact hU_free c (isConstrainedCycle_induceVerts_iff.2 ⟨hcG, hcU⟩)
      have hPR'_nec : ∀ w ∈ insert v P ∩ R.erase v, ∃ c,
          IsConstrainedCycle (induceVerts G.toDigraph ((insert w (insert v U) : Finset V) : Set V))
            k c ∧ w ∈ c := by
        intro w hw
        obtain ⟨hwP', hwR'⟩ := Finset.mem_inter.1 hw
        obtain ⟨hwv, hwR⟩ := Finset.mem_erase.1 hwR'
        have hwP : w ∈ P := (Finset.mem_insert.1 hwP').resolve_left hwv
        obtain ⟨c, hc, hwc⟩ := hPR_nec w (Finset.mem_inter.2 ⟨hwP, hwR⟩)
        obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
        refine ⟨c, isConstrainedCycle_induceVerts_iff.2 ⟨hcG, fun x hx => ?_⟩, hwc⟩
        have hmem := hc_sub x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem ⊢
        tauto
      obtain ⟨hmin, hst⟩ := ih (insert v P) (insert v U) (R.erase v)
        (steps + (nodeNecessary G₀ k v).2.steps) hrest_nd hP' hU'_sub hR'_eq hU'_free hPR'_nec
      refine ⟨hmin, ?_⟩
      calc (topDownLoop G k rest (insert v U) (R.erase v)
              (steps + (nodeNecessary G₀ k v).2.steps)).2
          ≤ steps + (nodeNecessary G₀ k v).2.steps +
              rest.length * ((3 * k + 1) * G.edgeCount) := hst
        _ ≤ steps + (3 * k + 1) * G.edgeCount +
              rest.length * ((3 * k + 1) * G.edgeCount) := by omega
        _ = steps + (rest.length + 1) * ((3 * k + 1) * G.edgeCount) := by
            rw [Nat.add_mul rest.length 1, one_mul]; omega
    | some c =>
      have hU_sub' : U ⊆ insert v P := hUP.trans (Finset.subset_insert v P)
      have hsound := nodeNecessary_sound G₀ k v hres
      have hPR'_nec : ∀ w ∈ insert v P ∩ R, ∃ c',
          IsConstrainedCycle (induceVerts G.toDigraph ((insert w U : Finset V) : Set V))
            k c' ∧ w ∈ c' := by
        intro w hw
        obtain ⟨hwP', hwR⟩ := Finset.mem_inter.1 hw
        rcases Finset.mem_insert.1 hwP' with rfl | hwP
        · exact ⟨c, hG₀_dig ▸ hsound.1, hsound.2⟩
        · exact hPR_nec w (Finset.mem_inter.2 ⟨hwP, hwR⟩)
      obtain ⟨hmin, hst⟩ := ih (insert v P) U R
        (steps + (nodeNecessary G₀ k v).2.steps) hrest_nd hP' hU_sub' hRU hU_free hPR'_nec
      refine ⟨hmin, ?_⟩
      calc (topDownLoop G k rest U R (steps + (nodeNecessary G₀ k v).2.steps)).2
          ≤ steps + (nodeNecessary G₀ k v).2.steps +
              rest.length * ((3 * k + 1) * G.edgeCount) := hst
        _ ≤ steps + (3 * k + 1) * G.edgeCount +
              rest.length * ((3 * k + 1) * G.edgeCount) := by omega
        _ = steps + (rest.length + 1) * ((3 * k + 1) * G.edgeCount) := by
            rw [Nat.add_mul rest.length 1, one_mul]; omega

private theorem not_isConstrainedCycle_induceVerts_empty (G : Digraph V) (k : ℕ)
    (c : List V) (hc : IsConstrainedCycle (induceVerts G ((∅ : Finset V) : Set V)) k c) :
    False := by
  obtain ⟨hcG, hsub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
  obtain ⟨hcyc, _, _⟩ := isConstrainedCycle_iff.1 hcG
  obtain ⟨hne, _, _⟩ := isSimpleCycle_iff.1 hcyc
  cases c with
  | nil => exact hne rfl
  | cons a _ =>
    have : a ∈ (∅ : Set V) := by simpa using hsub a (List.mem_cons_self ..)
    exact this

private theorem topDown_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    IsMinimalCycleCover G.toDigraph k ((topDown G k verts).1 : Set V) ∧
      (topDown G k verts).2 ≤ verts.length * ((3 * k + 1) * G.edgeCount) := by
  have hspec := topDownLoop_spec G k verts ∅ ∅ Finset.univ 0 hnd
    (fun v => by simp [hmem v]) (Finset.empty_subset _) (by simp)
    (not_isConstrainedCycle_induceVerts_empty G.toDigraph k)
    (fun w hw => by simp at hw)
  simpa [topDown] using hspec

/-- **Theorem 7 (`main.tex:1634-1636`)**: for any duplicate-free enumeration `verts` of all
vertices of `V`, Algorithm 8 (`topDown`) produces a feasible and inclusion-minimal hop-constrained
cycle cover of `G`. -/
theorem topDown_isMinimalCover [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    IsMinimalCycleCover G.toDigraph k ((topDown G k verts).1 : Set V) :=
  (topDown_spec G k verts hnd hmem).1

/-- **Time complexity of Algorithm 8 (`main.tex:1609`)**: `topDown` performs at most
`|verts| * (3 * k + 1) * m` edge inspections (`O(k * m * n)`). -/
theorem topDown_steps_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    (topDown G k verts).2 ≤ verts.length * ((3 * k + 1) * G.edgeCount) :=
  (topDown_spec G k verts hnd hmem).2

/-- **Cardinality form of `O(k * m * n)` (`main.tex:1609`)**: when `verts` enumerates `V` without
duplicates, `topDown` performs at most `|V| * (3 * k + 1) * m` edge inspections. -/
theorem topDown_steps_le_card [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    (topDown G k verts).2 ≤ Fintype.card V * ((3 * k + 1) * G.edgeCount) :=
  (topDown_steps_le G k verts hnd hmem).trans (Nat.mul_le_mul_right _ hnd.length_le_card)

/-- **Unconstrained cycle cover specialization (`main.tex:1504-1509`)**: since every simple directed
cycle on a finite vertex set `V` has length at most `|V|`, running `topDown` with
`k = Fintype.card V` yields an inclusion-minimal cover of all simple directed cycles of length
`≥ 3`. -/
theorem topDown_card_covers_all_ge_three_cycles [Fintype V] [DecidableEq V] (G : AdjDigraph V)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    (∀ c, IsSimpleCycle G.toDigraph c → 3 ≤ c.length →
      ∃ v ∈ c, v ∈ (topDown G (Fintype.card V) verts).1) ∧
    ∀ w ∈ (topDown G (Fintype.card V) verts).1,
      ∃ c, IsSimpleCycle G.toDigraph c ∧ 3 ≤ c.length ∧ w ∈ c ∧
        ∀ x ∈ c, x ∈ (topDown G (Fintype.card V) verts).1 → x = w := by
  have hmin := topDown_isMinimalCover G (Fintype.card V) verts hnd hmem
  obtain ⟨hcov, hrem⟩ := isMinimalCycleCover_iff.1 hmin
  refine ⟨fun c hcyc h3 => ?_, fun w hw => ?_⟩
  · have hlen : c.length ≤ Fintype.card V := (isSimpleCycle_iff.1 hcyc).2.1.length_le_card
    exact (isHopConstrainedCycleCover_iff.1 hcov) c (isConstrainedCycle_iff.2 ⟨hcyc, h3, hlen⟩)
  · have hnot := hrem w hw
    rw [isHopConstrainedCycleCover_iff] at hnot
    push Not at hnot
    obtain ⟨c, hcK, hno⟩ := hnot
    obtain ⟨hcyc, h3, _⟩ := isConstrainedCycle_iff.1 hcK
    obtain ⟨v, hvc, hvR⟩ := (isHopConstrainedCycleCover_iff.1 hcov) c hcK
    have hvw : v = w := by
      by_contra hne
      exact hno v hvc ⟨hvR, hne⟩
    subst hvw
    refine ⟨c, hcyc, h3, hvc, fun x hxc hxR => ?_⟩
    by_contra hxw
    exact hno x hxc ⟨hxR, hxw⟩

/-! ### Algorithm 11 (`alg:bfs_filter`, `main.tex:1642-1698`), Example 2, and `TDB++` -/

/-- Vertices reachable from `s` in `G` within at most `d` directed hops (BFS layers `0..d`). -/
@[expose]
def bfsReachable [DecidableEq V] (G : AdjDigraph V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | d + 1 =>
    let prev := bfsReachable G s d
    prev ∪ prev.biUnion fun u => (G.adjOut u).toFinset

private theorem bfsReachable_mono [DecidableEq V] (G : AdjDigraph V) (s : V) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : bfsReachable G s d₁ ⊆ bfsReachable G s d₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

private theorem mem_bfsReachable_of_isDirPath [DecidableEq V] {G : AdjDigraph V} {s : V} :
    ∀ {p : List V} {w : V} {d : ℕ}, IsDirPath G.toDigraph s w p → pathLen p ≤ d →
      w ∈ bfsReachable G s d := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro w d hp; exact (isDirPath_ne_nil hp rfl).elim
  | append_singleton p' y ih =>
    intro w d hp hlen
    obtain ⟨hh, hl, hch⟩ := isDirPath_iff.1 hp
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])] at hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst w
    cases p' with
    | nil =>
      simp only [List.nil_append, List.head?_singleton, Option.some.injEq] at hh
      subst y
      exact bfsReachable_mono G s (Nat.zero_le d) (Finset.mem_singleton_self s)
    | cons a rest =>
      have hpne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hhead' : (a :: rest).head? = some s := by
        rw [List.head?_append_of_ne_nil _ hpne] at hh
        exact hh
      obtain ⟨hch', _, hstep⟩ := List.isChain_append.1 hch
      have hlast_ex : ∃ u, (a :: rest).getLast? = some u :=
        ⟨(a :: rest).getLast hpne, List.getLast?_eq_some_getLast hpne⟩
      obtain ⟨u, hu_last⟩ := hlast_ex
      have huy : G.toDigraph.Adj u y :=
        hstep u hu_last y (by simp)
      have hp'_path : IsDirPath G.toDigraph s u (a :: rest) :=
        isDirPath_iff.2 ⟨hhead', hu_last, hch'⟩
      have hd_pos : 1 ≤ d := by
        rw [pathLen_append_singleton hpne y] at hlen
        omega
      have hlen' : pathLen (a :: rest) ≤ d - 1 := by
        rw [pathLen_append_singleton hpne y] at hlen
        omega
      have hu_mem : u ∈ bfsReachable G s (d - 1) := ih hp'_path hlen'
      have hd_eq : d = (d - 1) + 1 := by omega
      rw [hd_eq, bfsReachable]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu_mem, ?_⟩)
      exact List.mem_toFinset.2 ((G.mem_adjOut_iff u y).2 huy)

/-- **Algorithm 11 (`BFS-filter`, `main.tex:1664-1693`)**: computes whether the BFS return distance
from `s` back to `s` (excluding self-loops) exceeds `k`. Returns `true` when `s` can be safely
pruned without calling `nodeNecessary`, and `false` when `s` requires further verification. -/
@[expose]
def bfsFilter [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V) : Bool :=
  if k < 3 then
    true
  else
    !(G.adjIn s).any fun u => decide (u ≠ s) && decide (u ∈ bfsReachable G s (k - 1))

/-- **Soundness of Algorithm 11 (`BFS-filter`, `main.tex:1651, 1694`)**: if
`bfsFilter G k s = true`, then `s` belongs to no constrained cycle of length `3 ≤ |c| ≤ k` in `G`
and may be safely pruned. -/
theorem bfsFilter_sound [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (hprune : bfsFilter G k s = true) :
    ¬ ∃ c, IsConstrainedCycle G.toDigraph k c ∧ s ∈ c := by
  rintro ⟨c, hcK, hsc⟩
  obtain ⟨hcyc, h3, hk_le⟩ := isConstrainedCycle_iff.1 hcK
  have hk3 : ¬ k < 3 := by omega
  unfold bfsFilter at hprune
  rw [ite_eq_right hk3, Bool.not_eq_true', List.any_eq_false] at hprune
  obtain ⟨tail, hc_nd, hc_len, hc_ch, _⟩ := exists_simpleCycle_head_eq hcyc hsc
  cases htail : tail using List.reverseRecOn with
  | nil =>
    rw [htail] at hc_len
    simp at hc_len
    omega
  | append_singleton pref u =>
    rw [htail] at hc_nd hc_len hc_ch
    have hlast_u : (s :: (pref ++ [u])).getLast? = some u := by
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u [])]
      rfl
    have hpath_su : IsDirPath G.toDigraph s u (s :: (pref ++ [u])) := by
      have hch_su : (s :: (pref ++ [u])).IsChain G.toDigraph.Adj := by
        have h1 : s :: ((pref ++ [u]) ++ [s]) = (s :: (pref ++ [u])) ++ [s] := rfl
        rw [h1] at hc_ch
        exact (List.isChain_append.1 hc_ch).1
      exact isDirPath_iff.2 ⟨rfl, hlast_u, hch_su⟩
    have hus : G.toDigraph.Adj u s := by
      have h1 : s :: ((pref ++ [u]) ++ [s]) = (s :: (pref ++ [u])) ++ [s] := rfl
      rw [h1] at hc_ch
      have hstep := (List.isChain_append.1 hc_ch).2.2
      exact hstep u hlast_u s (by simp)
    have hu_in : u ∈ G.adjIn s := (G.mem_adjIn_iff u s).2 hus
    have hu_ne_s : u ≠ s := by
      intro h
      subst h
      have hs_not := (List.nodup_cons.1 hc_nd).1
      exact hs_not (by simp)
    have hplen : pathLen (s :: (pref ++ [u])) ≤ k - 1 := by
      rw [← List.cons_append, pathLen_append_singleton_eq_length]
      simp only [List.length_cons, List.length_append, List.length_nil] at hc_len ⊢
      omega
    have hu_reach : u ∈ bfsReachable G s (k - 1) :=
      mem_bfsReachable_of_isDirPath hpath_su hplen
    have hbad := hprune u hu_in
    simp [hu_ne_s, hu_reach] at hbad

/-- **Incompleteness of BFS filtering (Example 2 motivation, `main.tex:1320-1325, 1651`)**: on the
4-vertex digraph on `Fin 4` with bidirectional 2-cycle `0 ↔ 1` and 3-cycle `1 → 2 → 3 → 1`
(`k = 4`), `bfsFilter G 4 0 = false` (because `1 ∈ adj_in[0]` is reachable in 1 hop), yet vertex
`0` belongs to NO constrained cycle of length `3 ≤ |c| ≤ 4` — demonstrating why `nodeNecessary`
verification is still required after BFS filtering. -/
theorem bfsFilter_incomplete_example :
    ∃ (G : AdjDigraph (Fin 4)),
      bfsFilter G 4 0 = false ∧
      IsConstrainedCycle G.toDigraph 4 [1, 2, 3] ∧
      (¬ ∃ c, IsConstrainedCycle G.toDigraph 4 c ∧ 0 ∈ c) ∧
      (nodeNecessary G 4 0).1 = none := by
  let adjOutF : Fin 4 → List (Fin 4) := ![[1], [0, 2], [3], [1]]
  let adjInF : Fin 4 → List (Fin 4) := ![[1], [0, 3], [1], [2]]
  let G : AdjDigraph (Fin 4) :=
    { toDigraph := ⟨fun u v => v ∈ adjOutF u⟩
      adjOut := adjOutF
      adjIn := adjInF
      nodup_adjOut := by decide
      nodup_adjIn := by decide
      mem_adjOut_iff := fun _ _ => Iff.rfl
      mem_adjIn_iff := by decide }
  have hno0 : ¬ ∃ c, IsConstrainedCycle G.toDigraph 4 c ∧ 0 ∈ c := by
    rintro ⟨c, hcK, h0c⟩
    obtain ⟨hcyc, h3, _⟩ := isConstrainedCycle_iff.1 hcK
    obtain ⟨tail, hc_nd, hc_len, hc_ch, _⟩ := exists_simpleCycle_head_eq hcyc h0c
    cases tail with
    | nil => simp at hc_len; omega
    | cons a rest =>
      cases hrest : rest using List.reverseRecOn with
      | nil =>
        rw [hrest] at hc_len
        simp at hc_len
        omega
      | append_singleton mid b =>
        rw [hrest] at hc_nd hc_ch
        have h0a : G.toDigraph.Adj 0 a := List.isChain_iff_getElem.1 hc_ch 0 (by simp)
        have ha1 : a = 1 := by
          have : a ∈ adjOutF 0 := h0a
          simpa [adjOutF] using this
        have hlast_b : (0 :: a :: (mid ++ [b])).getLast? = some b := by
          rw [← List.cons_append, ← List.cons_append,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]
          rfl
        have hb0 : G.toDigraph.Adj b 0 := by
          have h1 : 0 :: ((a :: (mid ++ [b])) ++ [0]) = (0 :: a :: (mid ++ [b])) ++ [0] := rfl
          rw [h1] at hc_ch
          exact (List.isChain_append.1 hc_ch).2.2 b hlast_b 0 (by simp)
        have hb1 : b = 1 := by
          have : b ∈ adjInF 0 := (G.mem_adjIn_iff b 0).2 hb0
          simpa [adjInF] using this
        have ha_not : a ∉ mid ++ [b] := (List.nodup_cons.1 (List.nodup_cons.1 hc_nd).2).1
        exact ha_not (by simp [ha1, hb1])
  have hnone : (nodeNecessary G 4 0).1 = none := by
    cases hres : (nodeNecessary G 4 0).1 with
    | none => rfl
    | some c => exact (hno0 ⟨c, nodeNecessary_sound G 4 0 hres⟩).elim
  refine ⟨G, ?_, ?_, hno0, hnone⟩
  · simp only [bfsFilter, bfsReachable, G, adjOutF, adjInF, Matrix.cons_val_zero]
    decide
  · refine isConstrainedCycle_iff.2 ⟨isSimpleCycle_iff.2 ⟨by decide, by decide, ?_⟩,
      by decide, by decide⟩
    rw [Cycle.chain_coe_cons]
    decide

/-- Recursive loop of `TDB++` (Algorithm 8 accelerated by Algorithm 11 `bfsFilter`): skips
`nodeNecessary` whenever `bfsFilter G₀ k v = true`. -/
private def topDownPlusPlusLoop [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) :
    List V → Finset V → Finset V → ℕ → Finset V × ℕ
  | [], _, R, steps => (R, steps)
  | v :: rest, U, R, steps =>
    let G₀ := G.induceVerts (insert v U)
    if bfsFilter G₀ k v then
      topDownPlusPlusLoop G k rest (insert v U) (R.erase v) steps
    else
      let res := nodeNecessary G₀ k v
      match res.1 with
      | none => topDownPlusPlusLoop G k rest (insert v U) (R.erase v) (steps + res.2.steps)
      | some _ => topDownPlusPlusLoop G k rest U R (steps + res.2.steps)

/-- **`TDB++` (Algorithm 8 + Algorithm 11 `BFS-filter`, `main.tex:1642-1698`)**: applies
`bfsFilter` before `nodeNecessary` at every vertex of `verts`. Returns `(R, dfsSteps)`. -/
def topDownPlusPlus [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) (verts : List V) :
    Finset V × ℕ :=
  topDownPlusPlusLoop G k verts ∅ Finset.univ 0

private theorem topDownPlusPlusLoop_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ) :
    ∀ (ws : List V) (P U R : Finset V) (steps : ℕ),
      ws.Nodup →
      (∀ v, v ∈ P ↔ v ∉ ws) →
      U ⊆ P →
      R = Finset.univ \ U →
      (∀ c, IsConstrainedCycle (induceVerts G.toDigraph (U : Set V)) k c → False) →
      (∀ w ∈ P ∩ R, ∃ c,
        IsConstrainedCycle (induceVerts G.toDigraph ((insert w U : Finset V) : Set V))
          k c ∧ w ∈ c) →
      let res := topDownPlusPlusLoop G k ws U R steps
      IsMinimalCycleCover G.toDigraph k (res.1 : Set V) ∧
      res.2 ≤ steps + ws.length * ((3 * k + 1) * G.edgeCount) := by
  intro ws
  induction ws with
  | nil =>
    intro P U R steps _ hP hUP hRU hU_free hPR_nec
    have hP_univ : P = Finset.univ := by ext v; simp [hP v]
    have hcover : IsHopConstrainedCycleCover G.toDigraph k (R : Set V) := by
      refine isHopConstrainedCycleCover_iff.2 fun c hc => ?_
      by_contra hno
      push Not at hno
      have hcU : ∀ x ∈ c, x ∈ (U : Set V) := by
        intro x hx
        have hxR : x ∉ R := fun h => hno x hx h
        rw [hRU, Finset.mem_sdiff] at hxR
        by_contra hxU
        exact hxR ⟨Finset.mem_univ x, hxU⟩
      exact hU_free c (isConstrainedCycle_induceVerts_iff.2 ⟨hc, hcU⟩)
    have hmin : ∀ w ∈ (R : Set V),
        ¬ IsHopConstrainedCycleCover G.toDigraph k ((R : Set V) \ {w}) := by
      intro w hwR hcov_w
      have hwPR : w ∈ P ∩ R := Finset.mem_inter.2 ⟨hP_univ ▸ Finset.mem_univ w, hwR⟩
      obtain ⟨c, hc_ind, hwc⟩ := hPR_nec w hwPR
      obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc_ind
      obtain ⟨x, hxc, hxR'⟩ := (isHopConstrainedCycleCover_iff.1 hcov_w) c hcG
      have hx_in := hc_sub x hxc
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx_in
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hxR'
      rcases hx_in with rfl | hxU
      · exact hxR'.2 rfl
      · have : x ∉ R := by rw [hRU, Finset.mem_sdiff]; intro h; exact h.2 hxU
        exact this hxR'.1
    refine ⟨isMinimalCycleCover_iff.2 ⟨hcover, hmin⟩, by simp [topDownPlusPlusLoop]⟩
  | cons v rest ih =>
    intro P U R steps hnd hP hUP hRU hU_free hPR_nec
    have hv_not_rest : v ∉ rest := (List.nodup_cons.1 hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.1 hnd).2
    have hv_not_P : v ∉ P := by rw [hP]; exact fun h => h (List.mem_cons_self ..)
    have hP' : ∀ x, x ∈ insert v P ↔ x ∉ rest := by
      intro x
      simp only [Finset.mem_insert, hP x, List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨_, hxr⟩)
        · exact hv_not_rest
        · exact hxr
      · intro hxr
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxv, hxr⟩
    set G₀ := G.induceVerts (insert v U)
    have hG₀_dig : G₀.toDigraph = induceVerts G.toDigraph ((insert v U : Finset V) : Set V) :=
      G.toDigraph_induceVerts (insert v U)
    have hU'_sub : insert v U ⊆ insert v P := Finset.insert_subset_insert v hUP
    have hR'_eq : R.erase v = Finset.univ \ insert v U := by
      ext x
      simp only [Finset.mem_erase, hRU, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or]
    have hPR'_nec_erase : ∀ w ∈ insert v P ∩ R.erase v, ∃ c,
        IsConstrainedCycle (induceVerts G.toDigraph ((insert w (insert v U) : Finset V) : Set V))
          k c ∧ w ∈ c := by
      intro w hw
      obtain ⟨hwP', hwR'⟩ := Finset.mem_inter.1 hw
      obtain ⟨hwv, hwR⟩ := Finset.mem_erase.1 hwR'
      have hwP : w ∈ P := (Finset.mem_insert.1 hwP').resolve_left hwv
      obtain ⟨c, hc, hwc⟩ := hPR_nec w (Finset.mem_inter.2 ⟨hwP, hwR⟩)
      obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
      refine ⟨c, isConstrainedCycle_induceVerts_iff.2 ⟨hcG, fun x hx => ?_⟩, hwc⟩
      have hmem := hc_sub x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem ⊢
      tauto
    simp only [topDownPlusPlusLoop, List.length_cons]
    by_cases hfilt : bfsFilter G₀ k v = true
    · rw [ite_eq_left hfilt]
      have hU'_free : ∀ c, IsConstrainedCycle
          (induceVerts G.toDigraph ((insert v U : Finset V) : Set V)) k c → False := by
        intro c hc
        by_cases hvc : v ∈ c
        · exact bfsFilter_sound G₀ k v hfilt ⟨c, hG₀_dig ▸ hc, hvc⟩
        · obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
          have hcU : ∀ x ∈ c, x ∈ (U : Set V) := by
            intro x hx
            have hmem := hc_sub x hx
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
            rcases hmem with rfl | hxU
            · exact (hvc hx).elim
            · exact hxU
          exact hU_free c (isConstrainedCycle_induceVerts_iff.2 ⟨hcG, hcU⟩)
      obtain ⟨hmin, hst⟩ := ih (insert v P) (insert v U) (R.erase v) steps hrest_nd hP' hU'_sub
        hR'_eq hU'_free hPR'_nec_erase
      refine ⟨hmin, ?_⟩
      calc (topDownPlusPlusLoop G k rest (insert v U) (R.erase v) steps).2
          ≤ steps + rest.length * ((3 * k + 1) * G.edgeCount) := hst
        _ ≤ steps + (rest.length + 1) * ((3 * k + 1) * G.edgeCount) := by
            rw [Nat.add_mul rest.length 1, one_mul]; omega
    · rw [ite_eq_right hfilt]
      have hstep_le : (nodeNecessary G₀ k v).2.steps ≤ (3 * k + 1) * G.edgeCount :=
        (nodeNecessary_steps_le G₀ k v).trans
          (Nat.mul_le_mul_left _ (G.edgeCount_induceVerts_le (insert v U)))
      cases hres : (nodeNecessary G₀ k v).1 with
      | none =>
        have hU'_free : ∀ c, IsConstrainedCycle
            (induceVerts G.toDigraph ((insert v U : Finset V) : Set V)) k c → False := by
          intro c hc
          by_cases hvc : v ∈ c
          · have hcomp := nodeNecessary_complete G₀ k v ⟨c, hG₀_dig ▸ hc, hvc⟩
            rw [hres] at hcomp; simp at hcomp
          · obtain ⟨hcG, hc_sub⟩ := isConstrainedCycle_induceVerts_iff.1 hc
            have hcU : ∀ x ∈ c, x ∈ (U : Set V) := by
              intro x hx
              have hmem := hc_sub x hx
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
              rcases hmem with rfl | hxU
              · exact (hvc hx).elim
              · exact hxU
            exact hU_free c (isConstrainedCycle_induceVerts_iff.2 ⟨hcG, hcU⟩)
        obtain ⟨hmin, hst⟩ := ih (insert v P) (insert v U) (R.erase v)
          (steps + (nodeNecessary G₀ k v).2.steps) hrest_nd hP' hU'_sub hR'_eq hU'_free
          hPR'_nec_erase
        refine ⟨hmin, ?_⟩
        calc (topDownPlusPlusLoop G k rest (insert v U) (R.erase v)
              (steps + (nodeNecessary G₀ k v).2.steps)).2
            ≤ steps + (nodeNecessary G₀ k v).2.steps +
                rest.length * ((3 * k + 1) * G.edgeCount) := hst
          _ ≤ steps + (rest.length + 1) * ((3 * k + 1) * G.edgeCount) := by
              rw [Nat.add_mul rest.length 1, one_mul]; omega
      | some c =>
        have hU_sub' : U ⊆ insert v P := hUP.trans (Finset.subset_insert v P)
        have hsound := nodeNecessary_sound G₀ k v hres
        have hPR'_nec : ∀ w ∈ insert v P ∩ R, ∃ c',
            IsConstrainedCycle (induceVerts G.toDigraph ((insert w U : Finset V) : Set V))
              k c' ∧ w ∈ c' := by
          intro w hw
          obtain ⟨hwP', hwR⟩ := Finset.mem_inter.1 hw
          rcases Finset.mem_insert.1 hwP' with rfl | hwP
          · exact ⟨c, hG₀_dig ▸ hsound.1, hsound.2⟩
          · exact hPR_nec w (Finset.mem_inter.2 ⟨hwP, hwR⟩)
        obtain ⟨hmin, hst⟩ := ih (insert v P) U R
          (steps + (nodeNecessary G₀ k v).2.steps) hrest_nd hP' hU_sub' hRU hU_free hPR'_nec
        refine ⟨hmin, ?_⟩
        calc (topDownPlusPlusLoop G k rest U R (steps + (nodeNecessary G₀ k v).2.steps)).2
            ≤ steps + (nodeNecessary G₀ k v).2.steps +
                rest.length * ((3 * k + 1) * G.edgeCount) := hst
          _ ≤ steps + (rest.length + 1) * ((3 * k + 1) * G.edgeCount) := by
              rw [Nat.add_mul rest.length 1, one_mul]; omega

private theorem topDownPlusPlus_spec [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    IsMinimalCycleCover G.toDigraph k ((topDownPlusPlus G k verts).1 : Set V) ∧
      (topDownPlusPlus G k verts).2 ≤ verts.length * ((3 * k + 1) * G.edgeCount) := by
  have hspec := topDownPlusPlusLoop_spec G k verts ∅ ∅ Finset.univ 0 hnd
    (fun v => by simp [hmem v]) (Finset.empty_subset _) (by simp)
    (not_isConstrainedCycle_induceVerts_empty G.toDigraph k)
    (fun w hw => by simp at hw)
  simpa [topDownPlusPlus] using hspec

/-- **Correctness and minimality of `TDB++` (Algorithm 8 + Algorithm 11)**: produces a feasible
and inclusion-minimal hop-constrained cycle cover of `G`. -/
theorem topDownPlusPlus_isMinimalCover [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    IsMinimalCycleCover G.toDigraph k ((topDownPlusPlus G k verts).1 : Set V) :=
  (topDownPlusPlus_spec G k verts hnd hmem).1

/-- **Complexity of `TDB++`**: performs at most `|verts| * (3 * k + 1) * m` DFS edge inspections
(`O(k * m * n)`). -/
theorem topDownPlusPlus_steps_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (k : ℕ)
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) :
    (topDownPlusPlus G k verts).2 ≤ verts.length * ((3 * k + 1) * G.edgeCount) :=
  (topDownPlusPlus_spec G k verts hnd hmem).2

end Papers.arxiv_2209_05909
