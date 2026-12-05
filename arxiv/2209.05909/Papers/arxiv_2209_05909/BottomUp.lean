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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2209_05909.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Approach and Minimal Pruning (`BUR` / `BUR+`)

This module formalizes Section 4 (*Bottom-Up Approach*) of Peng, Lin, Yu, Zhang, and Qin,
*"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs"*
(`arXiv:2209.05909`, `main.tex:944-1228`), including explicit adjacency-list graph representations
used by both the Bottom-Up and Top-Down algorithms:

## Main definitions

* `Papers.arxiv_2209_05909.AdjDigraph`: finite directed graph equipped with duplicate-free
  out-neighbor (`adjOut`) and in-neighbor (`adjIn`) lists synchronized with `Digraph V`.
* `Papers.arxiv_2209_05909.findCycle`: Algorithm 5 (`alg:findCycle`, `main.tex:1055-1099`),
  hop-constrained simple cycle DFS starting from `v`, instrumented with an edge-inspection counter.
* `Papers.arxiv_2209_05909.findCoverNode`: Algorithm 6 (`alg:findCoverNode`,
  `main.tex:1115-1143`), selecting the vertex on a cycle with maximum hit count `H`.
* `Papers.arxiv_2209_05909.bottomUp`: Algorithm 4 (`alg:adp`, `main.tex:984-1031`), iterative
  hit-time bottom-up hop-constrained cycle cover construction (`BUR`).
* `Papers.arxiv_2209_05909.findMinimalCover`: Algorithm 7 (`alg:minimal`, `main.tex:1174-1206`),
  minimal pruning procedure (`BUR+`).

## Main results

* `Papers.arxiv_2209_05909.findCycle_sound` and `Papers.arxiv_2209_05909.findCycle_complete`:
  correctness of `findCycle` and exact `O(n^k)` step bound (`findCycle_steps_le`).
* `Papers.arxiv_2209_05909.bottomUp_isCover`: correctness of Algorithm 4 (`main.tex:1146-1160`).
* `Papers.arxiv_2209_05909.findMinimalCover_isMinimalCover`: **Theorem 4 (`theorem:min`,
  `main.tex:1213-1222`)**, Algorithm 7 returns a feasible and minimal hop-constrained cycle cover.
* `Papers.arxiv_2209_05909.bottomUpMinimal_isMinimalCover`: end-to-end feasibility and
  minimality of `BUR+` (`bottomUp` followed by `findMinimalCover`).
-/

public section

namespace Papers.arxiv_2209_05909

universe u

/-! ### Adjacency-list directed graphs (`adj_out` and `adj_in`, Table 1, `main.tex:359-360`) -/

/-- A directed graph on vertex type `V` equipped with duplicate-free out-neighbor and in-neighbor
adjacency lists matching `toDigraph.Adj`. -/
@[ext]
structure AdjDigraph (V : Type u) where
  /-- Underlying `Mathlib` directed graph. -/
  toDigraph : Digraph V
  /-- Out-neighbors `adj_out[v]` of each vertex `v`. -/
  adjOut : V → List V
  /-- In-neighbors `adj_in[v]` of each vertex `v`. -/
  adjIn : V → List V
  /-- Out-neighbor lists have no duplicates. -/
  nodup_adjOut : ∀ v, (adjOut v).Nodup
  /-- In-neighbor lists have no duplicates. -/
  nodup_adjIn : ∀ v, (adjIn v).Nodup
  /-- Out-neighbor membership agrees with `toDigraph.Adj`. -/
  mem_adjOut_iff : ∀ u v, v ∈ adjOut u ↔ toDigraph.Adj u v
  /-- In-neighbor membership agrees with `toDigraph.Adj`. -/
  mem_adjIn_iff : ∀ u v, u ∈ adjIn v ↔ toDigraph.Adj u v

namespace AdjDigraph

variable {V : Type u}

/-- Number of directed edges `m = ∑ v, |adj_out[v]|` in a finite `AdjDigraph`. -/
@[expose]
def edgeCount [Fintype V] (G : AdjDigraph V) : ℕ :=
  ∑ v : V, (G.adjOut v).length

/-- Double-counting identity: `∑ v, |adj_in[v]| = ∑ v, |adj_out[v]| = G.edgeCount`. -/
theorem sum_length_adjIn_eq_edgeCount [Fintype V] (G : AdjDigraph V) :
    ∑ v : V, (G.adjIn v).length = G.edgeCount := by
  classical
  have h1 : ∀ u : V, (G.adjOut u).length = ∑ v : V, if G.toDigraph.Adj u v then 1 else 0 := by
    intro u
    rw [← List.toFinset_card_of_nodup (G.nodup_adjOut u)]
    have hfilt : (G.adjOut u).toFinset = Finset.univ.filter fun v => G.toDigraph.Adj u v := by
      ext v
      simp [G.mem_adjOut_iff]
    rw [hfilt, Finset.card_filter]
  have h2 : ∀ v : V, (G.adjIn v).length = ∑ u : V, if G.toDigraph.Adj u v then 1 else 0 := by
    intro v
    rw [← List.toFinset_card_of_nodup (G.nodup_adjIn v)]
    have hfilt : (G.adjIn v).toFinset = Finset.univ.filter fun u => G.toDigraph.Adj u v := by
      ext u
      simp [G.mem_adjIn_iff]
    rw [hfilt, Finset.card_filter]
  simp_rw [edgeCount, h1, h2]
  exact Finset.sum_comm

/-- Every single vertex's out-degree is bounded by the total directed edge count. -/
theorem length_adjOut_le_edgeCount [Fintype V] (G : AdjDigraph V) (v : V) :
    (G.adjOut v).length ≤ G.edgeCount :=
  Finset.single_le_sum (fun u _ => Nat.zero_le (G.adjOut u).length) (Finset.mem_univ v)

/-- Any out-degree weighted sum with per-vertex weights bounded by `c` is at most `c * m`. -/
theorem sum_mul_length_adjOut_le [Fintype V] (G : AdjDigraph V) {f : V → ℕ} {c : ℕ}
    (hf : ∀ v, f v ≤ c) : ∑ v : V, f v * (G.adjOut v).length ≤ c * G.edgeCount := by
  unfold edgeCount
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hf v)

/-- Construct an `AdjDigraph` from any decidable finite `Digraph` using a duplicate-free vertex
enumeration. -/
def ofDigraph (G : Digraph V) [DecidableRel G.Adj]
    (verts : List V) (hnd : verts.Nodup) (hmem : ∀ v, v ∈ verts) : AdjDigraph V where
  toDigraph := G
  adjOut u := verts.filter fun v => decide (G.Adj u v)
  adjIn v := verts.filter fun u => decide (G.Adj u v)
  nodup_adjOut _ := hnd.filter _
  nodup_adjIn _ := hnd.filter _
  mem_adjOut_iff u v := by simp [hmem v]
  mem_adjIn_iff u v := by simp [hmem u]

/-- Delete a finite set of vertices `R` from an `AdjDigraph`. -/
def deleteVerts [DecidableEq V] (G : AdjDigraph V) (R : Finset V) : AdjDigraph V where
  toDigraph := Papers.arxiv_2209_05909.deleteVerts G.toDigraph (R : Set V)
  adjOut u := if u ∈ R then [] else (G.adjOut u).filter fun v => decide (v ∉ R)
  adjIn v := if v ∈ R then [] else (G.adjIn v).filter fun u => decide (u ∉ R)
  nodup_adjOut u := by
    split_ifs
    · exact List.nodup_nil
    · exact (G.nodup_adjOut u).filter _
  nodup_adjIn v := by
    split_ifs
    · exact List.nodup_nil
    · exact (G.nodup_adjIn v).filter _
  mem_adjOut_iff u v := by
    rw [deleteVerts_adj]
    split_ifs with hu
    · simp [hu]
    · simp [G.mem_adjOut_iff, hu]
  mem_adjIn_iff u v := by
    rw [deleteVerts_adj]
    split_ifs with hv
    · simp [hv]
    · simp [G.mem_adjIn_iff, hv]

/-- Induce an `AdjDigraph` on a finite vertex subset `U`. -/
def induceVerts [DecidableEq V] (G : AdjDigraph V) (U : Finset V) : AdjDigraph V where
  toDigraph := Papers.arxiv_2209_05909.induceVerts G.toDigraph (U : Set V)
  adjOut u := if u ∈ U then (G.adjOut u).filter fun v => decide (v ∈ U) else []
  adjIn v := if v ∈ U then (G.adjIn v).filter fun u => decide (u ∈ U) else []
  nodup_adjOut u := by
    split_ifs
    · exact (G.nodup_adjOut u).filter _
    · exact List.nodup_nil
  nodup_adjIn v := by
    split_ifs
    · exact (G.nodup_adjIn v).filter _
    · exact List.nodup_nil
  mem_adjOut_iff u v := by
    rw [induceVerts_adj]
    split_ifs with hu
    · simp [G.mem_adjOut_iff, hu]
    · simp [hu]
  mem_adjIn_iff u v := by
    rw [induceVerts_adj]
    split_ifs with hv
    · simp [G.mem_adjIn_iff, hv]
    · simp [hv]

theorem toDigraph_deleteVerts [DecidableEq V] (G : AdjDigraph V) (R : Finset V) :
    (G.deleteVerts R).toDigraph =
      Papers.arxiv_2209_05909.deleteVerts G.toDigraph (R : Set V) := by
  rfl

theorem toDigraph_induceVerts [DecidableEq V] (G : AdjDigraph V) (U : Finset V) :
    (G.induceVerts U).toDigraph =
      Papers.arxiv_2209_05909.induceVerts G.toDigraph (U : Set V) := by
  rfl

theorem edgeCount_deleteVerts_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (R : Finset V) :
    (G.deleteVerts R).edgeCount ≤ G.edgeCount := by
  unfold edgeCount deleteVerts
  refine Finset.sum_le_sum fun v _ => ?_
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact List.length_filter_le _ _

theorem edgeCount_induceVerts_le [Fintype V] [DecidableEq V] (G : AdjDigraph V) (U : Finset V) :
    (G.induceVerts U).edgeCount ≤ G.edgeCount := by
  unfold edgeCount induceVerts
  refine Finset.sum_le_sum fun v _ => ?_
  dsimp only
  split_ifs
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

theorem length_adjOut_le_card [Fintype V] (G : AdjDigraph V) (u : V) :
    (G.adjOut u).length ≤ Fintype.card V :=
  (G.nodup_adjOut u).length_le_card

end AdjDigraph

/-! ### Algorithm 5 (`alg:findCycle`, `main.tex:1055-1099`): Constrained-cycle DFS -/

section FindCycle

variable {V : Type u}

private theorem isSimpleCycle_of_path_return {G : Digraph V} {s cur : V} {visited : List V}
    (hnd : visited.Nodup) (hp : IsDirPath G s cur visited.reverse) (hret : G.Adj cur s) :
    IsSimpleCycle G visited.reverse := by
  obtain ⟨hhead, hlast, hpch⟩ := isDirPath_iff.1 hp
  have hne : visited.reverse ≠ [] := isDirPath_ne_nil hp
  have hnd' : visited.reverse.Nodup := List.nodup_reverse.2 hnd
  obtain ⟨a, l, heq⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = s := by
    rw [heq] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead
  subst ha
  have hch : (visited.reverse : Cycle V).Chain G.Adj := by
    rw [heq, Cycle.chain_coe_cons]
    have hpch' : (a :: l).IsChain G.Adj := heq ▸ hpch
    have hlast' : (a :: l).getLast? = some cur := heq ▸ hlast
    exact List.IsChain.append hpch' (List.isChain_singleton a) fun x hx y hy => by
      rw [hlast'] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact hret
  exact isSimpleCycle_iff.2 ⟨hne, hnd', hch⟩

/-- Rotate any simple cycle containing `s` so that `s` is its head vertex. -/
theorem exists_simpleCycle_head_eq {G : Digraph V} {c : List V} (hc : IsSimpleCycle G c)
    {s : V} (hs : s ∈ c) :
    ∃ tail : List V, (s :: tail).Nodup ∧ (s :: tail).length = c.length ∧
      (s :: (tail ++ [s])).IsChain G.Adj ∧ ∀ x, x ∈ s :: tail ↔ x ∈ c := by
  obtain ⟨_, hnd, hch⟩ := isSimpleCycle_iff.1 hc
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs
  refine ⟨l₂ ++ l₁, ?_, ?_, ?_, ?_⟩
  · have hperm : (s :: (l₂ ++ l₁)).Perm (l₁ ++ s :: l₂) := by
      have h1 : (s :: (l₂ ++ l₁)) = (s :: l₂) ++ l₁ := rfl
      rw [h1]
      exact List.perm_append_comm
    exact hperm.nodup_iff.2 hnd
  · simp; omega
  · have hrot : ((l₁ ++ s :: l₂ : List V) : Cycle V) = ((s :: (l₂ ++ l₁) : List V) : Cycle V) := by
      have h1 : (s :: (l₂ ++ l₁) : List V) = (s :: l₂) ++ l₁ := rfl
      rw [h1]
      exact Cycle.coe_eq_coe.2 List.isRotated_append
    rw [hrot] at hch
    exact (Cycle.chain_coe_cons G.Adj s (l₂ ++ l₁)).1 hch
  · intro x
    simp only [List.mem_cons, List.mem_append]
    tauto

variable [DecidableEq V]

/-- Helper for Algorithm 5 (`FindCycle`): explores out-neighbors of `cur` with `rem` additional
internal vertices allowed, keeping the current simple path `visited` in reverse order
(`visited.head? = some cur`, `visited.getLast? = some s`), and returns `(cycle?, steps)`. -/
def findCycleAux (G : AdjDigraph V) (s : V) :
    ℕ → V → List V → Option (List V) × ℕ
  | 0, cur, visited =>
    let rec scanZero : List V → Option (List V) × ℕ
      | [] => (none, 0)
      | w :: ws =>
        if w = s ∧ 3 ≤ visited.length then
          (some visited.reverse, 1)
        else
          let (res, st) := scanZero ws
          (res, st + 1)
    scanZero (G.adjOut cur)
  | rem + 1, cur, visited =>
    let rec scanSucc : List V → Option (List V) × ℕ
      | [] => (none, 0)
      | w :: ws =>
        if w = s ∧ 3 ≤ visited.length then
          (some visited.reverse, 1)
        else if w ∈ visited then
          let (res₂, st₂) := scanSucc ws
          (res₂, st₂ + 1)
        else
          let (res₁, st₁) := findCycleAux G s rem w (w :: visited)
          match res₁ with
          | some c => (some c, st₁ + 1)
          | none =>
            let (res₂, st₂) := scanSucc ws
            (res₂, st₁ + st₂ + 1)
    scanSucc (G.adjOut cur)

/-- **Algorithm 5 (`FindCycle`, `main.tex:1055-1099`)**: searches for a constrained cycle
(`3 ≤ |c| ≤ k`) containing `s` in `G`, returning `(some c, steps)` if found and `(none, steps)`
otherwise. -/
def findCycle (G : AdjDigraph V) (k : ℕ) (s : V) : Option (List V) × ℕ :=
  if k < 3 then (none, 0)
  else findCycleAux G s (k - 1) s [s]

private theorem findCycleAux_sound (G : AdjDigraph V) (s : V) (rem : ℕ) :
    ∀ (cur : V) (visited : List V) (c : List V),
      visited.Nodup →
      IsDirPath G.toDigraph s cur visited.reverse →
      (findCycleAux G s rem cur visited).1 = some c →
      IsSimpleCycle G.toDigraph c ∧ s ∈ c ∧ 3 ≤ c.length ∧ c.length ≤ visited.length + rem := by
  induction rem with
  | zero =>
    intro cur visited c hnd hp hres
    unfold findCycleAux at hres
    have hscan : ∀ (ws : List V),
        (∀ w ∈ ws, G.toDigraph.Adj cur w) →
        (findCycleAux.scanZero s visited ws).1 = some c →
        IsSimpleCycle G.toDigraph c ∧ s ∈ c ∧ 3 ≤ c.length ∧ c.length ≤ visited.length + 0 := by
      intro ws hws h
      induction ws with
      | nil => simp [findCycleAux.scanZero] at h
      | cons w ws ih =>
        unfold findCycleAux.scanZero at h
        by_cases hcond : w = s ∧ 3 ≤ visited.length
        · rw [ite_eq_left hcond] at h
          simp only [Option.some.injEq] at h
          subst h
          have hadj : G.toDigraph.Adj cur s := hcond.1 ▸ hws w (List.mem_cons_self ..)
          refine ⟨isSimpleCycle_of_path_return hnd hp hadj, isDirPath_head_mem hp,
            by simpa using hcond.2, by simp⟩
        · rw [ite_eq_right hcond] at h
          exact ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h
    exact hscan (G.adjOut cur) (fun w hw => (G.mem_adjOut_iff cur w).1 hw) hres
  | succ rem ih =>
    intro cur visited c hnd hp hres
    unfold findCycleAux at hres
    have hscan : ∀ (ws : List V),
        (∀ w ∈ ws, G.toDigraph.Adj cur w) →
        (findCycleAux.scanSucc G s rem visited ws).1 = some c →
        IsSimpleCycle G.toDigraph c ∧ s ∈ c ∧ 3 ≤ c.length ∧
          c.length ≤ visited.length + (rem + 1) := by
      intro ws hws h
      induction ws with
      | nil => simp [findCycleAux.scanSucc] at h
      | cons w ws ihws =>
        unfold findCycleAux.scanSucc at h
        by_cases hcond : w = s ∧ 3 ≤ visited.length
        · rw [ite_eq_left hcond] at h
          simp only [Option.some.injEq] at h
          subst h
          have hadj : G.toDigraph.Adj cur s := hcond.1 ▸ hws w (List.mem_cons_self ..)
          refine ⟨isSimpleCycle_of_path_return hnd hp hadj, isDirPath_head_mem hp,
            by simpa using hcond.2, by simp⟩
        · rw [ite_eq_right hcond] at h
          by_cases hmem : w ∈ visited
          · rw [ite_eq_left hmem] at h
            exact ihws (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h
          · rw [ite_eq_right hmem] at h
            have hadj : G.toDigraph.Adj cur w := hws w (List.mem_cons_self ..)
            have hp' : IsDirPath G.toDigraph s w (w :: visited).reverse := by
              have hstep : IsDirPath G.toDigraph cur w [cur, w] :=
                isDirPath_cons hadj (isDirPath_singleton G.toDigraph w)
              have happ := isDirPath_append hp hstep
              have hne : visited.reverse ≠ [] := isDirPath_ne_nil hp
              have hlast : visited.reverse.getLast hne = cur := by
                have hgl := (isDirPath_iff.1 hp).2.1
                rw [List.getLast?_eq_some_getLast hne] at hgl
                exact Option.some.inj hgl
              have hsplit : visited.reverse.dropLast ++ [cur, w] = visited.reverse ++ [w] := by
                rw [show ([cur, w] : List V) = [cur] ++ [w] from rfl, ← List.append_assoc,
                  ← hlast, List.dropLast_append_getLast hne]
              rw [hsplit] at happ
              simpa [List.reverse_cons] using happ
            cases hrec : findCycleAux G s rem w (w :: visited) with
            | mk res₁ st₁ =>
              rw [hrec] at h
              cases res₁ with
              | some c₁ =>
                simp only [Option.some.injEq] at h
                subst h
                have h1 := ih w (w :: visited) c₁ (List.nodup_cons.2 ⟨hmem, hnd⟩) hp'
                  (by rw [hrec])
                refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
                have := h1.2.2.2
                simp only [List.length_cons] at this
                omega
              | none =>
                exact ihws (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h
    exact hscan (G.adjOut cur) (fun w hw => (G.mem_adjOut_iff cur w).1 hw) hres

/-- **Soundness of Algorithm 5 (`FindCycle`)**: any returned list is a constrained cycle containing
`s`. -/
theorem findCycle_sound (G : AdjDigraph V) (k : ℕ) (s : V) {c : List V}
    (h : (findCycle G k s).1 = some c) :
    IsConstrainedCycle G.toDigraph k c ∧ s ∈ c := by
  unfold findCycle at h
  by_cases hk : k < 3
  · rw [ite_eq_left hk] at h
    cases h
  · rw [ite_eq_right hk] at h
    have hres := findCycleAux_sound G s (k - 1) s [s] c (List.nodup_singleton s)
      (isDirPath_singleton G.toDigraph s) h
    refine ⟨isConstrainedCycle_iff.2 ⟨hres.1, hres.2.2.1, ?_⟩, hres.2.1⟩
    have := hres.2.2.2
    simp only [List.length_singleton] at this
    omega

private theorem findCycleAux_complete (G : AdjDigraph V) (s : V) (rem : ℕ) :
    ∀ (cur : V) (visited tail : List V),
      tail.length ≤ rem →
      (∀ x ∈ tail, x ∉ visited) →
      tail.Nodup →
      (cur :: (tail ++ [s])).IsChain G.toDigraph.Adj →
      3 ≤ visited.length + tail.length →
      (findCycleAux G s rem cur visited).1.isSome = true := by
  induction rem with
  | zero =>
    intro cur visited tail hlen _ _ hch h3
    have hnil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    subst hnil
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    simp only [List.length_nil, Nat.add_zero] at h3
    have hs_mem : s ∈ G.adjOut cur := (G.mem_adjOut_iff cur s).2 hch
    unfold findCycleAux
    have hscan : ∀ (ws : List V), s ∈ ws →
        (findCycleAux.scanZero s visited ws).1.isSome = true := by
      intro ws hws
      induction ws with
      | nil => simp at hws
      | cons w ws ih =>
        unfold findCycleAux.scanZero
        by_cases hcond : w = s ∧ 3 ≤ visited.length
        · rw [ite_eq_left hcond]; rfl
        · rw [ite_eq_right hcond]
          rcases List.mem_cons.1 hws with rfl | htail
          · exact (hcond ⟨rfl, h3⟩).elim
          · exact ih htail
    exact hscan (G.adjOut cur) hs_mem
  | succ rem ih =>
    intro cur visited tail hlen hdisj hnd hch h3
    unfold findCycleAux
    cases tail with
    | nil =>
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
      simp only [List.length_nil, Nat.add_zero] at h3
      have hs_mem : s ∈ G.adjOut cur := (G.mem_adjOut_iff cur s).2 hch
      have hscan : ∀ (ws : List V), s ∈ ws →
          (findCycleAux.scanSucc G s rem visited ws).1.isSome = true := by
        intro ws hws
        induction ws with
        | nil => simp at hws
        | cons w ws ihws =>
          unfold findCycleAux.scanSucc
          by_cases hcond : w = s ∧ 3 ≤ visited.length
          · rw [ite_eq_left hcond]; rfl
          · rw [ite_eq_right hcond]
            by_cases hmem : w ∈ visited
            · rw [ite_eq_left hmem]
              rcases List.mem_cons.1 hws with rfl | htail
              · exact (hcond ⟨rfl, h3⟩).elim
              · exact ihws htail
            · rw [ite_eq_right hmem]
              cases hrec : findCycleAux G s rem w (w :: visited) with
              | mk res₁ st₁ =>
                cases res₁ with
                | some _ => rfl
                | none =>
                  rcases List.mem_cons.1 hws with rfl | htail
                  · exact (hcond ⟨rfl, h3⟩).elim
                  · exact ihws htail
      exact hscan (G.adjOut cur) hs_mem
    | cons nxt rest =>
      simp only [List.length_cons] at hlen h3
      have hnxt_adj : G.toDigraph.Adj cur nxt :=
        List.isChain_iff_getElem.1 hch 0 (by simp)
      have hnxt_mem : nxt ∈ G.adjOut cur := (G.mem_adjOut_iff cur nxt).2 hnxt_adj
      have hnxt_not : nxt ∉ visited := hdisj nxt (List.mem_cons_self ..)
      have hrest_nd : rest.Nodup := (List.nodup_cons.1 hnd).2
      have hnxt_not_rest : nxt ∉ rest := (List.nodup_cons.1 hnd).1
      have hrest_disj : ∀ x ∈ rest, x ∉ nxt :: visited := by
        intro x hx hmem
        rcases List.mem_cons.1 hmem with rfl | hxv
        · exact hnxt_not_rest hx
        · exact hdisj x (List.mem_cons_of_mem _ hx) hxv
      have hch_rest : (nxt :: (rest ++ [s])).IsChain G.toDigraph.Adj := by
        have := hch.tail
        simpa using this
      have hrec_some : (findCycleAux G s rem nxt (nxt :: visited)).1.isSome = true :=
        ih nxt (nxt :: visited) rest (by omega) hrest_disj hrest_nd hch_rest
          (by simp only [List.length_cons]; omega)
      have hscan : ∀ (ws : List V), nxt ∈ ws →
          (findCycleAux.scanSucc G s rem visited ws).1.isSome = true := by
        intro ws hws
        induction ws with
        | nil => simp at hws
        | cons w ws ihws =>
          unfold findCycleAux.scanSucc
          by_cases hcond : w = s ∧ 3 ≤ visited.length
          · rw [ite_eq_left hcond]; rfl
          · rw [ite_eq_right hcond]
            by_cases hmem : w ∈ visited
            · rw [ite_eq_left hmem]
              rcases List.mem_cons.1 hws with rfl | htail
              · exact (hnxt_not hmem).elim
              · exact ihws htail
            · rw [ite_eq_right hmem]
              rcases List.mem_cons.1 hws with hwn | htail
              · rw [hwn] at hrec_some
                cases hrec : findCycleAux G s rem w (w :: visited) with
                | mk res₁ st₁ =>
                  rw [hrec] at hrec_some
                  cases res₁ with
                  | some _ => rfl
                  | none => simp at hrec_some
              · cases hrec : findCycleAux G s rem w (w :: visited) with
                | mk res₁ st₁ =>
                  cases res₁ with
                  | some _ => rfl
                  | none => exact ihws htail
      exact hscan (G.adjOut cur) hnxt_mem

/-- **Completeness of Algorithm 5 (`FindCycle`)**: if `G` contains any constrained cycle through
`s`, then `findCycle G k s` returns `some c` for some constrained cycle `c` through `s`. -/
theorem findCycle_complete (G : AdjDigraph V) (k : ℕ) (s : V)
    (hex : ∃ c, IsConstrainedCycle G.toDigraph k c ∧ s ∈ c) :
    (findCycle G k s).1.isSome = true := by
  obtain ⟨c, hcK, hs⟩ := hex
  obtain ⟨hc, h3, hk⟩ := isConstrainedCycle_iff.1 hcK
  have hk3 : ¬ k < 3 := by omega
  unfold findCycle
  rw [ite_eq_right hk3]
  obtain ⟨tail, hnd, hlen, hch, _⟩ := exists_simpleCycle_head_eq hc hs
  simp only [List.length_cons] at hlen
  obtain ⟨hs_not, htail_nd⟩ := List.nodup_cons.1 hnd
  refine findCycleAux_complete G s (k - 1) s [s] tail (by omega) ?_ htail_nd hch (by simp; omega)
  intro x hx hmem
  simp only [List.mem_singleton] at hmem
  exact hs_not (hmem ▸ hx)

/-- Exact worst-case step bound for Algorithm 5 (`FindCycle`, `main.tex:1163`):
at most `(rem + 1) * n ^ (rem + 1)` edge inspections (hence `≤ k * n ^ k = O(n^k)`). -/
theorem findCycleAux_steps_le [Fintype V] (G : AdjDigraph V) (s : V) (rem : ℕ)
    (hn : 1 ≤ Fintype.card V) :
    ∀ (cur : V) (visited : List V),
      (findCycleAux G s rem cur visited).2 ≤ (rem + 1) * Fintype.card V ^ (rem + 1) := by
  let n := Fintype.card V
  induction rem with
  | zero =>
    intro cur visited
    unfold findCycleAux
    have hscan : ∀ ws : List V, (findCycleAux.scanZero s visited ws).2 ≤ ws.length := by
      intro ws
      induction ws with
      | nil => simp [findCycleAux.scanZero]
      | cons w ws ih =>
        unfold findCycleAux.scanZero
        by_cases hcond : w = s ∧ 3 ≤ visited.length
        · rw [ite_eq_left hcond]; simp
        · rw [ite_eq_right hcond]; simp only [List.length_cons]; omega
    exact (hscan (G.adjOut cur)).trans (by simpa [n] using G.length_adjOut_le_card cur)
  | succ rem ih =>
    intro cur visited
    unfold findCycleAux
    have hscan : ∀ ws : List V,
        (findCycleAux.scanSucc G s rem visited ws).2 ≤
          ws.length * ((rem + 1) * n ^ (rem + 1) + 1) := by
      intro ws
      induction ws with
      | nil => simp [findCycleAux.scanSucc]
      | cons w ws ihws =>
        unfold findCycleAux.scanSucc
        by_cases hcond : w = s ∧ 3 ≤ visited.length
        · rw [ite_eq_left hcond]
          simp only [List.length_cons]
          nlinarith [Nat.one_le_pow (rem + 1) n hn]
        · rw [ite_eq_right hcond]
          by_cases hmem : w ∈ visited
          · rw [ite_eq_left hmem]
            simp only [List.length_cons]
            nlinarith [Nat.zero_le ((rem + 1) * n ^ (rem + 1))]
          · rw [ite_eq_right hmem]
            have hsub := ih w (w :: visited)
            cases hrec : findCycleAux G s rem w (w :: visited) with
            | mk res₁ st₁ =>
              rw [hrec] at hsub
              cases res₁ with
              | some _ =>
                simp only [List.length_cons]
                nlinarith
              | none =>
                simp only [List.length_cons]
                nlinarith
    have hdeg : (G.adjOut cur).length ≤ n := G.length_adjOut_le_card cur
    have hpow : 1 ≤ n ^ (rem + 1) := Nat.one_le_pow (rem + 1) n hn
    calc (findCycleAux.scanSucc G s rem visited (G.adjOut cur)).2
        ≤ (G.adjOut cur).length * ((rem + 1) * n ^ (rem + 1) + 1) := hscan (G.adjOut cur)
      _ ≤ n * ((rem + 1) * n ^ (rem + 1) + n ^ (rem + 1)) :=
          Nat.mul_le_mul hdeg (Nat.add_le_add_left hpow _)
      _ = (rem + 2) * n ^ (rem + 2) := by
          rw [pow_succ']
          ring

/-- **Worst-case `O(n^k)` time bound for Algorithm 5 (`FindCycle`, `main.tex:1163`)**. -/
theorem findCycle_steps_le [Fintype V] (G : AdjDigraph V) (k : ℕ) (s : V)
    (hn : 1 ≤ Fintype.card V) :
    (findCycle G k s).2 ≤ k * Fintype.card V ^ k := by
  unfold findCycle
  split_ifs with hk
  · exact Nat.zero_le _
  · have hk1 : k - 1 + 1 = k := by omega
    simpa [hk1] using findCycleAux_steps_le G s (k - 1) hn s [s]

end FindCycle

/-! ### Algorithm 6 (`alg:findCoverNode`) and Algorithm 4 (`alg:adp`, `Bottom-Up` / `BUR`) -/

section BottomUp

variable {V : Type u}

/-- **Algorithm 6 (`FindCoverNode`, `main.tex:1115-1143`)**: selects a vertex on the nonempty
cycle `c` maximizing hit count `H`. -/
def findCoverNode (H : V → ℕ) : (c : List V) → c ≠ [] → V
  | [v], _ => v
  | v :: w :: ws, _ =>
    let best := findCoverNode H (w :: ws) (List.cons_ne_nil w ws)
    if H best > H v then best else v

theorem findCoverNode_mem (H : V → ℕ) : ∀ (c : List V) (hc : c ≠ []),
    findCoverNode H c hc ∈ c
  | [], hc => (hc rfl).elim
  | [v], _ => List.mem_singleton_self v
  | v :: w :: ws, _ => by
    unfold findCoverNode
    dsimp only
    split_ifs
    · exact List.mem_cons_of_mem v (findCoverNode_mem H (w :: ws) (List.cons_ne_nil w ws))
    · exact List.mem_cons_self ..

theorem findCoverNode_max (H : V → ℕ) : ∀ (c : List V) (hc : c ≠ []) (x : V),
    x ∈ c → H x ≤ H (findCoverNode H c hc)
  | [], hc, _, _ => (hc rfl).elim
  | [v], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    rfl
  | v :: w :: ws, _, x, hx => by
    unfold findCoverNode
    dsimp only
    have ih := findCoverNode_max H (w :: ws) (List.cons_ne_nil w ws)
    split_ifs with hgt
    · rcases List.mem_cons.1 hx with rfl | htail
      · omega
      · exact ih x htail
    · rcases List.mem_cons.1 hx with rfl | htail
      · exact le_rfl
      · exact (ih x htail).trans (by omega)

variable [DecidableEq V]

/-- Increment hit count `H` by `1` for every vertex on `c` (`main.tex:1012-1016`). -/
def updateHitTimes (H : V → ℕ) (c : List V) : V → ℕ :=
  fun v => if v ∈ c then H v + 1 else H v

/-- Inner while-loop of Algorithm 4 (`Bottom-Up`, `main.tex:1008-1028`) for a single vertex `v`,
bounded by `fuel` iterations (set to `|V \ R|`). -/
def bottomUpVertex (G : AdjDigraph V) (k : ℕ) (v : V) :
    ℕ → Finset V → (V → ℕ) → Finset V × (V → ℕ) × ℕ
  | 0, R, H => (R, H, 0)
  | fuel + 1, R, H =>
    let (res, st₁) := findCycle (G.deleteVerts R) k v
    match res with
    | none => (R, H, st₁)
    | some c =>
      if hc : c = [] then
        (R, H, st₁)
      else
        let H' := updateHitTimes H c
        let u := findCoverNode H' c hc
        let (R', H'', st₂) := bottomUpVertex G k v fuel (insert u R) H'
        (R', H'', st₁ + st₂)

private def bottomUpStep [Fintype V] (G : AdjDigraph V) (k : ℕ)
    (acc : Finset V × (V → ℕ) × ℕ) (v : V) : Finset V × (V → ℕ) × ℕ :=
  let (R, H, st) := acc
  let (R', H', st') := bottomUpVertex G k v (Fintype.card V - R.card + 1) R H
  (R', H', st + st')

/-- **Algorithm 4 (`Bottom-Up`, `main.tex:984-1031`)**: iterates over `verts`, repeatedly finding
constrained cycles through each vertex, updating hit counts, and inserting the highest-hit vertex
into the cover `R`. Returns `(R, finalHitTimes, totalSteps)`. -/
def bottomUp [Fintype V] (G : AdjDigraph V) (k : ℕ) (verts : List V) :
    Finset V × (V → ℕ) × ℕ :=
  verts.foldl (bottomUpStep G k) (∅, fun _ => 0, 0)

private theorem bottomUpVertex_spec [Fintype V] (G : AdjDigraph V) (k : ℕ) (v : V) :
    ∀ (fuel : ℕ) (R : Finset V) (H : V → ℕ),
      Fintype.card V - R.card < fuel →
      let res := bottomUpVertex G k v fuel R H
      R ⊆ res.1 ∧
        (∀ c, IsConstrainedCycle (G.deleteVerts res.1).toDigraph k c → v ∉ c) ∧
        res.2.2 ≤ ((res.1.card - R.card) + 1) * (k * Fintype.card V ^ k) := by
  intro fuel
  induction fuel with
  | zero => intro R H h; omega
  | succ fuel ih =>
    intro R H hfuel
    unfold bottomUpVertex
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    have hst1 : (findCycle (G.deleteVerts R) k v).2 ≤ k * Fintype.card V ^ k :=
      findCycle_steps_le (G.deleteVerts R) k v hn
    cases hfc : findCycle (G.deleteVerts R) k v with
    | mk res st₁ =>
      rw [hfc] at hst1
      cases res with
      | none =>
        refine ⟨Finset.Subset.refl R, ?_, by simpa using hst1⟩
        intro c hc hvc
        have hcomp := findCycle_complete (G.deleteVerts R) k v ⟨c, hc, hvc⟩
        rw [hfc] at hcomp
        simp at hcomp
      | some c =>
        have hsound := findCycle_sound (G.deleteVerts R) k v (by rw [hfc])
        have hcne : c ≠ [] := hsound.1.isSimpleCycle.ne_nil
        simp only [hcne, ↓reduceDIte]
        let H' := updateHitTimes H c
        let u := findCoverNode H' c hcne
        have hu_mem : u ∈ c := findCoverNode_mem H' c hcne
        have hu_not_R : u ∉ R := by
          have hc' := isConstrainedCycle_deleteVerts_iff.1 hsound.1
          exact hc'.2 u hu_mem
        have hcard_ins : (insert u R).card = R.card + 1 := Finset.card_insert_of_notMem hu_not_R
        have hcard_le : (insert u R).card ≤ Fintype.card V := Finset.card_le_univ _
        have hfuel' : Fintype.card V - (insert u R).card < fuel := by omega
        have hih := ih (insert u R) H' hfuel'
        have hsub : R ⊆ (bottomUpVertex G k v fuel (insert u R) H').1 :=
          (Finset.subset_insert u R).trans hih.1
        have hcard_mono : (insert u R).card ≤ (bottomUpVertex G k v fuel (insert u R) H').1.card :=
          Finset.card_le_card hih.1
        refine ⟨hsub, hih.2.1, ?_⟩
        have hsteps_ih := hih.2.2
        have hdiff : (bottomUpVertex G k v fuel (insert u R) H').1.card - R.card =
            ((bottomUpVertex G k v fuel (insert u R) H').1.card - (insert u R).card) + 1 := by
          omega
        change st₁ + (bottomUpVertex G k v fuel (insert u R) H').2.2 ≤
          ((bottomUpVertex G k v fuel (insert u R) H').1.card - R.card + 1) *
            (k * Fintype.card V ^ k)
        rw [hdiff]
        nlinarith

/-- **Correctness of Algorithm 4 (`Bottom-Up`, `main.tex:1146-1160`)**: when `verts` enumerates all
vertices of `G`, `bottomUp G k verts` returns a valid hop-constrained cycle cover of `G`. -/
theorem bottomUp_isCover [Fintype V] (G : AdjDigraph V) (k : ℕ) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    IsHopConstrainedCycleCover G.toDigraph k ((bottomUp G k verts).1 : Set V) := by
  have hfold : ∀ (l : List V) (R₀ : Finset V) (H₀ : V → ℕ) (st₀ : ℕ),
      (∀ v, v ∉ l → ∀ c, IsConstrainedCycle (G.deleteVerts R₀).toDigraph k c → v ∉ c) →
      let res := l.foldl (bottomUpStep G k) (R₀, H₀, st₀)
      R₀ ⊆ res.1 ∧
        ∀ v, ∀ c, IsConstrainedCycle (G.deleteVerts res.1).toDigraph k c → v ∉ c := by
    intro l
    induction l with
    | nil =>
      intro R₀ H₀ st₀ hinv
      exact ⟨Finset.Subset.refl R₀, fun v c hc => hinv v (by simp) c hc⟩
    | cons a l ih =>
      intro R₀ H₀ st₀ hinv
      simp only [List.foldl_cons, bottomUpStep]
      have hspec := bottomUpVertex_spec G k a (Fintype.card V - R₀.card + 1) R₀ H₀ (by omega)
      set step := bottomUpVertex G k a (Fintype.card V - R₀.card + 1) R₀ H₀
      have hinv' : ∀ v, v ∉ l →
          ∀ c, IsConstrainedCycle (G.deleteVerts step.1).toDigraph k c → v ∉ c := by
        intro v hvl c hc
        by_cases hva : v = a
        · exact hva ▸ hspec.2.1 c hc
        · have hc₀ : IsConstrainedCycle (G.deleteVerts R₀).toDigraph k c := by
            obtain ⟨hcG, hdisj⟩ := isConstrainedCycle_deleteVerts_iff.1 hc
            exact isConstrainedCycle_deleteVerts_iff.2
              ⟨hcG, fun x hx hxR₀ => hdisj x hx (hspec.1 hxR₀)⟩
          exact hinv v (by simp [hva, hvl]) c hc₀
      have htail := ih step.1 step.2.1 (st₀ + step.2.2) hinv'
      exact ⟨hspec.1.trans htail.1, htail.2⟩
  have hmain := hfold verts ∅ (fun _ => 0) 0 (fun v hnv => (hnv (hverts v)).elim)
  rw [isHopConstrainedCycleCover_iff_no_constrainedCycle]
  intro c hc
  obtain ⟨v, hvc⟩ := List.exists_mem_of_ne_nil c hc.isSimpleCycle.ne_nil
  exact hmain.2 v c hc hvc

/-! ### Algorithm 7 (`alg:minimal`, `FindMinimalCover`) and Theorem 4 (`theorem:min`) -/

private def findMinimalCoverStep (G : AdjDigraph V) (k : ℕ)
    (acc : Finset V × ℕ) (v : V) : Finset V × ℕ :=
  let (R, st) := acc
  if v ∈ R then
    let (res, st') := findCycle (G.deleteVerts (R.erase v)) k v
    match res with
    | none => (R.erase v, st + st')
    | some _ => (R, st + st')
  else
    (R, st)

/-- **Algorithm 7 (`FindMinimalCover`, `main.tex:1174-1206`)**: iterates over `order`, removing
each `v ∈ R` whenever `G - (R \ {v})` has no constrained cycle containing `v`. Returns
`(minimalCover, totalSteps)`. -/
def findMinimalCover (G : AdjDigraph V) (k : ℕ) (R₀ : Finset V) (order : List V) :
    Finset V × ℕ :=
  order.foldl (findMinimalCoverStep G k) (R₀, 0)

/-- **Theorem 4 (`theorem:min`, `main.tex:1213-1222`)**: given any feasible hop-constrained cycle
cover `R₀` and an ordering covering `R₀`, Algorithm 7 (`FindMinimalCover`) returns a subset
`R ⊆ R₀` that is both a **feasible** and **minimal** hop-constrained cycle cover of `G`, using at
most `order.length * (k * n ^ k)` edge inspections (`O(n^{k+1})`). -/
theorem findMinimalCover_isMinimalCover [Fintype V] (G : AdjDigraph V) (k : ℕ)
    {R₀ : Finset V} (hcov₀ : IsHopConstrainedCycleCover G.toDigraph k (R₀ : Set V))
    (order : List V) (horder : ∀ v ∈ R₀, v ∈ order) :
    let res := findMinimalCover G k R₀ order
    res.1 ⊆ R₀ ∧
      IsMinimalCycleCover G.toDigraph k (res.1 : Set V) ∧
      res.2 ≤ order.length * (k * Fintype.card V ^ k) := by
  have hfold : ∀ (l : List V) (R : Finset V) (st : ℕ),
      IsHopConstrainedCycleCover G.toDigraph k (R : Set V) →
      (∀ v ∈ R, v ∉ l → ∃ c, IsConstrainedCycle G.toDigraph k c ∧ v ∈ c ∧
        ∀ x ∈ c, x ∈ R → x = v) →
      let res := l.foldl (findMinimalCoverStep G k) (R, st)
      res.1 ⊆ R ∧
        IsHopConstrainedCycleCover G.toDigraph k (res.1 : Set V) ∧
        (∀ v ∈ res.1, ∃ c, IsConstrainedCycle G.toDigraph k c ∧ v ∈ c ∧
          ∀ x ∈ c, x ∈ res.1 → x = v) ∧
        res.2 ≤ st + l.length * (k * Fintype.card V ^ k) := by
    intro l
    induction l with
    | nil =>
      intro R st hcov hwit
      exact ⟨Finset.Subset.refl R, hcov, fun v hv => hwit v hv (by simp), by simp⟩
    | cons a l ih =>
      intro R st hcov hwit
      simp only [List.foldl_cons, findMinimalCoverStep]
      have hcard_pos : ∀ (v : V), 1 ≤ Fintype.card V := fun v => Fintype.card_pos_iff.2 ⟨v⟩
      by_cases haR : a ∈ R
      · simp only [haR, ↓reduceIte]
        have hst' : (findCycle (G.deleteVerts (R.erase a)) k a).2 ≤ k * Fintype.card V ^ k :=
          findCycle_steps_le (G.deleteVerts (R.erase a)) k a (hcard_pos a)
        cases hfc : findCycle (G.deleteVerts (R.erase a)) k a with
        | mk res st' =>
          rw [hfc] at hst'
          cases res with
          | none =>
            have hcov' :
                IsHopConstrainedCycleCover G.toDigraph k ((R.erase a : Finset V) : Set V) := by
              rw [isHopConstrainedCycleCover_iff_no_constrainedCycle]
              intro c hc
              obtain ⟨hcG, hdisj⟩ := isConstrainedCycle_deleteVerts_iff.1 hc
              by_cases hac : a ∈ c
              · have hcomp := findCycle_complete (G.deleteVerts (R.erase a)) k a ⟨c, hc, hac⟩
                rw [hfc] at hcomp
                simp at hcomp
              · obtain ⟨v, hvc, hvR⟩ := (isHopConstrainedCycleCover_iff.1 hcov) c hcG
                have hva : v ≠ a := fun h => hac (h ▸ hvc)
                exact hdisj v hvc (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hva, hvR⟩))
            have hwit' : ∀ v ∈ R.erase a, v ∉ l →
                ∃ c, IsConstrainedCycle G.toDigraph k c ∧ v ∈ c ∧
                  ∀ x ∈ c, x ∈ R.erase a → x = v := by
              intro v hv hvl
              obtain ⟨hva, hvR⟩ := Finset.mem_erase.1 hv
              obtain ⟨c, hc, hvc, huniq⟩ := hwit v hvR (by simp [hva, hvl])
              exact ⟨c, hc, hvc, fun x hx hxR => huniq x hx (Finset.erase_subset a R hxR)⟩
            have htail := ih (R.erase a) (st + st') hcov' hwit'
            refine ⟨htail.1.trans (Finset.erase_subset a R), htail.2.1, htail.2.2.1, ?_⟩
            have hlen : (a :: l).length = l.length + 1 := rfl
            rw [hlen]
            nlinarith [htail.2.2.2]
          | some cw =>
            have hsound := findCycle_sound (G.deleteVerts (R.erase a)) k a (by rw [hfc])
            obtain ⟨hcwG, hcw_disj⟩ := isConstrainedCycle_deleteVerts_iff.1 hsound.1
            have hwit' : ∀ v ∈ R, v ∉ l →
                ∃ c, IsConstrainedCycle G.toDigraph k c ∧ v ∈ c ∧
                  ∀ x ∈ c, x ∈ R → x = v := by
              intro v hvR hvl
              by_cases hva : v = a
              · subst hva
                refine ⟨cw, hcwG, hsound.2, fun x hxc hxR => ?_⟩
                by_contra hne
                exact hcw_disj x hxc (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hxR⟩))
              · exact hwit v hvR (by simp [hva, hvl])
            have htail := ih R (st + st') hcov hwit'
            refine ⟨htail.1, htail.2.1, htail.2.2.1, ?_⟩
            have hlen : (a :: l).length = l.length + 1 := rfl
            rw [hlen]
            nlinarith [htail.2.2.2]
      · simp only [haR, ↓reduceIte]
        have hwit' : ∀ v ∈ R, v ∉ l →
            ∃ c, IsConstrainedCycle G.toDigraph k c ∧ v ∈ c ∧
              ∀ x ∈ c, x ∈ R → x = v := by
          intro v hvR hvl
          have hva : v ≠ a := fun h => haR (h ▸ hvR)
          exact hwit v hvR (by simp [hva, hvl])
        have htail := ih R st hcov hwit'
        refine ⟨htail.1, htail.2.1, htail.2.2.1, ?_⟩
        have hlen : (a :: l).length = l.length + 1 := rfl
        rw [hlen]
        have h0 : 0 ≤ k * Fintype.card V ^ k := Nat.zero_le _
        nlinarith [htail.2.2.2]
  have hmain := hfold order R₀ 0 hcov₀ (fun v hv hno => (hno (horder v hv)).elim)
  refine ⟨hmain.1, isMinimalCycleCover_iff.2 ⟨hmain.2.1, ?_⟩,
    by simpa [findMinimalCover] using hmain.2.2.2⟩
  intro v hv hrem
  have hvF : v ∈ (findMinimalCover G k R₀ order).1 := Finset.mem_coe.1 hv
  obtain ⟨c, hc, hvc, huniq⟩ := hmain.2.2.1 v hvF
  obtain ⟨x, hxc, hxrem⟩ := (isHopConstrainedCycleCover_iff.1 hrem) c hc
  obtain ⟨hxR, hxv⟩ := Set.mem_sdiff_singleton.1 hxrem
  exact hxv (huniq x hxc (Finset.mem_coe.1 hxR))

/-- **Combined `BUR+` correctness (`bottomUp` + `findMinimalCover`, `main.tex:1213-1222`)**:
running Algorithm 4 followed by Algorithm 7 produces a feasible and minimal hop-constrained cycle
cover of `G`. -/
theorem bottomUpMinimal_isMinimalCover [Fintype V] (G : AdjDigraph V) (k : ℕ) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    let R₁ := (bottomUp G k verts).1
    IsMinimalCycleCover G.toDigraph k ((findMinimalCover G k R₁ verts).1 : Set V) :=
  (findMinimalCover_isMinimalCover G k (bottomUp_isCover G k verts hverts) verts
    (fun v _ => hverts v)).2.1

end BottomUp

end Papers.arxiv_2209_05909
