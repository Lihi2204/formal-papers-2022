module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.DFS
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Tree-Bipartite Decomposition Engine (Algorithm & Time Complexity)

This module defines the computable, unit-cost `TimeM ℕ` algorithm `buildTBD` implementing
Lemma 1 of `arXiv:2202.13727`, together with its subtree-collection subroutine `collectSubtree`,
exact functional characterization of `collectSubtree`, and linear `O(n + m)` time bound.

## Main definitions

* `TBDComp`: a component `(verts, isIOC, iocRoot)` emitted by `buildTBD`.
* `TBDState`: working state `(removed, maxOdd, maxEven, compsRev)` during the bottom-up pass.
* `collectSubtree`: amortized `O(|component|)`-time subtree collector using DFS child lists.
* `buildTBD`: linear-time algorithm constructing a tree-bipartite decomposition of a connected
  graph on `Fin n`.

## Main results

* `collectSubtree_spec`: exact vertex characterization (collects all unremoved DFS descendants of
  `root` under downward-closed `removed`), `Nodup`, downward-closure preservation, and potential
  time bound.
* `buildTBD_time_le`: `(buildTBD A.adj).time ≤ 17 * adjListSize A.adj + 85 * n + 35`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

/-- Maximum of two `Option ℕ` depth values (`none` acts as `-∞`). -/
def maxOpt (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (max x y)

/-- A component produced by the linear-time tree-bipartite decomposition algorithm. -/
structure TBDComp (n : ℕ) where
  /-- Nonempty duplicate-free list of vertices in the component. -/
  verts : List (Fin n)
  /-- `true` iff this component was peeled as an IOC tree. -/
  isIOC : Bool
  /-- For an IOC tree, the DFS-parent vertex `r` witnessing the odd cycle; `none` otherwise. -/
  iocRoot : Option (Fin n)

/-- Working state of the bottom-up `preorder` pass of `buildTBD`. -/
structure TBDState (n : ℕ) where
  /-- Whether vertex `v` has already been assigned to an emitted component. -/
  removed : Vector Bool n
  /-- Maximum ancestor depth reachable by a same-parity back-edge from `v`'s surviving subtree. -/
  maxOdd : Vector (Option ℕ) n
  /-- Maximum ancestor depth reachable by an opposite-parity back-edge from `v`'s surviving
  subtree. -/
  maxEven : Vector (Option ℕ) n
  /-- Emitted components accumulated in reverse order. -/
  compsRev : List (TBDComp n)

/-- One stack step of `collectSubtree`: explores unremoved children in `children`, marking them
removed and prepending them to `acc`. -/
def collectStep {n : ℕ} (children : Vector (List (Fin n)) n)
    (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n))) :
    TimeM ℕ (Vector Bool n × List (Fin n) × List (Fin n × List (Fin n))) :=
  match stk with
  | [] => do
    TimeM.tick 1
    pure (rem, acc, [])
  | (_, []) :: rest => do
    TimeM.tick 1
    pure (rem, acc, rest)
  | (u, c :: cs) :: rest => do
    let rc ← vget rem c
    if rc then
      pure (rem, acc, (u, cs) :: rest)
    else
      let rem1 ← vset rem c true
      let chC ← vget children c
      pure (rem1, c :: acc, (c, chC) :: (u, cs) :: rest)

/-- Fuel-bounded drain loop for `collectStep`. -/
def collectDrain {n : ℕ} (children : Vector (List (Fin n)) n) :
    ℕ → Vector Bool n → List (Fin n) → List (Fin n × List (Fin n)) →
    TimeM ℕ (Vector Bool n × List (Fin n) × List (Fin n × List (Fin n)))
  | 0, rem, acc, stk => do
    TimeM.tick 1
    pure (rem, acc, stk)
  | _ + 1, rem, acc, [] => do
    TimeM.tick 1
    pure (rem, acc, [])
  | fuel + 1, rem, acc, p :: rest => do
    TimeM.tick 1
    let (rem', acc', stk') ← collectStep children rem acc (p :: rest)
    collectDrain children fuel rem' acc' stk'

/-- Collects the entire surviving subtree rooted at `root` (assuming `rem[root] = false`),
marking every collected vertex removed in amortized `O(|collected|)` ticks. -/
def collectSubtree {n : ℕ} (children : Vector (List (Fin n)) n) (fuel : ℕ)
    (rem : Vector Bool n) (root : Fin n) : TimeM ℕ (Vector Bool n × List (Fin n)) := do
  let rem1 ← vset rem root true
  let chR ← vget children root
  let (rem2, acc, _) ← collectDrain children fuel rem1 [root] [(root, chR)]
  pure (rem2, acc)

/-- Potential function governing amortized linear time of `collectSubtree`. -/
def remPot {n : ℕ} (children : Vector (List (Fin n)) n) (rem : Vector Bool n)
    (stk : List (Fin n × List (Fin n))) : ℕ :=
  (∑ v : Fin n, if rem[v] then 0 else 2 + (children[v]).length) +
    (stk.map fun p => p.2.length + 1).sum

private theorem sum_unrem_set_true {n : ℕ} (children : Vector (List (Fin n)) n)
    (rem : Vector Bool n) (w : Fin n) (hw : rem[w] = false) :
    (∑ v : Fin n, if (rem.set w true)[v] then 0 else 2 + (children[v]).length) +
        (2 + (children[w]).length) =
      ∑ v : Fin n, if rem[v] then 0 else 2 + (children[v]).length := by
  have h1 : ∀ v : Fin n,
      (if (rem.set w true)[v] then 0 else 2 + (children[v]).length) +
        (if v = w then 2 + (children[w]).length else 0) =
      if rem[v] then 0 else 2 + (children[v]).length := by
    intro v
    by_cases hvw : v = w
    · subst hvw; simp [hw]
    · simp [hvw, vec_get_set_ne _ hvw]
  calc (∑ v : Fin n, if (rem.set w true)[v] then 0 else 2 + (children[v]).length) +
        (2 + (children[w]).length)
      = (∑ v : Fin n, if (rem.set w true)[v] then 0 else 2 + (children[v]).length) +
          ∑ v : Fin n, (if v = w then 2 + (children[w]).length else 0) := by simp
    _ = ∑ v : Fin n, ((if (rem.set w true)[v] then 0 else 2 + (children[v]).length) +
          if v = w then 2 + (children[w]).length else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ v : Fin n, if rem[v] then 0 else 2 + (children[v]).length :=
          Finset.sum_congr rfl fun v _ => h1 v

private theorem collectStep_time_le {n : ℕ} (children : Vector (List (Fin n)) n)
    (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n))) :
    (collectStep children rem acc stk).time ≤ 3 := by
  cases stk with
  | nil => simp [collectStep]
  | cons p rest =>
    rcases p with ⟨u, cs⟩
    cases cs with
    | nil => simp [collectStep]
    | cons c cs' =>
      simp only [collectStep, vget_bind]
      cases rem[c] <;> simp

private theorem collectStep_pot_lt {n : ℕ} (children : Vector (List (Fin n)) n)
    (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n)))
    (hne : stk ≠ []) :
    let res := (collectStep children rem acc stk).ret
    remPot children res.1 res.2.2 + 1 ≤ remPot children rem stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases p with ⟨u, cs⟩
    cases cs with
    | nil => simp [collectStep, remPot]
    | cons c cs' =>
      cases hrc : rem[c]
      · simp only [collectStep, vget_bind, vset_ret, TimeM.ret_bind, TimeM.ret_pure, hrc,
        Bool.false_eq_true, ↓reduceIte, remPot, List.map_cons, List.sum_cons, List.length_cons]
        have hsum := sum_unrem_set_true children rem c hrc
        omega
      · simp [collectStep, hrc, remPot]

private theorem collectDrain_time_and_empty {n : ℕ} (children : Vector (List (Fin n)) n) :
    ∀ (fuel : ℕ) (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n))),
      remPot children rem stk ≤ fuel →
      (collectDrain children fuel rem acc stk).ret.2.2 = [] ∧
      (collectDrain children fuel rem acc stk).time +
          4 * remPot children (collectDrain children fuel rem acc stk).ret.1 [] ≤
        4 * remPot children rem stk + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem acc stk hle
    cases stk with
    | nil => simp [collectDrain]; omega
    | cons p rest => simp [remPot] at hle
  | succ fuel ih =>
    intro rem acc stk hle
    cases stk with
    | nil => simp [collectDrain]; omega
    | cons p rest =>
      have hne : p :: rest ≠ [] := List.cons_ne_nil p rest
      have hpot := collectStep_pot_lt children rem acc (p :: rest) hne
      have hst := collectStep_time_le children rem acc (p :: rest)
      rcases hstep : (collectStep children rem acc (p :: rest)).ret with ⟨rem1, acc1, stk1⟩
      dsimp only at hpot
      rw [hstep] at hpot
      dsimp only at hpot
      have hle' : remPot children rem1 stk1 ≤ fuel := by omega
      obtain ⟨hemp, ht⟩ := ih rem1 acc1 stk1 hle'
      refine ⟨?_, ?_⟩
      · simp only [collectDrain, TimeM.ret_bind, hstep]; exact hemp
      · simp only [collectDrain, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, hstep]
        omega

/-- Amortized potential bound for a single call to `collectSubtree`. -/
theorem collectSubtree_time_pot {n : ℕ} (children : Vector (List (Fin n)) n) (fuel : ℕ)
    (rem : Vector Bool n) (root : Fin n) (hroot : rem[root] = false)
    (hfuel : remPot children rem [] ≤ fuel) :
    (collectSubtree children fuel rem root).time +
        4 * remPot children (collectSubtree children fuel rem root).ret.1 [] ≤
      4 * remPot children rem [] := by
  simp only [collectSubtree, vget_bind, vset_ret, vset_time, TimeM.time_bind,
    TimeM.ret_bind, TimeM.time_pure]
  have hpot1 : remPot children (rem.set root true) [(root, children[root])] + 1 =
      remPot children rem [] := by
    simp only [remPot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hsum := sum_unrem_set_true children rem root hroot
    omega
  have hle_fuel : remPot children (rem.set root true) [(root, children[root])] ≤ fuel := by omega
  obtain ⟨_, ht⟩ := collectDrain_time_and_empty children fuel (rem.set root true) [root]
    [(root, children[root])] hle_fuel
  change 1 + (1 + ((collectDrain children fuel (rem.set root true) [root]
    [(root, children[root])]).time + 0)) +
    4 * remPot children (collectDrain children fuel (rem.set root true) [root]
      [(root, children[root])]).ret.1 [] ≤ 4 * remPot children rem []
  omega

/-- Sum of DFS child-list lengths is at most `n`. -/
theorem sum_children_length_le {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) :
    (∑ u : Fin n, (st.children[u]).length) ≤ n := by
  have hlen : ∀ u : Fin n, (st.children[u]).length =
      (Finset.univ.filter fun w : Fin n =>
        st.visited[w] = true ∧ w ≠ st.parent[w] ∧ st.parent[w] = u).card := by
    intro u
    rw [← List.toFinset_card_of_nodup (hinv.children_nodup u)]
    congr 1
    ext w
    rw [List.mem_toFinset, Finset.mem_filter, hinv.mem_children_iff u w]
    simp
  calc (∑ u : Fin n, (st.children[u]).length)
      = ∑ u : Fin n, (Finset.univ.filter fun w : Fin n =>
          st.visited[w] = true ∧ w ≠ st.parent[w] ∧ st.parent[w] = u).card :=
        Finset.sum_congr rfl fun u _ => hlen u
    _ = ((Finset.univ : Finset (Fin n)).biUnion fun u =>
          Finset.univ.filter fun w : Fin n =>
            st.visited[w] = true ∧ w ≠ st.parent[w] ∧ st.parent[w] = u).card := by
        symm
        apply Finset.card_biUnion
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hne (hw1.2.2.symm.trans hw2.2.2)
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

/-- Initial potential `remPot` on a DFS state is at most `3 * n`. -/
theorem remPot_le_three_mul {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (rem : Vector Bool n) :
    remPot st.children rem [] ≤ 3 * n := by
  simp only [remPot, List.map_nil, List.sum_nil, Nat.add_zero]
  calc (∑ v : Fin n, if rem[v] then 0 else 2 + (st.children[v]).length)
      ≤ ∑ v : Fin n, (2 + (st.children[v]).length) :=
        Finset.sum_le_sum fun v _ => by cases rem[v] <;> simp
    _ = 2 * n + ∑ v : Fin n, (st.children[v]).length := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_comm]
    _ ≤ 3 * n := by
        have := sum_children_length_le hinv
        omega

/-- Downward-closure of `rem` with respect to DFS `parent` edges: if an ancestor is removed,
every descendant is also removed. -/
def DownwardClosed {n : ℕ} (parent : Vector (Fin n) n) (rem : Vector Bool n) : Prop :=
  ∀ u v : Fin n, IsAnc parent u v → rem[u] = true → rem[v] = true

private structure CollectInv {n : ℕ} (st : DFSState n) (rem0 : Vector Bool n) (root : Fin n)
    (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n))) : Prop where
  acc_nodup : acc.Nodup
  mem_acc_iff : ∀ v : Fin n, v ∈ acc ↔ rem0[v] = false ∧ rem[v] = true
  rem_mono : ∀ v : Fin n, rem0[v] = true → rem[v] = true
  acc_anc : ∀ v ∈ acc, IsAnc st.parent root v
  stk_in_acc : ∀ p ∈ stk, p.1 ∈ acc
  stk_rem_sub : ∀ p ∈ stk, ∀ c ∈ p.2, c ∈ st.children[p.1]
  stk_rem_seen : ∀ p ∈ stk, ∀ c ∈ st.children[p.1], c ∉ p.2 → rem[c] = true
  closed : ∀ u ∈ acc, u ∉ stk.map Prod.fst → ∀ c ∈ st.children[u], rem[c] = true

private theorem collectStep_preserves_inv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) {rem0 : Vector Bool n} {root : Fin n}
    {rem : Vector Bool n} {acc : List (Fin n)} {stk : List (Fin n × List (Fin n))}
    (hc : CollectInv st rem0 root rem acc stk) :
    let res := (collectStep st.children rem acc stk).ret
    CollectInv st rem0 root res.1 res.2.1 res.2.2 := by
  cases stk with
  | nil => simpa [collectStep] using hc
  | cons p rest =>
    rcases p with ⟨u, cs⟩
    cases cs with
    | nil =>
      have hstep : (collectStep st.children rem acc ((u, []) :: rest)).ret = (rem, acc, rest) := by
        simp [collectStep]
      rw [hstep]; dsimp only
      refine
        { acc_nodup := hc.acc_nodup
          mem_acc_iff := hc.mem_acc_iff
          rem_mono := hc.rem_mono
          acc_anc := hc.acc_anc
          stk_in_acc := fun q hq => hc.stk_in_acc q (List.mem_cons_of_mem _ hq)
          stk_rem_sub := fun q hq => hc.stk_rem_sub q (List.mem_cons_of_mem _ hq)
          stk_rem_seen := fun q hq => hc.stk_rem_seen q (List.mem_cons_of_mem _ hq)
          closed := fun x hx hxnot c hcmem => by
            by_cases hxu : x = u
            · subst hxu
              exact hc.stk_rem_seen (x, []) List.mem_cons_self c hcmem (by simp)
            · exact hc.closed x hx (by simp [hxu, hxnot]) c hcmem }
    | cons c cs' =>
      cases hrc : rem[c]
      · have hstep : (collectStep st.children rem acc ((u, c :: cs') :: rest)).ret =
            (rem.set c true, c :: acc, (c, st.children[c]) :: (u, cs') :: rest) := by
          simp [collectStep, hrc]
        rw [hstep]; dsimp only
        have hc_not_acc : c ∉ acc := fun h => by
          have := ((hc.mem_acc_iff c).mp h).2; rw [hrc] at this; cases this
        have hc_rem0 : rem0[c] = false := by
          cases h0 : rem0[c] with
          | false => rfl
          | true => have := hc.rem_mono c h0; rw [hrc] at this; cases this
        have hu_in_acc : u ∈ acc := hc.stk_in_acc (u, c :: cs') List.mem_cons_self
        have hc_child : c ∈ st.children[u] :=
          hc.stk_rem_sub (u, c :: cs') List.mem_cons_self c List.mem_cons_self
        have hc_par : c ≠ st.parent[c] ∧ st.parent[c] = u :=
          ((hinv.mem_children_iff u c).mp hc_child).2
        have hc_anc : IsAnc st.parent root c :=
          (hc.acc_anc u hu_in_acc).trans (hc_par.2 ▸ IsAnc.of_parent hc_par.1)
        have hrem_iff : ∀ v : Fin n, (rem.set c true)[v] = true ↔ v = c ∨ rem[v] = true := by
          intro v
          by_cases hvc : v = c
          · subst hvc; simp
          · simp [vec_get_set_ne _ hvc, hvc]
        refine
          { acc_nodup := List.nodup_cons.mpr ⟨hc_not_acc, hc.acc_nodup⟩
            mem_acc_iff := fun v => by
              rw [List.mem_cons, hc.mem_acc_iff, hrem_iff]
              by_cases hvc : v = c
              · subst hvc; simp [hc_rem0]
              · simp [hvc]
            rem_mono := fun v hv => (hrem_iff v).mpr (Or.inr (hc.rem_mono v hv))
            acc_anc := fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hc_anc
              · exact hc.acc_anc v hv'
            stk_in_acc := fun q hq => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem c hu_in_acc
              · exact List.mem_cons_of_mem c (hc.stk_in_acc q (List.mem_cons_of_mem _ hr))
            stk_rem_sub := fun q hq x hx => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact hx
              · exact hc.stk_rem_sub (u, c :: cs') List.mem_cons_self x (List.mem_cons_of_mem c hx)
              · exact hc.stk_rem_sub q (List.mem_cons_of_mem _ hr) x hx
            stk_rem_seen := fun q hq x hx hxnot => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact absurd hx hxnot
              · by_cases hxc : x = c
                · exact (hrem_iff x).mpr (Or.inl hxc)
                · exact (hrem_iff x).mpr (Or.inr (hc.stk_rem_seen (u, c :: cs') List.mem_cons_self
                    x hx (by simp [hxc, hxnot])))
              · exact (hrem_iff x).mpr (Or.inr (hc.stk_rem_seen q (List.mem_cons_of_mem _ hr)
                  x hx hxnot))
            closed := fun x hx hxnot y hy => by
              have hxc : x ≠ c := fun h => hxnot (h ▸ List.mem_cons_self)
              have hx' : x ∈ acc := (List.mem_cons.mp hx).resolve_left hxc
              have hxnot' : x ∉ ((u, c :: cs') :: rest).map Prod.fst := fun h =>
                hxnot (List.mem_cons_of_mem c h)
              exact (hrem_iff y).mpr (Or.inr (hc.closed x hx' hxnot' y hy)) }
      · have hstep : (collectStep st.children rem acc ((u, c :: cs') :: rest)).ret =
            (rem, acc, (u, cs') :: rest) := by
          simp [collectStep, hrc]
        rw [hstep]; dsimp only
        refine
          { acc_nodup := hc.acc_nodup
            mem_acc_iff := hc.mem_acc_iff
            rem_mono := hc.rem_mono
            acc_anc := hc.acc_anc
            stk_in_acc := fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hr
              · exact hc.stk_in_acc (u, c :: cs') List.mem_cons_self
              · exact hc.stk_in_acc q (List.mem_cons_of_mem _ hr)
            stk_rem_sub := fun q hq x hx => by
              rcases List.mem_cons.mp hq with rfl | hr
              · exact hc.stk_rem_sub (u, c :: cs') List.mem_cons_self x (List.mem_cons_of_mem c hx)
              · exact hc.stk_rem_sub q (List.mem_cons_of_mem _ hr) x hx
            stk_rem_seen := fun q hq x hx hxnot => by
              rcases List.mem_cons.mp hq with rfl | hr
              · by_cases hxc : x = c
                · exact hxc ▸ hrc
                · exact hc.stk_rem_seen (u, c :: cs') List.mem_cons_self x hx (by simp [hxc, hxnot])
              · exact hc.stk_rem_seen q (List.mem_cons_of_mem _ hr) x hx hxnot
            closed := hc.closed }

private theorem collectDrain_preserves_inv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) {rem0 : Vector Bool n} {root : Fin n} :
    ∀ (fuel : ℕ) (rem : Vector Bool n) (acc : List (Fin n)) (stk : List (Fin n × List (Fin n))),
      CollectInv st rem0 root rem acc stk →
      let res := (collectDrain st.children fuel rem acc stk).ret
      CollectInv st rem0 root res.1 res.2.1 res.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro rem acc stk hc; simpa [collectDrain] using hc
  | succ fuel ih =>
    intro rem acc stk hc
    cases stk with
    | nil => simpa [collectDrain] using hc
    | cons p rest =>
      simp only [collectDrain, TimeM.ret_bind]
      exact ih _ _ _ (collectStep_preserves_inv hinv hc)

/-- Exact correctness specification of `collectSubtree` under a downward-closed `rem`. -/
theorem collectSubtree_spec {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {rem : Vector Bool n} (hdc : DownwardClosed st.parent rem) {root : Fin n}
    (hroot : rem[root] = false) {fuel : ℕ} (hfuel : remPot st.children rem [] ≤ fuel) :
    let res := (collectSubtree st.children fuel rem root).ret
    res.2.Nodup ∧
    root ∈ res.2 ∧
    (∀ v : Fin n, v ∈ res.2 ↔ IsAnc st.parent root v ∧ rem[v] = false) ∧
    (∀ v : Fin n, res.1[v] = true ↔ v ∈ res.2 ∨ rem[v] = true) ∧
    DownwardClosed st.parent res.1 := by
  have hrem1_iff : ∀ v : Fin n, (rem.set root true)[v] = true ↔ v = root ∨ rem[v] = true := by
    intro v
    by_cases hv : v = root
    · subst hv; simp
    · simp [vec_get_set_ne _ hv, hv]
  have hc0 : CollectInv st rem root (rem.set root true) [root] [(root, st.children[root])] :=
    { acc_nodup := List.nodup_singleton root
      mem_acc_iff := fun v => by
        rw [List.mem_singleton, hrem1_iff]
        by_cases hv : v = root
        · subst hv; simp [hroot]
        · simp [hv]
      rem_mono := fun v hv => (hrem1_iff v).mpr (Or.inr hv)
      acc_anc := fun v hv => by rw [List.mem_singleton] at hv; subst hv; exact IsAnc.refl _ _
      stk_in_acc := fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; exact List.mem_singleton.mpr rfl
      stk_rem_sub := fun q hq c hc => by rw [List.mem_singleton] at hq; subst hq; exact hc
      stk_rem_seen := fun q hq c hc hnot => by
        rw [List.mem_singleton] at hq; subst hq; exact absurd hc hnot
      closed := fun u hu hunot => by
        rw [List.mem_singleton] at hu; subst hu
        exact absurd (by simp) hunot }
  have hpot1 : remPot st.children (rem.set root true) [(root, st.children[root])] ≤ fuel := by
    have hsum := sum_unrem_set_true st.children rem root hroot
    simp only [remPot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hfuel ⊢
    omega
  have hemp := (collectDrain_time_and_empty st.children fuel (rem.set root true) [root]
    [(root, st.children[root])] hpot1).1
  have hc_end := collectDrain_preserves_inv hinv fuel (rem.set root true) [root]
    [(root, st.children[root])] hc0
  dsimp only at hc_end
  rw [hemp] at hc_end
  have hret_eq : (collectSubtree st.children fuel rem root).ret =
      ((collectDrain st.children fuel (rem.set root true) [root]
        [(root, st.children[root])]).ret.1,
       (collectDrain st.children fuel (rem.set root true) [root]
        [(root, st.children[root])]).ret.2.1) := by
    simp [collectSubtree]
  set rem' := (collectDrain st.children fuel (rem.set root true) [root]
    [(root, st.children[root])]).ret.1
  set acc' := (collectDrain st.children fuel (rem.set root true) [root]
    [(root, st.children[root])]).ret.2.1
  have hroot_rem' : rem'[root] = true := by
    have hmono : ∀ (f : ℕ) (r : Vector Bool n) (a : List (Fin n)) (s : List (Fin n × List (Fin n))),
        r[root] = true → (collectDrain st.children f r a s).ret.1[root] = true := by
      intro f
      induction f with
      | zero => intro r a s hr; simpa [collectDrain] using hr
      | succ f ihf =>
        intro r a s hr
        cases s with
        | nil => simpa [collectDrain] using hr
        | cons p rest =>
          simp only [collectDrain, TimeM.ret_bind]
          apply ihf
          rcases p with ⟨u, cs⟩
          cases cs with
          | nil => simpa [collectStep] using hr
          | cons c cs' =>
            cases hrc : r[c]
            · simp only [collectStep, vget_bind, vset_ret, hrc, Bool.false_eq_true, ↓reduceIte,
              TimeM.ret_bind, TimeM.ret_pure]
              by_cases hrc' : root = c
              · subst hrc'; exact vec_get_set_eq _ _ _
              · rw [vec_get_set_ne _ hrc']; exact hr
            · simpa [collectStep, hrc] using hr
    exact hmono fuel (rem.set root true) [root] [(root, st.children[root])] (vec_get_set_eq _ _ _)
  have hroot_mem : root ∈ acc' := (hc_end.mem_acc_iff root).mpr ⟨hroot, hroot_rem'⟩
  -- Every unremoved descendant of `root` is collected.
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v hne => (hinv.parent_props v (hall v) hne).2.2.1
  have hdesc_in : ∀ v : Fin n, IsAnc st.parent root v → rem[v] = false → v ∈ acc' := by
    have hgen : ∀ (d : ℕ) (v : Fin n),
        IsAnc st.parent root v → rem[v] = false → st.depth[v] - st.depth[root] = d → v ∈ acc' := by
      intro d
      induction d with
      | zero =>
        intro v hanc _ hd0
        have heq : root = v := by
          by_contra hne
          have hlt := hanc.depth_lt_of_ne hstep_d hne
          omega
        exact heq ▸ hroot_mem
      | succ d ih =>
        intro v hanc hv hd
        have hne : root ≠ v := fun h => by simp only [h] at hd; omega
        obtain ⟨hnp, hanc'⟩ := hanc.to_parent_of_ne hne
        have hdv := hstep_d v hnp
        have hle := hanc'.depth_le hstep_d
        have hp_unrem : rem[st.parent[v]] = false := by
          cases hrb : rem[st.parent[v]] with
          | false => rfl
          | true =>
            have := hdc st.parent[v] v (IsAnc.of_parent hnp) hrb
            rw [hv] at this; cases this
        have hp_in : st.parent[v] ∈ acc' := ih st.parent[v] hanc' hp_unrem (by omega)
        have hv_child : v ∈ st.children[st.parent[v]] :=
          (hinv.mem_children_iff st.parent[v] v).mpr ⟨hall v, hnp, rfl⟩
        have hv_rem' : rem'[v] = true := hc_end.closed st.parent[v] hp_in (by simp) v hv_child
        exact (hc_end.mem_acc_iff v).mpr ⟨hv, hv_rem'⟩
    intro v hanc hv
    exact hgen (st.depth[v] - st.depth[root]) v hanc hv rfl
  have hacc_iff : ∀ v : Fin n, v ∈ acc' ↔ IsAnc st.parent root v ∧ rem[v] = false := fun v =>
    ⟨fun hv => ⟨hc_end.acc_anc v hv, ((hc_end.mem_acc_iff v).mp hv).1⟩,
     fun ⟨hanc, hv⟩ => hdesc_in v hanc hv⟩
  have hrem'_iff : ∀ v : Fin n, rem'[v] = true ↔ v ∈ acc' ∨ rem[v] = true := fun v => by
    rw [hc_end.mem_acc_iff]
    cases h0 : rem[v] with
    | false => simp
    | true => simp [hc_end.rem_mono v h0]
  have hdc' : DownwardClosed st.parent rem' := by
    intro u v huv hu
    rw [hrem'_iff] at hu ⊢
    rcases hu with hu_acc | hu_old
    · have hru : IsAnc st.parent root u := (hacc_iff u).mp hu_acc |>.1
      cases h0 : rem[v] with
      | false => exact Or.inl ((hacc_iff v).mpr ⟨hru.trans huv, h0⟩)
      | true => exact Or.inr rfl
    · exact Or.inr (hdc u v huv hu_old)
  rw [hret_eq]
  exact ⟨hc_end.acc_nodup, hroot_mem, hacc_iff, hrem'_iff, hdc'⟩

/-- Step A of processing vertex `r`: peels all unremoved children `c` of `r` whose
`maxOdd[c] = some depth[r]` as IOC trees rooted at `r`. -/
def peelIOCChildren {n : ℕ} (st : DFSState n) (fuel : ℕ) (r : Fin n) (dr : ℕ)
    (s : TBDState n) : TimeM ℕ (TBDState n) := do
  let chR ← vget st.children r
  listFoldM chR s fun cur c => do
    let rc ← vget cur.removed c
    if rc then pure cur
    else
      let mo ← vget cur.maxOdd c
      if mo == some dr then
        let (rem', comp) ← collectSubtree st.children fuel cur.removed c
        pure { cur with removed := rem', compsRev := ⟨comp, true, some r⟩ :: cur.compsRev }
      else pure cur

/-- Step B check: tests whether any remaining unremoved child `c` of `r` has
`maxEven[c] = some depth[r]`. -/
def hasEvenBackChild {n : ℕ} (st : DFSState n) (r : Fin n) (dr : ℕ) (s : TBDState n) :
    TimeM ℕ Bool := do
  let chR ← vget st.children r
  listFoldM chR false fun found c => do
    let rc ← vget s.removed c
    if rc then pure found
    else
      let me ← vget s.maxEven c
      if me == some dr then pure true else pure found

/-- Step C of processing vertex `r`: updates `maxOdd[r]` and `maxEven[r]` from back-edges out of
`r` and from all surviving children of `r`. -/
def updateBackDepths {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n) (r : Fin n)
    (dr : ℕ) (s : TBDState n) : TimeM ℕ (TBDState n) := do
  let pr ← vget st.parent r
  let nbrs ← vget adj r
  let (odd1, even1) ← listFoldM nbrs (none, none) fun acc w => do
    let dw ← vget st.depth w
    if dw < dr && w ≠ pr then
      if dw % 2 == dr % 2 then
        pure (maxOpt acc.1 (some dw), acc.2)
      else
        pure (acc.1, maxOpt acc.2 (some dw))
    else pure acc
  let chR ← vget st.children r
  let (odd2, even2) ← listFoldM chR (odd1, even1) fun acc c => do
    let rc ← vget s.removed c
    if rc then pure acc
    else
      let mo ← vget s.maxOdd c
      let me ← vget s.maxEven c
      pure (maxOpt acc.1 mo, maxOpt acc.2 me)
  let mo' ← vset s.maxOdd r odd2
  let me' ← vset s.maxEven r even2
  pure { s with maxOdd := mo', maxEven := me' }

/-- Processes one vertex `r` during the bottom-up `preorder` pass of `buildTBD`. -/
def processTBDVertex {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n) (fuel : ℕ)
    (s : TBDState n) (r : Fin n) : TimeM ℕ (TBDState n) := do
  let dr ← vget st.depth r
  let s1 ← peelIOCChildren st fuel r dr s
  let hasEven ← hasEvenBackChild st r dr s1
  if hasEven then
    let (rem', comp) ← collectSubtree st.children fuel s1.removed r
    pure { s1 with removed := rem', compsRev := ⟨comp, false, none⟩ :: s1.compsRev }
  else
    updateBackDepths adj st r dr s1

/-- Finalizes `buildTBD` after the bottom-up pass: collects the remaining root component if
unremoved, then reverses `compsRev`. -/
def finishTBD {n : ℕ} (st : DFSState n) (fuel : ℕ) (sEnd : TBDState n) (r₀ : Fin n) :
    TimeM ℕ (List (TBDComp n)) := do
  let remR0 ← vget sEnd.removed r₀
  let compsRev ←
    if remR0 then pure sEnd.compsRev
    else do
      let (_, comp) ← collectSubtree st.children fuel sEnd.removed r₀
      pure (⟨comp, false, none⟩ :: sEnd.compsRev)
  TimeM.tick (compsRev.length + 1)
  pure compsRev.reverse

/-- Linear-time algorithm constructing a tree-bipartite decomposition of a connected graph `G`
on `Fin n` (Lemma 1 of `arXiv:2202.13727`). Returns `[]` only when `n = 0`. -/
def buildTBD {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (List (TBDComp n)) :=
  if hn : 0 < n then do
    let r₀ : Fin n := ⟨0, hn⟩
    let st ← runDFS adj [r₀]
    let rem0 ← vinit n false
    let mo0 ← vinit n (none : Option ℕ)
    let me0 ← vinit n (none : Option ℕ)
    let fuel := 3 * n + 1
    let s0 : TBDState n := ⟨rem0, mo0, me0, []⟩
    let sEnd ← listFoldM st.preorder s0 (processTBDVertex adj st fuel)
    finishTBD st fuel sEnd r₀
  else do
    TimeM.tick 1
    pure []

private theorem peelIOCChildren_time_pot {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (r : Fin n) (dr : ℕ) (s : TBDState n) :
    let fuel := 3 * n + 1
    (peelIOCChildren st fuel r dr s).time +
        4 * remPot st.children (peelIOCChildren st fuel r dr s).ret.removed [] ≤
      4 * remPot st.children s.removed [] + 4 * (st.children[r]).length + 2 := by
  let fuel := 3 * n + 1
  let f : TBDState n → Fin n → TimeM ℕ (TBDState n) := fun st' c => do
    let rc ← vget st'.removed c
    if rc then pure st'
    else
      let mo ← vget st'.maxOdd c
      if mo == some dr then
        let (rem', comp) ← collectSubtree st.children fuel st'.removed c
        pure { st' with removed := rem', compsRev := ⟨comp, true, some r⟩ :: st'.compsRev }
      else pure st'
  have hfold : ∀ (L : List (Fin n)) (cur : TBDState n),
      (listFoldM L cur f).time + 4 * remPot st.children (listFoldM L cur f).ret.removed [] ≤
        4 * remPot st.children cur.removed [] + 4 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro cur; simp only [listFoldM_nil_ret, listFoldM_nil_time]; omega
    | cons c cs ih =>
      intro cur
      simp only [listFoldM_cons_ret, listFoldM_cons_time, List.length_cons]
      have hrec := ih (f cur c).ret
      have hst : (f cur c).time + 4 * remPot st.children (f cur c).ret.removed [] ≤
          4 * remPot st.children cur.removed [] + 3 := by
        dsimp only [f]
        cases hrc : cur.removed[c]
        · simp only [TimeM.time_bind, TimeM.ret_bind]
          have h1t : (vget cur.removed c).time = 1 := rfl
          have h1r : (vget cur.removed c).ret = false := hrc
          simp only [h1t, h1r, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          have h2t : (vget cur.maxOdd c).time = 1 := rfl
          have h2r : (vget cur.maxOdd c).ret = cur.maxOdd[c] := rfl
          simp only [h2t, h2r]
          by_cases hmo : (cur.maxOdd[c] == some dr) = true
          · simp only [hmo, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
              TimeM.ret_pure]
            have hcol := collectSubtree_time_pot st.children fuel cur.removed c hrc
              (by have := remPot_le_three_mul hinv cur.removed; omega)
            omega
          · simp only [hmo, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
            omega
        · simp only [TimeM.time_bind, TimeM.ret_bind]
          have h1t : (vget cur.removed c).time = 1 := rfl
          have h1r : (vget cur.removed c).ret = true := hrc
          simp only [h1t, h1r, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
          omega
      omega
  simp only [peelIOCChildren, TimeM.time_bind, TimeM.ret_bind]
  have hvt : (vget st.children r).time = 1 := rfl
  have hvr : (vget st.children r).ret = st.children[r] := rfl
  simp only [hvt, hvr]
  have hf := hfold st.children[r] s
  dsimp only [f, fuel] at hf
  omega

private theorem hasEvenBackChild_time_le {n : ℕ} (st : DFSState n) (r : Fin n) (dr : ℕ)
    (s : TBDState n) :
    (hasEvenBackChild st r dr s).time ≤ 3 * (st.children[r]).length + 2 := by
  simp only [hasEvenBackChild, TimeM.time_bind]
  have hvt : (vget st.children r).time = 1 := rfl
  have hvr : (vget st.children r).ret = st.children[r] := rfl
  rw [hvt, hvr]
  have hf := listFoldM_time_le st.children[r] false
    (fun found c => do
      let rc ← vget s.removed c
      if rc then pure found
      else
        let me ← vget s.maxEven c
        if me == some dr then pure true else pure found) 2
    (fun found c => by
      simp only [vget_bind]
      cases s.removed[c]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      · simp)
  omega

private theorem updateBackDepths_time_le {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n)
    (r : Fin n) (dr : ℕ) (s : TBDState n) :
    (updateBackDepths adj st r dr s).time ≤
      2 * (adj[r]).length + 4 * (st.children[r]).length + 7 := by
  simp only [updateBackDepths, TimeM.time_bind, TimeM.time_pure]
  have h1t : (vget st.parent r).time = 1 := rfl
  have h1r : (vget st.parent r).ret = st.parent[r] := rfl
  have h2t : (vget adj r).time = 1 := rfl
  have h2r : (vget adj r).ret = adj[r] := rfl
  have h3t : (vget st.children r).time = 1 := rfl
  have h3r : (vget st.children r).ret = st.children[r] := rfl
  rw [h1t, h1r, h2t, h2r, h3t, h3r]
  have h1 := listFoldM_time_le adj[r] ((none, none) : Option ℕ × Option ℕ)
    (fun acc w => do
      let dw ← vget st.depth w
      if dw < dr && w ≠ st.parent[r] then
        if dw % 2 == dr % 2 then
          pure (maxOpt acc.1 (some dw), acc.2)
        else
          pure (acc.1, maxOpt acc.2 (some dw))
      else pure acc) 1
    (fun acc w => by
      simp only [vget_bind]
      split_ifs <;> simp)
  have h2 := listFoldM_time_le st.children[r]
    ((listFoldM adj[r] (none, none) fun acc w => do
      let dw ← vget st.depth w
      if dw < dr && w ≠ st.parent[r] then
        if dw % 2 == dr % 2 then
          pure (maxOpt acc.1 (some dw), acc.2)
        else
          pure (acc.1, maxOpt acc.2 (some dw))
      else pure acc).ret.1,
     (listFoldM adj[r] (none, none) fun acc w => do
      let dw ← vget st.depth w
      if dw < dr && w ≠ st.parent[r] then
        if dw % 2 == dr % 2 then
          pure (maxOpt acc.1 (some dw), acc.2)
        else
          pure (acc.1, maxOpt acc.2 (some dw))
      else pure acc).ret.2)
    (fun acc c => do
      let rc ← vget s.removed c
      if rc then pure acc
      else
        let mo ← vget s.maxOdd c
        let me ← vget s.maxEven c
        pure (maxOpt acc.1 mo, maxOpt acc.2 me)) 3
    (fun acc c => by
      simp only [vget_bind]
      cases s.removed[c] <;> simp)
  have hvset1 : ∀ x, (vset s.maxOdd r x).time = 1 := fun _ => rfl
  have hvset2 : ∀ x, (vset s.maxEven r x).time = 1 := fun _ => rfl
  rw [hvset1, hvset2]
  omega

private theorem peelIOCChildren_rem_and_dc {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    (r : Fin n) (s : TBDState n) (hdc : DownwardClosed st.parent s.removed) :
    let s1 := (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret
    DownwardClosed st.parent s1.removed ∧
    (∀ v : Fin n, s1.removed[v] = true → s.removed[v] = true ∨ (IsAnc st.parent r v ∧ v ≠ r)) ∧
    (∀ v : Fin n, s.removed[v] = true → s1.removed[v] = true) ∧
    s1.compsRev.length + (Finset.univ.filter fun v : Fin n => s1.removed[v] = false).card ≤
      s.compsRev.length + (Finset.univ.filter fun v : Fin n => s.removed[v] = false).card := by
  let fuel := 3 * n + 1
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v hne => (hinv.parent_props v (hall v) hne).2.2.1
  have hfold : ∀ (L : List (Fin n)) (cur : TBDState n),
      (∀ c ∈ L, c ∈ st.children[r]) →
      DownwardClosed st.parent cur.removed →
      let nxt := (listFoldM L cur fun st' c => do
        let rc ← vget st'.removed c
        if rc then pure st'
        else
          let mo ← vget st'.maxOdd c
          if mo == some st.depth[r] then
            let (rem', comp) ← collectSubtree st.children fuel st'.removed c
            pure { st' with removed := rem', compsRev := ⟨comp, true, some r⟩ :: st'.compsRev }
          else pure st').ret
      DownwardClosed st.parent nxt.removed ∧
      (∀ v : Fin n, nxt.removed[v] = true → cur.removed[v] = true ∨ (IsAnc st.parent r v ∧ v ≠ r)) ∧
      (∀ v : Fin n, cur.removed[v] = true → nxt.removed[v] = true) ∧
      nxt.compsRev.length +
          (Finset.univ.filter fun v : Fin n => nxt.removed[v] = false).card ≤
        cur.compsRev.length +
          (Finset.univ.filter fun v : Fin n => cur.removed[v] = false).card := by
    intro L
    induction L with
    | nil =>
      intro cur _ hdc_cur
      exact ⟨hdc_cur, fun v hv => Or.inl (by simpa using hv),
        fun v hv => by simpa using hv, le_rfl⟩
    | cons c cs ih =>
      intro cur hL hdc_cur
      have hc_ch : c ∈ st.children[r] := hL c List.mem_cons_self
      obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc_ch
      have hrc_anc : IsAnc st.parent r c := hc_par ▸ IsAnc.of_parent hc_np
      have hrc_ne : c ≠ r := fun h => hc_np (h.trans hc_par.symm)
      let stepM : TimeM ℕ (TBDState n) := do
        let rc ← vget cur.removed c
        if rc then pure cur
        else
          let mo ← vget cur.maxOdd c
          if mo == some st.depth[r] then
            let (rem', comp) ← collectSubtree st.children fuel cur.removed c
            pure { cur with removed := rem', compsRev := ⟨comp, true, some r⟩ :: cur.compsRev }
          else pure cur
      have hstep : DownwardClosed st.parent stepM.ret.removed ∧
          (∀ v : Fin n, stepM.ret.removed[v] = true →
            cur.removed[v] = true ∨ (IsAnc st.parent r v ∧ v ≠ r)) ∧
          (∀ v : Fin n, cur.removed[v] = true → stepM.ret.removed[v] = true) ∧
          stepM.ret.compsRev.length +
              (Finset.univ.filter fun v : Fin n => stepM.ret.removed[v] = false).card ≤
            cur.compsRev.length +
              (Finset.univ.filter fun v : Fin n => cur.removed[v] = false).card := by
        dsimp only [stepM]
        cases hrc : cur.removed[c]
        · simp only [TimeM.ret_bind]
          have h1r : (vget cur.removed c).ret = false := hrc
          have h2r : (vget cur.maxOdd c).ret = cur.maxOdd[c] := rfl
          simp only [h1r, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, h2r]
          by_cases hmo : (cur.maxOdd[c] == some st.depth[r]) = true
          · simp only [hmo, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
            have hspec := collectSubtree_spec (fuel := fuel) hinv hall hdc_cur hrc
              (by have := remPot_le_three_mul hinv cur.removed; omega)
            obtain ⟨_, hc_in, hacc_iff, hrem_iff, hdc'⟩ := hspec
            refine ⟨hdc', fun v hv => ?_, fun v hv => (hrem_iff v).mpr (Or.inr hv), ?_⟩
            · rcases (hrem_iff v).mp hv with hv_acc | hv_old
              · right
                have hcv : IsAnc st.parent c v := ((hacc_iff v).mp hv_acc).1
                have hrv : IsAnc st.parent r v := hrc_anc.trans hcv
                have hvne : v ≠ r := fun heq => by
                  subst heq
                  have hd1 := hrc_anc.depth_lt_of_ne hstep_d hrc_ne.symm
                  have hd2 := hcv.depth_le hstep_d
                  omega
                exact ⟨hrv, hvne⟩
              · exact Or.inl hv_old
            · have hsub : (Finset.univ.filter fun v : Fin n =>
                  (collectSubtree st.children fuel cur.removed c).ret.1[v] = false) ⊆
                (Finset.univ.filter fun v : Fin n => cur.removed[v] = false).erase c := by
                intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
                refine ⟨fun hvc => ?_, ?_⟩
                · subst hvc
                  have ht : (collectSubtree st.children fuel cur.removed v).ret.1[v] = true :=
                    (hrem_iff v).mpr (Or.inl hc_in)
                  rw [ht] at hv; cases hv
                · cases h0 : cur.removed[v] with
                  | false => rfl
                  | true =>
                    have ht := (hrem_iff v).mpr (Or.inr h0)
                    rw [ht] at hv; cases hv
              have hcard := Finset.card_le_card hsub
              have hc_mem_f : c ∈ Finset.univ.filter fun v : Fin n => cur.removed[v] = false := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ c, hrc⟩
              rw [Finset.card_erase_of_mem hc_mem_f] at hcard
              have hpos : 0 < (Finset.univ.filter fun v : Fin n => cur.removed[v] = false).card :=
                Finset.card_pos.mpr ⟨c, hc_mem_f⟩
              rw [List.length_cons]
              omega
          · simp only [hmo, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
            exact ⟨hdc_cur, fun _ hv => Or.inl hv, fun _ hv => hv, le_rfl⟩
        · simp only [TimeM.ret_bind]
          have h1r : (vget cur.removed c).ret = true := hrc
          simp only [h1r, ↓reduceIte, TimeM.ret_pure]
          exact ⟨hdc_cur, fun _ hv => Or.inl hv, fun _ hv => hv, le_rfl⟩
      obtain ⟨ih_dc, ih_anc, ih_mono, ih_card⟩ :=
        ih stepM.ret (fun x hx => hL x (List.mem_cons_of_mem c hx)) hstep.1
      simp only [listFoldM_cons_ret, TimeM.ret_bind]
      change DownwardClosed st.parent (listFoldM cs stepM.ret _).ret.removed ∧ _
      refine ⟨ih_dc, fun v hv => ?_, fun v hv => ih_mono v (hstep.2.2.1 v hv),
        ih_card.trans hstep.2.2.2⟩
      rcases ih_anc v hv with hv1 | hv2
      · exact hstep.2.1 v hv1
      · exact Or.inr hv2
  simpa [peelIOCChildren] using hfold st.children[r] s (fun _ h => h) hdc

private theorem processTBDVertex_time_and_inv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    (r : Fin n) (s : TBDState n) (hr_unrem : s.removed[r] = false)
    (hdc : DownwardClosed st.parent s.removed) :
    let fuel := 3 * n + 1
    let res := (processTBDVertex A.adj st fuel s r).ret
    DownwardClosed st.parent res.removed ∧
    (∀ v : Fin n, res.removed[v] = true → s.removed[v] = true ∨ IsAnc st.parent r v) ∧
    (∀ v : Fin n, s.removed[v] = true → res.removed[v] = true) ∧
    res.compsRev.length + (Finset.univ.filter fun v : Fin n => res.removed[v] = false).card ≤
      s.compsRev.length + (Finset.univ.filter fun v : Fin n => s.removed[v] = false).card ∧
    (processTBDVertex A.adj st fuel s r).time + 4 * remPot st.children res.removed [] ≤
      4 * remPot st.children s.removed [] + 2 * (A.adj[r]).length +
        11 * (st.children[r]).length + 13 := by
  let fuel := 3 * n + 1
  obtain ⟨hdc1, hanc1, hmono1, hcard1⟩ := peelIOCChildren_rem_and_dc hinv hall r s hdc
  have ht1 := peelIOCChildren_time_pot hinv r st.depth[r] s
  set s1 := (peelIOCChildren st fuel r st.depth[r] s).ret
  have hr1 : s1.removed[r] = false := by
    cases h : s1.removed[r] with
    | false => rfl
    | true =>
      rcases hanc1 r h with h0 | ⟨_, hne⟩
      · rw [hr_unrem] at h0; cases h0
      · exact absurd rfl hne
  have ht2 := hasEvenBackChild_time_le st r st.depth[r] s1
  have hpot1_le : remPot st.children s1.removed [] ≤ fuel := by
    have := remPot_le_three_mul hinv s1.removed; omega
  simp only [processTBDVertex, TimeM.ret_bind, TimeM.time_bind]
  have hvdr_t : (vget st.depth r).time = 1 := rfl
  have hvdr_r : (vget st.depth r).ret = st.depth[r] := rfl
  simp only [hvdr_t, hvdr_r]
  dsimp only [fuel, s1] at hr1 ht1 ht2 hpot1_le hdc1 hanc1 hmono1 hcard1 ⊢
  by_cases hev :
      (hasEvenBackChild st r st.depth[r]
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret).ret = true
  · simp only [hev, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    obtain ⟨_, hr_in, hacc_iff, hrem_iff, hdc2⟩ :=
      collectSubtree_spec (fuel := 3 * n + 1) hinv hall hdc1 hr1 hpot1_le
    have ht3 := collectSubtree_time_pot st.children (3 * n + 1)
      (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed r hr1 hpot1_le
    have hcard2 : ((peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.compsRev.length + 1) +
        (Finset.univ.filter fun v : Fin n =>
          (collectSubtree st.children (3 * n + 1)
            (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed r).ret.1[v] = false).card ≤
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.compsRev.length +
          (Finset.univ.filter fun v : Fin n =>
            (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed[v] = false).card := by
      have hsub : (Finset.univ.filter fun v : Fin n =>
            (collectSubtree st.children (3 * n + 1)
              (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed r).ret.1[v] = false) ⊆
          (Finset.univ.filter fun v : Fin n =>
            (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed[v] = false).erase r := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
        refine ⟨fun hvr => ?_, ?_⟩
        · subst hvr
          have ht := (hrem_iff v).mpr (Or.inl hr_in)
          rw [ht] at hv; cases hv
        · cases h0 : (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed[v] with
          | false => rfl
          | true =>
            have ht := (hrem_iff v).mpr (Or.inr h0)
            rw [ht] at hv; cases hv
      have hc := Finset.card_le_card hsub
      have hrm : r ∈ Finset.univ.filter fun v : Fin n =>
          (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed[v] = false := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ r, hr1⟩
      rw [Finset.card_erase_of_mem hrm] at hc
      have hpos : 0 < (Finset.univ.filter fun v : Fin n =>
          (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed[v] = false).card :=
        Finset.card_pos.mpr ⟨r, hrm⟩
      omega
    refine ⟨hdc2, fun v hv => ?_, fun v hv => (hrem_iff v).mpr (Or.inr (hmono1 v hv)),
      by rw [List.length_cons]; omega, by omega⟩
    rcases (hrem_iff v).mp hv with hv_acc | hv_s1
    · exact Or.inr ((hacc_iff v).mp hv_acc).1
    · rcases hanc1 v hv_s1 with h0 | ⟨ha, _⟩
      · exact Or.inl h0
      · exact Or.inr ha
  · simp only [hev, Bool.false_eq_true, ↓reduceIte]
    have ht3 := updateBackDepths_time_le A.adj st r st.depth[r]
      (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret
    have hrem_eq : (updateBackDepths A.adj st r st.depth[r]
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret).ret.removed =
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.removed := by
      simp [updateBackDepths]
    have hcomp_eq : (updateBackDepths A.adj st r st.depth[r]
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret).ret.compsRev =
        (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret.compsRev := by
      simp [updateBackDepths]
    refine ⟨by simp only [hrem_eq]; exact hdc1,
      fun v hv => by
        simp only [hrem_eq] at hv
        rcases hanc1 v hv with h0 | ⟨ha, _⟩
        · exact Or.inl h0
        · exact Or.inr ha,
      fun v hv => by simp only [hrem_eq]; exact hmono1 v hv,
      by simp only [hrem_eq, hcomp_eq]; exact hcard1,
      by simp only [hrem_eq]; omega⟩

/-- Linear `O(n + m)` time bound for `buildTBD` on any connected graph `G`. -/
theorem buildTBD_time_le {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) (hconn : G.Connected) :
    (buildTBD A.adj).time ≤ 17 * adjListSize A.adj + 85 * n + 35 := by
  by_cases hn : 0 < n
  · let r₀ : Fin n := ⟨0, hn⟩
    obtain ⟨hinv, _, _⟩ := runDFS_spec A [r₀]
    obtain ⟨hall, _, _⟩ := runDFS_connected_single_root A hconn r₀
    set st := (runDFS A.adj [r₀]).ret
    let fuel := 3 * n + 1
    have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
      fun v hne => (hinv.parent_props v (hall v) hne).2.2.1
    have hanc_idx : ∀ {u v : Fin n}, IsAnc st.parent u v → u ≠ v →
        st.preorder.idxOf v < st.preorder.idxOf u := by
      have hgen : ∀ (d : ℕ) (u v : Fin n),
          IsAnc st.parent u v → u ≠ v → st.depth[v] - st.depth[u] = d →
          st.preorder.idxOf v < st.preorder.idxOf u := by
        intro d
        induction d with
        | zero =>
          intro u v hanc hne hd0
          have hlt := hanc.depth_lt_of_ne hstep_d hne
          omega
        | succ d ih =>
          intro u v hanc hne hd
          obtain ⟨hnp, hanc'⟩ := hanc.to_parent_of_ne hne
          have hord := hinv.preorder_order v (hall v) hnp
          have hdv := hstep_d v hnp
          by_cases hup : u = st.parent[v]
          · rw [hup]; exact hord
          · have hlt_u := hanc'.depth_lt_of_ne hstep_d hup
            exact hord.trans (ih u st.parent[v] hanc' hup (by omega))
      intro u v hanc hne
      exact hgen (st.depth[v] - st.depth[u]) u v hanc hne rfl
    have hfold : ∀ (L : List (Fin n)) (s : TBDState n),
        L.Nodup →
        (∀ u ∈ L, ∀ v ∈ L, IsAnc st.parent v u → v ≠ u → L.idxOf u < L.idxOf v) →
        (∀ u ∈ L, s.removed[u] = false) →
        DownwardClosed st.parent s.removed →
        let sEnd := (listFoldM L s (processTBDVertex A.adj st fuel)).ret
        DownwardClosed st.parent sEnd.removed ∧
        sEnd.compsRev.length + (Finset.univ.filter fun v : Fin n => sEnd.removed[v] = false).card ≤
          s.compsRev.length + (Finset.univ.filter fun v : Fin n => s.removed[v] = false).card ∧
        (listFoldM L s (processTBDVertex A.adj st fuel)).time +
            4 * remPot st.children sEnd.removed [] ≤
          4 * remPot st.children s.removed [] +
            (L.map fun r => 2 * (A.adj[r]).length + 11 * (st.children[r]).length + 14).sum + 1 := by
      intro L
      induction L with
      | nil =>
        intro s _ _ _ hdc
        exact ⟨hdc, le_rfl, by simp only [listFoldM_nil_ret, listFoldM_nil_time]; omega⟩
      | cons r rs ih =>
        intro s hnd hord hunrem hdc
        obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
        have hr_unrem : s.removed[r] = false := hunrem r List.mem_cons_self
        obtain ⟨hdc1, hanc1, _, hcard1, ht1⟩ :=
          processTBDVertex_time_and_inv hinv hall r s hr_unrem hdc
        have hrs_unrem : ∀ u ∈ rs, (processTBDVertex A.adj st fuel s r).ret.removed[u] = false := by
          intro u hu
          cases h : (processTBDVertex A.adj st fuel s r).ret.removed[u] with
          | false => rfl
          | true =>
            rcases hanc1 u h with h0 | hru
            · have := hunrem u (List.mem_cons_of_mem r hu); rw [h0] at this; cases this
            · have hur : r ≠ u := fun heq => hr_not (heq ▸ hu)
              have hlt := hord u (List.mem_cons_of_mem r hu) r List.mem_cons_self hru hur
              rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hur] at hlt
              omega
        have hrs_ord : ∀ u ∈ rs, ∀ v ∈ rs, IsAnc st.parent v u → v ≠ u →
            rs.idxOf u < rs.idxOf v := by
          intro u hu v hv hvu hne
          have hlt := hord u (List.mem_cons_of_mem r hu) v (List.mem_cons_of_mem r hv) hvu hne
          have hru : r ≠ u := fun h => hr_not (h ▸ hu)
          have hrv : r ≠ v := fun h => hr_not (h ▸ hv)
          rw [List.idxOf_cons_ne _ hru, List.idxOf_cons_ne _ hrv] at hlt
          exact Nat.lt_of_succ_lt_succ hlt
        obtain ⟨ih_dc, ih_card, ih_t⟩ :=
          ih (processTBDVertex A.adj st fuel s r).ret hrs_nd hrs_ord hrs_unrem hdc1
        have hret_c : (listFoldM (r :: rs) s (processTBDVertex A.adj st fuel)).ret =
            (listFoldM rs (processTBDVertex A.adj st fuel s r).ret
              (processTBDVertex A.adj st fuel)).ret := by
          simp
        have ht_c : (listFoldM (r :: rs) s (processTBDVertex A.adj st fuel)).time =
            1 + ((processTBDVertex A.adj st fuel s r).time +
              (listFoldM rs (processTBDVertex A.adj st fuel s r).ret
                (processTBDVertex A.adj st fuel)).time) := by
          simp
        rw [hret_c, ht_c, List.map_cons, List.sum_cons]
        dsimp only [fuel] at hcard1 ht1 ih_card ih_t ⊢
        exact ⟨ih_dc, by omega, by omega⟩
    let s0 : TBDState n := ⟨(vinit n false).ret, (vinit n none).ret, (vinit n none).ret, []⟩
    have hs0_unrem : ∀ u ∈ st.preorder, s0.removed[u] = false := fun u _ => by
      change (Vector.replicate n false)[u.val] = false; simp
    have hs0_dc : DownwardClosed st.parent s0.removed := fun u _ _ hu => by
      have : s0.removed[u] = false := hs0_unrem u ((hinv.mem_preorder_iff u).mpr (hall u))
      rw [this] at hu; cases hu
    obtain ⟨hdc_end, hcard_end, ht_fold⟩ := hfold st.preorder s0 hinv.preorder_nodup
      (fun u _ v _ hvu hne => hanc_idx hvu hne) hs0_unrem hs0_dc
    set sEnd := (listFoldM st.preorder s0 (processTBDVertex A.adj st fuel)).ret
    have hpre_finset : st.preorder.toFinset = Finset.univ := by
      ext v; simp [hinv.mem_preorder_iff v, hall v]
    have hsum_pre : (st.preorder.map fun r =>
        2 * (A.adj[r]).length + 11 * (st.children[r]).length + 14).sum ≤
        2 * adjListSize A.adj + 25 * n := by
      rw [← List.sum_toFinset _ hinv.preorder_nodup, hpre_finset]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hch := sum_children_length_le hinv
      change 2 * adjListSize A.adj + 11 * (∑ x : Fin n, (st.children[x]).length) + n * 14 ≤ _
      omega
    have hcard_s0 : s0.compsRev.length +
        (Finset.univ.filter fun v : Fin n => s0.removed[v] = false).card = n := by
      have hfilt : (Finset.univ.filter fun v : Fin n => s0.removed[v] = false) = Finset.univ := by
        ext v
        rw [Finset.mem_filter]
        exact ⟨fun _ => Finset.mem_univ v, fun _ =>
          ⟨Finset.mem_univ v, hs0_unrem v ((hinv.mem_preorder_iff v).mpr (hall v))⟩⟩
      rw [hfilt]; simp [s0]
    have hpot0 : remPot st.children s0.removed [] ≤ 3 * n := remPot_le_three_mul hinv s0.removed
    have hdfs_t := runDFS_time_le A.adj [r₀]
    simp only [List.length_singleton] at hdfs_t
    have hclen : sEnd.compsRev.length ≤ n := by
      have hce : sEnd.compsRev.length +
          (Finset.univ.filter fun v : Fin n => sEnd.removed[v] = false).card ≤
          s0.compsRev.length + (Finset.univ.filter fun v : Fin n => s0.removed[v] = false).card :=
        hcard_end
      omega
    have hfin_t : (finishTBD st fuel sEnd r₀).time ≤
        4 * remPot st.children sEnd.removed [] + n + 3 := by
      simp only [finishTBD, TimeM.time_bind]
      have hvt : (vget sEnd.removed r₀).time = 1 := rfl
      have hvr : (vget sEnd.removed r₀).ret = sEnd.removed[r₀] := rfl
      simp only [hvt, hvr]
      cases hr0 : sEnd.removed[r₀]
      · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, TimeM.ret_pure, List.length_cons]
        have hcol := collectSubtree_time_pot st.children fuel sEnd.removed r₀ hr0
          (by have := remPot_le_three_mul hinv sEnd.removed; omega)
        omega
      · simp only [↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_pure]
        omega
    have hv1 : (vinit n false).time = n + 1 := rfl
    have hv2 : (vinit n (none : Option ℕ)).time = n + 1 := rfl
    have hbuild_eq : (buildTBD A.adj).time =
        (runDFS A.adj [r₀]).time + ((vinit n false).time + ((vinit n (none : Option ℕ)).time +
          ((vinit n (none : Option ℕ)).time +
            ((listFoldM st.preorder s0 (processTBDVertex A.adj st fuel)).time +
              (finishTBD st fuel sEnd r₀).time)))) := by
      simp only [buildTBD, hn, ↓reduceDIte, TimeM.time_bind]
      rfl
    rw [hbuild_eq]
    have htf : (listFoldM st.preorder s0 (processTBDVertex A.adj st fuel)).time +
        4 * remPot st.children sEnd.removed [] ≤
        4 * remPot st.children s0.removed [] +
          (st.preorder.map fun r => 2 * (A.adj[r]).length + 11 * (st.children[r]).length + 14).sum +
          1 := ht_fold
    omega
  · simp [buildTBD, hn]

/-- `maxOpt none x = x`. -/
theorem maxOpt_none_left (x : Option ℕ) : maxOpt none x = x := by
  cases x <;> rfl

/-- `maxOpt x none = x`. -/
theorem maxOpt_none_right (x : Option ℕ) : maxOpt x none = x := by
  cases x <;> rfl

/-- `maxOpt (some x) (some y) = some (max x y)`. -/
theorem maxOpt_some_some (x y : ℕ) : maxOpt (some x) (some y) = some (max x y) := by
  rfl

/-- Characterization of `DownwardClosed`. -/
theorem downwardClosed_iff {n : ℕ} {parent : Vector (Fin n) n} {rem : Vector Bool n} :
    DownwardClosed parent rem ↔
      ∀ u v : Fin n, IsAnc parent u v → rem[u] = true → rem[v] = true :=
  Iff.rfl

/-- Applying downward-closure along an ancestor relation. -/
theorem DownwardClosed.apply {n : ℕ} {parent : Vector (Fin n) n} {rem : Vector Bool n}
    (h : DownwardClosed parent rem) {u v : Fin n} (hanc : IsAnc parent u v) (hu : rem[u] = true) :
    rem[v] = true :=
  h u v hanc hu

/-- Functional `List.foldl` characterization of `peelIOCChildren`. -/
theorem peelIOCChildren_ret {n : ℕ} (st : DFSState n) (fuel : ℕ) (r : Fin n) (dr : ℕ)
    (s : TBDState n) :
    (peelIOCChildren st fuel r dr s).ret =
      (st.children[r]).foldl (fun cur c =>
        if cur.removed[c] then cur
        else if cur.maxOdd[c] == some dr then
          let res := (collectSubtree st.children fuel cur.removed c).ret
          { cur with removed := res.1, compsRev := ⟨res.2, true, some r⟩ :: cur.compsRev }
        else cur) s := by
  simp only [peelIOCChildren, vget_bind]
  rw [listFoldM_ret]
  congr 1; funext cur c
  cases cur.removed[c]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (cur.maxOdd[c] == some dr) <;> simp
  · simp

/-- Functional `List.foldl` characterization of `hasEvenBackChild`. -/
theorem hasEvenBackChild_ret {n : ℕ} (st : DFSState n) (r : Fin n) (dr : ℕ) (s : TBDState n) :
    (hasEvenBackChild st r dr s).ret =
      (st.children[r]).foldl (fun found c =>
        if s.removed[c] then found
        else if s.maxEven[c] == some dr then true
        else found) false := by
  simp only [hasEvenBackChild, vget_bind]
  rw [listFoldM_ret]
  congr 1; funext found c
  cases s.removed[c]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (s.maxEven[c] == some dr) <;> simp
  · simp

/-- Functional `List.foldl` characterization of `updateBackDepths`. -/
theorem updateBackDepths_ret {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n)
    (r : Fin n) (dr : ℕ) (s : TBDState n) :
    (updateBackDepths adj st r dr s).ret =
      let p1 := (adj[r]).foldl (fun acc w =>
        if st.depth[w] < dr && w ≠ st.parent[r] then
          if st.depth[w] % 2 == dr % 2 then (maxOpt acc.1 (some st.depth[w]), acc.2)
          else (acc.1, maxOpt acc.2 (some st.depth[w]))
        else acc) (none, none)
      let p2 := (st.children[r]).foldl (fun acc c =>
        if s.removed[c] then acc
        else (maxOpt acc.1 s.maxOdd[c], maxOpt acc.2 s.maxEven[c])) p1
      { s with maxOdd := s.maxOdd.set r p2.1, maxEven := s.maxEven.set r p2.2 } := by
  rw [updateBackDepths, vget_bind, vget_bind]
  dsimp only
  rw [TimeM.ret_bind, vget_bind]
  simp only [TimeM.ret_bind, vset_bind, TimeM.ret_pure]
  have h1 : (listFoldM adj[r] (none, none) fun acc w => do
      let dw ← vget st.depth w
      if (decide (dw < dr) && decide (w ≠ st.parent[r])) = true then
        if (dw % 2 == dr % 2) = true then pure (maxOpt acc.1 (some dw), acc.2)
        else pure (acc.1, maxOpt acc.2 (some dw))
      else pure acc).ret =
      (adj[r]).foldl (fun acc w =>
        if st.depth[w] < dr && w ≠ st.parent[r] then
          if st.depth[w] % 2 == dr % 2 then (maxOpt acc.1 (some st.depth[w]), acc.2)
          else (acc.1, maxOpt acc.2 (some st.depth[w]))
        else acc) (none, none) := by
    rw [listFoldM_ret]
    congr 1; funext acc w
    simp only [vget_bind]
    split_ifs <;> rfl
  have h2 : ∀ p : Option ℕ × Option ℕ,
      (listFoldM st.children[r] p fun acc c => do
        let rc ← vget s.removed c
        if rc = true then pure acc
        else do
          let mo ← vget s.maxOdd c
          let me ← vget s.maxEven c
          pure (maxOpt acc.1 mo, maxOpt acc.2 me)).ret =
      (st.children[r]).foldl (fun acc c =>
        if s.removed[c] then acc
        else (maxOpt acc.1 s.maxOdd[c], maxOpt acc.2 s.maxEven[c])) p := by
    intro p
    rw [listFoldM_ret]
    congr 1; funext acc c
    simp only [vget_bind]
    cases s.removed[c] <;> simp
  rw [h1, h2]

/-- Functional characterization of `processTBDVertex`. -/
theorem processTBDVertex_ret {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n)
    (fuel : ℕ) (s : TBDState n) (r : Fin n) :
    (processTBDVertex adj st fuel s r).ret =
      let dr := st.depth[r]
      let s1 := (peelIOCChildren st fuel r dr s).ret
      if (hasEvenBackChild st r dr s1).ret then
        let res := (collectSubtree st.children fuel s1.removed r).ret
        { s1 with removed := res.1, compsRev := ⟨res.2, false, none⟩ :: s1.compsRev }
      else
        (updateBackDepths adj st r dr s1).ret := by
  simp only [processTBDVertex, vget_bind, TimeM.ret_bind]
  split_ifs <;> simp

/-- Functional characterization of `finishTBD`. -/
theorem finishTBD_ret {n : ℕ} (st : DFSState n) (fuel : ℕ) (sEnd : TBDState n) (r₀ : Fin n) :
    (finishTBD st fuel sEnd r₀).ret =
      (if sEnd.removed[r₀] then sEnd.compsRev
       else ⟨(collectSubtree st.children fuel sEnd.removed r₀).ret.2, false, none⟩ ::
         sEnd.compsRev).reverse := by
  simp only [finishTBD, vget_bind]
  cases sEnd.removed[r₀] <;> simp

/-- Functional characterization of `buildTBD` when `0 < n`. -/
theorem buildTBD_ret_pos {n : ℕ} (adj : Vector (List (Fin n)) n) (hn : 0 < n) :
    (buildTBD adj).ret =
      let r₀ : Fin n := ⟨0, hn⟩
      let st := (runDFS adj [r₀]).ret
      let s0 : TBDState n := ⟨(vinit n false).ret, (vinit n none).ret, (vinit n none).ret, []⟩
      let sEnd := (listFoldM st.preorder s0 (processTBDVertex adj st (3 * n + 1))).ret
      (finishTBD st (3 * n + 1) sEnd r₀).ret := by
  simp only [buildTBD, hn, ↓reduceDIte, TimeM.ret_bind]

end Papers.arxiv_2202_13727
