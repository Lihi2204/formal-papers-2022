module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.DirectedTrees
import Mathlib.Data.Nat.Log

/-!
# Heavy Skeleton Construction for Arbitrary-Height Directed Trees

This module implements the streaming Misra–Gries leaf-pruned heavy skeleton (`SkelTree`,
`buildSkelAux`, `locateDeepest`) used in `ArbitraryHeightTrees.lean` to prove Theorem
`thm:arbitrary` (`main.tex:448-450` and Appendix A, `main.tex:940-947`).

## Main definitions

- `bsearchChain`: binary search along a monotone root-to-leaf chain in `≤ ⌊log₂ n⌋ + 1` queries.
- `SkelTree`: induced Hasse skeleton on a subset of vertices containing the root `r`.
- `locateDeepest`: finds the unique deepest ancestor of a query vertex in `T` using at most
  `l * (⌊log₂ n⌋ + 1)` path queries.
- `buildSkelAux`: streams vertices into the skeleton while repeatedly pruning antichains of at
  least `l + 1` leaves whenever the leaf count exceeds `l`.

## Main results

- `eval_locateDeepest`, `countQueries_locateDeepest_le`: correctness and query complexity of
  `locateDeepest`.
- `buildSkelAux_spec`: correctness and `O(n l log n)` query complexity of streaming skeleton
  construction.
- `dipath_missing_le_div`: every dipath of `G` misses at most `⌊n / (l + 1)⌋` vertices from the
  pruned skeleton.
-/

public section

namespace Papers.arxiv_2208_04216

section BinarySearchChain

/-- Binary search along a chain `xs` for the deepest vertex `x ∈ best :: xs` with
`path(x, v) = true`. -/
def bsearchChain {V : Type} (v : V) :
    ℕ → List V → V → Cslib.FreeM (PathQuery V) V
  | 0, _, best => pure best
  | _, [], best => pure best
  | fuel + 1, xs, best =>
      let mid := xs.length / 2
      match xs[mid]? with
      | none => pure best
      | some m => do
          let b ← askPath m v
          if b then bsearchChain v fuel (xs.drop (mid + 1)) m
          else bsearchChain v fuel (xs.take mid) best

/-- Exact logarithmic query bound for `bsearchChain`: at most `Nat.log 2 xs.length + 1` queries. -/
theorem countQueries_bsearchChain_le {V : Type} (G : Digraph V) (v : V) :
    ∀ (k : ℕ) (fuel : ℕ) (xs : List V) (best : V), xs.length = k →
      Cslib.FreeM.countQueries (pathOracle G) (bsearchChain v fuel xs best) ≤
        Nat.log 2 k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel xs best hlen
    cases fuel with
    | zero => simp [bsearchChain]
    | succ fuel =>
      cases xs with
      | nil => simp [bsearchChain]
      | cons x xs' =>
        unfold bsearchChain
        dsimp only
        have hpos : 0 < (x :: xs').length := by simp
        set mid := (x :: xs').length / 2
        have hmid_lt : mid < (x :: xs').length := Nat.div_lt_self hpos (by omega)
        rw [List.getElem?_eq_getElem hmid_lt]
        simp only [Cslib.FreeM.countQueries_bind, countQueries_askPath]
        rw [eval_askPath]
        by_cases h1 : k = 1
        · have hxs : xs' = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          subst hxs
          have hmid0 : mid = 0 := by simp [mid]
          simp only [hmid0]
          split_ifs <;> cases fuel <;> simp [bsearchChain]
        · have hk2 : 2 ≤ k := by omega
          have hmid_eq : mid = k / 2 := by simp [mid, hlen]
          have hlog : Nat.log 2 (k / 2) + 1 = Nat.log 2 k := by
            rw [Nat.log_of_one_lt_of_le (by omega) hk2]
          by_cases hmv : pathQuery G (x :: xs')[mid] v = true
          · rw [ite_eq_left hmv]
            have hdl : ((x :: xs').drop (mid + 1)).length ≤ k / 2 := by
              rw [List.length_drop, hlen, hmid_eq]; omega
            set dlen := ((x :: xs').drop (mid + 1)).length
            have hsub := ih dlen (by omega) fuel ((x :: xs').drop (mid + 1)) (x :: xs')[mid] rfl
            have hmono : Nat.log 2 dlen ≤ Nat.log 2 (k / 2) := Nat.log_mono_right hdl
            omega
          · rw [ite_eq_right hmv]
            have htl : ((x :: xs').take mid).length = k / 2 := by
              rw [List.length_take, hlen, hmid_eq]; omega
            have hsub := ih (k / 2) (by omega) fuel ((x :: xs').take mid) best htl
            omega

/-- Correctness of `bsearchChain` on any monotone chain `xs` below `best`. -/
theorem eval_bsearchChain {V : Type} {G : Digraph V} (v : V) :
    ∀ (k : ℕ) (fuel : ℕ) (xs : List V) (best : V),
      xs.length = k → k ≤ fuel →
      (∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
        i ≤ j → Relation.ReflTransGen G.Adj xs[i] xs[j]) →
      Relation.ReflTransGen G.Adj best v →
      (∀ x ∈ xs, Relation.ReflTransGen G.Adj best x) →
      let res := Cslib.FreeM.eval (pathOracle G) (bsearchChain v fuel xs best)
      res ∈ best :: xs ∧ Relation.ReflTransGen G.Adj res v ∧
        ∀ x ∈ xs, Relation.ReflTransGen G.Adj x v → Relation.ReflTransGen G.Adj x res := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel xs best hlen hfuel hchain hbv hbx
    cases xs with
    | nil =>
      cases fuel <;> exact ⟨List.mem_cons_self, hbv, fun _ h => absurd h List.not_mem_nil⟩
    | cons y ys =>
      cases fuel with
      | zero => simp at hlen; omega
      | succ fuel =>
        dsimp only
        unfold bsearchChain
        dsimp only
        have hpos : 0 < (y :: ys).length := by simp
        set mid := (y :: ys).length / 2
        have hmid_lt : mid < (y :: ys).length := Nat.div_lt_self hpos (by omega)
        rw [List.getElem?_eq_getElem hmid_lt]
        simp only [Cslib.FreeM.eval_bind]
        rw [eval_askPath]
        set l := y :: ys
        by_cases hmv : pathQuery G l[mid] v = true
        · rw [ite_eq_left hmv]
          have hmv' : Relation.ReflTransGen G.Adj l[mid] v := pathQuery_eq_true.mp hmv
          have hdl_lt : (l.drop (mid + 1)).length < k := by simp [l, mid] at hlen ⊢; omega
          have hchain' : ∀ (i j : ℕ) (hi : i < (l.drop (mid + 1)).length)
              (hj : j < (l.drop (mid + 1)).length), i ≤ j →
              Relation.ReflTransGen G.Adj (l.drop (mid + 1))[i] (l.drop (mid + 1))[j] := by
            intro i j hi hj hij
            simp only [List.getElem_drop]
            exact hchain (mid + 1 + i) (mid + 1 + j) (by simp at hi; omega)
              (by simp at hj; omega) (by omega)
          have hbx' : ∀ x ∈ l.drop (mid + 1), Relation.ReflTransGen G.Adj l[mid] x := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            simp only [List.getElem_drop]
            exact hchain mid (mid + 1 + i) hmid_lt (by simp at hi; omega) (by omega)
          obtain ⟨hmem, hrv, hmax⟩ := ih _ hdl_lt fuel (l.drop (mid + 1)) l[mid] rfl (by omega)
            hchain' hmv' hbx'
          refine ⟨?_, hrv, ?_⟩
          · rcases List.mem_cons.mp hmem with hEq | hmem'
            · rw [hEq]; exact List.mem_cons_of_mem best (List.getElem_mem hmid_lt)
            · exact List.mem_cons_of_mem best (List.mem_of_mem_drop hmem')
          · intro x hx hxv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            by_cases him : i ≤ mid
            · have hres_from_mid : Relation.ReflTransGen G.Adj l[mid]
                  (Cslib.FreeM.eval (pathOracle G)
                    (bsearchChain v fuel (l.drop (mid + 1)) l[mid])) := by
                rcases List.mem_cons.mp hmem with hEq | hmem'
                · rw [hEq]
                · exact hbx' _ hmem'
              exact (hchain i mid hi hmid_lt him).trans hres_from_mid
            · have hmem_drop : l[i] ∈ l.drop (mid + 1) := by
                have hidx : i - (mid + 1) < (l.drop (mid + 1)).length := by
                  rw [List.length_drop]; simp only [l] at hi ⊢; omega
                have : (l.drop (mid + 1))[i - (mid + 1)] = l[i] := by
                  simp only [List.getElem_drop]
                  congr 1; omega
                rw [← this]
                exact List.getElem_mem hidx
              exact hmax l[i] hmem_drop hxv
        · rw [ite_eq_right hmv]
          have hnotmv : ¬Relation.ReflTransGen G.Adj l[mid] v :=
            pathQuery_eq_false.mp (Bool.eq_false_iff.mpr hmv)
          have htl_lt : (l.take mid).length < k := by simp [l, mid] at hlen ⊢; omega
          have hchain' : ∀ (i j : ℕ) (hi : i < (l.take mid).length)
              (hj : j < (l.take mid).length), i ≤ j →
              Relation.ReflTransGen G.Adj (l.take mid)[i] (l.take mid)[j] := by
            intro i j hi hj hij
            simp only [List.getElem_take]
            exact hchain i j (by simp at hi; omega) (by simp at hj; omega) hij
          have hbx' : ∀ x ∈ l.take mid, Relation.ReflTransGen G.Adj best x := fun x hx =>
            hbx x (List.mem_of_mem_take hx)
          obtain ⟨hmem, hrv, hmax⟩ := ih _ htl_lt fuel (l.take mid) best rfl (by omega)
            hchain' hbv hbx'
          refine ⟨?_, hrv, ?_⟩
          · rcases List.mem_cons.mp hmem with hEq | hmem'
            · rw [hEq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem best (List.mem_of_mem_take hmem')
          · intro x hx hxv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            by_cases him : i < mid
            · have hmem_take : l[i] ∈ l.take mid := by
                have hidx : i < (l.take mid).length := by
                  rw [List.length_take]; simp only [l] at hi ⊢; omega
                have : (l.take mid)[i] = l[i] := List.getElem_take
                rw [← this]
                exact List.getElem_mem hidx
              exact hmax l[i] hmem_take hxv
            · exfalso
              exact hnotmv ((hchain mid i hmid_lt hi (by omega)).trans hxv)

end BinarySearchChain

/-! ## Heavy Skeleton Construction via Misra–Gries Leaf Pruning -/

section HeavySkeleton

private theorem trans_reflTransGen {V : Type} {G : Digraph V} {a b c : V}
    (h1 : Relation.TransGen G.Adj a b) (h2 : Relation.ReflTransGen G.Adj b c) :
    Relation.TransGen G.Adj a c := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with rfl | h2'
  · exact h1
  · exact h1.trans h2'

private theorem isChain_transGen_nodup {V : Type} {G : Digraph V} (hDAG : IsDAG G) :
    ∀ {l : List V}, l.IsChain (Relation.TransGen G.Adj) → l.Nodup := by
  intro l hl
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    cases as with
    | nil => exact List.nodup_singleton a
    | cons b bs =>
      rw [List.isChain_cons_cons] at hl
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hl.2⟩
      have hba : Relation.ReflTransGen G.Adj b a := by
        have h2 := hl.2
        clear hl ih
        induction bs generalizing b with
        | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact .refl
        | cons c cs ih2 =>
          rw [List.isChain_cons_cons] at h2
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact .refl
          · exact h2.1.to_reflTransGen.trans (ih2 c hmem' h2.2)
      exact hDAG.irrefl a (trans_reflTransGen hl.1 hba)

private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Induced Hasse skeleton on a subset of vertices containing `r`. -/
structure SkelTree (V : Type) where
  /-- Duplicate-free list of vertices currently in the skeleton (always containing `r`). -/
  verts : List V
  /-- Parent function in the induced Hasse diagram (`par r = r`). -/
  par : V → V

/-- Leaves of `T` other than the root `r`. -/
def skelLeaves {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) : List V :=
  (T.verts.erase r).filter fun u => T.verts.all fun w => decide (w = r ∨ T.par w ≠ u)

/-- A singleton skeleton `{r}` has no non-root leaves. -/
theorem skelLeaves_singleton {V : Type} [DecidableEq V] (r : V) :
    skelLeaves ⟨[r], fun _ => r⟩ r = [] := by
  simp [skelLeaves]

/-- Children of `a` in `T`. -/
def skelChildren {V : Type} [DecidableEq V] (T : SkelTree V) (r a : V) : List V :=
  (T.verts.erase r).filter fun c => decide (T.par c = a)

/-- Walk up `T.par` from `u` to `r` (reversed chain). -/
def skelAncRev {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) : ℕ → V → List V
  | 0, u => [u]
  | fuel + 1, u => if u = r then [r] else u :: skelAncRev T r fuel (T.par u)

/-- Root-to-`u` chain in `T`. -/
def skelChain {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) (fuel : ℕ) (u : V) : List V :=
  (skelAncRev T r fuel u).reverse

/-- Depth of `u` in `T` (length of its ancestor chain). -/
def skelDepth {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) (fuel : ℕ) (u : V) : ℕ :=
  (skelAncRev T r fuel u).length

/-- Repeatedly prune all leaves whenever the leaf count exceeds `l`. -/
def pruneLeaves {V : Type} [DecidableEq V] (r : V) (l : ℕ) : ℕ → SkelTree V → SkelTree V
  | 0, T => T
  | fuel + 1, T =>
      let L := skelLeaves T r
      if L.length ≤ l then T
      else pruneLeaves r l fuel ⟨T.verts.filter fun x => decide (x ∉ L), T.par⟩

/-- Core Hasse invariant for `SkelTree V` inside an arborescence `G` rooted at `r` (without the
leaf-count bound, used before pruning). -/
structure SkelHasseInv {V : Type} (G : Digraph V) (r : V) (T : SkelTree V) : Prop where
  /-- The vertex list of the skeleton has no duplicates. -/
  nodup : T.verts.Nodup
  /-- The root belongs to the skeleton. -/
  root_mem : r ∈ T.verts
  /-- The root is its own skeleton parent. -/
  par_root : T.par r = r
  /-- Every non-root skeleton vertex has its parent inside the skeleton. -/
  par_mem : ∀ u ∈ T.verts, u ≠ r → T.par u ∈ T.verts
  /-- Every non-root skeleton vertex is strictly reachable from its skeleton parent in `G`. -/
  par_trans : ∀ u ∈ T.verts, u ≠ r → Relation.TransGen G.Adj (T.par u) u
  /-- The skeleton parent is the deepest proper ancestor of `u` in `T.verts`. -/
  par_max : ∀ u ∈ T.verts, u ≠ r → ∀ w ∈ T.verts,
    Relation.TransGen G.Adj w u → Relation.ReflTransGen G.Adj w (T.par u)

private theorem mem_skelLeaves_iff {V : Type} [DecidableEq V] {T : SkelTree V} {r u : V}
    (hnd : T.verts.Nodup) :
    u ∈ skelLeaves T r ↔ u ∈ T.verts ∧ u ≠ r ∧ ∀ w ∈ T.verts, w ≠ r → T.par w ≠ u := by
  simp only [skelLeaves, List.mem_filter, hnd.mem_erase_iff, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hne, hu⟩, h⟩
    exact ⟨hu, hne, fun w hw hwr => (h w hw).resolve_left hwr⟩
  · rintro ⟨hu, hne, h⟩
    refine ⟨⟨hne, hu⟩, fun w hw => ?_⟩
    by_cases hwr : w = r
    · exact Or.inl hwr
    · exact Or.inr (h w hw hwr)

private theorem mem_skelChildren_iff {V : Type} [DecidableEq V] {T : SkelTree V} {r a c : V}
    (hnd : T.verts.Nodup) :
    c ∈ skelChildren T r a ↔ c ∈ T.verts ∧ c ≠ r ∧ T.par c = a := by
  simp only [skelChildren, List.mem_filter, hnd.mem_erase_iff, decide_eq_true_eq]
  tauto

/-- Every `x ∈ T.verts` reaches `r` via `skelAncRev` when `fuel ≥ Fintype.card V`, and every step
along `skelChain` is strictly ordered in `G`. -/
private theorem skelAncRev_spec {V : Type} [Finite V] [DecidableEq V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) {T : SkelTree V} (hT : SkelHasseInv G r T) :
    ∀ {f : V → ℕ}, (∀ a b, G.Adj a b → f a < f b) →
      ∀ (fuel : ℕ) (u : V), u ∈ T.verts → f u ≤ fuel →
      let l := skelAncRev T r fuel u
      l.head? = some u ∧ l.getLast? = some r ∧
      (∀ x ∈ l, x ∈ T.verts) ∧
      (∀ x ∈ l, Relation.ReflTransGen G.Adj x u) ∧
      (∀ x ∈ T.verts, Relation.ReflTransGen G.Adj x u → x ∈ l) ∧
      l.reverse.IsChain (Relation.TransGen G.Adj) := by
  intro f hf fuel
  induction fuel with
  | zero =>
    intro u hu hfu
    have hur : u = r := by
      by_contra hne
      have hlt : f (T.par u) < f u := rank_lt_of_transGen hf (hT.par_trans u hu hne)
      omega
    subst u
    refine ⟨rfl, rfl,
      fun x hx => by simp only [skelAncRev, List.mem_singleton] at hx; exact hx ▸ hu,
      fun x hx => by simp only [skelAncRev, List.mem_singleton] at hx; exact hx ▸ .refl,
      fun x _ hxr => ?_, List.isChain_singleton _⟩
    have hEq : x = r := hG.isDAG.antisymm_reflTransGen hxr (hG.reachable_from_root x)
    simp [skelAncRev, hEq]
  | succ fuel ih =>
    intro u hu hfu
    by_cases hur : u = r
    · subst u
      refine ⟨by simp [skelAncRev], by simp [skelAncRev],
        fun x hx => by
          simp only [skelAncRev, ↓reduceIte, List.mem_singleton] at hx; exact hx ▸ hu,
        fun x hx => by
          simp only [skelAncRev, ↓reduceIte, List.mem_singleton] at hx; exact hx ▸ .refl,
        fun x _ hxr => ?_, by simp [skelAncRev]⟩
      have hEq : x = r := hG.isDAG.antisymm_reflTransGen hxr (hG.reachable_from_root x)
      simp [skelAncRev, hEq]
    · have hpmem : T.par u ∈ T.verts := hT.par_mem u hu hur
      have hptr : Relation.TransGen G.Adj (T.par u) u := hT.par_trans u hu hur
      have hpf : f (T.par u) ≤ fuel := by
        have := rank_lt_of_transGen hf hptr; omega
      obtain ⟨hhd, hlst, hmem, hreach, hall, hch⟩ := ih (T.par u) hpmem hpf
      simp only [skelAncRev, hur, ↓reduceIte]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · cases hp : skelAncRev T r fuel (T.par u) with
        | nil => rw [hp] at hhd; simp at hhd
        | cons a as =>
          rw [List.getLast?_cons_cons]
          exact hp ▸ hlst
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact hmem x hx'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact .refl
        · exact (hreach x hx').trans hptr.to_reflTransGen
      · intro x hx hxu
        by_cases hxe : x = u
        · exact hxe ▸ List.mem_cons_self
        · have htr : Relation.TransGen G.Adj x u :=
            (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hxu, hxe⟩
          exact List.mem_cons_of_mem u (hall x hx (hT.par_max u hu hur x hx htr))
      · rw [List.reverse_cons, List.isChain_append]
        refine ⟨hch, List.isChain_singleton u, fun a ha b hb => ?_⟩
        rw [List.head?_singleton, Option.mem_some_iff] at hb
        subst hb
        rw [List.getLast?_reverse, hhd, Option.mem_some_iff] at ha
        subst ha
        exact hptr

/-- Every `x ∈ T.verts` with `x ≠ r` has a descendant in `skelLeaves T r`. -/
private theorem exists_leaf_descendant_skel {V : Type} [Finite V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) {x : V} (hx : x ∈ T.verts) (hxr : x ≠ r) :
    ∃ u ∈ skelLeaves T r, Relation.ReflTransGen G.Adj x u := by
  let _ := Fintype.ofFinite V
  obtain ⟨f, hlt, hf⟩ := hG.isDAG.exists_rank_fintype
  have haux : ∀ k : ℕ, ∀ y ∈ T.verts, y ≠ r → Fintype.card V - f y = k →
      ∃ u ∈ skelLeaves T r, Relation.ReflTransGen G.Adj y u := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hy hyr hfy
      by_cases hleaf : y ∈ skelLeaves T r
      · exact ⟨y, hleaf, .refl⟩
      · rw [mem_skelLeaves_iff hT.nodup] at hleaf
        push Not at hleaf
        obtain ⟨w, hw, hwr, hpw⟩ := hleaf hy hyr
        have htr : Relation.TransGen G.Adj y w := hpw ▸ hT.par_trans w hw hwr
        have hfl : f y < f w := rank_lt_of_transGen hf htr
        have hfw : f w < Fintype.card V := hlt w
        obtain ⟨u, hu, hwu⟩ := ih (Fintype.card V - f w) (by omega) w hw hwr rfl
        exact ⟨u, hu, htr.to_reflTransGen.trans hwu⟩
  exact haux (Fintype.card V - f x) x hx hxr rfl

/-- `skelLeaves T r` is an antichain in `G` (pairwise incomparable). -/
private theorem skelLeaves_antichain {V : Type} [Finite V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) :
    ∀ u ∈ skelLeaves T r, ∀ w ∈ skelLeaves T r, u ≠ w → ¬Relation.ReflTransGen G.Adj u w := by
  intro u hu w hw hne huw
  let _ := Fintype.ofFinite V
  obtain ⟨f, hlt, hf⟩ := hG.isDAG.exists_rank_fintype
  obtain ⟨huV, hur, huleaf⟩ := (mem_skelLeaves_iff hT.nodup).mp hu
  obtain ⟨hwV, hwr, -⟩ := (mem_skelLeaves_iff hT.nodup).mp hw
  have haux : ∀ k : ℕ, ∀ z ∈ T.verts, f z = k → z ≠ r →
      Relation.TransGen G.Adj u z → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hz hfz hzr huz
      have hup : Relation.ReflTransGen G.Adj u (T.par z) := hT.par_max z hz hzr u huV huz
      by_cases hpEq : T.par z = u
      · exact huleaf z hz hzr hpEq
      · have htr : Relation.TransGen G.Adj u (T.par z) :=
          (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hup, Ne.symm hpEq⟩
        have hpr : T.par z ≠ r := fun hr => by
          have hru := hr ▸ htr
          have hur' := hG.reachable_from_root u
          exact hG.isDAG.irrefl u (trans_reflTransGen hru hur')
        have hflt : f (T.par z) < k := hfz ▸ rank_lt_of_transGen hf (hT.par_trans z hz hzr)
        exact ih (f (T.par z)) hflt (T.par z) (hT.par_mem z hz hzr) rfl hpr htr
  exact haux (f w) w hwV rfl hwr ((hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨huw, hne⟩)

/-- In any Hasse skeleton, every vertex `a` has at most `(skelLeaves T r).length` children. -/
private theorem length_skelChildren_le_leaves {V : Type} [Finite V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) (a : V) :
    (skelChildren T r a).length ≤ (skelLeaves T r).length := by
  classical
  have hnd_c : (skelChildren T r a).Nodup := (hT.nodup.erase r).filter _
  have hnd_l : (skelLeaves T r).Nodup := (hT.nodup.erase r).filter _
  rw [← List.toFinset_card_of_nodup hnd_c, ← List.toFinset_card_of_nodup hnd_l]
  have hch : ∀ c : V, c ∈ (skelChildren T r a).toFinset →
      ∃ u ∈ skelLeaves T r, Relation.ReflTransGen G.Adj c u := by
    intro c hc
    obtain ⟨hcV, hcr, -⟩ := (mem_skelChildren_iff hT.nodup).mp (List.mem_toFinset.mp hc)
    exact exists_leaf_descendant_skel hG hT hcV hcr
  let pick : V → V := fun c => if hc : c ∈ (skelChildren T r a).toFinset then
    (hch c hc).choose else r
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro c hc
    have hc' : c ∈ (skelChildren T r a).toFinset := Finset.mem_coe.mp hc
    simp only [pick, dite_eq_left hc']
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hch c hc').choose_spec.1)
  · intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ (skelChildren T r a).toFinset := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ (skelChildren T r a).toFinset := Finset.mem_coe.mp hc₂
    have h1 := (hch c₁ hc₁').choose_spec.2
    have h2 := (hch c₂ hc₂').choose_spec.2
    have hu_eq : (hch c₁ hc₁').choose = (hch c₂ hc₂').choose := by
      simp only [pick, dite_eq_left hc₁', dite_eq_left hc₂'] at heq
      exact heq
    rw [hu_eq] at h1
    obtain ⟨hc₁V, hc₁r, hp₁⟩ := (mem_skelChildren_iff hT.nodup).mp (List.mem_toFinset.mp hc₁')
    obtain ⟨hc₂V, hc₂r, hp₂⟩ := (mem_skelChildren_iff hT.nodup).mp (List.mem_toFinset.mp hc₂')
    rcases hG.ancestors_total h1 h2 with h12 | h21
    · by_contra hne
      have htr : Relation.TransGen G.Adj c₁ c₂ :=
        (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨h12, hne⟩
      have hle : Relation.ReflTransGen G.Adj c₁ a := hp₂ ▸ hT.par_max c₂ hc₂V hc₂r c₁ hc₁V htr
      have hac₁ : Relation.TransGen G.Adj a c₁ := hp₁ ▸ hT.par_trans c₁ hc₁V hc₁r
      exact hG.isDAG.irrefl a (trans_reflTransGen hac₁ hle)
    · by_contra hne
      have htr : Relation.TransGen G.Adj c₂ c₁ :=
        (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨h21, Ne.symm hne⟩
      have hle : Relation.ReflTransGen G.Adj c₂ a := hp₁ ▸ hT.par_max c₁ hc₁V hc₁r c₂ hc₂V htr
      have hac₂ : Relation.TransGen G.Adj a c₂ := hp₂ ▸ hT.par_trans c₂ hc₂V hc₂r
      exact hG.isDAG.irrefl a (trans_reflTransGen hac₂ hle)

/-- `skelDepth` strictly increases along `Relation.TransGen G.Adj` on `T.verts`. -/
private theorem skelDepth_lt_of_transGen {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) {x y : V} (hx : x ∈ T.verts) (hy : y ∈ T.verts)
    (hxy : Relation.TransGen G.Adj x y) :
    skelDepth T r (Fintype.card V) x < skelDepth T r (Fintype.card V) y := by
  obtain ⟨f, hlt, hf⟩ := hG.isDAG.exists_rank_fintype
  have hspec_x := skelAncRev_spec hG hT hf (Fintype.card V) x hx (hlt x).le
  have hspec_y := skelAncRev_spec hG hT hf (Fintype.card V) y hy (hlt y).le
  have hnd_x : (skelAncRev T r (Fintype.card V) x).Nodup :=
    List.nodup_reverse.mp (isChain_transGen_nodup hG.isDAG hspec_x.2.2.2.2.2)
  have hnd_y : (skelAncRev T r (Fintype.card V) y).Nodup :=
    List.nodup_reverse.mp (isChain_transGen_nodup hG.isDAG hspec_y.2.2.2.2.2)
  have hsub : (skelAncRev T r (Fintype.card V) x).toFinset ⊂
      (skelAncRev T r (Fintype.card V) y).toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y, List.mem_toFinset.mpr (List.mem_of_head? hspec_y.1), fun hyx => ?_⟩
      have hyx' := hspec_x.2.2.2.1 y (List.mem_toFinset.mp hyx)
      exact hG.isDAG.irrefl x (trans_reflTransGen hxy hyx')
    · intro z hz
      have hz' := List.mem_toFinset.mp hz
      exact List.mem_toFinset.mpr (hspec_y.2.2.2.2.1 z (hspec_x.2.2.1 z hz')
        ((hspec_x.2.2.2.1 z hz').trans hxy.to_reflTransGen))
  have hlt_card := Finset.card_lt_card hsub
  rw [List.toFinset_card_of_nodup hnd_x, List.toFinset_card_of_nodup hnd_y] at hlt_card
  exact hlt_card

/-- Locate the deepest ancestor of `v` in `T` by binary searching the root-to-leaf chain for each
leaf in `skelLeaves T r`. -/
def locateDeepestAux {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) (n : ℕ) (v : V) :
    List V → V → Cslib.FreeM (PathQuery V) V
  | [], best => pure best
  | u :: us, best => do
      let cand ← bsearchChain v n (skelChain T r n u) r
      let nextBest := if skelDepth T r n best < skelDepth T r n cand then cand else best
      locateDeepestAux T r n v us nextBest

/-- Wrapper calling `locateDeepestAux` on `skelLeaves T r` starting from `r`. -/
def locateDeepest {V : Type} [DecidableEq V] (T : SkelTree V) (r : V) (n : ℕ) (v : V) :
    Cslib.FreeM (PathQuery V) V :=
  locateDeepestAux T r n v (skelLeaves T r) r

/-- Query bound for `locateDeepest`: at most `(skelLeaves T r).length * (Nat.log 2 n + 1)`. -/
theorem countQueries_locateDeepest_le {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) (v : V) :
    Cslib.FreeM.countQueries (pathOracle G) (locateDeepest T r (Fintype.card V) v) ≤
      (skelLeaves T r).length * (Nat.log 2 (Fintype.card V) + 1) := by
  obtain ⟨f, hlt, hf⟩ := hG.isDAG.exists_rank_fintype
  have haux : ∀ (us : List V) (best : V), (∀ u ∈ us, u ∈ T.verts) →
      Cslib.FreeM.countQueries (pathOracle G)
        (locateDeepestAux T r (Fintype.card V) v us best) ≤
        us.length * (Nat.log 2 (Fintype.card V) + 1) := by
    intro us
    induction us with
    | nil => intro best _; simp [locateDeepestAux]
    | cons u us ih =>
      intro best hus
      simp only [locateDeepestAux, Cslib.FreeM.countQueries_bind, List.length_cons]
      have huV : u ∈ T.verts := hus u List.mem_cons_self
      have hspec := skelAncRev_spec hG hT hf (Fintype.card V) u huV (hlt u).le
      have hchain_len : (skelChain T r (Fintype.card V) u).length ≤ Fintype.card V := by
        unfold skelChain
        rw [List.length_reverse]
        have hnd : (skelAncRev T r (Fintype.card V) u).Nodup :=
          List.nodup_reverse.mp (isChain_transGen_nodup hG.isDAG hspec.2.2.2.2.2)
        exact hnd.length_le_card
      have hq1 := countQueries_bsearchChain_le G v _ (Fintype.card V)
        (skelChain T r (Fintype.card V) u) r rfl
      have hmono : Nat.log 2 (skelChain T r (Fintype.card V) u).length ≤
          Nat.log 2 (Fintype.card V) := Nat.log_mono_right hchain_len
      set cand := Cslib.FreeM.eval (pathOracle G)
        (bsearchChain v (Fintype.card V) (skelChain T r (Fintype.card V) u) r)
      set nextBest := if skelDepth T r (Fintype.card V) best <
          skelDepth T r (Fintype.card V) cand then cand else best
      have hq2 := ih nextBest (fun w hw => hus w (List.mem_cons_of_mem u hw))
      calc Cslib.FreeM.countQueries (pathOracle G)
              (bsearchChain v (Fintype.card V) (skelChain T r (Fintype.card V) u) r) +
            Cslib.FreeM.countQueries (pathOracle G)
              (locateDeepestAux T r (Fintype.card V) v us nextBest)
          ≤ (Nat.log 2 (Fintype.card V) + 1) + us.length * (Nat.log 2 (Fintype.card V) + 1) :=
            Nat.add_le_add (by omega) hq2
        _ = (us.length + 1) * (Nat.log 2 (Fintype.card V) + 1) := by ring
  exact haux (skelLeaves T r) r fun u hu => ((mem_skelLeaves_iff hT.nodup).mp hu).1

/-- Correctness of `locateDeepest`: returns the unique deepest ancestor of `v` in `T.verts`. -/
theorem eval_locateDeepest {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {T : SkelTree V}
    (hT : SkelHasseInv G r T) (v : V) :
    let a := Cslib.FreeM.eval (pathOracle G) (locateDeepest T r (Fintype.card V) v)
    a ∈ T.verts ∧ Relation.ReflTransGen G.Adj a v ∧
      ∀ x ∈ T.verts, Relation.ReflTransGen G.Adj x v → Relation.ReflTransGen G.Adj x a := by
  obtain ⟨f, hlt, hf⟩ := hG.isDAG.exists_rank_fintype
  have hchain_mono : ∀ {l : List V}, l.IsChain (Relation.TransGen G.Adj) →
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        i ≤ j → Relation.ReflTransGen G.Adj l[i] l[j] := by
    intro l
    induction l with
    | nil => intro _ _ _ hi; simp at hi
    | cons a as ih =>
      intro hch i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => exact .refl
        | succ j' =>
          cases as with
          | nil => simp at hj
          | cons b bs =>
            rw [List.isChain_cons_cons] at hch
            have h1 := ih hch.2 0 j' (by simp)
              (by simp only [List.length_cons] at hj ⊢; omega) (Nat.zero_le _)
            exact hch.1.to_reflTransGen.trans h1
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hch.tail i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
  have haux : ∀ (us : List V) (best : V),
      (∀ u ∈ us, u ∈ T.verts) →
      best ∈ T.verts → Relation.ReflTransGen G.Adj best v →
      let a := Cslib.FreeM.eval (pathOracle G) (locateDeepestAux T r (Fintype.card V) v us best)
      a ∈ T.verts ∧ Relation.ReflTransGen G.Adj a v ∧
        Relation.ReflTransGen G.Adj best a ∧
        ∀ u ∈ us, ∀ x ∈ skelChain T r (Fintype.card V) u,
          Relation.ReflTransGen G.Adj x v → Relation.ReflTransGen G.Adj x a := by
    intro us
    induction us with
    | nil =>
      intro best _ hbm hbv
      exact ⟨hbm, hbv, .refl, fun _ h => absurd h List.not_mem_nil⟩
    | cons u us ih =>
      intro best hus hbm hbv
      simp only [locateDeepestAux, Cslib.FreeM.eval_bind]
      have huV : u ∈ T.verts := hus u List.mem_cons_self
      have hspec := skelAncRev_spec hG hT hf (Fintype.card V) u huV (hlt u).le
      have hlen_le : (skelChain T r (Fintype.card V) u).length ≤ Fintype.card V := by
        unfold skelChain
        rw [List.length_reverse]
        have hnd : (skelAncRev T r (Fintype.card V) u).Nodup :=
          List.nodup_reverse.mp (isChain_transGen_nodup hG.isDAG hspec.2.2.2.2.2)
        exact hnd.length_le_card
      obtain ⟨hcmem, hcv, hcmax⟩ := eval_bsearchChain v _ (Fintype.card V)
        (skelChain T r (Fintype.card V) u) r rfl hlen_le (hchain_mono hspec.2.2.2.2.2)
        (hG.reachable_from_root v) (fun x _ => hG.reachable_from_root x)
      set cand := Cslib.FreeM.eval (pathOracle G)
        (bsearchChain v (Fintype.card V) (skelChain T r (Fintype.card V) u) r)
      have hcandV : cand ∈ T.verts := by
        rcases List.mem_cons.mp hcmem with hEq | hmem'
        · exact hEq ▸ hT.root_mem
        · exact hspec.2.2.1 cand (List.mem_reverse.mp hmem')
      set nextBest := if skelDepth T r (Fintype.card V) best <
          skelDepth T r (Fintype.card V) cand then cand else best
      have hbest_le : Relation.ReflTransGen G.Adj best nextBest ∧
          Relation.ReflTransGen G.Adj cand nextBest ∧
          nextBest ∈ T.verts ∧ Relation.ReflTransGen G.Adj nextBest v := by
        rcases hG.ancestors_total hbv hcv with hbc | hcb
        · by_cases heq : best = cand
          · subst heq
            simp [nextBest, hbm, hbv, Relation.ReflTransGen.refl]
          · have hlt_d := skelDepth_lt_of_transGen hG hT hbm hcandV
              ((hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hbc, heq⟩)
            simp [nextBest, hlt_d, hbc, hcandV, hcv, Relation.ReflTransGen.refl]
        · by_cases heq : cand = best
          · subst heq
            simp [nextBest, hbm, hbv, Relation.ReflTransGen.refl]
          · have hlt_d := skelDepth_lt_of_transGen hG hT hcandV hbm
              ((hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hcb, heq⟩)
            have hnot : ¬skelDepth T r (Fintype.card V) best <
                skelDepth T r (Fintype.card V) cand := by omega
            simp [nextBest, hnot, hcb, hbm, hbv, Relation.ReflTransGen.refl]
      obtain ⟨haV, hav, hna, hall⟩ := ih nextBest
        (fun w hw => hus w (List.mem_cons_of_mem u hw)) hbest_le.2.2.1 hbest_le.2.2.2
      refine ⟨haV, hav, hbest_le.1.trans hna, fun w hw x hx hxv => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact (hcmax x hx hxv).trans (hbest_le.2.1.trans hna)
      · exact hall w hw' x hx hxv
  obtain ⟨haV, hav, -, hall⟩ := haux (skelLeaves T r) r
    (fun u hu => ((mem_skelLeaves_iff hT.nodup).mp hu).1) hT.root_mem (hG.reachable_from_root v)
  refine ⟨haV, hav, fun x hx hxv => ?_⟩
  by_cases hxr : x = r
  · exact hxr ▸ hG.reachable_from_root _
  · obtain ⟨u, huL, hxu⟩ := exists_leaf_descendant_skel hG hT hx hxr
    have huV := ((mem_skelLeaves_iff hT.nodup).mp huL).1
    have hspec := skelAncRev_spec hG hT hf (Fintype.card V) u huV (hlt u).le
    have hx_chain : x ∈ skelChain T r (Fintype.card V) u :=
      List.mem_reverse.mpr (hspec.2.2.2.2.1 x hx hxu)
    exact hall u huL x hx_chain hxv

/-- Query which elements of `cs` are descendants of `v`. -/
def filterChildrenBelow {V : Type} (v : V) : List V → Cslib.FreeM (PathQuery V) (List V)
  | [] => pure []
  | c :: cs => do
      let b ← askPath v c
      let rest ← filterChildrenBelow v cs
      pure (if b then c :: rest else rest)

private theorem countQueries_filterChildrenBelow {V : Type} (G : Digraph V) (v : V)
    (cs : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (filterChildrenBelow v cs) = cs.length := by
  induction cs with
  | nil => simp [filterChildrenBelow]
  | cons c cs ih => simp [filterChildrenBelow, ih]; omega

private theorem eval_filterChildrenBelow {V : Type} (G : Digraph V) (v : V) (cs : List V) :
    Cslib.FreeM.eval (pathOracle G) (filterChildrenBelow v cs) =
      cs.filter fun c => pathQuery G v c := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterChildrenBelow, Cslib.FreeM.eval_bind, eval_askPath, ih,
      Cslib.FreeM.eval_pure, List.filter_cons]

/-- Insert one vertex `v ∉ T.verts` into the skeleton and prune leaves if `> l`. -/
def insertSkel {V : Type} [DecidableEq V] (r : V) (l n : ℕ) (T : SkelTree V) (v : V) :
    Cslib.FreeM (PathQuery V) (SkelTree V) := do
  let a ← locateDeepest T r n v
  let below ← filterChildrenBelow v (skelChildren T r a)
  let T' : SkelTree V :=
    ⟨v :: T.verts, fun x => if x = v then a else if x ∈ below then v else T.par x⟩
  pure (pruneLeaves r l n T')

/-- Stream a list of vertices into the skeleton. -/
def buildSkelAux {V : Type} [DecidableEq V] (r : V) (l n : ℕ) :
    SkelTree V → List V → Cslib.FreeM (PathQuery V) (SkelTree V)
  | T, [] => pure T
  | T, v :: vs => do
      let T' ← insertSkel r l n T v
      buildSkelAux r l n T' vs

/-- Misra–Gries invariant for streaming skeleton construction. -/
structure StreamInv {V : Type} [DecidableEq V] (G : Digraph V) (r : V) (l : ℕ)
    (seen : List V) (T : SkelTree V) : Prop where
  /-- Hasse diagram invariant on `T`. -/
  hasse : SkelHasseInv G r T
  /-- At most `l` leaves remain in `T`. -/
  leaves_le : (skelLeaves T r).length ≤ l
  /-- Every skeleton vertex is either `r` or has been seen. -/
  verts_sub : ∀ x ∈ T.verts, x = r ∨ x ∈ seen
  /-- Seen vertices absent from `T` are partitioned into pairwise-disjoint antichains of size
  at least `l + 1`. -/
  exists_antichains : ∃ As : List (Finset V),
    (∀ A ∈ As, l + 1 ≤ A.card) ∧
    (∀ A ∈ As, ∀ x ∈ A, x ∈ seen ∧ x ∉ T.verts) ∧
    (∀ A ∈ As, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Relation.ReflTransGen G.Adj x y) ∧
    As.Pairwise Disjoint ∧
    (∀ x ∈ seen, x ∈ T.verts ∨ ∃ A ∈ As, x ∈ A)

/-- Deleting `skelLeaves T r` preserves `SkelHasseInv` and appends an antichain of size `≥ l + 1`.
-/
private theorem pruneLeaves_spec {V : Type} [Finite V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {l : ℕ} (hl : 1 ≤ l) :
    ∀ (k : ℕ) (fuel : ℕ) (seen : List V) (T : SkelTree V),
      T.verts.length = k → k ≤ fuel →
      SkelHasseInv G r T →
      (∀ x ∈ T.verts, x = r ∨ x ∈ seen) →
      (∃ As : List (Finset V),
        (∀ A ∈ As, l + 1 ≤ A.card) ∧
        (∀ A ∈ As, ∀ x ∈ A, x ∈ seen ∧ x ∉ T.verts) ∧
        (∀ A ∈ As, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Relation.ReflTransGen G.Adj x y) ∧
        As.Pairwise Disjoint ∧
        (∀ x ∈ seen, x ∈ T.verts ∨ ∃ A ∈ As, x ∈ A)) →
      StreamInv G r l seen (pruneLeaves r l fuel T) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel seen T hlen hfuel hT hsub hAs
    cases fuel with
    | zero =>
      have hpos : 1 ≤ T.verts.length := List.length_pos_of_mem hT.root_mem
      omega
    | succ fuel =>
      simp only [pruneLeaves]
      set L := skelLeaves T r
      by_cases hle : L.length ≤ l
      · simp only [hle, ↓reduceIte]
        exact ⟨hT, hle, hsub, hAs⟩
      · simp only [hle, ↓reduceIte]
        have hL_ge : l + 1 ≤ L.length := by omega
        have hL_nd : L.Nodup := (hT.nodup.erase r).filter _
        set T' : SkelTree V := ⟨T.verts.filter fun x => decide (x ∉ L), T.par⟩
        have hr_not_L : r ∉ L := fun h => ((mem_skelLeaves_iff hT.nodup).mp h).2.1 rfl
        have hT'_hasse : SkelHasseInv G r T' := by
          refine ⟨hT.nodup.filter _, List.mem_filter.mpr ⟨hT.root_mem, by simp [hr_not_L]⟩,
            hT.par_root, ?_, ?_, ?_⟩
          · intro u hu hur
            have huT : u ∈ T.verts := (List.mem_filter.mp hu).1
            refine List.mem_filter.mpr ⟨hT.par_mem u huT hur, ?_⟩
            simp only [decide_eq_true_eq]
            intro hpL
            exact ((mem_skelLeaves_iff hT.nodup).mp hpL).2.2 u huT hur rfl
          · intro u hu hur
            exact hT.par_trans u (List.mem_filter.mp hu).1 hur
          · intro u hu hur w hw hwu
            exact hT.par_max u (List.mem_filter.mp hu).1 hur w (List.mem_filter.mp hw).1 hwu
        have hT'_lt : T'.verts.length < k := by
          have hsub_len := length_filter_add_not (fun x => decide (x ∉ L)) T.verts
          have hL_pos : 0 < L.length := by omega
          obtain ⟨u0, hu0⟩ := List.exists_mem_of_length_pos hL_pos
          have hu0T : u0 ∈ T.verts := ((mem_skelLeaves_iff hT.nodup).mp hu0).1
          have hnot_pos : 0 < (T.verts.filter fun x => !decide (x ∉ L)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hu0T, by simp [hu0]⟩)
          change (T.verts.filter fun x => decide (x ∉ L)).length < k
          omega
        obtain ⟨As, hAcard, hAsub, hAanti, hAdisj, hAcov⟩ := hAs
        have hAs' : ∃ As' : List (Finset V),
            (∀ A ∈ As', l + 1 ≤ A.card) ∧
            (∀ A ∈ As', ∀ x ∈ A, x ∈ seen ∧ x ∉ T'.verts) ∧
            (∀ A ∈ As', ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Relation.ReflTransGen G.Adj x y) ∧
            As'.Pairwise Disjoint ∧
            (∀ x ∈ seen, x ∈ T'.verts ∨ ∃ A ∈ As', x ∈ A) := by
          refine ⟨L.toFinset :: As, ?_, ?_, ?_, ?_, ?_⟩
          · intro A hA
            rcases List.mem_cons.mp hA with rfl | hA'
            · rw [List.toFinset_card_of_nodup hL_nd]; exact hL_ge
            · exact hAcard A hA'
          · intro A hA x hx
            rcases List.mem_cons.mp hA with rfl | hA'
            · have hxL : x ∈ L := List.mem_toFinset.mp hx
              obtain ⟨hxT, hxr, -⟩ := (mem_skelLeaves_iff hT.nodup).mp hxL
              exact ⟨(hsub x hxT).resolve_left hxr, fun hx' =>
                (by simpa [T'] using (List.mem_filter.mp hx').2 : x ∉ L) hxL⟩
            · obtain ⟨hxs, hxnotT⟩ := hAsub A hA' x hx
              exact ⟨hxs, fun hx' => hxnotT (List.mem_filter.mp hx').1⟩
          · intro A hA x hx y hy hne
            rcases List.mem_cons.mp hA with rfl | hA'
            · exact skelLeaves_antichain hG hT x (List.mem_toFinset.mp hx)
                y (List.mem_toFinset.mp hy) hne
            · exact hAanti A hA' x hx y hy hne
          · refine List.pairwise_cons.mpr ⟨fun A hA => ?_, hAdisj⟩
            rw [Finset.disjoint_left]
            intro x hxL hxA
            exact (hAsub A hA x hxA).2 ((mem_skelLeaves_iff hT.nodup).mp
              (List.mem_toFinset.mp hxL)).1
          · intro x hx
            by_cases hxL : x ∈ L
            · exact Or.inr ⟨L.toFinset, List.mem_cons_self, List.mem_toFinset.mpr hxL⟩
            · rcases hAcov x hx with hxT | ⟨A, hA, hxA⟩
              · exact Or.inl (List.mem_filter.mpr ⟨hxT, by simp [hxL]⟩)
              · exact Or.inr ⟨A, List.mem_cons_of_mem _ hA, hxA⟩
        exact ih T'.verts.length hT'_lt fuel seen T' rfl (by omega) hT'_hasse
          (fun x hx => hsub x (List.mem_filter.mp hx).1) hAs'

/-- Correctness and query bound of `insertSkel`. -/
private theorem insertSkel_spec {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {l : ℕ} (hl : 1 ≤ l)
    {seen : List V} {T : SkelTree V} (hinv : StreamInv G r l seen T)
    {v : V} (hvr : v ≠ r) (hvnot : v ∉ seen) :
    StreamInv G r l (v :: seen)
      (Cslib.FreeM.eval (pathOracle G) (insertSkel r l (Fintype.card V) T v)) ∧
    Cslib.FreeM.countQueries (pathOracle G) (insertSkel r l (Fintype.card V) T v) ≤
      l * (Nat.log 2 (Fintype.card V) + 2) := by
  simp only [insertSkel, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
    Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure, Nat.add_zero]
  set a := Cslib.FreeM.eval (pathOracle G) (locateDeepest T r (Fintype.card V) v)
  obtain ⟨haV, hav, hamax⟩ := eval_locateDeepest hG hinv.hasse v
  rw [eval_filterChildrenBelow, countQueries_filterChildrenBelow]
  set below := (skelChildren T r a).filter fun c => pathQuery G v c
  have hvnotT : v ∉ T.verts := fun hv => (hinv.verts_sub v hv).elim hvr hvnot
  have hav_tr : Relation.TransGen G.Adj a v :=
    (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hav, fun h => hvnotT (h ▸ haV)⟩
  set T' : SkelTree V :=
    ⟨v :: T.verts, fun x => if x = v then a else if x ∈ below then v else T.par x⟩
  have hbelow_mem : ∀ c : V, c ∈ below ↔
      c ∈ T.verts ∧ c ≠ r ∧ T.par c = a ∧ Relation.TransGen G.Adj v c := by
    intro c
    simp only [below, List.mem_filter, mem_skelChildren_iff hinv.hasse.nodup, pathQuery_eq_true]
    constructor
    · rintro ⟨⟨hcV, hcr, hpc⟩, hvc⟩
      exact ⟨hcV, hcr, hpc, (hG.isDAG.transGen_iff_reflTransGen_ne).mpr
        ⟨hvc, fun h => hvnotT (h ▸ hcV)⟩⟩
    · rintro ⟨hcV, hcr, hpc, hvc⟩
      exact ⟨⟨hcV, hcr, hpc⟩, hvc.to_reflTransGen⟩
  have hT'_hasse : SkelHasseInv G r T' := by
    refine ⟨List.nodup_cons.mpr ⟨hvnotT, hinv.hasse.nodup⟩,
      List.mem_cons_of_mem v hinv.hasse.root_mem, ?_, ?_, ?_, ?_⟩
    · have hr_not_below : r ∉ below := fun h => ((hbelow_mem r).mp h).2.1 rfl
      simp [T', hvr.symm, hr_not_below, hinv.hasse.par_root]
    · intro u hu hur
      rcases List.mem_cons.mp hu with rfl | huT
      · exact List.mem_cons_of_mem u (by simpa [T'] using haV)
      · have huv : u ≠ v := fun h => hvnotT (h ▸ huT)
        by_cases hub : u ∈ below
        · simp [T', huv, hub]
        · exact List.mem_cons_of_mem v
            (by simpa [T', huv, hub] using hinv.hasse.par_mem u huT hur)
    · intro u hu hur
      rcases List.mem_cons.mp hu with rfl | huT
      · simpa [T'] using hav_tr
      · have huv : u ≠ v := fun h => hvnotT (h ▸ huT)
        by_cases hub : u ∈ below
        · simp only [T', huv, ↓reduceIte, hub]
          exact ((hbelow_mem u).mp hub).2.2.2
        · simp only [T', huv, ↓reduceIte, hub]
          exact hinv.hasse.par_trans u huT hur
    · intro u hu hur w hw hwu
      rcases List.mem_cons.mp hu with rfl | huT
      · simp only [T', ↓reduceIte]
        rcases List.mem_cons.mp hw with rfl | hwT
        · exact absurd hwu (hG.isDAG.irrefl w)
        · exact hamax w hwT hwu.to_reflTransGen
      · have huv : u ≠ v := fun h => hvnotT (h ▸ huT)
        by_cases hub : u ∈ below
        · simp only [T', huv, ↓reduceIte, hub]
          rcases List.mem_cons.mp hw with rfl | hwT
          · exact .refl
          · have hvu : Relation.TransGen G.Adj v u := ((hbelow_mem u).mp hub).2.2.2
            rcases hG.ancestors_total hwu.to_reflTransGen hvu.to_reflTransGen with hwv | hvw
            · exact hwv
            · exfalso
              have hwa : Relation.ReflTransGen G.Adj w a :=
                ((hbelow_mem u).mp hub).2.2.1 ▸ hinv.hasse.par_max u huT hur w hwT hwu
              have hnot : ¬Relation.TransGen G.Adj a w := fun haw =>
                hG.isDAG.irrefl a (trans_reflTransGen haw hwa)
              exact hnot (trans_reflTransGen hav_tr hvw)
        · simp only [T', huv, ↓reduceIte, hub]
          rcases List.mem_cons.mp hw with rfl | hwT
          · have hnot_pa : T.par u ≠ a := fun hpa => hub ((hbelow_mem u).mpr ⟨huT, hur, hpa, hwu⟩)
            have hpuV := hinv.hasse.par_mem u huT hur
            have hpuu := hinv.hasse.par_trans u huT hur
            rcases hG.ancestors_total hwu.to_reflTransGen hpuu.to_reflTransGen with hvp | hpv
            · exact hvp
            · exfalso
              have hpa : Relation.ReflTransGen G.Adj (T.par u) a := hamax (T.par u) hpuV hpv
              have hap : Relation.ReflTransGen G.Adj a (T.par u) :=
                hinv.hasse.par_max u huT hur a haV (hav_tr.trans hwu)
              exact hnot_pa (hG.isDAG.antisymm_reflTransGen hpa hap)
          · exact hinv.hasse.par_max u huT hur w hwT hwu
  have hT'_len : T'.verts.length ≤ Fintype.card V := hT'_hasse.nodup.length_le_card
  obtain ⟨As, hAcard, hAsub, hAanti, hAdisj, hAcov⟩ := hinv.exists_antichains
  have hAs' : ∃ As' : List (Finset V),
      (∀ A ∈ As', l + 1 ≤ A.card) ∧
      (∀ A ∈ As', ∀ x ∈ A, x ∈ v :: seen ∧ x ∉ T'.verts) ∧
      (∀ A ∈ As', ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Relation.ReflTransGen G.Adj x y) ∧
      As'.Pairwise Disjoint ∧
      (∀ x ∈ v :: seen, x ∈ T'.verts ∨ ∃ A ∈ As', x ∈ A) := by
    refine ⟨As, hAcard, ?_, hAanti, hAdisj, ?_⟩
    · intro A hA x hx
      obtain ⟨hxs, hxT⟩ := hAsub A hA x hx
      refine ⟨List.mem_cons_of_mem v hxs, fun hx' => ?_⟩
      rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hvnot hxs
      · exact hxT hx''
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · rcases hAcov x hx' with hxT | hA
        · exact Or.inl (List.mem_cons_of_mem v hxT)
        · exact Or.inr hA
  refine ⟨pruneLeaves_spec hG hl T'.verts.length (Fintype.card V) (v :: seen) T' rfl hT'_len
    hT'_hasse (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxT
      · exact Or.inr List.mem_cons_self
      · exact (hinv.verts_sub x hxT).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem v h)))
    hAs', ?_⟩
  have hq1 := countQueries_locateDeepest_le hG hinv.hasse v
  have hq2 : (skelChildren T r a).length ≤ l :=
    (length_skelChildren_le_leaves hG hinv.hasse a).trans hinv.leaves_le
  have hq1' : Cslib.FreeM.countQueries (pathOracle G) (locateDeepest T r (Fintype.card V) v) ≤
      l * (Nat.log 2 (Fintype.card V) + 1) :=
    hq1.trans (Nat.mul_le_mul_right _ hinv.leaves_le)
  calc Cslib.FreeM.countQueries (pathOracle G) (locateDeepest T r (Fintype.card V) v) +
        (skelChildren T r a).length
      ≤ l * (Nat.log 2 (Fintype.card V) + 1) + l := Nat.add_le_add hq1' hq2
    _ = l * (Nat.log 2 (Fintype.card V) + 2) := by ring

/-- Streaming all of `V \ {r}` produces a skeleton `T` whose complement misses at most
`n / (l + 1)` vertices on every dipath of `G`, using at most `n * l * (⌊log₂ n⌋ + 2)` queries. -/
theorem buildSkelAux_spec {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {l : ℕ} (hl : 1 ≤ l) :
    ∀ (vs seen : List V) (T : SkelTree V),
      vs.Nodup → (∀ v ∈ vs, v ≠ r ∧ v ∉ seen) → StreamInv G r l seen T →
      StreamInv G r l (vs.reverse ++ seen)
        (Cslib.FreeM.eval (pathOracle G) (buildSkelAux r l (Fintype.card V) T vs)) ∧
      Cslib.FreeM.countQueries (pathOracle G) (buildSkelAux r l (Fintype.card V) T vs) ≤
        vs.length * (l * (Nat.log 2 (Fintype.card V) + 2)) := by
  intro vs
  induction vs with
  | nil =>
    intro seen T _ _ hinv
    simpa [buildSkelAux] using hinv
  | cons v vs ih =>
    intro seen T hnd hdisj hinv
    simp only [buildSkelAux, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind,
      List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨hvne, hvseen⟩ := hdisj v List.mem_cons_self
    obtain ⟨hinv', hq1⟩ := insertSkel_spec hG hl hinv hvne hvseen
    obtain ⟨hnd_v, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hdisj' : ∀ w ∈ vs, w ≠ r ∧ w ∉ v :: seen := by
      intro w hw
      obtain ⟨hwr, hwseen⟩ := hdisj w (List.mem_cons_of_mem v hw)
      exact ⟨hwr, fun h => (List.mem_cons.mp h).elim (fun heq => hnd_v (heq ▸ hw)) hwseen⟩
    obtain ⟨hfin, hq2⟩ := ih (v :: seen) _ hnd_vs hdisj' hinv'
    refine ⟨hfin, ?_⟩
    calc Cslib.FreeM.countQueries (pathOracle G) (insertSkel r l (Fintype.card V) T v) +
          Cslib.FreeM.countQueries (pathOracle G) (buildSkelAux r l (Fintype.card V) _ vs)
        ≤ l * (Nat.log 2 (Fintype.card V) + 2) +
          vs.length * (l * (Nat.log 2 (Fintype.card V) + 2)) := Nat.add_le_add hq1 hq2
      _ = (vs.length + 1) * (l * (Nat.log 2 (Fintype.card V) + 2)) := by ring

/-- Key Misra–Gries consequence: every dipath of `G` has at most `|V| / (l + 1)` vertices outside
`T.verts`. -/
theorem dipath_missing_le_div {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsArborescence G r) {l : ℕ}
    {seen : List V} {T : SkelTree V} (hinv : StreamInv G r l seen T)
    (hseen_all : ∀ x : V, x = r ∨ x ∈ seen) {u v : V} {p : List V} (hp : G.IsDipath u v p) :
    (p.filter fun x => decide (x ∉ T.verts)).length ≤ Fintype.card V / (l + 1) := by
  obtain ⟨As, hAcard, -, hAanti, hAdisj, hAcov⟩ := hinv.exists_antichains
  have hsum_card : As.length * (l + 1) ≤ Fintype.card V := by
    let unionF : Finset V → Finset V → Finset V := (· ∪ ·)
    have hmem_fold : ∀ (M : List (Finset V)) (x : V),
        x ∈ M.foldr unionF ∅ → ∃ B ∈ M, x ∈ B := by
      intro M
      induction M with
      | nil => intro _ hx; simp at hx
      | cons B Bs ih2 =>
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxBs
        · exact ⟨B, List.mem_cons_self, hxB⟩
        · obtain ⟨C, hC, hxC⟩ := ih2 x hxBs
          exact ⟨C, List.mem_cons_of_mem B hC, hxC⟩
    have haux : ∀ (L : List (Finset V)), (∀ A ∈ L, l + 1 ≤ A.card) → L.Pairwise Disjoint →
        L.length * (l + 1) ≤ (L.foldr unionF ∅).card := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons A L ih =>
        intro hcard hpw
        obtain ⟨hdisjA, hpwL⟩ := List.pairwise_cons.mp hpw
        have hdisj_fold : Disjoint A (L.foldr unionF ∅) := by
          rw [Finset.disjoint_left]
          intro x hxA hxF
          obtain ⟨B, hB, hxB⟩ := hmem_fold L x hxF
          exact Finset.disjoint_left.mp (hdisjA B hB) hxA hxB
        have hih := ih (fun B hB => hcard B (List.mem_cons_of_mem A hB)) hpwL
        have hA := hcard A List.mem_cons_self
        change (L.length + 1) * (l + 1) ≤ (A ∪ L.foldr unionF ∅).card
        rw [Finset.card_union_of_disjoint hdisj_fold]
        calc (L.length + 1) * (l + 1) = L.length * (l + 1) + (l + 1) := by ring
          _ ≤ (L.foldr unionF ∅).card + A.card := Nat.add_le_add hih hA
          _ = A.card + (L.foldr unionF ∅).card := Nat.add_comm _ _
    exact (haux As hAcard hAdisj).trans (Finset.card_le_univ _)
  set miss := p.filter fun x => decide (x ∉ T.verts)
  have hmiss_nd : miss.Nodup := hp.1.filter _
  have hchain_p : ∀ x ∈ p, ∀ y ∈ p,
      Relation.ReflTransGen G.Adj x y ∨ Relation.ReflTransGen G.Adj y x := by
    intro x hx y hy
    exact hG.ancestors_total (mem_isDipath_reach hp hx).2 (mem_isDipath_reach hp hy).2
  have hmiss_le_As : miss.length ≤ As.length := by
    have hcov_miss : ∀ x ∈ miss, ∃ A ∈ As, x ∈ A := by
      intro x hx
      have hxnotT : x ∉ T.verts := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      have hxr : x ≠ r := fun h => hxnotT (h ▸ hinv.hasse.root_mem)
      exact (hAcov x ((hseen_all x).resolve_left hxr)).resolve_left hxnotT
    classical
    have hex_idx : ∀ x ∈ miss.toFinset, ∃ i : Fin As.length, x ∈ As[i] := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := hcov_miss x (List.mem_toFinset.mp hx)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      exact ⟨⟨i, hi⟩, hxA⟩
    by_cases hme : miss = []
    · simp [hme]
    · obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil miss hme
      obtain ⟨i0, -⟩ := hex_idx x0 (List.mem_toFinset.mpr hx0)
      let f_idx : V → Fin As.length := fun x =>
        if hx : x ∈ miss.toFinset then (hex_idx x hx).choose else i0
      rw [← List.toFinset_card_of_nodup hmiss_nd]
      calc miss.toFinset.card
          ≤ (Finset.univ : Finset (Fin As.length)).card := by
            refine Finset.card_le_card_of_injOn f_idx
              (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun x hx y hy hxy => ?_)
            have hx' := Finset.mem_coe.mp hx
            have hy' := Finset.mem_coe.mp hy
            have heq : (hex_idx x hx').choose = (hex_idx y hy').choose := by
              simp only [f_idx, dite_eq_left hx', dite_eq_left hy'] at hxy
              exact hxy
            have hxA : x ∈ As[(hex_idx x hx').choose] := (hex_idx x hx').choose_spec
            have hyA : y ∈ As[(hex_idx x hx').choose] := by
              have hAeq : As[(hex_idx x hx').choose] = As[(hex_idx y hy').choose] :=
                congrArg (fun i : Fin As.length => As[i]) heq
              rw [hAeq]
              exact (hex_idx y hy').choose_spec
            have hA_mem : As[(hex_idx x hx').choose] ∈ As := List.getElem_mem _
            by_contra hne
            have hxp : x ∈ p := (List.mem_filter.mp (List.mem_toFinset.mp hx')).1
            have hyp : y ∈ p := (List.mem_filter.mp (List.mem_toFinset.mp hy')).1
            rcases hchain_p x hxp y hyp with h1 | h2
            · exact hAanti _ hA_mem x hxA y hyA hne h1
            · exact hAanti _ hA_mem y hyA x hxA (Ne.symm hne) h2
        _ = As.length := by simp
  exact hmiss_le_As.trans ((Nat.le_div_iff_mul_le (by omega)).mpr hsum_card)

end HeavySkeleton

end Papers.arxiv_2208_04216
