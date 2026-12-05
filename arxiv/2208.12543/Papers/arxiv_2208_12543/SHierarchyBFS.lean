module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.SHierarchyCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Elementary `k`-Fat Elimination Tree Finder (`lem:fat-compute`)

This module proves the full mathematical soundness, completeness, obstruction size bounds, and
elimination-forest conversion for the DFS bounded-search-tree `k`-fat elimination tree finder
(`dfsSolveFat`, `dfsBranchFat`, `dfsFindFatElim`, and `findOptimalFatElim`), together with the
shared list indexing helper `list_getD_eq`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity

/-! ### Capped powers of two and BFS / `growConnected` specifications -/

public section

/-- Convenience lemma: `List.getD` equals `List.getElem` at in-bounds indices. -/
theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Compute `min (2 ^ e) cap` in at most `min e cap` doublings. -/
@[expose] def cappedPow2 (e cap : ℕ) : ℕ :=
  (fun x => min (2 * x) cap)^[min e cap] (min 1 cap)

theorem cappedPow2_eq (e cap : ℕ) : cappedPow2 e cap = min (2 ^ e) cap := by
  have hiter : ∀ t, (fun x => min (2 * x) cap)^[t] (min 1 cap) = min (2 ^ t) cap := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      omega
  unfold cappedPow2
  rw [hiter (min e cap)]
  rcases le_total e cap with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    have h1 : cap ≤ 2 ^ cap := le_of_lt Nat.lt_two_pow_self
    have h2 : cap ≤ 2 ^ e := h1.trans (Nat.pow_le_pow_right (by omega) h)
    omega

/-- DFS connected-obstruction size bound for depth `d' + 1` and bag size `k`. -/
@[expose] def branchObsBound (B : ℕ) : ℕ → ℕ
  | 0 => B
  | r + 1 => B + B * branchObsBound B r

theorem branchObsBound_zero (B : ℕ) : branchObsBound B 0 = B := rfl

theorem branchObsBound_succ (B r : ℕ) :
    branchObsBound B (r + 1) = B + B * branchObsBound B r := rfl

/-- Total connected-obstruction size bound for `dfsSolveFat d' G k S`. -/
@[expose] def dfsObsBound : ℕ → ℕ → ℕ
  | 0, k => k + 1
  | d' + 1, k =>
    let L := 2 ^ ((d' + 2) * k)
    let B := dfsObsBound d' k
    max (L + 1) (branchObsBound B k * (L + 1))

theorem dfsObsBound_zero (k : ℕ) : dfsObsBound 0 k = k + 1 := rfl

theorem dfsObsBound_succ (d' k : ℕ) :
    dfsObsBound (d' + 1) k = (
      let L := 2 ^ ((d' + 2) * k)
      let B := dfsObsBound d' k
      max (L + 1) (branchObsBound B k * (L + 1))
    ) := rfl

theorem growConnected_spec {G : Cslib.Complexity.Graph} {U : List ℕ}
    (hconn : IsConnectedSub G U) (hnd : U.Nodup) :
    ∀ r, r < U.length →
      let R := growConnected G U r
      IsConnectedSub G R ∧ R.Nodup ∧ (∀ v ∈ R, v ∈ U) ∧ R.length = r + 1
  | 0, hlt => by
      cases U with
      | nil => simp at hlt
      | cons u rest =>
        simp only [growConnected_zero, List.take_succ_cons, List.take_zero]
        refine ⟨⟨List.cons_ne_nil _ _, fun a ha b hb => ?_⟩, List.nodup_singleton u,
          fun v hv => by simp [List.mem_singleton.mp hv], rfl⟩
        have ha' : a = u := List.mem_singleton.mp ha
        have hb' : b = u := List.mem_singleton.mp hb
        subst ha'; subst hb'
        exact SimpleGraph.Reachable.refl _
  | r + 1, hlt => by
      obtain ⟨hRconn, hRnd, hRsub, hRlen⟩ := growConnected_spec hconn hnd r (by omega)
      set R := growConnected G U r
      have hex : ∃ v ∈ U, (!(R.any (· == v)) && R.any fun u => isAdjB G u v) = true := by
        have hnot_all : ∃ w ∈ U, w ∉ R := by
          by_contra hall
          push Not at hall
          have hsub : U.toFinset ⊆ R.toFinset := fun x hx =>
            List.mem_toFinset.mpr (hall x (List.mem_toFinset.mp hx))
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hRnd] at hcard
          omega
        obtain ⟨w, hwU, hwR⟩ := hnot_all
        obtain ⟨u₀, hu₀R⟩ := List.exists_mem_of_ne_nil R hRconn.1
        obtain ⟨p⟩ := hconn.2 u₀ (hRsub u₀ hu₀R) w hwU
        have hcross : ∀ {a b : {x // x ∈ U}} (q : (G.toSimpleGraph.induce {x | x ∈ U}).Walk a b),
            a.1 ∈ R → b.1 ∉ R → ∃ x ∈ R, ∃ y ∈ U, y ∉ R ∧ G.toSimpleGraph.Adj x y := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact (hb ha).elim
          | @cons x y z hxy q ih =>
            intro hx hz
            by_cases hy : y.1 ∈ R
            · exact ih hy hz
            · exact ⟨x.1, hx, y.1, y.2, hy, hxy⟩
        obtain ⟨u, huR, v, hvU, hvR, huv⟩ := hcross p hu₀R hwR
        refine ⟨v, hvU, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
          beq_iff_eq]
        refine ⟨fun x hxR hxv => hvR (hxv ▸ hxR), u, huR, (isAdjB_eq_true_iff G u v).mpr huv⟩
      dsimp only [growConnected_zero, growConnected_succ]
      cases hfind : U.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB G u v with
      | none =>
        obtain ⟨v, hvU, hvP⟩ := hex
        exact absurd ((List.find?_eq_none.mp hfind) v hvU) (by simp [hvP])
      | some v =>
        have hvU : v ∈ U := List.mem_of_find?_eq_some hfind
        have hvP := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
          beq_iff_eq] at hvP
        obtain ⟨hvR, u, huR, huv⟩ := hvP
        have hv_notin : v ∉ R := fun h => hvR v h rfl
        have huv_adj : G.toSimpleGraph.Adj u v := (isAdjB_eq_true_iff G u v).mp huv
        refine ⟨⟨List.cons_ne_nil _ _, fun a ha b hb => ?_⟩, List.nodup_cons.mpr ⟨hv_notin, hRnd⟩,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxR
            · exact hvU
            · exact hRsub x hxR, by change (v :: R).length = r + 2; simp [hRlen]⟩
        have hlift : ∀ x (hx : x ∈ R) y (hy : y ∈ R),
            (G.toSimpleGraph.induce {z | z ∈ v :: R}).Reachable
              ⟨x, List.mem_cons_of_mem v hx⟩ ⟨y, List.mem_cons_of_mem v hy⟩ := by
          intro x hx y hy
          obtain ⟨q⟩ := hRconn.2 x hx y hy
          let f : G.toSimpleGraph.induce {z | z ∈ R} →g G.toSimpleGraph.induce {z | z ∈ v :: R} :=
            ⟨fun z => ⟨z.1, List.mem_cons_of_mem v z.2⟩, fun h => h⟩
          exact ⟨q.map f⟩
        have huv' : (G.toSimpleGraph.induce {z | z ∈ v :: R}).Reachable
            ⟨v, List.mem_cons_self⟩ ⟨u, List.mem_cons_of_mem v huR⟩ :=
          (SimpleGraph.Adj.reachable (G := G.toSimpleGraph.induce {z | z ∈ v :: R})
            (u := ⟨v, List.mem_cons_self⟩) (v := ⟨u, List.mem_cons_of_mem v huR⟩) huv_adj.symm)
        rcases List.mem_cons.mp ha with rfl | haR <;>
          rcases List.mem_cons.mp hb with rfl | hbR
        · exact SimpleGraph.Reachable.refl _
        · exact huv'.trans (hlift u huR b hbR)
        · exact (hlift a haR u huR).trans huv'.symm
        · exact hlift a haR b hbR

/-- Invariant maintained by `bfsStep` after `t` layers from `r = S.headD 0`. -/
structure BfsInv (G : Cslib.Complexity.Graph) (S : List ℕ) (r : ℕ) (t : ℕ)
    (seen : List (ℕ × ℕ)) (front : List ℕ) : Type where
  /-- BFS distance layer of each vertex from root `r`. -/
  layer : ℕ → ℕ
  keys_nodup : (seen.map Prod.fst).Nodup
  seen_sub : ∀ p ∈ seen, p.1 ∈ S ∧ p.2 ∈ S
  root_mem : (r, r) ∈ seen
  root_layer : layer r = 0
  parent_spec : ∀ p ∈ seen, (p.1 = r ∧ p.2 = r) ∨
    (p.1 ≠ r ∧ G.toSimpleGraph.Adj p.2 p.1 ∧ (∃ q ∈ seen, q.1 = p.2) ∧
      layer p.2 + 1 = layer p.1)
  layer_le : ∀ p ∈ seen, layer p.1 ≤ t
  front_iff : ∀ v, v ∈ front ↔ (∃ p ∈ seen, p.1 = v) ∧ layer v = t
  closed : ∀ p ∈ seen, layer p.1 < t → ∀ w ∈ S, G.toSimpleGraph.Adj p.1 w →
    ∃ q ∈ seen, q.1 = w

private noncomputable def bfsStep_preserves {G : Cslib.Complexity.Graph} {S : List ℕ} {r : ℕ}
    {t : ℕ} {seen : List (ℕ × ℕ)} {front : List ℕ} (hSnd : S.Nodup)
    (hinv : BfsInv G S r t seen front) :
    BfsInv G S r (t + 1) (bfsStep G S r (seen, front)).1 (bfsStep G S r (seen, front)).2 := by
  classical
  dsimp only [bfsStep_eq]
  set nextVerts := S.filter fun v =>
    !(seen.any fun p => p.1 == v) && front.any fun u => isAdjB G u v
  set nextPairs := nextVerts.map fun v =>
    (v, (front.find? fun u => isAdjB G u v).getD r)
  have hnv_nd : nextVerts.Nodup := hSnd.filter _
  have hnv_spec : ∀ v, v ∈ nextVerts ↔
      v ∈ S ∧ (∀ p ∈ seen, p.1 ≠ v) ∧ ∃ u ∈ front, G.toSimpleGraph.Adj u v := by
    intro v
    simp only [nextVerts, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hvS, hnot, u, hu, hadj⟩
      exact ⟨hvS, hnot, u, hu, (isAdjB_eq_true_iff G u v).mp hadj⟩
    · rintro ⟨hvS, hnot, u, hu, hadj⟩
      exact ⟨hvS, hnot, u, hu, (isAdjB_eq_true_iff G u v).mpr hadj⟩
  let layer' : ℕ → ℕ := fun v => if v ∈ nextVerts then t + 1 else hinv.layer v
  have hkeys : ((seen ++ nextPairs).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hmap : nextPairs.map Prod.fst = nextVerts := by simp [nextPairs, Function.comp_def]
    rw [hmap]
    refine ⟨hinv.keys_nodup, hnv_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ((hnv_spec p.1).mp hy).2.1 p hp rfl
  refine {
    layer := layer'
    keys_nodup := hkeys
    seen_sub := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hinv.seen_sub p hp
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hvS, _, u, hu, hadj⟩ := (hnv_spec v).mp hv
        cases hfind : front.find? fun w => isAdjB G w v with
        | none =>
          exact absurd ((List.find?_eq_none.mp hfind) u hu)
            (by simp [(isAdjB_eq_true_iff G u v).mpr hadj])
        | some w =>
          have hwF : w ∈ front := List.mem_of_find?_eq_some hfind
          obtain ⟨⟨q, hq, rfl⟩, _⟩ := (hinv.front_iff w).mp hwF
          exact ⟨hvS, (hinv.seen_sub q hq).1⟩
    root_mem := List.mem_append_left _ hinv.root_mem
    root_layer := by
      have hr_not : r ∉ nextVerts := fun h =>
        ((hnv_spec r).mp h).2.1 (r, r) hinv.root_mem rfl
      simp [layer', hr_not, hinv.root_layer]
    parent_spec := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · rcases hinv.parent_spec p hp with ⟨h1, h2⟩ | ⟨hne, hadj, ⟨q, hq, hqeq⟩, hlay⟩
        · exact Or.inl ⟨h1, h2⟩
        · have hp1_not : p.1 ∉ nextVerts := fun h => ((hnv_spec p.1).mp h).2.1 p hp rfl
          have hp2_not : p.2 ∉ nextVerts := fun h => ((hnv_spec p.2).mp h).2.1 q hq hqeq
          exact Or.inr ⟨hne, hadj, ⟨q, List.mem_append_left _ hq, hqeq⟩, by
            simp [layer', hp1_not, hp2_not, hlay]⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        obtain ⟨_, hnot, u, hu, hadj⟩ := (hnv_spec v).mp hv
        have hv_ne_r : v ≠ r := fun h => hnot (r, r) hinv.root_mem h.symm
        cases hfind : front.find? fun w => isAdjB G w v with
        | none =>
          exact absurd ((List.find?_eq_none.mp hfind) u hu)
            (by simp [(isAdjB_eq_true_iff G u v).mpr hadj])
        | some w =>
          have hwF : w ∈ front := List.mem_of_find?_eq_some hfind
          have hwAdj : G.toSimpleGraph.Adj w v :=
            (isAdjB_eq_true_iff G w v).mp (by simpa using List.find?_some hfind)
          obtain ⟨⟨q, hq, hqeq⟩, hwLay⟩ := (hinv.front_iff w).mp hwF
          have hw_not : w ∉ nextVerts := fun h => ((hnv_spec w).mp h).2.1 q hq hqeq
          exact Or.inr ⟨hv_ne_r, hwAdj, ⟨q, List.mem_append_left _ hq, hqeq⟩, by
            simp [layer', hv, hw_not, hwLay]⟩
    layer_le := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · have hp1_not : p.1 ∉ nextVerts := fun h => ((hnv_spec p.1).mp h).2.1 p hp rfl
        have := hinv.layer_le p hp
        simp [layer', hp1_not]; omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        simp [layer', hv]
    front_iff := fun v => by
      constructor
      · intro hv
        refine ⟨⟨(v, (front.find? fun u => isAdjB G u v).getD r),
          List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩), rfl⟩, ?_⟩
        simp [layer', hv]
      · rintro ⟨⟨p, hp, rfl⟩, hlay⟩
        by_contra hnot
        have hp_seen : p ∈ seen := by
          rcases List.mem_append.mp hp with h | h
          · exact h
          · obtain ⟨w, hw, hpw⟩ := List.mem_map.mp h
            rw [← hpw] at hnot; exact (hnot hw).elim
        have hle := hinv.layer_le p hp_seen
        simp [layer', hnot] at hlay
        omega
    closed := fun p hp hlay w hwS hadj => by
      by_cases hw_seen : ∃ q ∈ seen, q.1 = w
      · obtain ⟨q, hq, hqeq⟩ := hw_seen
        exact ⟨q, List.mem_append_left _ hq, hqeq⟩
      · have hp_seen : p ∈ seen := by
          rcases List.mem_append.mp hp with h | h
          · exact h
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
            simp [layer', hv] at hlay
        have hp1_not : p.1 ∉ nextVerts := fun h => ((hnv_spec p.1).mp h).2.1 p hp_seen rfl
        simp [layer', hp1_not] at hlay
        have hle := hinv.layer_le p hp_seen
        rcases lt_or_eq_of_le hle with hlt | heq
        · obtain ⟨q, hq, hqeq⟩ := hinv.closed p hp_seen hlt w hwS hadj
          exact ⟨q, List.mem_append_left _ hq, hqeq⟩
        · have hpF : p.1 ∈ front := (hinv.front_iff p.1).mpr ⟨⟨p, hp_seen, rfl⟩, heq⟩
          have hwNV : w ∈ nextVerts := (hnv_spec w).mpr
            ⟨hwS, fun q hq hqeq => hw_seen ⟨q, hq, hqeq⟩, p.1, hpF, hadj⟩
          exact ⟨(w, (front.find? fun u => isAdjB G u w).getD r),
            List.mem_append_right _ (List.mem_map.mpr ⟨w, hwNV, rfl⟩), rfl⟩
  }

/-- Invariant witness establishing `BfsInv` after `L` BFS layers from `S.headD 0`. -/
noncomputable def bfsLayers_inv {G : Cslib.Complexity.Graph} {S : List ℕ} (hSnd : S.Nodup)
    (hne : S ≠ []) (L : ℕ) :
    BfsInv G S (S.headD 0) L (bfsLayers G S L).1 (bfsLayers G S L).2 := by
  simp only [bfsLayers_eq]
  set r := S.headD 0
  have hrS : r ∈ S := by
    cases S with
    | nil => exact (hne rfl).elim
    | cons a _ => simp [r]
  induction L with
  | zero =>
    refine {
      layer := fun _ => 0
      keys_nodup := List.nodup_singleton r
      seen_sub := fun p hp => by rcases List.mem_singleton.mp hp; exact ⟨hrS, hrS⟩
      root_mem := List.mem_singleton_self _
      root_layer := rfl
      parent_spec := fun p hp => by rcases List.mem_singleton.mp hp; exact Or.inl ⟨rfl, rfl⟩
      layer_le := fun _ _ => le_rfl
      front_iff := fun v => by simp [eq_comm]
      closed := fun _ _ h => by omega
    }
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    exact bfsStep_preserves hSnd ih

private lemma bfsParent_eq_of_mem {seen : List (ℕ × ℕ)} (hnd : (seen.map Prod.fst).Nodup)
    {p : ℕ × ℕ} (hp : p ∈ seen) : bfsParent seen p.1 = p.2 := by
  simp only [bfsParent_eq]
  cases hfind : seen.find? fun q => q.1 == p.1 with
  | none =>
    exact absurd ((List.find?_eq_none.mp hfind) p hp) (by simp)
  | some q =>
    have hq : q ∈ seen := List.mem_of_find?_eq_some hfind
    have hq1 : q.1 = p.1 := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    obtain ⟨ip, hip, hpeq⟩ := List.getElem_of_mem hp
    obtain ⟨iq, hiq, hqeq⟩ := List.getElem_of_mem hq
    have hmap_eq : (seen.map Prod.fst)[iq]'(by simpa using hiq) =
        (seen.map Prod.fst)[ip]'(by simpa using hip) := by
      simp [hqeq, hpeq, hq1]
    have hfin : (⟨iq, by simpa using hiq⟩ : Fin (seen.map Prod.fst).length) =
        ⟨ip, by simpa using hip⟩ := (List.nodup_iff_injective_getElem.mp hnd) hmap_eq
    have hi_eq : iq = ip := congrArg Fin.val hfin
    have hqp : q = p := by rw [← hqeq, ← hpeq]; simp [hi_eq]
    rw [hqp]

theorem bfsPath_spec {G : Cslib.Complexity.Graph} {S : List ℕ} {r t : ℕ}
    {seen : List (ℕ × ℕ)} {front : List ℕ} (hinv : BfsInv G S r t seen front) :
    ∀ (s : ℕ) (v : ℕ), (∃ p ∈ seen, p.1 = v) → hinv.layer v ≤ s →
      let P := bfsPath seen s v
      P.Nodup ∧ P.length = hinv.layer v + 1 ∧ v ∈ P ∧ r ∈ P ∧
      (∀ x ∈ P, x ∈ S ∧ hinv.layer x ≤ hinv.layer v) ∧
      (∀ i (hi : i + 1 < P.length), G.toSimpleGraph.Adj P[i] P[i + 1])
  | 0, v, ⟨p, hp, hpeq⟩, hlay => by
      subst hpeq
      have h0 : hinv.layer p.1 = 0 := Nat.eq_zero_of_le_zero hlay
      have hp_r : p.1 = r := by
        rcases hinv.parent_spec p hp with ⟨h1, _⟩ | ⟨_, _, _, hinc⟩
        · exact h1
        · omega
      simp only [bfsPath_zero, h0]
      refine ⟨List.nodup_singleton _, rfl, List.mem_singleton_self _, by simp [hp_r], fun x hx => by
          rcases List.mem_singleton.mp hx with rfl
          exact ⟨(hinv.seen_sub p hp).1, h0.le⟩, fun i hi => by simp at hi⟩
  | s + 1, v, ⟨p, hp, hpeq⟩, hlay => by
      subst hpeq
      have hpar := bfsParent_eq_of_mem hinv.keys_nodup hp
      rcases hinv.parent_spec p hp with ⟨hr1, hr2⟩ | ⟨hne, hadj, ⟨q, hq, hqeq⟩, hinc⟩
      · have hP_eq : bfsPath seen (s + 1) p.1 = [p.1] := by
          simp only [bfsPath_succ]; rw [hpar, hr1, hr2]; simp
        have hlay_p : hinv.layer p.1 = 0 := by rw [hr1, hinv.root_layer]
        dsimp only; rw [hlay_p]
        have hgoal : ∀ P : List ℕ, P = [p.1] →
            P.Nodup ∧ P.length = 0 + 1 ∧ p.1 ∈ P ∧ r ∈ P ∧
            (∀ x ∈ P, x ∈ S ∧ hinv.layer x ≤ 0) ∧
            (∀ i (hi : i + 1 < P.length), G.toSimpleGraph.Adj P[i] P[i + 1]) := by
          rintro _ rfl
          refine ⟨List.nodup_singleton _, rfl, List.mem_singleton_self _, by simp [hr1],
            fun x hx => by
              rcases List.mem_singleton.mp hx with rfl
              exact ⟨(hinv.seen_sub p hp).1, by omega⟩, fun i hi => by simp at hi⟩
        exact hgoal _ hP_eq
      · have hp_ne : p.2 ≠ p.1 := hadj.ne
        obtain ⟨hQnd, hQlen, hQp2, hQr, hQsub, hQadj⟩ :=
          bfsPath_spec hinv s p.2 ⟨q, hq, hqeq⟩ (by omega)
        set Q := bfsPath seen s p.2
        have hp1_notQ : p.1 ∉ Q := fun h => by
          have := (hQsub p.1 h).2; omega
        have hP_eq : bfsPath seen (s + 1) p.1 = p.1 :: Q := by
          simp only [bfsPath_succ]; rw [hpar]; simp [hp_ne, Q]
        have hQhead : Q[0]'(by omega) = p.2 := by
          cases s with
          | zero => simp [Q, bfsPath_zero]
          | succ s' =>
            simp only [Q, bfsPath_succ]
            split_ifs <;> rfl
        dsimp only
        have hgoal : ∀ P : List ℕ, P = p.1 :: Q →
            P.Nodup ∧ P.length = hinv.layer p.1 + 1 ∧ p.1 ∈ P ∧ r ∈ P ∧
            (∀ x ∈ P, x ∈ S ∧ hinv.layer x ≤ hinv.layer p.1) ∧
            (∀ i (hi : i + 1 < P.length), G.toSimpleGraph.Adj P[i] P[i + 1]) := by
          rintro _ rfl
          refine ⟨List.nodup_cons.mpr ⟨hp1_notQ, hQnd⟩, by simp [hQlen, ← hinc],
            List.mem_cons_self, List.mem_cons_of_mem _ hQr, fun x hx => ?_, fun i hi => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxQ
            · exact ⟨(hinv.seen_sub p hp).1, le_rfl⟩
            · obtain ⟨hxS, hxL⟩ := hQsub x hxQ
              exact ⟨hxS, by omega⟩
          · cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, hQhead]
              exact hadj.symm
            | succ i' =>
              simp only [List.getElem_cons_succ]
              exact hQadj i' (by simpa using hi)
        exact hgoal _ hP_eq

private lemma bfsLayers_all_seen_of_empty_front {G : Cslib.Complexity.Graph} {S : List ℕ}
    {r t : ℕ} {seen : List (ℕ × ℕ)} (hconn : IsConnectedSub G S)
    (hinv : BfsInv G S r t seen []) :
    ∀ v ∈ S, (∃ p ∈ seen, p.1 = v) ∧ hinv.layer v < t ∨ (v = r ∧ t = 0) := by
  have hrS : r ∈ S := (hinv.seen_sub (r, r) hinv.root_mem).1
  by_cases ht0 : t = 0
  · subst ht0
    have hfront_r : r ∈ ([] : List ℕ) :=
      (hinv.front_iff r).mpr ⟨⟨(r, r), hinv.root_mem, rfl⟩, hinv.root_layer⟩
    exact nomatch hfront_r
  · intro v hvS
    left
    have hstep : ∀ {a b : {x // x ∈ S}} (q : (G.toSimpleGraph.induce {x | x ∈ S}).Walk a b),
        (∃ p ∈ seen, p.1 = a.1) → (∃ p ∈ seen, p.1 = b.1) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy q ih =>
        intro ⟨p, hp, hpeq⟩
        have hlt : hinv.layer p.1 < t := by
          have hle := hinv.layer_le p hp
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact nomatch ((hinv.front_iff p.1).mpr ⟨⟨p, hp, rfl⟩, h⟩)
        obtain ⟨q', hq', hq'eq⟩ := hinv.closed p hp hlt y.1 y.2 (by rwa [hpeq])
        exact ih ⟨q', hq', hq'eq⟩
    obtain ⟨w⟩ := hconn.2 r hrS v hvS
    obtain ⟨p, hp, hpeq⟩ := hstep w ⟨(r, r), hinv.root_mem, rfl⟩
    refine ⟨⟨p, hp, hpeq⟩, ?_⟩
    have hle := hinv.layer_le p hp
    rw [hpeq] at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exact nomatch ((hinv.front_iff v).mpr ⟨⟨p, hp, hpeq⟩, h⟩)

private lemma bfsPath_length_le (seen : List (ℕ × ℕ)) :
    ∀ s v, (bfsPath seen s v).length ≤ s + 1
  | 0, _ => le_rfl
  | s + 1, v => by
      dsimp only [bfsPath]
      split_ifs
      · simp
      · have := bfsPath_length_le seen s (bfsParent seen v)
        simp; omega

private lemma mem_bfsPath_self (seen : List (ℕ × ℕ)) :
    ∀ s v, v ∈ bfsPath seen s v
  | 0, _ => List.mem_singleton_self _
  | s + 1, v => by
      dsimp only [bfsPath]
      split_ifs <;> simp

theorem connectToRoot_spec {G : Cslib.Complexity.Graph} {S : List ℕ} {r L : ℕ}
    {seen : List (ℕ × ℕ)} (hconn : IsConnectedSub G S)
    (hinv : BfsInv G S r L seen []) {W : List ℕ} (hWne : W ≠ []) (hWsub : ∀ w ∈ W, w ∈ S) :
    let O := connectToRoot seen L W
    IsConnectedSub G O ∧ O.Nodup ∧ (∀ v ∈ O, v ∈ S) ∧ (∀ w ∈ W, w ∈ O) ∧
    O.length ≤ W.length * (L + 1) := by
  have hseen_all := bfsLayers_all_seen_of_empty_front hconn hinv
  have hW_in : ∀ w ∈ W, (∃ p ∈ seen, p.1 = w) ∧ hinv.layer w ≤ L := fun w hw => by
    rcases hseen_all w (hWsub w hw) with ⟨h1, h2⟩ | ⟨_, ht0⟩
    · exact ⟨h1, le_of_lt h2⟩
    · subst ht0
      exact nomatch ((hinv.front_iff r).mpr ⟨⟨(r, r), hinv.root_mem, rfl⟩, hinv.root_layer⟩)
  set O := connectToRoot seen L W
  have hmem_O : ∀ x, x ∈ O ↔ ∃ w ∈ W, x ∈ bfsPath seen L w := by
    intro x; simp [O, connectToRoot_eq]
  have hrO : r ∈ O := by
    obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil W hWne
    obtain ⟨h1, h2⟩ := hW_in w₀ hw₀
    have hspec := bfsPath_spec hinv L w₀ h1 h2
    exact (hmem_O r).mpr ⟨w₀, hw₀, hspec.2.2.2.1⟩
  have hreach_r : ∀ x (hx : x ∈ O),
      (G.toSimpleGraph.induce {z | z ∈ O}).Reachable ⟨x, hx⟩ ⟨r, hrO⟩ := by
    intro x hx
    obtain ⟨w, hwW, hxw⟩ := (hmem_O x).mp hx
    obtain ⟨h1, h2⟩ := hW_in w hwW
    obtain ⟨_, _, _, hrP, _, hPadj⟩ := bfsPath_spec hinv L w h1 h2
    set P := bfsPath seen L w
    have hP_sub : ∀ y ∈ P, y ∈ O := fun y hy => (hmem_O y).mpr ⟨w, hwW, hy⟩
    have hwalk : ∀ i (hi : i < P.length), (G.toSimpleGraph.induce {z | z ∈ O}).Reachable
          ⟨P[0]'(by omega), hP_sub _ (List.getElem_mem _)⟩
          ⟨P[i], hP_sub _ (List.getElem_mem hi)⟩ := by
      intro i
      induction i with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ i ih =>
        intro hi
        have hadj : (G.toSimpleGraph.induce {z | z ∈ O}).Adj
            ⟨P[i]'(by omega), hP_sub _ (List.getElem_mem _)⟩
            ⟨P[i + 1], hP_sub _ (List.getElem_mem hi)⟩ := hPadj i hi
        exact (ih (by omega)).trans hadj.reachable
    obtain ⟨ix, hix, hxeq⟩ := List.getElem_of_mem hxw
    obtain ⟨ir, hir, hreq⟩ := List.getElem_of_mem hrP
    have h1' := hwalk ix hix
    have h2' := hwalk ir hir
    have hx' : (⟨P[ix], hP_sub _ (List.getElem_mem hix)⟩ : {z | z ∈ O}) = ⟨x, hx⟩ :=
      Subtype.ext hxeq
    have hr' : (⟨P[ir], hP_sub _ (List.getElem_mem hir)⟩ : {z | z ∈ O}) = ⟨r, hrO⟩ :=
      Subtype.ext hreq
    rw [hx'] at h1'; rw [hr'] at h2'
    exact h1'.symm.trans h2'
  refine ⟨⟨(fun hemp => by rw [hemp] at hrO; exact nomatch hrO),
    fun u hu v hv => (hreach_r u hu).trans (hreach_r v hv).symm⟩, List.nodup_dedup _, fun x hx => by
      obtain ⟨w, hwW, hxw⟩ := (hmem_O x).mp hx
      obtain ⟨h1, h2⟩ := hW_in w hwW
      exact ((bfsPath_spec hinv L w h1 h2).2.2.2.2.1 x hxw).1,
    fun w hw => (hmem_O w).mpr ⟨w, hw, mem_bfsPath_self seen L w⟩, ?_⟩
  calc O.length
      ≤ (W.flatMap fun w => bfsPath seen L w).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ = (W.map fun w => (bfsPath seen L w).length).sum := List.length_flatMap
    _ ≤ W.length * (L + 1) := by
        have hle : ∀ w ∈ W, (bfsPath seen L w).length ≤ L + 1 :=
          fun w _ => bfsPath_length_le seen L w
        clear hmem_O hrO hreach_r hW_in hseen_all hWne hWsub
        induction W with
        | nil => simp
        | cons a ws ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hle a List.mem_cons_self
          have h2 := ih fun w hw => hle w (List.mem_cons_of_mem a hw)
          nlinarith

/-! ### Validity of `mergeFat` and `FatElimData.toElimForestData` -/

/-- Validity of `mergeFat U trees` when `U` is a root bag of size `≤ k` and `trees` are valid
`k`-fat elimination trees of depth `≤ d'` for the connected components of `G[S' \ U]`. -/
theorem mergeFat_valid {G : Cslib.Complexity.Graph} {S' U : List ℕ} {d' k : ℕ}
    {comps : List (List ℕ)} {trees : List FatElimData}
    (hUnd : U.Nodup) (hUlen : U.length ≤ k) (hUsub : ∀ v ∈ U, v ∈ S')
    (hcomps_len : comps.length = trees.length)
    (hcomps_sub : ∀ C ∈ comps, ∀ v ∈ C, v ∈ S' ∧ v ∉ U)
    (hcomps_cov : ∀ v ∈ S', v ∉ U → ∃ C ∈ comps, v ∈ C)
    (hcomps_disj : comps.Pairwise fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂)
    (hcomps_edge : ∀ u ∈ S', u ∉ U → ∀ v ∈ S', v ∉ U → G.toSimpleGraph.Adj u v →
      ∃ C ∈ comps, u ∈ C ∧ v ∈ C)
    (htrees : ∀ idx (hidx : idx < trees.length),
      trees[idx].IsValidForSub G (comps[idx]'(by omega)) (d' + 1) k) :
    (mergeFat U trees).IsValidForSub G S' (d' + 2) k := by
  let step : FatElimData → FatElimData → FatElimData := fun acc T =>
    let off := acc.length + 1
    acc ++ (List.range T.length).map fun i =>
      let e := T.getD i (0, [])
      (if i == 0 then 0 else off + e.1, e.2)
  have hfold_len_ge : ∀ (L' : List FatElimData) (a : FatElimData),
      a.length ≤ (L'.foldl step a).length := by
    intro L'; induction L' with
    | nil => intro a; exact le_rfl
    | cons T rs ih =>
      intro a; dsimp only [List.foldl]
      exact Nat.le_trans (by simp [step]) (ih _)
  -- Track slices for each child tree in the foldl result `body = trees.foldl step []`.
  have hfold_spec : ∀ (L : List FatElimData) (acc : FatElimData), let res := L.foldl step acc
      (∀ i (hi : i < acc.length), res[i]'(lt_of_lt_of_le hi (hfold_len_ge L acc)) = acc[i]) ∧
      ∃ offsets : List ℕ, ∃ hlen : offsets.length = L.length, (∀ c (hc : c < L.length),
          ∃ hbound : offsets[c]'(by omega) + L[c].length ≤ res.length,
          acc.length ≤ offsets[c]'(by omega) ∧
          ∀ i (hi : i < L[c].length), res[offsets[c]'(by omega) + i]'(by omega) =
              (if i == 0 then 0 else offsets[c]'(by omega) + 1 + L[c][i].1, L[c][i].2)) ∧
        (∀ j (hj : j < res.length), acc.length ≤ j →
          ∃ c, ∃ hc : c < L.length, ∃ i, ∃ hi : i < L[c].length, j = offsets[c]'(by omega) + i) ∧
        (∀ c₁ (hc₁ : c₁ < L.length) c₂ (hc₂ : c₂ < L.length), c₁ < c₂ →
          offsets[c₁]'(by omega) + L[c₁].length ≤ offsets[c₂]'(by omega)) := by
    intro L
    induction L with
    | nil =>
      intro acc
      exact ⟨fun _ _ => rfl, [], rfl, (fun c hc => nomatch hc),
        fun j hj hge => by dsimp only [List.foldl] at hj; omega, (fun c₁ hc₁ => nomatch hc₁)⟩
    | cons T rest ih =>
      intro acc
      let acc' := step acc T
      have hacc'_len : acc'.length = acc.length + T.length := by simp [acc', step]
      obtain ⟨hpref, offs, hoffs_len, hoffs_get, hoffs_cov, hoffs_mono⟩ := ih acc'
      have hle_res : acc'.length ≤ (rest.foldl step acc').length := hfold_len_ge rest acc'
      refine ⟨fun i hi => ?_, acc.length :: offs, by simp [hoffs_len], ?_, ?_, ?_⟩
      · have hi' : i < acc'.length := by omega
        change (rest.foldl step acc')[i]'(lt_of_lt_of_le hi' hle_res) = acc[i]
        rw [hpref i hi']
        simp only [acc', step, List.getElem_append_left hi]
      · intro c hc
        cases c with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨by change acc.length + T.length ≤ (rest.foldl step acc').length; omega,
            le_rfl, fun i hi => ?_⟩
          have hi' : acc.length + i < acc'.length := by omega
          change (rest.foldl step acc')[acc.length + i]'(lt_of_lt_of_le hi' hle_res) = _
          rw [hpref (acc.length + i) hi']
          simp only [acc', step, List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
          rw [list_getD_eq _ _ hi]
        | succ c' =>
          simp only [List.getElem_cons_succ]
          obtain ⟨h1, h2, h3⟩ := hoffs_get c' (by simpa using hc)
          exact ⟨h1, by omega, h3⟩
      · intro j hj hge
        change j < (rest.foldl step acc').length at hj
        rcases lt_or_ge j acc'.length with hlt | hge'
        · refine ⟨0, Nat.zero_lt_succ _, j - acc.length, by simp; omega, ?_⟩
          simp; omega
        · obtain ⟨c', hc', i, hi, heq⟩ := hoffs_cov j hj hge'
          exact ⟨c' + 1, Nat.succ_lt_succ hc', i, hi, by simpa using heq⟩
      · intro c₁ hc₁ c₂ hc₂ hlt
        cases c₁ with
        | zero =>
          cases c₂ with
          | zero => omega
          | succ c₂' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h2 := (hoffs_get c₂' (by simpa using hc₂)).2.1
            omega
        | succ c₁' =>
          cases c₂ with
          | zero => omega
          | succ c₂' =>
            simp only [List.getElem_cons_succ]
            exact hoffs_mono c₁' (by simpa using hc₁) c₂' (by simpa using hc₂) (by omega)
  set body := trees.foldl step []
  have hbody_len : (trees.foldl step []).length = body.length := rfl
  obtain ⟨_, offs, hoffs_len, hoffs_get, hoffs_cov, hoffs_mono⟩ := hfold_spec trees []
  set M := mergeFat U trees
  have hM_eq : M = (0, U) :: body := rfl
  have hM_len : M.length = body.length + 1 := by simp [hM_eq]
  -- Helper: locate any node `j > 0` of `M` uniquely in some child tree `c` at local index `i`.
  have hloc : ∀ j (hj : j < M.length), 0 < j →
      ∃ c, ∃ hc : c < trees.length, ∃ i, ∃ hi : i < trees[c].length, j = offs[c] + 1 + i ∧
        M[j] = (if i == 0 then 0 else offs[c] + 1 + trees[c][i].1, trees[c][i].2) := by
    intro j hj hpos
    obtain ⟨c, hc, i, hi, heq⟩ := hoffs_cov (j - 1) (by omega) (Nat.zero_le _)
    refine ⟨c, hc, i, hi, by omega, ?_⟩
    have hget := (hoffs_get c hc).2.2 i hi
    have hj_eq : j = (offs[c] + i) + 1 := by omega
    simp only [hM_eq]
    have hsub : M[j] = body[j - 1]'(by omega) := by
      cases j with
      | zero => omega
      | succ j' => rfl
    rw [show ((0, U) :: body)[j] = body[j - 1]'(by omega) from hsub]
    simpa [body, heq] using hget
  -- Parent iteration inside child tree `c` matches `trees[c].parentOf` until reaching root `0`.
  have hiter_child : ∀ c (hc : c < trees.length) (m i : ℕ) (hi : i < trees[c].length),
      (∀ r < m, (trees[c].parentOf)^[r] i ≠ 0) →
      (M.parentOf)^[m] (offs[c] + 1 + i) = offs[c] + 1 + (trees[c].parentOf)^[m] i := by
    intro c hc m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro i hi hne0
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih i hi (fun r hr => hne0 r (by omega))]
      set x := (trees[c].parentOf)^[m] i
      have hx_ne0 : x ≠ 0 := hne0 m (Nat.lt_succ_self m)
      have hT_nodes := (htrees c hc).2.1
      have hiter_lt : ∀ r, (trees[c].parentOf)^[r] i < trees[c].length := by
        intro r; induction r with
        | zero => exact hi
        | succ r' ihr =>
          rw [Function.iterate_succ_apply']
          set y := (trees[c].parentOf)^[r'] i
          have hy_lt : y < trees[c].length := ihr
          have hy_eq : trees[c].parentOf y = trees[c][y].1 := by
            rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hy_lt]
          rw [hy_eq]
          rcases Nat.eq_zero_or_pos y with h0 | hp
          · rw [(hT_nodes y hy_lt).1 h0]; exact Nat.pos_of_ne_zero (by omega)
          · exact ((hT_nodes y hy_lt).2.1 hp).trans hy_lt
      have hx_lt : x < trees[c].length := hiter_lt m
      have hbounds := (hoffs_get c hc).1
      have hM_get := (hoffs_get c hc).2.2 x hx_lt
      have hMx_lt : offs[c] + 1 + x < M.length := by omega
      have hMp : M.parentOf (offs[c] + 1 + x) = M[offs[c] + 1 + x].1 := by
        rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hMx_lt]
      have hTp : trees[c].parentOf x = trees[c][x].1 := by
        rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hx_lt]
      have hM_elem : M[offs[c] + 1 + x] =
          (if x == 0 then 0 else offs[c] + 1 + trees[c][x].1, trees[c][x].2) := by
        have hidx_eq : offs[c] + 1 + x = (offs[c] + x) + 1 := by omega
        simpa [hM_eq, hidx_eq] using hM_get
      rw [hMp, hM_elem, hTp]
      simp [hx_ne0]
  -- Reaching `0` in `trees[c]` in `< d' + 1` steps means reaching `0` in `M` in `< d' + 2` steps!
  have hanc_child : ∀ c (hc : c < trees.length) (i j : ℕ)
      (hi : i < trees[c].length) (hj : j < trees[c].length),
      trees[c].IsAncestor i j → M.IsAncestor (offs[c] + 1 + i) (offs[c] + 1 + j) := by
    intro c hc i j hi hj ⟨m, hm⟩
    -- Take the least `m` with `parentOf^[m] j = i`; no earlier iterate hits `0` unless `i = 0`
    have hT_nodes := (htrees c hc).2.1
    have hpar_fix : trees[c].parentOf 0 = 0 := by
      have h0lt : 0 < trees[c].length := Nat.pos_of_ne_zero (by omega)
      rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ h0lt]
      exact (hT_nodes 0 h0lt).1 rfl
    have hpar_iter0 : ∀ r, (trees[c].parentOf)^[r] 0 = 0 := by
      intro r; induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, hpar_fix]
    have hex_min : ∃ m', (trees[c].parentOf)^[m'] j = i ∧
        ∀ r < m', (trees[c].parentOf)^[r] j ≠ 0 := by
      classical
      have hne_s : {m' : ℕ | (trees[c].parentOf)^[m'] j = i}.Nonempty := ⟨m, hm⟩
      let m' := Nat.find hne_s
      refine ⟨m', Nat.find_spec hne_s, fun r hr h0 => ?_⟩
      have hreach : (trees[c].parentOf)^[m'] j = 0 := by
        rw [show m' = (m' - r) + r by omega, Function.iterate_add_apply, h0, hpar_iter0]
      have hi0 : i = 0 := (Nat.find_spec hne_s).symm.trans hreach
      exact Nat.find_min hne_s hr (h0.trans hi0.symm)
    obtain ⟨m', hm', hne0⟩ := hex_min
    exact ⟨m', (hiter_child c hc m' j hj hne0).trans (by rw [hm'])⟩
  refine ⟨Or.inr (by omega), fun j hj => ?_, fun v hv => ?_, ?_, ?_⟩
  · cases j with
    | zero =>
      refine ⟨fun _ => rfl, (fun h => nomatch h), hUnd, hUlen, hUsub, 0, by omega, rfl⟩
    | succ j' =>
      obtain ⟨c, hc, i, hi, hj_eq, hMj⟩ := hloc (j' + 1) hj (Nat.succ_pos _)
      have hT_node := (htrees c hc).2.1 i hi
      refine ⟨(fun h => nomatch h), fun _ => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hMj]; dsimp only
        split_ifs with hi0
        · omega
        · have hip : 0 < i := Nat.pos_of_ne_zero fun h => hi0 (beq_iff_eq.mpr h)
          have := hT_node.2.1 hip
          omega
      · rw [hMj]; exact hT_node.2.2.1
      · rw [hMj]; exact hT_node.2.2.2.1
      · intro v hv; rw [hMj] at hv
        exact (hcomps_sub _ (List.getElem_mem _) v (hT_node.2.2.2.2.1 v hv)).1
      · obtain ⟨m, hm, hm0⟩ := hT_node.2.2.2.2.2
        -- Take least `m' ≤ m` hitting `0` in `trees[c]`, then one more step in `M` hits `0`!
        classical
        have hne_s : {m' : ℕ | (trees[c].parentOf)^[m'] i = 0}.Nonempty := ⟨m, hm0⟩
        let m' := Nat.find hne_s
        have hm'_le : m' ≤ m := Nat.find_min' hne_s hm0
        have hm'_0 : (trees[c].parentOf)^[m'] i = 0 := Nat.find_spec hne_s
        have hm'_ne : ∀ r < m', (trees[c].parentOf)^[r] i ≠ 0 := fun r hr => Nat.find_min hne_s hr
        refine ⟨m' + 1, by omega, ?_⟩
        rw [hj_eq, Function.iterate_succ_apply', hiter_child c hc m' i hi hm'_ne, hm'_0]
        have h0lt : 0 < trees[c].length := Nat.pos_of_ne_zero (by omega)
        have hM0_lt : offs[c] + 1 + 0 < M.length := by have := (hoffs_get c hc).1; omega
        have hM0_get := (hoffs_get c hc).2.2 0 h0lt
        have hMp : M.parentOf (offs[c] + 1 + 0) = M[offs[c] + 1 + 0].1 := by
          rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hM0_lt]
        have hM0_elem : M[offs[c] + 1 + 0] = (0, trees[c][0].2) := by
          simpa [hM_eq] using hM0_get
        rw [hMp, hM0_elem]
  · by_cases hvU : v ∈ U
    · exact ⟨0, by omega, hvU⟩
    · obtain ⟨C, hC, hvC⟩ := hcomps_cov v hv hvU
      obtain ⟨c, hc_c, rfl⟩ := List.getElem_of_mem hC
      have hc : c < trees.length := by omega
      obtain ⟨i, hi, hvi⟩ := (htrees c hc).2.2.1 v hvC
      have hbounds := (hoffs_get c hc).1
      refine ⟨offs[c] + 1 + i, by omega, ?_⟩
      have hget := (hoffs_get c hc).2.2 i hi
      have hidx_eq : offs[c] + 1 + i = (offs[c] + i) + 1 := by omega
      have hMe : M[offs[c] + 1 + i]'(by omega) =
          (if i == 0 then 0 else offs[c] + 1 + trees[c][i].1, trees[c][i].2) := by
        simpa [hM_eq, hidx_eq] using hget
      rw [hMe]; exact hvi
  · intro j₁ hj₁ j₂ hj₂ hne v hv₁ hv₂
    cases j₁ with
    | zero =>
      obtain ⟨c₂, hc₂, i₂, hi₂, _, hM₂⟩ := hloc j₂ hj₂ (Nat.pos_of_ne_zero hne.symm)
      rw [hM₂] at hv₂
      have hvC₂ := (htrees c₂ hc₂).2.1 i₂ hi₂ |>.2.2.2.2.1 v hv₂
      exact (hcomps_sub _ (List.getElem_mem _) v hvC₂).2 hv₁
    | succ j₁' =>
      cases j₂ with
      | zero =>
        obtain ⟨c₁, hc₁, i₁, hi₁, _, hM₁⟩ := hloc (j₁' + 1) hj₁ (Nat.succ_pos _)
        rw [hM₁] at hv₁
        have hvC₁ := (htrees c₁ hc₁).2.1 i₁ hi₁ |>.2.2.2.2.1 v hv₁
        exact (hcomps_sub _ (List.getElem_mem _) v hvC₁).2 hv₂
      | succ j₂' =>
        obtain ⟨c₁, hc₁, i₁, hi₁, h1eq, hM₁⟩ := hloc (j₁' + 1) hj₁ (Nat.succ_pos _)
        obtain ⟨c₂, hc₂, i₂, hi₂, h2eq, hM₂⟩ := hloc (j₂' + 1) hj₂ (Nat.succ_pos _)
        rw [hM₁] at hv₁; rw [hM₂] at hv₂
        by_cases hceq : c₁ = c₂
        · subst hceq
          have hi_ne : i₁ ≠ i₂ := fun h => hne (by omega)
          exact (htrees c₁ hc₁).2.2.2.1 i₁ hi₁ i₂ hi₂ hi_ne v hv₁ hv₂
        · have hvC₁ := (htrees c₁ hc₁).2.1 i₁ hi₁ |>.2.2.2.2.1 v hv₁
          have hvC₂ := (htrees c₂ hc₂).2.1 i₂ hi₂ |>.2.2.2.2.1 v hv₂
          have hpw := List.pairwise_iff_getElem.mp hcomps_disj
          rcases lt_or_gt_of_ne hceq with hlt | hgt
          · exact hpw c₁ c₂ (by omega) (by omega) hlt v hvC₁ hvC₂
          · exact hpw c₂ c₁ (by omega) (by omega) hgt v hvC₂ hvC₁
  · intro j₁ hj₁ j₂ hj₂ u hu v hv hadj
    -- Root `0` is an ancestor of every node `j < M.length`!
    have hroot_anc : ∀ j (hj : j < M.length), M.IsAncestor 0 j := by
      intro j hj
      cases j with
      | zero => exact ⟨0, rfl⟩
      | succ j' =>
        obtain ⟨c, hc, i, hi, hj_eq, _⟩ := hloc (j' + 1) hj (Nat.succ_pos _)
        obtain ⟨m, _, hm0⟩ := (htrees c hc).2.1 i hi |>.2.2.2.2.2
        classical
        have hne_s : {m' : ℕ | (trees[c].parentOf)^[m'] i = 0}.Nonempty := ⟨m, hm0⟩
        let m' := Nat.find hne_s
        refine ⟨m' + 1, ?_⟩
        rw [hj_eq, Function.iterate_succ_apply',
          hiter_child c hc m' i hi (fun r hr => Nat.find_min hne_s hr), Nat.find_spec hne_s]
        have h0lt : 0 < trees[c].length := Nat.pos_of_ne_zero (by omega)
        have hM0_lt : offs[c] + 1 + 0 < M.length := by have := (hoffs_get c hc).1; omega
        have hMp : M.parentOf (offs[c] + 1 + 0) = M[offs[c] + 1 + 0].1 := by
          rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hM0_lt]
        have hM0_elem : M[offs[c] + 1 + 0] = (0, trees[c][0].2) := by
          simpa [hM_eq] using (hoffs_get c hc).2.2 0 h0lt
        rw [hMp, hM0_elem]
    cases j₁ with
    | zero => exact Or.inl (hroot_anc j₂ hj₂)
    | succ j₁' =>
      cases j₂ with
      | zero => exact Or.inr (hroot_anc (j₁' + 1) hj₁)
      | succ j₂' =>
        obtain ⟨c₁, hc₁, i₁, hi₁, h1eq, hM₁⟩ := hloc (j₁' + 1) hj₁ (Nat.succ_pos _)
        obtain ⟨c₂, hc₂, i₂, hi₂, h2eq, hM₂⟩ := hloc (j₂' + 1) hj₂ (Nat.succ_pos _)
        rw [hM₁] at hu; rw [hM₂] at hv
        have huC₁ := (htrees c₁ hc₁).2.1 i₁ hi₁ |>.2.2.2.2.1 u hu
        have hvC₂ := (htrees c₂ hc₂).2.1 i₂ hi₂ |>.2.2.2.2.1 v hv
        have huS := hcomps_sub _ (List.getElem_mem _) u huC₁
        have hvS := hcomps_sub _ (List.getElem_mem _) v hvC₂
        obtain ⟨C, hC, huC, hvC⟩ := hcomps_edge u huS.1 huS.2 v hvS.1 hvS.2 hadj
        obtain ⟨c, hc_c, rfl⟩ := List.getElem_of_mem hC
        have hpw := List.pairwise_iff_getElem.mp hcomps_disj
        have hc1_eq : c₁ = c := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw c₁ c (by omega) hc_c hlt u huC₁ huC
          · exact hpw c c₁ hc_c (by omega) hgt u huC huC₁
        have hc2_eq : c₂ = c := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpw c₂ c (by omega) hc_c hlt v hvC₂ hvC
          · exact hpw c c₂ hc_c (by omega) hgt v hvC hvC₂
        rcases hc1_eq.symm with rfl; rcases hc2_eq.symm with rfl
        rcases (htrees c hc₁).2.2.2.2 i₁ hi₁ i₂ hi₂ u hu v hv hadj with h | h
        · rw [h1eq, h2eq]; exact Or.inl (hanc_child c hc₁ i₁ i₂ hi₁ hi₂ h)
        · rw [h1eq, h2eq]; exact Or.inr (hanc_child c hc₁ i₂ i₁ hi₂ hi₁ h)

/-- Helper: `FatElimData.toElimForestData` yields a valid `ElimForestData` of depth `d * k` for
every valid `FatElimData` of depth `≤ d` and bag size `≤ k`. -/
theorem FatElimData.toElimForestData_isValidFor {T : FatElimData} {G : Cslib.Complexity.Graph}
    {d k : ℕ} (hT : T.IsValidFor G d k) :
    (T.toElimForestData d k).IsValidFor G := by
  obtain ⟨hne, hnodes, hcov, hdisj, hedge⟩ := hT
  set F := T.toElimForestData d k
  set nne := FatElimData.toElimForestData.nearestNonempty T
  -- Properties of `nne`: finds the nearest ancestor bag (including `idx`) that is nonempty.
  have hnne_spec : ∀ fuel idx (hidx : idx < T.length), idx < fuel →
      (∀ j, nne fuel idx = some j →
        ∃ hj : j < T.length, T[j].2 ≠ [] ∧ T.IsAncestor j idx ∧
        ∀ m, (∀ r < m, (T.parentOf)^[r] idx ≠ j) →
          (T.parentOf)^[m] idx ≠ j → T[(T.parentOf)^[m] idx]?.map Prod.snd = some []) ∧
      (nne fuel idx = none → ∀ m, T[(T.parentOf)^[m] idx]?.map Prod.snd = some [] ∨
        T.length ≤ (T.parentOf)^[m] idx) := by
    intro fuel
    induction fuel with
    | zero => intro idx _ hlt; omega
    | succ fuel ih =>
      intro idx hidx hlt
      have hbag_eq : (T.getD idx (0, [])).2 = T[idx].2 := by
        rw [list_getD_eq _ _ hidx]
      have hpar_lt : 0 < idx → T.parentOf idx < idx := fun hp => by
        rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hidx]
        exact (hnodes idx hidx).2.1 hp
      have hpar0 : T.parentOf 0 = 0 := by
        have h0lt : 0 < T.length := Nat.pos_of_ne_zero (by omega)
        rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ h0lt]
        exact (hnodes 0 h0lt).1 rfl
      by_cases hemp : T[idx].2.isEmpty
      · have hnil : T[idx].2 = [] := List.isEmpty_iff.mp hemp
        by_cases h0 : idx = 0
        · subst h0
          have hval : nne (fuel + 1) 0 = none := by
            dsimp only [nne]
            rw [FatElimData.toElimForestData.nearestNonempty_succ]; dsimp only
            rw [hbag_eq, hemp]; rfl
          rw [hval]
          refine ⟨(fun _ h => nomatch h), fun _ m => ?_⟩
          have hiter0 : (T.parentOf)^[m] 0 = 0 := by
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hpar0]
          left; rw [hiter0, List.getElem?_eq_getElem hidx]; simp [hnil]
        · have hpos : 0 < idx := Nat.pos_of_ne_zero h0
          have hplt : T.parentOf idx < idx := hpar_lt hpos
          have hval : nne (fuel + 1) idx = nne fuel (T.parentOf idx) := by
            dsimp only [nne]
            rw [FatElimData.toElimForestData.nearestNonempty_succ]; dsimp only
            rw [hbag_eq, hemp]; simp [h0]
          rw [hval]
          obtain ⟨hsome, hnone⟩ := ih (T.parentOf idx) (hplt.trans hidx) (by omega)
          refine ⟨fun j hj => ?_, fun hno m => ?_⟩
          · obtain ⟨hjlt, hjne, ⟨m', hm'⟩, hskip⟩ := hsome j hj
            refine ⟨hjlt, hjne, ⟨m' + 1, by rw [Function.iterate_succ_apply]; exact hm'⟩,
              fun m hprev hne_j => ?_⟩
            cases m with
            | zero => simp [List.getElem?_eq_getElem hidx, hnil]
            | succ m'' =>
              rw [Function.iterate_succ_apply] at hne_j ⊢
              exact hskip m'' (fun r hr => hprev (r + 1) (by omega)) hne_j
          · cases m with
            | zero => left; simp [List.getElem?_eq_getElem hidx, hnil]
            | succ m'' => rw [Function.iterate_succ_apply]; exact hnone hno m''
      · have hval : nne (fuel + 1) idx = some idx := by
          dsimp only [nne]
          rw [FatElimData.toElimForestData.nearestNonempty_succ]; dsimp only
          rw [hbag_eq]
          have hfalse : T[idx].2.isEmpty = false := Bool.eq_false_iff.mpr hemp
          rw [hfalse]; rfl
        rw [hval]
        refine ⟨fun j hj => ?_, (fun h => nomatch h)⟩
        have heq : j = idx := (Option.some.inj hj).symm
        subst heq
        refine ⟨hidx, fun h => hemp (by simp [h]), ⟨0, rfl⟩, fun m hprev hne => ?_⟩
        cases m with
        | zero => exact (hne rfl).elim
        | succ _ => exact (hprev 0 (Nat.zero_lt_succ _) rfl).elim
  -- Every vertex `v ∈ G.vertices` appears in a unique `(i, pos)` and has a unique entry in
  -- `F.parents`.
  have hpair_uniq : ∀ i (hi : i < T.length) pos (hpos : pos < T[i].2.length), let v := T[i].2[pos]
      let ancIdx := if i == 0 then none else nne T.length (T.parentOf i)
      let ancRep := ancIdx.bind fun j => (T.getD j (0, [])).2.getLast?
      F.parentOf v = if pos == 0 then ancRep.getD v else T[i].2.getD (pos - 1) v := by
    intro i hi pos hpos
    set v := T[i].2[pos]
    set ancIdx := if i == 0 then none else nne T.length (T.parentOf i)
    set ancRep := ancIdx.bind fun j => (T.getD j (0, [])).2.getLast?
    set target := if pos == 0 then ancRep.getD v else T[i].2.getD (pos - 1) v
    have hmem_pair : (v, target) ∈ F.parents := by
      simp only [F, FatElimData.toElimForestData_eq, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨i, hi, pos, ?_, ?_⟩
      · rwa [list_getD_eq _ _ hi]
      · simp only [list_getD_eq _ _ hi, list_getD_eq _ _ hpos, target, ancRep, ancIdx, nne, v]
        split_ifs <;> rfl
    -- Any `(v, w) ∈ F.parents` must come from the SAME `(i, pos)`, hence `w = target`!
    have huniq : ∀ p ∈ F.parents, p.1 = v → p.2 = target := by
      intro p hp hp1
      simp only [F, FatElimData.toElimForestData_eq, List.mem_flatMap, List.mem_map,
        List.mem_range] at hp
      obtain ⟨i', hi', pos', hpos', hp_eq⟩ := hp
      rw [list_getD_eq _ _ hi'] at hpos'
      have hp1' : T[i'].2[pos'] = v := by
        have := congrArg Prod.fst hp_eq
        simp only [list_getD_eq _ _ hi', list_getD_eq _ _ hpos'] at this
        split_ifs at this <;> simpa [hp1] using this
      have hi_eq : i' = i := by
        by_contra hne
        exact hdisj i' hi' i hi hne v (hp1' ▸ List.getElem_mem hpos') (List.getElem_mem hpos)
      subst hi_eq
      have hpos_eq : pos' = pos := by
        have hfin : (⟨pos', hpos'⟩ : Fin T[i'].2.length) = ⟨pos, hpos⟩ :=
          (List.nodup_iff_injective_getElem.mp (hnodes i' hi').2.2.1) hp1'
        exact congrArg Fin.val hfin
      subst hpos_eq
      have := congrArg Prod.snd hp_eq
      simp only [list_getD_eq _ _ hi', list_getD_eq _ _ hpos'] at this
      by_cases hpos0 : pos' = 0
      · simp only [hpos0, beq_self_eq_true, ↓reduceIte] at this ⊢
        simpa [target, ancRep, ancIdx, nne, v, hpos0] using this.symm
      · simp only [beq_false_of_ne hpos0, Bool.false_eq_true, ↓reduceIte] at this ⊢
        simpa [target, v, hpos0] using this.symm
    cases hfind : F.parents.find? fun p => p.1 == v with
    | none => exact absurd ((List.find?_eq_none.mp hfind) (v, target) hmem_pair) (by simp)
    | some p =>
      simp only [ElimForestData.parentOf_eq, hfind]
      exact huniq p (List.mem_of_find?_eq_some hfind)
        (beq_iff_eq.mp (by simpa using List.find?_some hfind))
  -- Define a strict potential `pot v = nodeRank(i) * k + pos < d * k` for `v = T[i].2[pos]`!
  -- First compute `nodeDepth i = min m such that T.parentOf^[m] i = 0` (`< d`).
  have hdepth_exists : ∀ i (hi : i < T.length), ∃ m < d, (T.parentOf)^[m] i = 0 :=
    fun i hi => (hnodes i hi).2.2.2.2.2
  -- Show that within a bag `i`, walking `pos` steps reaches `T[i].2[0]`, and one more step jumps
  -- to `T[j].2.getLast` of a strict ancestor `j` of `i` (with strictly smaller node depth!).
  have hbag_walk : ∀ i (hi : i < T.length) pos (hpos : pos < T[i].2.length),
      ∀ r ≤ pos, (F.parentOf)^[r] T[i].2[pos] = T[i].2[pos - r]'(by omega) := by
    intro i hi pos hpos r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hne0 : pos - r ≠ 0 := by omega
      rw [hpair_uniq i hi (pos - r) (by omega)]
      simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
      rw [list_getD_eq _ _ (by omega)]
      congr 1
  -- Helper: strict ancestor relation in `T` lifts to `F.IsAncestor` between the bag elements!
  have hstrict_anc_parent : ∀ i (hi : i < T.length) (hne0 : i ≠ 0)
      (hnonemp : T[i].2 ≠ []), match nne T.length (T.parentOf i) with
      | some j =>
        ∃ (hj : j < T.length) (hjne : T[j].2 ≠ []),
          F.parentOf (T[i].2[0]'(List.length_pos_of_ne_nil hnonemp)) =
            T[j].2[T[j].2.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hjne) Nat.zero_lt_one)
      | none =>
        F.parentOf (T[i].2[0]'(List.length_pos_of_ne_nil hnonemp)) =
          T[i].2[0]'(List.length_pos_of_ne_nil hnonemp) := by
    intro i hi hne0 hnonemp
    have hpar_lt : T.parentOf i < i := by
      rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hi]
      exact (hnodes i hi).2.1 (Nat.pos_of_ne_zero hne0)
    have h0lt : 0 < T[i].2.length := List.length_pos_of_ne_nil hnonemp
    have hp := hpair_uniq i hi 0 h0lt
    simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne0, Bool.false_eq_true] at hp
    cases hne_res : nne T.length (T.parentOf i) with
    | none =>
      rw [hne_res] at hp; simpa using hp
    | some j =>
      obtain ⟨hj, hjne, _, _⟩ := (hnne_spec T.length (T.parentOf i) (hpar_lt.trans hi)
        (hpar_lt.trans hi)).1 j hne_res
      refine ⟨hj, hjne, ?_⟩
      rw [hne_res] at hp
      simp only [Option.bind_some, list_getD_eq _ _ hj,
        List.getLast?_eq_getElem?, List.getElem?_eq_getElem
          (Nat.sub_lt (List.length_pos_of_ne_nil hjne) Nat.zero_lt_one), Option.getD_some] at hp
      exact hp
  -- Show any ancestor `j` of `i` in `T` with `T[j].2 ≠ []` and `T[i].2 ≠ []` satisfies
  -- `F.IsAncestor (T[j].2[last]) (T[i].2[0])` (when `j ≠ i`).
  have hnode_anc_lift : ∀ m i (hi : i < T.length) (hne_i : T[i].2 ≠ []),
      ∀ j (hj : j < T.length) (hne_j : T[j].2 ≠ []), (T.parentOf)^[m] i = j →
        (i = j ∨ F.IsAncestor
          (T[j].2[T[j].2.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_j) Nat.zero_lt_one))
          (T[i].2[0]'(List.length_pos_of_ne_nil hne_i))) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hi hne_i j hj hne_j hm
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        have hi_ne0 : i ≠ 0 := by
          intro h0; subst h0
          have hpar0 : T.parentOf 0 = 0 := by
            rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hi]; exact (hnodes 0 hi).1 rfl
          have hit0 : ∀ r, (T.parentOf)^[r] 0 = 0 := fun r => by
            induction r with
            | zero => rfl
            | succ r ihr => rw [Function.iterate_succ_apply', ihr, hpar0]
          rw [hit0] at hm; exact hij hm
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hij (by simpa [h0] using hm)
        have hpar_lt : T.parentOf i < i := by
          rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hi]
          exact (hnodes i hi).2.1 (Nat.pos_of_ne_zero hi_ne0)
        have hspec := hnne_spec T.length (T.parentOf i) (hpar_lt.trans hi) (hpar_lt.trans hi)
        cases hne_res : nne T.length (T.parentOf i) with
        | none =>
          have hmt := hspec.2 hne_res (m - 1)
          have hiter_eq : (T.parentOf)^[m - 1] (T.parentOf i) = j := by
            have := Function.iterate_succ_apply T.parentOf (m - 1) i
            rw [show (m - 1).succ = m by omega] at this
            exact this.symm.trans hm
          rw [hiter_eq] at hmt
          rcases hmt with hmt | hmt
          · rw [List.getElem?_eq_getElem hj] at hmt
            simp only [Option.map_some, Option.some.injEq] at hmt
            exact (hne_j hmt).elim
          · omega
        | some j₁ =>
          obtain ⟨hj₁, hj₁ne, ⟨m₁, hm₁⟩, hskip⟩ := hspec.1 j₁ hne_res
          have hstep1 := hstrict_anc_parent i hi hi_ne0 hne_i
          rw [hne_res] at hstep1
          obtain ⟨_, _, hstep1_eq⟩ := hstep1
          have hanc1 : F.IsAncestor
              (T[j₁].2[T[j₁].2.length - 1]'(Nat.sub_lt
                (List.length_pos_of_ne_nil hj₁ne) Nat.zero_lt_one))
              (T[i].2[0]'(List.length_pos_of_ne_nil hne_i)) := ⟨1, by simpa using hstep1_eq⟩
          -- `j` is reached at some `r ≥ m₁` from `T.parentOf i`, so `j` is an ancestor of `j₁`.
          have hiter_eq : (T.parentOf)^[m - 1] (T.parentOf i) = j := by
            have := Function.iterate_succ_apply T.parentOf (m - 1) i
            rw [show (m - 1).succ = m by omega] at this
            exact this.symm.trans hm
          -- Find least `m₁'` hitting `j₁` from `T.parentOf i`
          classical
          have hex1 : {r | (T.parentOf)^[r] (T.parentOf i) = j₁}.Nonempty := ⟨m₁, hm₁⟩
          let r₁ := Nat.find hex1
          have hr₁_eq : (T.parentOf)^[r₁] (T.parentOf i) = j₁ := Nat.find_spec hex1
          have hr₁_le : r₁ ≤ m - 1 := by
            by_contra hgt
            have hskip_j := hskip (m - 1) (fun r hr => Nat.find_min hex1 (by omega))
              (fun h => by
                have := Nat.find_min' hex1 h; omega)
            rw [hiter_eq, List.getElem?_eq_getElem hj] at hskip_j
            simp only [Option.map_some, Option.some.injEq] at hskip_j
            exact hne_j hskip_j
          have hj_from_j₁ : (T.parentOf)^[m - 1 - r₁] j₁ = j := by
            rw [← hr₁_eq, ← Function.iterate_add_apply,
              show m - 1 - r₁ + r₁ = m - 1 by omega, hiter_eq]
          -- By IH at `m - 1 - r₁ < m`!
          have hih := ih (m - 1 - r₁) (by omega) j₁ hj₁ hj₁ne j hj hne_j hj_from_j₁
          rcases hih with rfl | ⟨m₂, hm₂⟩
          · exact hanc1
          · -- Combine `F.IsAncestor (last j) (first j₁)`, `(first j₁) (last j₁)`, and `hanc1`.
            have hbag_j₁ : (F.parentOf)^[T[j₁].2.length - 1]
                (T[j₁].2[T[j₁].2.length - 1]'(Nat.sub_lt
                  (List.length_pos_of_ne_nil hj₁ne) Nat.zero_lt_one)) =
                T[j₁].2[0]'(List.length_pos_of_ne_nil hj₁ne) := by
              have h := hbag_walk j₁ hj₁ (T[j₁].2.length - 1)
                (Nat.sub_lt (List.length_pos_of_ne_nil hj₁ne) Nat.zero_lt_one)
                (T[j₁].2.length - 1) le_rfl
              simpa [Nat.sub_self] using h
            refine ⟨m₂ + (T[j₁].2.length - 1) + 1, ?_⟩
            rw [Function.iterate_add_apply, Function.iterate_add_apply]
            simpa [hstep1_eq, hbag_j₁] using hm₂
  -- Now prove the 3 clauses of `F.IsValidFor G`!
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
  · obtain ⟨i, hi, hvi⟩ := hcov v hv
    obtain ⟨pos, hpos, hveq⟩ := List.getElem_of_mem hvi
    rw [← hveq, hpair_uniq i hi pos hpos]
    by_cases h0 : pos = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp only [hi0, beq_self_eq_true, ↓reduceIte, Option.bind_none, Option.getD_none]
        exact (hnodes 0 (hi0 ▸ hi)).2.2.2.2.1 _ (List.getElem_mem _)
      · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
        have hpar_lt : T.parentOf i < i := by
          rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hi]
          exact (hnodes i hi).2.1 (Nat.pos_of_ne_zero hi0)
        cases hne_res : nne T.length (T.parentOf i) with
        | none =>
          simp only [Option.bind_none, Option.getD_none]
          exact (hnodes i hi).2.2.2.2.1 _ (List.getElem_mem _)
        | some j =>
          obtain ⟨hj, hjne, _, _⟩ := (hnne_spec T.length (T.parentOf i)
            (hpar_lt.trans hi) (hpar_lt.trans hi)).1 j hne_res
          simp only [Option.bind_some, list_getD_eq _ _ hj, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem
              (Nat.sub_lt (List.length_pos_of_ne_nil hjne) Nat.zero_lt_one), Option.getD_some]
          exact (hnodes j hj).2.2.2.2.1 _ (List.getElem_mem _)
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      rw [list_getD_eq _ _ (by omega)]
      exact (hnodes i hi).2.2.2.2.1 _ (List.getElem_mem _)
  · -- Depth bound: every vertex `v = T[i].2[pos]` reaches a fixed point in `< d * k` steps!
    obtain ⟨i, hi, hvi⟩ := hcov v hv
    obtain ⟨pos, hpos, hveq⟩ := List.getElem_of_mem hvi
    obtain ⟨m, hmd, hm0⟩ := hdepth_exists i hi
    -- Prove by induction on `m` that if `(T.parentOf)^[m] i = 0`, then `T[i].2[pos]` reaches a
    -- fixed point in `≤ m * k + pos` steps (which is `< d * k` since `pos < k` and `m < d`)!
    have hreach_fp : ∀ m i (hi : i < T.length) pos (hpos : pos < T[i].2.length),
        (T.parentOf)^[m] i = 0 →
        ∃ steps ≤ m * k + pos, F.parentOf ((F.parentOf)^[steps] T[i].2[pos]) =
          (F.parentOf)^[steps] T[i].2[pos] := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro i hi pos hpos hm0
        have hbag0 := hbag_walk i hi pos hpos pos le_rfl
        simp only [Nat.sub_self] at hbag0
        have hne_i : T[i].2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨pos, by omega, ?_⟩
          rw [hbag0, hpair_uniq 0 hi 0 (by omega)]
          simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => hi0 (by simpa [h] using hm0)
          have hpar_lt : T.parentOf i < i := by
            rw [FatElimData.parentOf_unfold_eq, list_getD_eq _ _ hi]
            exact (hnodes i hi).2.1 (Nat.pos_of_ne_zero hi0)
          have hstep1 := hstrict_anc_parent i hi hi0 hne_i
          cases hne_res : nne T.length (T.parentOf i) with
          | none =>
            rw [hne_res] at hstep1
            refine ⟨pos, by omega, ?_⟩
            rw [hbag0]; exact hstep1
          | some j =>
            rw [hne_res] at hstep1
            obtain ⟨hj, hjne, hstep1_eq⟩ := hstep1
            have hspec := hnne_spec T.length (T.parentOf i) (hpar_lt.trans hi) (hpar_lt.trans hi)
            obtain ⟨_, _, ⟨m₁, hm₁⟩, _⟩ := hspec.1 j hne_res
            -- Since `T.parentOf^[m - 1] (T.parentOf i) = 0` and `j` is an ancestor of
            -- `T.parentOf i`, `j` reaches `0` in `≤ m - 1` steps!
            have hj_to0 : ∃ m' ≤ m - 1, (T.parentOf)^[m'] j = 0 := by
              have h0_lt : 0 < T.length := Nat.pos_of_ne_zero (by omega)
              have hpar0 : T.parentOf 0 = 0 := by
                rw [FatElimData.parentOf_unfold_eq,
                  list_getD_eq _ _ h0_lt]; exact (hnodes 0 h0_lt).1 rfl
              have hit0 : ∀ r, (T.parentOf)^[r] 0 = 0 := fun r => by
                induction r with
                | zero => rfl
                | succ r ihr => rw [Function.iterate_succ_apply', ihr, hpar0]
              have hm1_0 : (T.parentOf)^[m - 1] (T.parentOf i) = 0 := by
                have := Function.iterate_succ_apply T.parentOf (m - 1) i
                rw [show (m - 1).succ = m by omega] at this
                exact this.symm.trans hm0
              rcases le_or_gt m₁ (m - 1) with hle | hgt
              · refine ⟨m - 1 - m₁, by omega, ?_⟩
                rw [← hm₁, ← Function.iterate_add_apply,
                  show m - 1 - m₁ + m₁ = m - 1 by omega, hm1_0]
              · refine ⟨0, Nat.zero_le _, ?_⟩
                rw [← hm₁, show m₁ = (m₁ - (m - 1)) + (m - 1) by omega,
                  Function.iterate_add_apply, hm1_0, hit0]
                rfl
            obtain ⟨m', hm'_le, hm'_0⟩ := hj_to0
            have hjlen_pos : 0 < T[j].2.length := List.length_pos_of_ne_nil hjne
            have hjlen_le : T[j].2.length ≤ k := (hnodes j hj).2.2.2.1
            obtain ⟨s', hs'_le, hfp'⟩ :=
              ih m' (by omega) j hj (T[j].2.length - 1) (by omega) hm'_0
            refine ⟨s' + 1 + pos, ?_, ?_⟩
            · have hmul : m' * k + k ≤ m * k := by
                calc m' * k + k = (m' + 1) * k := by ring
                  _ ≤ m * k := Nat.mul_le_mul_right k (by omega)
              omega
            · rw [Function.iterate_add_apply, hbag0, Function.iterate_succ_apply, hstep1_eq]
              exact hfp'
    obtain ⟨steps, hsteps_le, hfp⟩ := hreach_fp m i hi pos hpos hm0
    have hpos_lt_k : pos < k := lt_of_lt_of_le hpos (hnodes i hi).2.2.2.1
    have hmk_lt : m * k + pos < d * k := by
      have : (m + 1) * k ≤ d * k := Nat.mul_le_mul_right k (by omega)
      have : m * k + k = (m + 1) * k := by ring
      omega
    exact ⟨steps, by change steps < d * k; omega, by rwa [← hveq]⟩
  · -- Edge ancestor-comparability
    obtain ⟨i, hi, hui⟩ := hcov u hu
    obtain ⟨j, hj, hvj⟩ := hcov v hv
    obtain ⟨pu, hpu, hueq⟩ := List.getElem_of_mem hui
    obtain ⟨pv, hpv, hveq⟩ := List.getElem_of_mem hvj
    have hne_i : T[i].2 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_j : T[j].2 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsame : ∀ a (ha : a < T.length) p₁ (hp₁ : p₁ < T[a].2.length)
        p₂ (hp₂ : p₂ < T[a].2.length),
        F.IsAncestor T[a].2[p₁] T[a].2[p₂] ∨ F.IsAncestor T[a].2[p₂] T[a].2[p₁] := by
      intro a ha p₁ hp₁ p₂ hp₂
      rcases le_total p₁ p₂ with hle | hle
      · left; refine ⟨p₂ - p₁, ?_⟩
        have h := hbag_walk a ha p₂ hp₂ (p₂ - p₁) (by omega)
        simpa [show p₂ - (p₂ - p₁) = p₁ by omega] using h
      · right; refine ⟨p₁ - p₂, ?_⟩
        have h := hbag_walk a ha p₁ hp₁ (p₁ - p₂) (by omega)
        simpa [show p₁ - (p₁ - p₂) = p₂ by omega] using h
    have hcross : ∀ a (ha : a < T.length) (hnea : T[a].2 ≠ [])
        b (hb : b < T.length) (hneb : T[b].2 ≠ [])
        pa (hpa : pa < T[a].2.length) pb (hpb : pb < T[b].2.length), T.IsAncestor a b →
        F.IsAncestor T[a].2[pa] T[b].2[pb] ∨ F.IsAncestor T[b].2[pb] T[a].2[pa] := by
      intro a ha hnea b hb hneb pa hpa pb hpb ⟨m, hm⟩
      rcases hnode_anc_lift m b hb hneb a ha hnea hm with rfl | ⟨m₁, hm₁⟩
      · exact hsame b hb pa hpa pb hpb
      · left
        -- Walk `pb` steps from `T[b].2[pb]` to `T[b].2[0]`, then `m₁` steps to `T[a].2[last]`,
        -- then `(last - pa)` steps to `T[a].2[pa]`!
        have h1 : (F.parentOf)^[pb] T[b].2[pb] = T[b].2[0]'(by omega) := by
          simpa [Nat.sub_self] using hbag_walk b hb pb hpb pb le_rfl
        have hlast : T[a].2.length - 1 < T[a].2.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hnea) Nat.zero_lt_one
        have h3 : (F.parentOf)^[T[a].2.length - 1 - pa] T[a].2[T[a].2.length - 1] =
            T[a].2[pa] := by
          have h := hbag_walk a ha (T[a].2.length - 1) hlast (T[a].2.length - 1 - pa) (by omega)
          simpa [show T[a].2.length - 1 - (T[a].2.length - 1 - pa) = pa by omega] using h
        refine ⟨(T[a].2.length - 1 - pa) + m₁ + pb, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, hm₁, h3]
    rw [← hueq, ← hveq]
    rcases hedge i hi j hj u hui v hvj hadj with h | h
    · exact hcross i hi hne_i j hj hne_j pu hpu pv hpv h
    · exact (hcross j hj hne_j i hi hne_i pv hpv pu hpu h).symm


end

end Papers.arxiv_2208_12543
