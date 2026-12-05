module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.BipartiteEulerCore

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-!
# Euler-Tour 2-Coloring & Arc-Cancellation Odd Cycle (`BipartiteEuler`)

This module builds on `BipartiteEulerCore` to derive the cycle-ranking invariants needed by the
external-memory bipartiteness certifier (`lem_cycle`, Lemma 4 of `arXiv:2210.13057`):
- `isCycleRanking_clen_eq_period` & `euler_clen_even`: unit-weight Euler orbits have even length.
- `eulerColor` & `eulerColor_valid`: `u ↦ (rank (firstOutEdge T u)) % 2` is a valid 2-coloring
  of any acyclic graph `T`.
- `eulerCancelCycle_isSimpleOddCycle`: filtering the cyclic Euler arc `[e_a, e_b)` to directed
  edges whose reverse twin lies outside `[e_a, e_b)` and ordering by `eulerArcPos` yields the
  unique simple `a–b` path in `T`, closing a simple odd cycle with `G.Adj b a`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Cycle-ranking parity, valid 2-coloring, and arc-cancellation odd cycle -/

/-- For unit weights `w ≡ 1`, `clen x` equals `cyclePeriod succ x`. -/
theorem isCycleRanking_clen_eq_period {L : ℕ} {succ : Fin L ≃ Fin L}
    {orig cid rank clen : Fin L → ℕ}
    (hcr : IsCycleRanking succ (fun _ => 1) orig cid rank clen) (x : Fin L) :
    clen x = cyclePeriod succ x := by
  classical
  have hfilt : (Finset.univ.filter fun y => cid y = cid x) =
      (Finset.range (cyclePeriod succ x)).image (fun k => (succ^[k]) x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [eq_comm, hcr.cid_eq_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % cyclePeriod succ x, Nat.mod_lt _ (cyclePeriod_pos succ x),
        (iterate_mod_cyclePeriod succ x k).symm⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  rw [hcr.clen_eq_sum, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact iterate_inj_lt_cyclePeriod succ x ha hb hab

/-- For unit weights `w ≡ 1`, every Euler-tour cycle on an acyclic graph has even length. -/
theorem euler_clen_even {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) {orig cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hcr : IsCycleRanking (eulerSucc T) (fun _ => 1) orig cid rank clen)
    (e : Fin (2 * T.edgeFinset.card)) : Even (clen e) := by
  obtain ⟨c, hc⟩ := acyclic_exists_two_coloring T hAcyc
  have hcol : ∀ k (x : Fin (2 * T.edgeFinset.card)),
      (c (dirEdgeEquiv T ((eulerSucc T)^[k] x)).val.1 = c (dirEdgeEquiv T x).val.1) ↔ Even k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', eulerSucc_head_tail]
        have hne : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.1 ≠
            c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.2 :=
          hc _ _ (dirEdgeEquiv T ((eulerSucc T)^[m] x)).2
        rw [Nat.even_add_one, ← ih x]
        cases h1 : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.1 <;>
          cases h2 : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.2 <;>
          cases h3 : c (dirEdgeEquiv T x).val.1 <;> simp_all
  have hper := iterate_cyclePeriod (eulerSucc T) e
  rw [← isCycleRanking_clen_eq_period hcr e] at hper
  exact (hcol (clen e) e).mp (by rw [hper])

/-- First outgoing directed-edge index of a non-isolated vertex `u` (`0 < T.degree u`). -/
@[expose]
def firstOutEdge {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u : Fin n) (hu : 0 < T.degree u) : Fin (2 * T.edgeFinset.card) :=
  ⟨adjOffset T u.val, by
    have h1 := adjOffset_succ T u.isLt
    have h2 := adjOffset_le_twice_edges T (k := u.val + 1) (by omega)
    simp only [Fin.eta] at h1; omega⟩

theorem firstOutEdge_tail {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u : Fin n) (hu : 0 < T.degree u) :
    (dirEdgeEquiv T (firstOutEdge T u hu)).val.1 = u := by
  rw [dirEdgeEquiv_val]
  have h0 : 0 < (adjList T u).length := by rw [adjList_length]; exact hu
  have hget := dirEdgeList_getElem_adjOffset T u h0
  simpa only [firstOutEdge, Nat.add_zero] using congrArg Prod.fst hget

/-- Canonical vertex 2-coloring of `T` derived from an Euler-tour cycle ranking:
`u ↦ (rank (firstOutEdge T u)) % 2 == 1` if `0 < T.degree u`, else `false`. -/
@[expose]
def eulerColor {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (rank : Fin (2 * T.edgeFinset.card) → ℕ) (u : Fin n) : Bool :=
  if h : 0 < T.degree u then decide (rank (firstOutEdge T u h) % 2 = 1) else false

theorem eulerColor_of_deg_zero {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (rank : Fin (2 * T.edgeFinset.card) → ℕ) {u : Fin n} (h0 : T.degree u = 0) :
    eulerColor T rank u = false := by
  unfold eulerColor; simp [h0]

theorem eulerColor_of_deg_pos {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (rank : Fin (2 * T.edgeFinset.card) → ℕ) {u : Fin n} (hpos : 0 < T.degree u) :
    eulerColor T rank u = decide (rank (firstOutEdge T u hpos) % 2 = 1) := by
  unfold eulerColor; simp [hpos]

/-- `eulerColor T rank` is a valid 2-coloring of any acyclic graph `T`. -/
theorem eulerColor_valid {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) {orig cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hcr : IsCycleRanking (eulerSucc T) (fun _ => 1) orig cid rank clen) :
    ∀ u v : Fin n, T.Adj u v → eulerColor T rank u ≠ eulerColor T rank v := by
  obtain ⟨c, hc⟩ := acyclic_exists_two_coloring T hAcyc
  have hcol_iter : ∀ k (x : Fin (2 * T.edgeFinset.card)),
      (c (dirEdgeEquiv T ((eulerSucc T)^[k] x)).val.1 = c (dirEdgeEquiv T x).val.1) ↔ Even k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', eulerSucc_head_tail]
        have hne : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.1 ≠
            c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.2 :=
          hc _ _ (dirEdgeEquiv T ((eulerSucc T)^[m] x)).2
        rw [Nat.even_add_one, ← ih x]
        cases h1 : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.1 <;>
          cases h2 : c (dirEdgeEquiv T ((eulerSucc T)^[m] x)).val.2 <;>
          cases h3 : c (dirEdgeEquiv T x).val.1 <;> simp_all
  intro u v huv
  have hu : 0 < T.degree u := by
    rw [← adjList_length]; exact List.length_pos_of_mem ((mem_adjList T).mpr huv)
  have hv : 0 < T.degree v := by
    rw [← adjList_length]; exact List.length_pos_of_mem ((mem_adjList T).mpr huv.symm)
  let eu := firstOutEdge T u hu
  let ev := firstOutEdge T v hv
  have hreach : T.Reachable (dirEdgeEquiv T eu).val.1 (dirEdgeEquiv T ev).val.1 := by
    rw [firstOutEdge_tail, firstOutEdge_tail]; exact huv.reachable
  obtain ⟨k, hk⟩ := eulerSucc_single_orbit T hAcyc eu ev hreach
  have hodd_k : ¬ Even k := by
    intro hev
    have hceq := (hcol_iter k eu).mpr hev
    rw [hk, firstOutEdge_tail, firstOutEdge_tail] at hceq
    exact hc u v huv hceq.symm
  have hrk := hcr.rank_iterate_unit eu k
  rw [hk] at hrk
  have hev_clen : Even (clen eu) := euler_clen_even T hAcyc hcr eu
  obtain ⟨q, hq⟩ := hev_clen
  have hmod2 : rank ev % 2 = (rank eu + k) % 2 := by
    rw [hrk, hq]
    have h2 : 2 ∣ q + q := ⟨q, by omega⟩
    exact Nat.mod_mod_of_dvd (rank eu + k) h2
  simp only [eulerColor, hu, hv, ↓reduceDIte]
  have hk_odd : k % 2 = 1 := by rw [Nat.even_iff] at hodd_k; omega
  have hne_mod : rank eu % 2 ≠ rank ev % 2 := by
    rw [hmod2]; omega
  intro heq
  have hiff : (rank eu % 2 = 1) ↔ (rank ev % 2 = 1) := by
    simpa only [decide_eq_decide] using heq
  omega

/-- Relative cyclic arc position of `e` from `e_a` along an Euler cycle of length `P`. -/
@[expose]
def eulerArcPos (rank_a P rank_e : ℕ) : ℕ :=
  (rank_e + P - rank_a) % P

/-- Whether edge `e` lies in the half-open cyclic arc `[e_a, e_b)` on `e_a`'s Euler cycle. -/
@[expose]
def eulerInArc (cid_a rank_a P pos_b cid_e rank_e : ℕ) : Bool :=
  decide (cid_e = cid_a ∧ eulerArcPos rank_a P rank_e < pos_b)

/-- Boolean transition lemma on `[0, m)`: if `f` changes `false → true` only at a unique index
`t_fwd` (if present) and `true → false` only at a unique index `t_bwd` (if present), then
`f 0 = false ∧ f m = true` iff `t_fwd` fires without `t_bwd`, and `f 0 = false ∧ f m = false` with
no `t_bwd` implies `t_fwd` never fires. -/
private theorem bool_trans_count (f : ℕ → Bool) (m : ℕ)
    (hup_uniq : ∀ t₁ t₂, t₁ < m → t₂ < m →
      f t₁ = false → f (t₁ + 1) = true → f t₂ = false → f (t₂ + 1) = true → t₁ = t₂)
    (hdn_uniq : ∀ t₁ t₂, t₁ < m → t₂ < m →
      f t₁ = true → f (t₁ + 1) = false → f t₂ = true → f (t₂ + 1) = false → t₁ = t₂) :
    let hasUp := ∃ t < m, f t = false ∧ f (t + 1) = true
    let hasDn := ∃ t < m, f t = true ∧ f (t + 1) = false
    ((f 0 = false ∧ f m = true) ↔ (hasUp ∧ ¬ hasDn)) ∧
    ((f 0 = false ∧ f m = false ∧ ¬ hasDn) → ¬ hasUp) := by
  -- Exact net transition invariant: #up - #dn = (if f m then 1 else 0) - (if f 0 then 1 else 0)
  have hsum : ∀ k ≤ m,
      ((List.range k).filter fun t => !f t && f (t + 1)).length + (if f 0 then 1 else 0) =
      ((List.range k).filter fun t => f t && !f (t + 1)).length + (if f k then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
        rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
          List.length_append]
        have hih := ih (by omega)
        cases hr : f r <;> cases hr1 : f (r + 1) <;> simp [hr, hr1] at hih ⊢ <;> omega
  have hle1_up : ((List.range m).filter fun t => !f t && f (t + 1)).length ≤ 1 := by
    let L := (List.range m).filter fun t => !f t && f (t + 1)
    change L.length ≤ 1
    by_contra hgt
    have hnd : L.Nodup := (List.nodup_range).filter _
    have h0 : 0 < L.length := by omega
    have h1 : 1 < L.length := by omega
    have hm0 := List.mem_filter.mp (List.getElem_mem h0)
    have hm1 := List.mem_filter.mp (List.getElem_mem h1)
    simp only [List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hm0 hm1
    have heq := hup_uniq L[0] L[1] hm0.1 hm1.1 hm0.2.1 hm0.2.2 hm1.2.1 hm1.2.2
    have hne : L[0] ≠ L[1] := fun h => by
      have heq' : (⟨0, h0⟩ : Fin L.length) = ⟨1, h1⟩ :=
        List.nodup_iff_injective_getElem.mp hnd h
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq'
      omega
    exact hne heq
  have hle1_dn : ((List.range m).filter fun t => f t && !f (t + 1)).length ≤ 1 := by
    let L := (List.range m).filter fun t => f t && !f (t + 1)
    change L.length ≤ 1
    by_contra hgt
    have hnd : L.Nodup := (List.nodup_range).filter _
    have h0 : 0 < L.length := by omega
    have h1 : 1 < L.length := by omega
    have hm0 := List.mem_filter.mp (List.getElem_mem h0)
    have hm1 := List.mem_filter.mp (List.getElem_mem h1)
    simp only [List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hm0 hm1
    have heq := hdn_uniq L[0] L[1] hm0.1 hm1.1 hm0.2.1 hm0.2.2 hm1.2.1 hm1.2.2
    have hne : L[0] ≠ L[1] := fun h => by
      have heq' : (⟨0, h0⟩ : Fin L.length) = ⟨1, h1⟩ :=
        List.nodup_iff_injective_getElem.mp hnd h
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq'
      omega
    exact hne heq
  have hup_iff : (∃ t < m, f t = false ∧ f (t + 1) = true) ↔
      ((List.range m).filter fun t => !f t && f (t + 1)).length = 1 := by
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      have hpos : 0 < ((List.range m).filter fun t => !f t && f (t + 1)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht, by simp [h1, h2]⟩)
      omega
    · intro h1
      have hne : ((List.range m).filter fun t => !f t && f (t + 1)) ≠ [] := by
        intro h; simp [h] at h1
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at ht
      exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
  have hdn_iff : (∃ t < m, f t = true ∧ f (t + 1) = false) ↔
      ((List.range m).filter fun t => f t && !f (t + 1)).length = 1 := by
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      have hpos : 0 < ((List.range m).filter fun t => f t && !f (t + 1)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht, by simp [h1, h2]⟩)
      omega
    · intro h1
      have hne : ((List.range m).filter fun t => f t && !f (t + 1)) ≠ [] := by
        intro h; simp [h] at h1
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at ht
      exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
  have hbal := hsum m le_rfl
  dsimp only
  simp only [hup_iff, hdn_iff]
  constructor
  · constructor
    · rintro ⟨hf0, hfm⟩
      simp only [hf0, hfm, Bool.false_eq_true, ↓reduceIte] at hbal; omega
    · rintro ⟨hu, hd⟩
      cases hf0 : f 0 <;> cases hfm : f m
      · simp [hf0, hfm] at hbal; omega
      · exact ⟨rfl, rfl⟩
      · simp [hf0, hfm] at hbal; omega
      · simp [hf0, hfm] at hbal; omega
  · rintro ⟨hf0, hfm, hd⟩
    simp only [hf0, hfm, Bool.false_eq_true, ↓reduceIte] at hbal; omega

/-- Helper extracting the directed edge list of a walk `p : T.Walk u v`. -/
private noncomputable def walkDirEdges {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] :
    ∀ {u v : Fin n}, T.Walk u v → List (Fin (2 * T.edgeFinset.card))
  | _, _, .nil => []
  | u, _, .cons huv rest => (dirEdgeEquiv T).symm ⟨(u, _), huv⟩ :: walkDirEdges rest

private theorem walkDirEdges_length {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {u v : Fin n} (p : T.Walk u v) : (walkDirEdges p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkDirEdges, ih]

private theorem walkDirEdges_map_fst_append {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {u v : Fin n} (p : T.Walk u v) :
    ((walkDirEdges p).map fun e => (dirEdgeEquiv T e).val.1) ++ [v] = p.support := by
  induction p with
  | nil => simp [walkDirEdges]
  | cons huv rest ih => simp [walkDirEdges, ih]

private theorem walkDirEdges_nodup_of_isPath {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {u v : Fin n} {p : T.Walk u v} (hp : p.IsPath) : (walkDirEdges p).Nodup := by
  have hmap := walkDirEdges_map_fst_append p
  have hnd := hp.support_nodup
  rw [← hmap, List.nodup_append] at hnd
  exact List.Nodup.of_map _ hnd.1

/-- On an acyclic graph `T`, deleting an edge `s(x, y)` disconnects `x` from `y`. -/
private theorem not_reachable_deleteEdge_of_isAcyclic {n : ℕ} {T : SimpleGraph (Fin n)}
    (hAcyc : T.IsAcyclic) {x y : Fin n} (hxy : T.Adj x y) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable x y := by
  intro hr
  obtain ⟨q, hq⟩ := hr.exists_isPath
  let qT : T.Walk x y := q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hqT_path : qT.IsPath := hq.map (fun _ _ h => h)
  have hnot_e : s(x, y) ∉ qT.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map] at hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    have he_eq : e = s(x, y) := by simpa using heq
    subst he_eq
    have hadj := q.adj_of_mem_edges he
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Set.mem_singleton _)
  let cyc : T.Walk x x := SimpleGraph.Walk.cons hxy qT.reverse
  have hcyc : cyc.IsCycle := by
    have hrev : qT.reverse.IsPath := hqT_path.reverse
    have hnot_rev : s(x, y) ∉ qT.reverse.edges := by
      simpa [SimpleGraph.Walk.edges_reverse] using hnot_e
    exact ⟨⟨⟨by simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                exact ⟨hnot_rev, hrev.isTrail.edges_nodup⟩⟩, by simp [cyc]⟩,
      by simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]; exact hrev.support_nodup⟩
  exact hAcyc cyc hcyc

/-- Along a simple path `p` in acyclic `T`, edge `e = (x, y)` belongs to `walkDirEdges p` iff
deleting `s(x, y)` separates `y` from `a` while keeping `y` reachable from `b`. -/
private theorem mem_walkDirEdges_iff_cut {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) {a b : Fin n} {p : T.Walk a b} (hp : p.IsPath)
    (e : Fin (2 * T.edgeFinset.card)) :
    e ∈ walkDirEdges p ↔
      (¬ (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
          (dirEdgeEquiv T e).val.2 a ∧
       (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
          (dirEdgeEquiv T e).val.2 b) := by
  let x := (dirEdgeEquiv T e).val.1
  let y := (dirEdgeEquiv T e).val.2
  have hxy : T.Adj x y := (dirEdgeEquiv T e).2
  let T_xy := T.deleteEdges {s(x, y)}
  change e ∈ walkDirEdges p ↔ (¬ T_xy.Reachable y a ∧ T_xy.Reachable y b)
  have hnot_xy : ¬ T_xy.Reachable x y := not_reachable_deleteEdge_of_isAcyclic hAcyc hxy
  constructor
  · intro hmem
    -- Split p at e = (x, y): since p is a path, neither prefix nor suffix uses s(x, y)
    have hgen : ∀ {u v : Fin n} (q : T.Walk u v), q.IsPath → e ∈ walkDirEdges q →
        T_xy.Reachable u x ∧ T_xy.Reachable y v := by
      intro u v q hq hm
      induction q with
      | nil => simp [walkDirEdges] at hm
      | @cons u' w v' huw rest ihq =>
          simp only [walkDirEdges, List.mem_cons] at hm
          rcases hm with hhead | htail
          · have hpair : (u', w) = (x, y) := by
              have h1 := congrArg (fun z => (dirEdgeEquiv T z).val) hhead
              simpa only [Equiv.apply_symm_apply] using h1.symm
            obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hpair
            have hnot_rest : s(u', w) ∉ rest.edges := by
              have htr := hq.isTrail
              rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons] at htr
              exact htr.1
            have hreach_w : T_xy.Reachable w v' :=
              ⟨rest.transfer T_xy fun ed hed => by
                induction ed using Sym2.ind with
                | _ r s =>
                    change T_xy.Adj r s
                    exact SimpleGraph.deleteEdges_adj.mpr
                      ⟨rest.adj_of_mem_edges hed,
                        fun h => hnot_rest (by
                          have h1 := Set.mem_singleton_iff.mp h
                          rw [← hx_eq, ← hy_eq] at h1
                          exact h1 ▸ hed)⟩⟩
            exact ⟨hx_eq ▸ SimpleGraph.Reachable.refl _, hy_eq ▸ hreach_w⟩
          · obtain ⟨hr1, hr2⟩ := ihq hq.of_cons htail
            have hne_edge : s(u', w) ≠ s(x, y) := by
              intro heq
              have hmem_rest : s(x, y) ∈ rest.edges := by
                have : ∀ {r s : Fin n} (q' : T.Walk r s),
                    e ∈ walkDirEdges q' → s(x, y) ∈ q'.edges := by
                  intro r s q' hm'; induction q' with
                  | nil => simp [walkDirEdges] at hm'
                  | @cons r' t s' hrt q'' ih'' =>
                      simp only [walkDirEdges, List.mem_cons] at hm'
                      rw [SimpleGraph.Walk.edges_cons]
                      rcases hm' with hh | ht
                      · have hp' := congrArg (fun z => (dirEdgeEquiv T z).val) hh
                        simp only [Equiv.apply_symm_apply] at hp'
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
                        exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (ih'' ht)
                exact this rest htail
              have htr := hq.isTrail
              rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons] at htr
              exact htr.1 (heq.symm ▸ hmem_rest)
            have huw' : T_xy.Adj u' w := SimpleGraph.deleteEdges_adj.mpr
              ⟨huw, Set.notMem_singleton_iff.mpr hne_edge⟩
            exact ⟨huw'.reachable.trans hr1, hr2⟩
    obtain ⟨hax, hyb⟩ := hgen p hp hmem
    exact ⟨fun hya => hnot_xy (hax.symm.trans hya.symm), hyb⟩
  · rintro ⟨hnya, hyb⟩
    have hgen : ∀ {u v : Fin n} (q : T.Walk u v),
        ¬ T_xy.Reachable y u → T_xy.Reachable y v → e ∈ walkDirEdges q := by
      intro u v q hnu hv
      induction q with
      | nil => exact absurd hv hnu
      | @cons u' w v' huw rest ihq =>
          by_cases hnw : T_xy.Reachable y w
          · have hse : s(u', w) = s(x, y) := by
              by_contra hne
              have hadj : T_xy.Adj u' w := SimpleGraph.deleteEdges_adj.mpr
                ⟨huw, Set.notMem_singleton_iff.mpr hne⟩
              exact hnu (hnw.trans hadj.symm.reachable)
            rw [Sym2.eq_iff] at hse
            rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [walkDirEdges, List.mem_cons]; left
              apply (dirEdgeEquiv T).injective; apply Subtype.ext
              simp only [Equiv.apply_symm_apply]; exact Prod.ext rfl rfl
            · exact absurd (SimpleGraph.Reachable.refl y) hnu
          · simp only [walkDirEdges, List.mem_cons]; right
            exact ihq hnw hv
    exact hgen p hnya hyb

/-- **Euler-Tour Arc-Cancellation Simple Odd Cycle Theorem (`eulerCancelCycle_isSimpleOddCycle`)**:
Given a spanning forest `T` of `G`, a unit-weight cycle ranking `(cid, rank, clen)` of
`eulerSucc T`, and an edge `G.Adj a b` whose endpoints share the same `eulerColor`, ANY list
`pathEdges` that is a permutation of the surviving arc edges `{ e | inArc e ∧ ¬ inArc (rev e) }`
sorted by `eulerArcPos` gives the exact simple `a–b` path in `T`, so
`(pathEdges.map tail) ++ [b]` is a `IsSimpleOddCycle G`! -/
theorem eulerCancelCycle_isSimpleOddCycle {n : ℕ} {G T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hSF : IsSpanningForestOf T G)
    {orig cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hcr : IsCycleRanking (eulerSucc T) (fun _ => 1) orig cid rank clen)
    {a b : Fin n} (hab : G.Adj a b) (hcol : eulerColor T rank a = eulerColor T rank b)
    (ha : 0 < T.degree a) (hb : 0 < T.degree b)
    {pathEdges : List (Fin (2 * T.edgeFinset.card))}
    (hperm : pathEdges.Perm ((List.finRange (2 * T.edgeFinset.card)).filter fun e =>
      let ea := firstOutEdge T a ha
      let eb := firstOutEdge T b hb
      let pos_b := eulerArcPos (rank ea) (clen ea) (rank eb)
      eulerInArc (cid ea) (rank ea) (clen ea) pos_b (cid e) (rank e) &&
        !eulerInArc (cid ea) (rank ea) (clen ea) pos_b
          (cid (revEdge T e)) (rank (revEdge T e))))
    (hsorted : pathEdges.Pairwise fun e₁ e₂ =>
      let ea := firstOutEdge T a ha
      eulerArcPos (rank ea) (clen ea) (rank e₁) ≤
        eulerArcPos (rank ea) (clen ea) (rank e₂)) :
    IsSimpleOddCycle G ((pathEdges.map fun e => (dirEdgeEquiv T e).val.1) ++ [b]) := by
  let L := 2 * T.edgeFinset.card
  let ea := firstOutEdge T a ha
  let eb := firstOutEdge T b hb
  let P := clen ea
  let pos (e : Fin L) : ℕ := eulerArcPos (rank ea) P (rank e)
  let inA (e : Fin L) : Bool := eulerInArc (cid ea) (rank ea) P (pos eb) (cid e) (rank e)
  have hP_eq : P = cyclePeriod (eulerSucc T) ea := isCycleRanking_clen_eq_period hcr ea
  have hP_pos : 0 < P := hcr.clen_pos ea
  have hreach_ab : T.Reachable a b := hSF.2.2 a b hab.reachable
  have horb_ab : ∃ k, (eulerSucc T)^[k] ea = eb :=
    eulerSucc_single_orbit T hSF.2.1 ea eb
      (by rw [firstOutEdge_tail, firstOutEdge_tail]; exact hreach_ab)
  have hcid_ab : cid ea = cid eb := (hcr.cid_eq_iff ea eb).mpr horb_ab
  -- Exact characterization of pos along the orbit of ea
  have hpos_iter : ∀ t < P, pos ((eulerSucc T)^[t] ea) = t := fun t ht => by
    dsimp only [pos, eulerArcPos]
    rw [hcr.rank_iterate_unit ea t]
    have hr_lt : rank ea < P := hcr.rank_lt ea
    by_cases hlt : rank ea + t < P
    · rw [Nat.mod_eq_of_lt hlt, show rank ea + t + P - rank ea = t + P by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have h1 : (rank ea + t) % P = rank ea + t - P := by
        conv_lhs => rw [show rank ea + t = (rank ea + t - P) + P by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show rank ea + t - P + P - rank ea = t by omega, Nat.mod_eq_of_lt ht]
  have hiter_pos : ∀ e : Fin L, cid e = cid ea → (eulerSucc T)^[pos e] ea = e := fun e hce => by
    obtain ⟨k, hk⟩ := (hcr.cid_eq_iff ea e).mp hce.symm
    have hkm : (eulerSucc T)^[k % P] ea = e := by
      rw [hP_eq, ← iterate_mod_cyclePeriod]; exact hk
    have hlt : k % P < P := Nat.mod_lt k hP_pos
    have hpe : pos e = k % P := by rw [← hkm, hpos_iter (k % P) hlt]
    rw [hpe, hkm]
  have hinA_iff : ∀ e : Fin L, inA e = true ↔ ∃ t < pos eb, (eulerSucc T)^[t] ea = e := fun e => by
    simp only [inA, eulerInArc, decide_eq_true_eq]
    constructor
    · rintro ⟨hce, hlt⟩
      exact ⟨pos e, hlt, hiter_pos e hce⟩
    · rintro ⟨t, ht, rfl⟩
      have htP : t < P := lt_trans ht (Nat.mod_lt _ hP_pos)
      exact ⟨hcr.cid_iterate ea t, by
        change pos ((eulerSucc T)^[t] ea) < pos eb
        rw [hpos_iter t htP]; exact ht⟩
  have hpos_inj : ∀ e₁ e₂ : Fin L, cid e₁ = cid ea → cid e₂ = cid ea →
      pos e₁ = pos e₂ → e₁ = e₂ := fun e₁ e₂ h1 h2 hp => by
    rw [← hiter_pos e₁ h1, ← hiter_pos e₂ h2, hp]
  -- Transition-counting bridge for any directed edge e = (x, y) on any sub-arc [0, m) with m ≤ P
  have hcut_arc : ∀ (e : Fin L) (m : ℕ) (_ : m ≤ P),
      ((¬ (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
            (dirEdgeEquiv T e).val.2 (dirEdgeEquiv T ((eulerSucc T)^[0] ea)).val.1 ∧
        (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
            (dirEdgeEquiv T e).val.2 (dirEdgeEquiv T ((eulerSucc T)^[m] ea)).val.1) ↔
        ((∃ t < m, (eulerSucc T)^[t] ea = e) ∧ ¬ (∃ t < m, (eulerSucc T)^[t] ea = revEdge T e))) ∧
      ((¬ (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
            (dirEdgeEquiv T e).val.2 (dirEdgeEquiv T ((eulerSucc T)^[0] ea)).val.1 ∧
        ¬ (T.deleteEdges {s((dirEdgeEquiv T e).val.1, (dirEdgeEquiv T e).val.2)}).Reachable
            (dirEdgeEquiv T e).val.2 (dirEdgeEquiv T ((eulerSucc T)^[m] ea)).val.1 ∧
        ¬ (∃ t < m, (eulerSucc T)^[t] ea = revEdge T e)) →
        ¬ (∃ t < m, (eulerSucc T)^[t] ea = e)) := by
    intro e m hm
    let x := (dirEdgeEquiv T e).val.1
    let y := (dirEdgeEquiv T e).val.2
    have hxy : T.Adj x y := (dirEdgeEquiv T e).2
    let T_xy := T.deleteEdges {s(x, y)}
    have hnot_xy : ¬ T_xy.Reachable x y := not_reachable_deleteEdge_of_isAcyclic hSF.2.1 hxy
    let tailAt (t : ℕ) : Fin n := (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.1
    classical
    let f (t : ℕ) : Bool := decide (T_xy.Reachable y (tailAt t))
    have hstep_up : ∀ t, (f t = false ∧ f (t + 1) = true) ↔ (eulerSucc T)^[t] ea = e := fun t => by
      have hnext_tail : tailAt (t + 1) = (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2 := by
        dsimp only [tailAt]; rw [Function.iterate_succ_apply', eulerSucc_head_tail]
      constructor
      · rintro ⟨hft, hft1⟩
        simp only [f, decide_eq_false_iff_not, decide_eq_true_eq, hnext_tail] at hft hft1
        have hse : s(tailAt t, (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2) = s(x, y) := by
          by_contra hne
          have hadj : T_xy.Adj (tailAt t) (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2 :=
            SimpleGraph.deleteEdges_adj.mpr
              ⟨(dirEdgeEquiv T ((eulerSucc T)^[t] ea)).2, Set.notMem_singleton_iff.mpr hne⟩
          exact hft (hft1.trans hadj.symm.reachable)
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (dirEdgeEquiv T).injective (Subtype.ext (Prod.ext h1 h2))
        · rw [h1] at hft; exact absurd (SimpleGraph.Reachable.refl _) hft
      · intro heq
        simp only [f, decide_eq_false_iff_not, decide_eq_true_eq, hnext_tail, tailAt, heq]
        exact ⟨fun hr => hnot_xy hr.symm, SimpleGraph.Reachable.refl y⟩
    have hstep_dn : ∀ t, (f t = true ∧ f (t + 1) = false) ↔
        (eulerSucc T)^[t] ea = revEdge T e := fun t => by
      have hnext_tail : tailAt (t + 1) = (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2 := by
        dsimp only [tailAt]; rw [Function.iterate_succ_apply', eulerSucc_head_tail]
      constructor
      · rintro ⟨hft, hft1⟩
        simp only [f, decide_eq_false_iff_not, decide_eq_true_eq, hnext_tail] at hft hft1
        have hse : s(tailAt t, (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2) = s(x, y) := by
          by_contra hne
          have hadj : T_xy.Adj (tailAt t) (dirEdgeEquiv T ((eulerSucc T)^[t] ea)).val.2 :=
            SimpleGraph.deleteEdges_adj.mpr
              ⟨(dirEdgeEquiv T ((eulerSucc T)^[t] ea)).2, Set.notMem_singleton_iff.mpr hne⟩
          exact hft1 (hft.trans hadj.reachable)
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2] at hft1; exact absurd (SimpleGraph.Reachable.refl _) hft1
        · apply (dirEdgeEquiv T).injective; apply Subtype.ext
          rw [revEdge_val]; exact Prod.ext h1 h2
      · intro heq
        simp only [f, decide_eq_false_iff_not, decide_eq_true_eq, hnext_tail, tailAt, heq,
          revEdge_val]
        exact ⟨SimpleGraph.Reachable.refl y, fun hr => hnot_xy hr.symm⟩
    have htr := bool_trans_count f m
      (fun t₁ t₂ ht1 ht2 h1 h2 h3 h4 =>
        iterate_inj_lt_cyclePeriod (eulerSucc T) ea (by omega) (by omega)
          (((hstep_up t₁).mp ⟨h1, h2⟩).trans ((hstep_up t₂).mp ⟨h3, h4⟩).symm))
      (fun t₁ t₂ ht1 ht2 h1 h2 h3 h4 =>
        iterate_inj_lt_cyclePeriod (eulerSucc T) ea (by omega) (by omega)
          (((hstep_dn t₁).mp ⟨h1, h2⟩).trans ((hstep_dn t₂).mp ⟨h3, h4⟩).symm))
    simp only [hstep_up, hstep_dn] at htr
    simp only [f, decide_eq_false_iff_not, decide_eq_true_eq] at htr
    exact htr
  -- Take the unique simple path p : T.Walk a b
  obtain ⟨p, hp⟩ := hreach_ab.exists_isPath
  let pEdges := walkDirEdges p
  have hpos_b_lt : pos eb < P := Nat.mod_lt _ hP_pos
  have htail0 : (dirEdgeEquiv T ((eulerSucc T)^[0] ea)).val.1 = a := firstOutEdge_tail T a ha
  have htail_b : (dirEdgeEquiv T ((eulerSucc T)^[pos eb] ea)).val.1 = b := by
    rw [hiter_pos eb hcid_ab.symm]; exact firstOutEdge_tail T b hb
  -- Prove pEdges is a permutation of the filtered surviving arc edges
  have hmem_surv : ∀ e : Fin L, e ∈ pEdges ↔ (inA e = true ∧ inA (revEdge T e) = false) := by
    intro e
    rw [mem_walkDirEdges_iff_cut hSF.2.1 hp e]
    have hc := (hcut_arc e (pos eb) (Nat.le_of_lt hpos_b_lt)).1
    simp only [htail0, htail_b] at hc
    rw [hc, hinA_iff e, Bool.eq_false_iff, ne_eq, hinA_iff (revEdge T e)]
  have hpEdges_perm :
      pEdges.Perm ((List.finRange L).filter fun e => inA e && !inA (revEdge T e)) := by
    refine (List.perm_ext_iff_of_nodup (walkDirEdges_nodup_of_isPath hp)
      ((List.nodup_finRange L).filter _)).mpr ?_
    intro e
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true']
    exact hmem_surv e
  -- Prove pEdges is strictly increasing in `pos`
  have hpEdges_pw_lt : pEdges.Pairwise fun e₁ e₂ => pos e₁ < pos e₂ := by
    -- Along p, if e₁ precedes e₂ in walkDirEdges p, then e₁'s tail is on the a-side of cut e₂!
    have hprefix_reach : ∀ {u v : Fin n} (q : T.Walk u v), q.IsPath →
        ∀ e₁ e₂ : Fin L, (walkDirEdges q).Pairwise (fun x y =>
          ¬ (T.deleteEdges {s((dirEdgeEquiv T y).val.1, (dirEdgeEquiv T y).val.2)}).Reachable
              (dirEdgeEquiv T y).val.2 (dirEdgeEquiv T x).val.1) := by
      intro u v q hq _ _
      induction q with
      | nil => exact List.Pairwise.nil
      | @cons u' w v' huw rest ihq =>
          rw [walkDirEdges, List.pairwise_cons]
          refine ⟨fun e₂ he₂ => ?_, ihq hq.of_cons⟩
          have hcut := (mem_walkDirEdges_iff_cut hSF.2.1 hq.of_cons e₂).mp he₂
          have hne_e : s(u', w) ≠ s((dirEdgeEquiv T e₂).val.1, (dirEdgeEquiv T e₂).val.2) := by
            intro heq
            have htr := hq.isTrail
            rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons] at htr
            have hmem_e2 :
                s((dirEdgeEquiv T e₂).val.1, (dirEdgeEquiv T e₂).val.2) ∈ rest.edges := by
              have : ∀ {r s : Fin n} (q' : T.Walk r s), e₂ ∈ walkDirEdges q' →
                  s((dirEdgeEquiv T e₂).val.1, (dirEdgeEquiv T e₂).val.2) ∈ q'.edges := by
                intro r s q' hm'; induction q' with
                | nil => simp [walkDirEdges] at hm'
                | @cons r' t s' hrt q'' ih'' =>
                    simp only [walkDirEdges, List.mem_cons] at hm'
                    rw [SimpleGraph.Walk.edges_cons]
                    rcases hm' with hh | ht
                    · have hp' := congrArg (fun z => (dirEdgeEquiv T z).val) hh
                      simp only [Equiv.apply_symm_apply] at hp'
                      obtain ⟨h1, h2⟩ := Prod.mk.inj hp'
                      rw [show s((dirEdgeEquiv T e₂).val.1, (dirEdgeEquiv T e₂).val.2) =
                        s(r', t) by rw [h1, h2]]
                      exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (ih'' ht)
              exact this rest he₂
            exact htr.1 (heq ▸ hmem_e2)
          have hadj : (T.deleteEdges {s((dirEdgeEquiv T e₂).val.1,
              (dirEdgeEquiv T e₂).val.2)}).Adj u' w :=
            SimpleGraph.deleteEdges_adj.mpr ⟨huw, Set.notMem_singleton_iff.mpr hne_e⟩
          simp only [Equiv.apply_symm_apply]
          intro hr
          exact hcut.1 (hr.trans hadj.reachable)
    have hpw_cut := hprefix_reach p hp ea eb
    have hpw_nd : pEdges.Pairwise (· ≠ ·) := walkDirEdges_nodup_of_isPath hp
    refine (hpw_cut.and hpw_nd).imp_of_mem ?_
    intro e₁ e₂ he₁ he₂ ⟨hnot_r, hne12⟩
    have h1 := (hmem_surv e₁).mp he₁
    have h2 := (hmem_surv e₂).mp he₂
    have h1a := (hinA_iff e₁).mp h1.1
    have h2a := (hinA_iff e₂).mp h2.1
    have h2n : ¬ ∃ t < pos eb, (eulerSucc T)^[t] ea = revEdge T e₂ := by
      intro h; have := (hinA_iff (revEdge T e₂)).mpr h; rw [h2.2] at this; cases this
    have hcid1 : cid e₁ = cid ea := by
      obtain ⟨t, _, rfl⟩ := h1a; exact hcr.cid_iterate ea t
    have hcid2 : cid e₂ = cid ea := by
      obtain ⟨t, _, rfl⟩ := h2a; exact hcr.cid_iterate ea t
    have hpos1_lt : pos e₁ < pos eb := by
      obtain ⟨t, ht, rfl⟩ := h1a; rwa [hpos_iter t (lt_trans ht hpos_b_lt)]
    have hpos2_lt : pos e₂ < pos eb := by
      obtain ⟨t, ht, rfl⟩ := h2a; rwa [hpos_iter t (lt_trans ht hpos_b_lt)]
    have hnot_in_pref := (hcut_arc e₂ (pos e₁) (by omega)).2
    have hcut2_a := ((mem_walkDirEdges_iff_cut hSF.2.1 hp e₂).mp he₂).1
    have htail1 :
        (dirEdgeEquiv T ((eulerSucc T)^[pos e₁] ea)).val.1 = (dirEdgeEquiv T e₁).val.1 := by
      rw [hiter_pos e₁ hcid1]
    have hno_e2 : ¬ ∃ t < pos e₁, (eulerSucc T)^[t] ea = e₂ :=
      hnot_in_pref ⟨by rwa [htail0], by rwa [htail1],
        fun ⟨t, ht, hteq⟩ => h2n ⟨t, by omega, hteq⟩⟩
    have hne_pos : pos e₁ ≠ pos e₂ := fun heq => hne12 (hpos_inj e₁ e₂ hcid1 hcid2 heq)
    by_contra hge
    exact hno_e2 ⟨pos e₂, by omega, hiter_pos e₂ hcid2⟩
  -- Deduce pathEdges = pEdges by eq_of_perm_pairwise
  have hpeq : pathEdges = pEdges := by
    refine eq_of_perm_pairwise (hperm.trans hpEdges_perm.symm) hsorted
      (hpEdges_pw_lt.imp fun h => Nat.le_of_lt h) ?_
    intro e₁ he₁ e₂ he₂ h12 h21
    have hm1 : e₁ ∈ pEdges := (hperm.trans hpEdges_perm.symm).subset he₁
    have hm2 : e₂ ∈ pEdges := (hperm.trans hpEdges_perm.symm).subset he₂
    have hc1 : cid e₁ = cid ea := by
      have := (hinA_iff e₁).mp ((hmem_surv e₁).mp hm1).1
      obtain ⟨t, _, rfl⟩ := this; exact hcr.cid_iterate ea t
    have hc2 : cid e₂ = cid ea := by
      have := (hinA_iff e₂).mp ((hmem_surv e₂).mp hm2).1
      obtain ⟨t, _, rfl⟩ := this; exact hcr.cid_iterate ea t
    exact hpos_inj e₁ e₂ hc1 hc2 (le_antisymm h12 h21)
  -- Conclude IsSimpleOddCycle G p.support
  rw [hpeq, walkDirEdges_map_fst_append p]
  have hvalid := eulerColor_valid T hSF.2.1 hcr
  have hparity : ∀ {u v : Fin n} (q : T.Walk u v),
      (eulerColor T rank u = eulerColor T rank v ↔ Even q.length) := by
    have hbool : ∀ b₁ b₂ b₃ : Bool, b₁ ≠ b₂ → ((b₁ = b₃) ↔ ¬ (b₂ = b₃)) := by decide
    intro u v q
    induction q with
    | nil => simp
    | @cons x y z hxy _ ih =>
        have hne := hvalid x y hxy
        simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
        rw [hbool _ _ _ hne, ih]
  have hp_even : Even p.length := (hparity p).mp hcol
  have hp_ne0 : p.length ≠ 0 := fun h0 => by
    have : a = b := SimpleGraph.Walk.eq_of_length_eq_zero h0
    exact G.ne_of_adj hab this
  have hp_ge2 : 2 ≤ p.length := by obtain ⟨r, hr⟩ := hp_even; omega
  have hslen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  refine ⟨by omega, by rw [hslen]; obtain ⟨r, hr⟩ := hp_even; exact ⟨r, by omega⟩,
    hp.support_nodup, fun i hi => ?_⟩
  by_cases hlast : i + 1 < p.support.length
  · simp only [Nat.mod_eq_of_lt hlast]
    have hget_adj : ∀ {u v : Fin n} (q : T.Walk u v) (j : ℕ) (hj : j + 1 < q.support.length),
        T.Adj (q.support[j]'(by omega)) (q.support[j + 1]'hj) := by
      intro u v q; induction q with
      | nil => intro j hj; simp at hj
      | @cons x y z hxy rest ihq =>
          intro j hj
          cases j with
          | zero => simp [hxy]
          | succ m =>
              simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
              exact ihq m
                (by simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hj; omega)
    exact hSF.1 (hget_adj p i hlast)
  · have hi_eq : i = p.support.length - 1 := by omega
    have hmod0 : (i + 1) % p.support.length = 0 := by
      rw [show i + 1 = p.support.length by omega, Nat.mod_self]
    simp only [hmod0]
    have h0 : p.support[0]'(by omega) = a := by cases p <;> rfl
    have hl : p.support[i]'hi = b := by
      have hlast_gen : ∀ {u v : Fin n} (q : T.Walk u v)
          (h : q.support.length - 1 < q.support.length),
          q.support[q.support.length - 1]'h = v := by
        intro u v q; induction q with
        | nil => intro _; rfl
        | @cons x y z _ rest ihq =>
            intro h
            have hlen_r := SimpleGraph.Walk.length_support rest
            simp only [SimpleGraph.Walk.support_cons, List.length_cons] at h ⊢
            have hsub : rest.support.length + 1 - 1 = rest.support.length - 1 + 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
            exact ihq (by omega)
      simpa only [hi_eq] using hlast_gen p (by omega)
    rw [h0, hl]; exact hab.symm

end Papers.arxiv_2210_13057
