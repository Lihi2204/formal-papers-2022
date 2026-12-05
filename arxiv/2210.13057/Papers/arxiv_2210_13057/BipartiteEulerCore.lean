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

public import Papers.arxiv_2210_13057.EMCycleRank
public import Papers.arxiv_2210_13057.GraphClassesChain

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-!
# Euler-Tour Combinatorics for Spanning-Forest Bipartiteness Certification (`lem:cycle`)

This module develops the pure combinatorial theory of Euler tours on finite acyclic graphs
`T : SimpleGraph (Fin n)` underlying Lemma 4 (`lem_cycle`) of Meyer–Tran–Tsakalidis
(`arXiv:2210.13057`):
- Certificate types (`BipartiteCert W`, `bipartiteCertArray`, `oddCycleCertArray`,
  `IsSimpleOddCycle`) and soundness (`IsSimpleOddCycle.not_isBipartite`).
- Directed-edge indexing (`dirEdgeList T`, `dirEdgeEquiv T`), reverse-twin involution
  (`revEdge T`), cyclic adjacency-list successor (`nextInc T`), and the fixed-point-free Euler
  tour permutation `eulerSucc T = (revEdge T).trans (nextInc T)`.
- Single-orbit theorem (`eulerSucc_single_orbit`): on any acyclic `T`, every connected component
  with `≥ 1` edge forms a single Euler orbit of even length.
- Valid 2-coloring theorem (`eulerColor_valid`): `u ↦ (rank e_u) % 2` is a valid 2-coloring of `T`.
- Arc-cancellation theorem (`eulerCancelCycle_isSimpleOddCycle`): for any same-color edge
  `G.Adj a b`, filtering the cyclic Euler arc `[e_a, e_b)` to directed edges whose reverse twin
  lies outside `[e_a, e_b)` and ordering by arc distance recovers the exact unique simple `a–b`
  path in `T`, yielding a simple odd cycle in `G`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Bipartiteness certificates & simple odd cycles -/

/-- Certificate returned by `emCertifyBipartite` (`lem_cycle`): either `yes` (bipartition written
at `certBase` in `O(scan(n))` I/Os) or `no len` (a simple odd cycle of length `len` written at
`certBase`). -/
inductive BipartiteCert (W : ℕ) where
  | yes
  | no (len : Fin W)
  deriving DecidableEq

instance instBoundedCtrlBipartiteCert (W : ℕ) [NeZero W] : BoundedCtrl W (BipartiteCert W) where
  numStates := 2
  numRegs := 1
  enc :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    ⟨fun
      | .yes => (⟨0, by omega⟩, ![z])
      | .no len => (⟨1, by omega⟩, ![len]), by
      intro x y h
      cases x <;> cases y <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      · rfl
      · omega
      · omega
      · have h0 := congrFun h.2 0
        simp only [Matrix.cons_val_zero] at h0
        rw [h0]⟩

/-- Canonical `n`-element YES-certificate array for a bipartition `col : Fin n → Bool`. -/
@[expose]
def bipartiteCertArray (W n : ℕ) [NeZero W] (col : Fin n → Bool) : List (EMElem W) :=
  (List.finRange n).map fun v => mkElem W v.val (if col v then 1 else 0) 0 0

theorem bipartiteCertArray_length (W n : ℕ) [NeZero W] (col : Fin n → Bool) :
    (bipartiteCertArray W n col).length = n := by
  simp [bipartiteCertArray]

theorem bipartiteCertArray_eq_map (W n : ℕ) [NeZero W] (col : Fin n → Bool) :
    bipartiteCertArray W n col =
      (List.finRange n).map fun v => mkElem W v.val (if col v then 1 else 0) 0 0 := rfl

/-- Canonical NO-certificate array storing the vertices of an odd cycle `cyc : List (Fin n)`. -/
@[expose]
def oddCycleCertArray (W : ℕ) [NeZero W] {n : ℕ} (cyc : List (Fin n)) : List (EMElem W) :=
  cyc.map fun v => mkElem W v.val 0 0 0

theorem oddCycleCertArray_length (W : ℕ) [NeZero W] {n : ℕ} (cyc : List (Fin n)) :
    (oddCycleCertArray W cyc).length = cyc.length := by
  simp [oddCycleCertArray]

theorem oddCycleCertArray_eq_map (W : ℕ) [NeZero W] {n : ℕ} (cyc : List (Fin n)) :
    oddCycleCertArray W cyc = cyc.map fun v => mkElem W v.val 0 0 0 := rfl

/-- A list `cyc : List (Fin n)` is a simple odd cycle in `G` if it has odd length `≥ 3`, distinct
vertices, and every cyclically consecutive pair is adjacent in `G`. -/
@[expose]
def IsSimpleOddCycle {n : ℕ} (G : SimpleGraph (Fin n)) (cyc : List (Fin n)) : Prop :=
  3 ≤ cyc.length ∧ Odd cyc.length ∧ cyc.Nodup ∧
    ∀ i (hi : i < cyc.length),
      G.Adj (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))

theorem IsSimpleOddCycle.not_isBipartite {n : ℕ} {G : SimpleGraph (Fin n)} {cyc : List (Fin n)}
    (hcyc : IsSimpleOddCycle G cyc) : ¬ G.IsBipartite := by
  rcases hcyc with ⟨hlen3, hodd, _, hadj⟩
  intro hbip
  obtain ⟨c⟩ := hbip
  have hcol : ∀ k (hk : k < cyc.length),
      (c (cyc[k]'hk) = c (cyc[0]'(by omega))) ↔ Even k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hm' : m < cyc.length := by omega
        have ha := hadj m hm'
        simp only [Nat.mod_eq_of_lt hm] at ha
        have hne : c (cyc[m]'hm') ≠ c (cyc[m + 1]'hm) := c.valid ha
        have hfin2 : ∀ r s t : Fin 2, r ≠ s → (s = t ↔ ¬ r = t) := by decide
        rw [hfin2 (c (cyc[m]'hm')) (c (cyc[m + 1]'hm)) (c (cyc[0]'(by omega))) hne, ih hm',
          Nat.even_add_one]
  have hlast_lt : cyc.length - 1 < cyc.length := by omega
  have hlast_even : Even (cyc.length - 1) := by
    obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
  have heq : c (cyc[cyc.length - 1]'hlast_lt) = c (cyc[0]'(by omega)) :=
    (hcol (cyc.length - 1) hlast_lt).mpr hlast_even
  have hwrap : (cyc.length - 1 + 1) % cyc.length = 0 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have ha := hadj (cyc.length - 1) hlast_lt
  simp only [hwrap] at ha
  exact c.valid ha heq

/-! ### Directed-edge list, indexing equivalence, and Euler-tour bijection -/

/-- Sorted list of all directed edges `(u, v)` of `T : SimpleGraph (Fin n)` matching
`dirEdgeArray W T`. -/
@[expose]
def dirEdgeList {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (adjList T u).map fun v => (u, v)

theorem dirEdgeList_eq_flatMap {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    dirEdgeList T = (List.finRange n).flatMap fun u => (adjList T u).map fun v => (u, v) := rfl

theorem dirEdgeList_length {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    (dirEdgeList T).length = 2 * T.edgeFinset.card := by
  unfold dirEdgeList
  rw [List.length_flatMap]
  have heq : ((List.finRange n).map fun u => ((adjList T u).map fun v => (u, v)).length) =
      (List.finRange n).map fun u => T.degree u := by
    apply List.map_congr_left; intro u _; simp [adjList_length]
  rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges, Fin.sum_univ_def]

theorem mem_dirEdgeList {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {p : Fin n × Fin n} : p ∈ dirEdgeList T ↔ T.Adj p.1 p.2 := by
  unfold dirEdgeList
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_adjList]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact huv
  · intro hp; exact ⟨p.1, p.2, hp, Prod.ext rfl rfl⟩

theorem dirEdgeList_nodup {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    (dirEdgeList T).Nodup := by
  unfold dirEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (adjList_nodup T u).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange n).imp_of_mem ?_
  intro u₁ u₂ _ _ hne p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨v₁, _, rfl⟩ := hp1
  obtain ⟨v₂, _, h⟩ := hp2
  exact hne (Prod.mk.inj h).1.symm

theorem dirEdgeArray_eq_map_dirEdgeList {W n : ℕ} [NeZero W] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    dirEdgeArray W T = (dirEdgeList T).map fun p => mkElem W p.1.val p.2.val 0 0 := by
  rw [dirEdgeArray_eq_flatMap, dirEdgeList_eq_flatMap]
  rw [List.map_flatMap]
  congr 1; ext u; rw [List.map_map]; rfl

private theorem flatMap_take_length {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (k : ℕ) :
    (((List.finRange n).take k).flatMap fun u => (adjList T u).map fun v => (u, v)).length =
      adjOffset T k := by
  rw [List.length_flatMap]; rw [adjOffset_eq_sum]
  congr 1; apply List.map_congr_left; intro u _; simp [adjList_length]

theorem dirEdgeList_getElem_adjOffset {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u : Fin n) {j : ℕ} (hj : j < (adjList T u).length) :
    (dirEdgeList T)[adjOffset T u.val + j]'(by
      rw [dirEdgeList_length, adjList_length] at *; have h1 := adjOffset_succ T u.isLt
      have h2 := adjOffset_le_twice_edges T (k := u.val + 1) (by omega)
      simp only [Fin.eta] at h1; omega) = (u, (adjList T u)[j]'hj) := by
  have hsplit : List.finRange n =
      (List.finRange n).take u.val ++ [u] ++ (List.finRange n).drop (u.val + 1) := by
    have h1 := (List.take_append_drop u.val (List.finRange n)).symm
    have h2 : (List.finRange n).drop u.val = u :: (List.finRange n).drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rw [h2] at h1; simpa [List.append_assoc] using h1
  let f : Fin n → List (Fin n × Fin n) := fun x => (adjList T x).map fun v => (x, v)
  have hflat : dirEdgeList T =
      ((List.finRange n).take u.val).flatMap f ++ f u ++
        ((List.finRange n).drop (u.val + 1)).flatMap f := by
    change (List.finRange n).flatMap f = _
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  have hlen_pre : (((List.finRange n).take u.val).flatMap f).length = adjOffset T u.val :=
    flatMap_take_length T u.val
  have hlen_u : (f u).length = (adjList T u).length := by simp [f]
  simp only [hflat]
  rw [List.getElem_append_left (by simp only [List.length_append, hlen_pre, hlen_u]; omega),
    List.getElem_append_right (by omega)]
  simp only [hlen_pre, Nat.add_sub_cancel_left, f, List.getElem_map]

theorem dirEdgeList_block_of_getElem {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {i : ℕ} (hi : i < (dirEdgeList T).length) :
    let u := ((dirEdgeList T)[i]'hi).1
    adjOffset T u.val ≤ i ∧ i < adjOffset T (u.val + 1) := by
  have hL : (dirEdgeList T).length = adjOffset T n := by
    rw [dirEdgeList_length, adjOffset_n]
  have hex : ∃ u : Fin n, adjOffset T u.val ≤ i ∧ i < adjOffset T (u.val + 1) := by
    have hgen : ∀ k (hk : k ≤ n), i < adjOffset T k →
        ∃ u : Fin n, u.val < k ∧ adjOffset T u.val ≤ i ∧ i < adjOffset T (u.val + 1) := by
      intro k
      induction k with
      | zero => intro _ h; rw [adjOffset_zero] at h; omega
      | succ m ih =>
          intro hm hlt
          by_cases hprev : i < adjOffset T m
          · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) hprev
            exact ⟨u, by omega, h1, h2⟩
          · exact ⟨⟨m, by omega⟩, by simp, by dsimp; omega, hlt⟩
    obtain ⟨u, _, h1, h2⟩ := hgen n le_rfl (by omega)
    exact ⟨u, h1, h2⟩
  obtain ⟨u, hlo, hhi⟩ := hex
  have hdeg : adjOffset T (u.val + 1) = adjOffset T u.val + (adjList T u).length := by
    rw [adjList_length]; simpa only [Fin.eta] using adjOffset_succ T u.isLt
  have hj : i - adjOffset T u.val < (adjList T u).length := by omega
  have hget := dirEdgeList_getElem_adjOffset T u hj
  have hadd : adjOffset T u.val + (i - adjOffset T u.val) = i := by omega
  have hfst : ((dirEdgeList T)[i]'hi).1 = u := by
    have h1 : (dirEdgeList T)[i]'hi = (u, (adjList T u)[i - adjOffset T u.val]'hj) := by
      simpa only [hadd] using hget
    rw [h1]
  simpa only [hfst] using And.intro hlo hhi

/-- Canonical bijection between `Fin (2 * T.edgeFinset.card)` and directed edges of `T`. -/
noncomputable def dirEdgeEquiv {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    Fin (2 * T.edgeFinset.card) ≃ { p : Fin n × Fin n // T.Adj p.1 p.2 } :=
  let toF : Fin (2 * T.edgeFinset.card) → { p : Fin n × Fin n // T.Adj p.1 p.2 } :=
    fun i => ⟨(dirEdgeList T)[i.val]'(by rw [dirEdgeList_length]; exact i.isLt),
      (mem_dirEdgeList T).mp (List.getElem_mem _)⟩
  have hinj : Function.Injective toF := fun i j h => by
    have hv : (dirEdgeList T)[i.val]'(by rw [dirEdgeList_length]; exact i.isLt) =
        (dirEdgeList T)[j.val]'(by rw [dirEdgeList_length]; exact j.isLt) := congrArg Subtype.val h
    have hidx : (⟨i.val, by rw [dirEdgeList_length]; exact i.isLt⟩ : Fin (dirEdgeList T).length) =
        ⟨j.val, by rw [dirEdgeList_length]; exact j.isLt⟩ :=
      (List.nodup_iff_injective_getElem.mp (dirEdgeList_nodup T)) hv
    exact Fin.ext (congrArg (Fin.val (n := (dirEdgeList T).length)) hidx)
  have hsurj : Function.Surjective toF := fun ⟨p, hp⟩ => by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((mem_dirEdgeList T).mpr hp)
    exact ⟨⟨i, by rw [← dirEdgeList_length T]; exact hi⟩, Subtype.ext heq⟩
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

theorem dirEdgeEquiv_val {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    (dirEdgeEquiv T i).val = (dirEdgeList T)[i.val]'(by rw [dirEdgeList_length]; exact i.isLt) := by
  rfl

/-- Reverse-twin involution on directed edges of `T`: `(u, v) ↦ (v, u)`. -/
def revEdgeD {n : ℕ} (T : SimpleGraph (Fin n)) :
    { p : Fin n × Fin n // T.Adj p.1 p.2 } ≃ { p : Fin n × Fin n // T.Adj p.1 p.2 } where
  toFun e := ⟨(e.val.2, e.val.1), e.2.symm⟩
  invFun e := ⟨(e.val.2, e.val.1), e.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reverse-twin involution on `Fin (2 * T.edgeFinset.card)`. -/
noncomputable def revEdge {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    Fin (2 * T.edgeFinset.card) ≃ Fin (2 * T.edgeFinset.card) :=
  (dirEdgeEquiv T).trans ((revEdgeD T).trans (dirEdgeEquiv T).symm)

theorem revEdge_val {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    (dirEdgeEquiv T (revEdge T i)).val =
      ((dirEdgeEquiv T i).val.2, (dirEdgeEquiv T i).val.1) := by
  simp [revEdge, revEdgeD]

theorem revEdge_invol {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) : revEdge T (revEdge T i) = i := by
  apply (dirEdgeEquiv T).injective
  apply Subtype.ext
  simp [revEdge_val]

/-- Cyclic successor within each vertex's contiguous block `[adjOffset T u, adjOffset T (u + 1))`
in `dirEdgeList T`. -/
def nextInc {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    Fin (2 * T.edgeFinset.card) ≃ Fin (2 * T.edgeFinset.card) :=
  let L := 2 * T.edgeFinset.card
  have hlen : (dirEdgeList T).length = L := dirEdgeList_length T
  let tailOf (i : Fin L) : Fin n := ((dirEdgeList T)[i.val]'(by rw [hlen]; exact i.isLt)).1
  have hblk : ∀ i : Fin L,
      adjOffset T (tailOf i).val ≤ i.val ∧ i.val < adjOffset T ((tailOf i).val + 1) :=
    fun i => dirEdgeList_block_of_getElem T (by rw [hlen]; exact i.isLt)
  have hhi_le : ∀ u : Fin n, adjOffset T (u.val + 1) ≤ L := fun u =>
    adjOffset_le_twice_edges T (k := u.val + 1) (by omega)
  let toF : Fin L → Fin L := fun i =>
    let u := tailOf i
    if h : i.val + 1 < adjOffset T (u.val + 1) then ⟨i.val + 1, by have := hhi_le u; omega⟩
    else ⟨adjOffset T u.val, by have := hblk i; have := hhi_le u; dsimp only [u] at *; omega⟩
  let invF : Fin L → Fin L := fun i =>
    let u := tailOf i
    if h : adjOffset T u.val < i.val then ⟨i.val - 1, by omega⟩
    else ⟨adjOffset T (u.val + 1) - 1, by
      have := hblk i; have := hhi_le u; dsimp only [u] at *; omega⟩
  have htail_eq : ∀ (u : Fin n) (k : ℕ) (h1 : adjOffset T u.val ≤ k)
      (h2 : k < adjOffset T (u.val + 1)),
      tailOf ⟨k, by have := hhi_le u; omega⟩ = u := fun u k h1 h2 => by
    have hdeg : adjOffset T (u.val + 1) = adjOffset T u.val + (adjList T u).length := by
      rw [adjList_length]; simpa only [Fin.eta] using adjOffset_succ T u.isLt
    have hj : k - adjOffset T u.val < (adjList T u).length := by omega
    have hget := dirEdgeList_getElem_adjOffset T u hj
    have hadd : adjOffset T u.val + (k - adjOffset T u.val) = k := by omega
    dsimp only [tailOf]
    have hget' : (dirEdgeList T)[k]'(by rw [hlen]; have := hhi_le u; omega) =
        (u, (adjList T u)[k - adjOffset T u.val]'hj) := by simpa only [hadd] using hget
    rw [hget']
  { toFun := toF
    invFun := invF
    left_inv := fun i => by
      have ⟨hlo, hhi⟩ := hblk i
      dsimp only [toF, invF]
      by_cases h1 : i.val + 1 < adjOffset T ((tailOf i).val + 1)
      · have ht := htail_eq (tailOf i) (i.val + 1) (by omega) h1
        simp only [h1, ↓reduceDIte, ht, show adjOffset T (tailOf i).val < i.val + 1 by omega]
        apply Fin.ext; dsimp only; omega
      · have ht := htail_eq (tailOf i) (adjOffset T (tailOf i).val) le_rfl (by omega)
        simp only [h1, ↓reduceDIte, ht, lt_irrefl]
        apply Fin.ext; dsimp only; omega
    right_inv := fun i => by
      have ⟨hlo, hhi⟩ := hblk i
      dsimp only [toF, invF]
      by_cases h1 : adjOffset T (tailOf i).val < i.val
      · have ht := htail_eq (tailOf i) (i.val - 1) (by omega) (by omega)
        simp only [h1, ↓reduceDIte, ht,
          show i.val - 1 + 1 < adjOffset T ((tailOf i).val + 1) by omega]
        apply Fin.ext; dsimp only; omega
      · have ht := htail_eq (tailOf i) (adjOffset T ((tailOf i).val + 1) - 1) (by omega) (by omega)
        simp only [h1, ↓reduceDIte, ht,
          show ¬ (adjOffset T ((tailOf i).val + 1) - 1 + 1 <
            adjOffset T ((tailOf i).val + 1)) by omega]
        apply Fin.ext; dsimp only; omega }

theorem nextInc_val_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    let u := (dirEdgeEquiv T i).val.1
    (nextInc T i).val =
      if i.val + 1 < adjOffset T (u.val + 1) then i.val + 1 else adjOffset T u.val := by
  simp only [nextInc, Equiv.coe_fn_mk, dirEdgeEquiv_val]
  split_ifs <;> rfl

theorem nextInc_tail {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    (dirEdgeEquiv T (nextInc T i)).val.1 = (dirEdgeEquiv T i).val.1 := by
  let u := (dirEdgeEquiv T i).val.1
  have hblk :=
    dirEdgeList_block_of_getElem T (i := i.val) (by rw [dirEdgeList_length]; exact i.isLt)
  change adjOffset T u.val ≤ i.val ∧ i.val < adjOffset T (u.val + 1) at hblk
  have hval := nextInc_val_eq T i
  change (nextInc T i).val =
    if i.val + 1 < adjOffset T (u.val + 1) then i.val + 1 else adjOffset T u.val at hval
  have hdeg : adjOffset T (u.val + 1) = adjOffset T u.val + (adjList T u).length := by
    rw [adjList_length]; simpa only [Fin.eta] using adjOffset_succ T u.isLt
  have hlo : adjOffset T u.val ≤ (nextInc T i).val := by split_ifs at hval <;> omega
  have hhi : (nextInc T i).val < adjOffset T (u.val + 1) := by split_ifs at hval <;> omega
  have hj : (nextInc T i).val - adjOffset T u.val < (adjList T u).length := by omega
  have hget := dirEdgeList_getElem_adjOffset T u hj
  have hadd : adjOffset T u.val + ((nextInc T i).val - adjOffset T u.val) = (nextInc T i).val := by
    omega
  rw [dirEdgeEquiv_val]
  have hget' : (dirEdgeList T)[(nextInc T i).val]'(by
        rw [dirEdgeList_length]; exact (nextInc T i).isLt) =
      (u, (adjList T u)[(nextInc T i).val - adjOffset T u.val]'hj) := by
    simpa only [hadd] using hget
  rw [hget']

/-- Cyclic adjacency-list successor transported to `{ p : Fin n × Fin n // T.Adj p.1 p.2 }`. -/
noncomputable def nextIncD {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    { p : Fin n × Fin n // T.Adj p.1 p.2 } ≃ { p : Fin n × Fin n // T.Adj p.1 p.2 } :=
  (dirEdgeEquiv T).symm.trans ((nextInc T).trans (dirEdgeEquiv T))

/-- Euler-tour successor permutation on `Fin (2 * T.edgeFinset.card)`:
`eulerSucc T (u, v) = nextInc T (v, u)`. -/
noncomputable def eulerSucc {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    Fin (2 * T.edgeFinset.card) ≃ Fin (2 * T.edgeFinset.card) :=
  (revEdge T).trans (nextInc T)

theorem eulerSucc_apply {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    eulerSucc T i = nextInc T (revEdge T i) := by
  rfl

/-- Euler-tour successor permutation on `{ p : Fin n × Fin n // T.Adj p.1 p.2 }`. -/
noncomputable def eulerSuccD {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    { p : Fin n × Fin n // T.Adj p.1 p.2 } ≃ { p : Fin n × Fin n // T.Adj p.1 p.2 } :=
  (revEdgeD T).trans (nextIncD T)

theorem eulerSuccD_apply_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (e : { p : Fin n × Fin n // T.Adj p.1 p.2 }) :
    eulerSuccD T e = nextIncD T ⟨(e.val.2, e.val.1), e.2.symm⟩ := by
  rfl

theorem eulerSucc_conj {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    dirEdgeEquiv T (eulerSucc T i) = eulerSuccD T (dirEdgeEquiv T i) := by
  simp [eulerSucc, eulerSuccD, revEdge, nextIncD]

theorem eulerSucc_iterate_conj {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (k : ℕ) (i : Fin (2 * T.edgeFinset.card)) :
    dirEdgeEquiv T ((eulerSucc T)^[k] i) = (eulerSuccD T)^[k] (dirEdgeEquiv T i) := by
  induction k generalizing i with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, eulerSucc_conj, ih]

theorem eulerSucc_head_tail {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) :
    (dirEdgeEquiv T (eulerSucc T i)).val.1 = (dirEdgeEquiv T i).val.2 := by
  dsimp only [eulerSucc, Equiv.trans_apply]
  rw [nextInc_tail, revEdge_val]

theorem eulerSucc_fpf {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (i : Fin (2 * T.edgeFinset.card)) : eulerSucc T i ≠ i := by
  intro heq
  have h1 := eulerSucc_head_tail T i
  rw [heq] at h1
  exact T.ne_of_adj (dirEdgeEquiv T i).2 h1

/-! ### Explicit cyclic formula for `nextIncD` on `adjList T u` -/

theorem nextIncD_apply_getElem {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u : Fin n) {j : ℕ} (hj : j < (adjList T u).length) :
    let v := (adjList T u)[j]'hj
    let hv : T.Adj u v := (mem_adjList T).mp (List.getElem_mem hj)
    let j' := (j + 1) % (adjList T u).length
    have hj' : j' < (adjList T u).length := Nat.mod_lt _ (by omega)
    (nextIncD T ⟨(u, v), hv⟩).val = (u, (adjList T u)[j']'hj') := by
  dsimp only
  have hdeg : adjOffset T (u.val + 1) = adjOffset T u.val + (adjList T u).length := by
    rw [adjList_length]; simpa only [Fin.eta] using adjOffset_succ T u.isLt
  have hhi_le : adjOffset T (u.val + 1) ≤ 2 * T.edgeFinset.card :=
    adjOffset_le_twice_edges T (k := u.val + 1) (by omega)
  let i : Fin (2 * T.edgeFinset.card) := ⟨adjOffset T u.val + j, by omega⟩
  have hi_eq : (dirEdgeEquiv T i).val = (u, (adjList T u)[j]'hj) :=
    dirEdgeList_getElem_adjOffset T u hj
  have hsymm : (dirEdgeEquiv T).symm ⟨(u, (adjList T u)[j]'hj),
      (mem_adjList T).mp (List.getElem_mem hj)⟩ = i := by
    apply (dirEdgeEquiv T).injective
    rw [Equiv.apply_symm_apply]; exact Subtype.ext hi_eq.symm
  dsimp only [nextIncD, Equiv.trans_apply]
  rw [hsymm]
  have hnv := nextInc_val_eq T i
  simp only [hi_eq, i] at hnv
  by_cases hlt : j + 1 < (adjList T u).length
  · have hmod : (j + 1) % (adjList T u).length = j + 1 := Nat.mod_eq_of_lt hlt
    have hnv' : (nextInc T i).val = adjOffset T u.val + (j + 1) := by
      rw [hnv]; simp only [show adjOffset T u.val + j + 1 < adjOffset T (u.val + 1) by omega,
        ↓reduceIte]; omega
    rw [dirEdgeEquiv_val]
    have hget := dirEdgeList_getElem_adjOffset T u hlt
    simpa only [hnv', hmod] using hget
  · have hjeq : j + 1 = (adjList T u).length := by omega
    have hmod : (j + 1) % (adjList T u).length = 0 := by rw [hjeq, Nat.mod_self]
    have hnv' : (nextInc T i).val = adjOffset T u.val + 0 := by
      rw [hnv]; simp only [show ¬ (adjOffset T u.val + j + 1 < adjOffset T (u.val + 1)) by omega,
        ↓reduceIte]; omega
    rw [dirEdgeEquiv_val]
    have hget := dirEdgeList_getElem_adjOffset T u (j := 0) (by omega)
    simpa only [hnv', hmod] using hget

/-! ### Acyclic graph lemmas: leaves, bipartiteness, and single Euler orbit -/

/-- Every finite acyclic graph with at least one edge has a leaf (vertex of degree `1`). -/
theorem exists_leaf_of_edgeFinset_nonempty {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) (hne : T.edgeFinset.Nonempty) :
    ∃ ℓ p : Fin n, T.Adj ℓ p ∧ ∀ x : Fin n, T.Adj ℓ x → x = p := by
  have hstep : ∀ (rem : ℕ) (a b : Fin n) (w : T.Walk a b),
      w.IsPath → 1 ≤ w.length → n - w.length ≤ rem →
      ∃ ℓ p : Fin n, T.Adj ℓ p ∧ ∀ x : Fin n, T.Adj ℓ x → x = p := by
    intro rem
    induction rem with
    | zero =>
        intro a b w hw hlen hrem
        have hnodup := hw.support_nodup
        have hcard : w.support.length ≤ n := by
          simpa using hnodup.length_le_card
        have hslen := SimpleGraph.Walk.length_support w
        omega
    | succ r ih =>
        intro a b w hw hlen hrem
        by_cases hext : ∃ x : Fin n, T.Adj b x ∧ x ∉ w.support
        · obtain ⟨x, hbx, hxnot⟩ := hext
          have hpath' : (w.concat hbx).IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
            refine ⟨hw.support_nodup, List.nodup_singleton _, fun y hy z hz => ?_⟩
            simp only [List.mem_singleton] at hz; subst hz; exact fun h => hxnot (h ▸ hy)
          exact ih a x (w.concat hbx) hpath' (by simp) (by simp; omega)
        · push Not at hext
          have hw_rev := hw.reverse
          cases hrev : w.reverse with
          | nil =>
              have hlen0 : w.reverse.length = 0 := by rw [hrev]; rfl
              rw [SimpleGraph.Walk.length_reverse] at hlen0; omega
          | @cons _ p _ hbp tail =>
              refine ⟨b, p, hbp, fun x hbx => ?_⟩
              by_contra hxp
              have hx_mem : x ∈ w.reverse.support := by
                rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
                exact hext x hbx
              rw [hrev, SimpleGraph.Walk.support_cons, List.mem_cons] at hx_mem
              rcases hx_mem with rfl | hx_tail
              · exact T.ne_of_adj hbx rfl
              · let q : T.Walk p x := tail.takeUntil x hx_tail
                have hq_path : q.IsPath := by
                  have htail_path : tail.IsPath := by
                    rw [hrev] at hw_rev; exact hw_rev.of_cons
                  exact htail_path.takeUntil hx_tail
                have hb_not_tail : b ∉ tail.support := by
                  rw [hrev] at hw_rev
                  have hnd := hw_rev.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1
                have hb_not_q : b ∉ q.support := fun hm =>
                  hb_not_tail (SimpleGraph.Walk.support_takeUntil_subset_support tail hx_tail hm)
                let cyc : T.Walk b b := SimpleGraph.Walk.cons hbp (q.concat hbx.symm)
                have hcyc_isCycle : cyc.IsCycle := by
                  have hqc_path : (q.concat hbx.symm).IsPath := by
                    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat,
                      List.nodup_append]
                    refine ⟨hq_path.support_nodup, List.nodup_singleton _, fun y hy z hz => ?_⟩
                    simp only [List.mem_singleton] at hz; subst hz; exact fun h => hb_not_q (h ▸ hy)
                  have hnot_edge : s(b, p) ∉ (q.concat hbx.symm).edges := by
                    intro hmem
                    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
                      List.mem_singleton] at hmem
                    rcases hmem with hmq | hmeq
                    · exact hb_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmq)
                    · have : p = x := by
                        have h1 : x ∈ s(b, p) := by rw [hmeq]; simp
                        simp only [Sym2.mem_iff] at h1
                        exact h1.elim (fun h => absurd h (T.ne_of_adj hbx).symm) Eq.symm
                      exact hxp this.symm
                  refine ⟨⟨⟨by
                    simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                    exact ⟨hnot_edge, hqc_path.isTrail.edges_nodup⟩⟩, by simp [cyc]⟩, ?_⟩
                  simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
                  exact hqc_path.support_nodup
                exact hAcyc cyc hcyc_isCycle
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
      have huv : T.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
      let w : T.Walk u v := SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil
      have hw : w.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [w, T.ne_of_adj huv]
      exact hstep n u v w hw (by simp [w]) (by omega)

/-- Every finite acyclic graph is bipartite (`∃ c : Fin n → Bool`, proper 2-coloring). -/
theorem acyclic_exists_two_coloring {n : ℕ} (T : SimpleGraph (Fin n))
    (hAcyc : T.IsAcyclic) : ∃ c : Fin n → Bool, ∀ u v : Fin n, T.Adj u v → c u ≠ c v := by
  classical
  generalize hm : T.edgeFinset.card = m
  induction m generalizing T with
  | zero =>
      refine ⟨fun _ => false, fun u v huv => ?_⟩
      have hmem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hpos : 0 < T.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  | succ k ih =>
      have hne : T.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨ℓ, p, hℓp, huniq⟩ := exists_leaf_of_edgeFinset_nonempty hAcyc hne
      let T' : SimpleGraph (Fin n) := T.deleteEdges {s(ℓ, p)}
      have hle : T' ≤ T := SimpleGraph.deleteEdges_le _
      have hAcyc' : T'.IsAcyclic := fun v c hc => hAcyc (c.map (SimpleGraph.Hom.ofLE hle))
        (hc.map (fun _ _ h => h))
      have hcard' : T'.edgeFinset.card = k := by
        have hmem : s(ℓ, p) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hℓp
        have heq : T'.edgeFinset = T.edgeFinset.erase s(ℓ, p) := by
          ext e; simp [T', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
          tauto
        rw [heq, Finset.card_erase_of_mem hmem]; omega
      obtain ⟨c', hc'⟩ := ih T' hAcyc' (by convert hcard')
      have hne_pℓ : p ≠ ℓ := (T.ne_of_adj hℓp).symm
      refine ⟨fun x => if x = ℓ then !c' p else c' x, fun u v huv => ?_⟩
      by_cases hu : u = ℓ
      · have hv : v = p := huniq v (hu ▸ huv)
        simp [hu, hv, hne_pℓ]
      · by_cases hv : v = ℓ
        · have hu' : u = p := huniq u (hv ▸ huv.symm)
          simp [hu', hv, hne_pℓ]
        · have huv' : T'.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, by
            rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction⟩
          simpa [hu, hv] using hc' u v huv'

/-- Orbit reachability helper: if `∀ x ∈ S, f x ∈ S` and every step of `g` is a positive iterate
of `f`, then `g`-reachability implies `f`-reachability. -/
private theorem iterate_of_step_iterate {α : Type*} (f g : α → α)
    (hstep : ∀ x, ∃ m, f^[m] x = g x) :
    ∀ k x, ∃ m, f^[m] x = g^[k] x := by
  intro k
  induction k with
  | zero => intro x; exact ⟨0, rfl⟩
  | succ r ih =>
      intro x
      obtain ⟨m1, hm1⟩ := hstep x
      obtain ⟨m2, hm2⟩ := ih (g x)
      refine ⟨m2 + m1, ?_⟩
      rw [Function.iterate_add_apply, hm1, hm2, ← Function.iterate_succ_apply]

/-- Helper comparing `adjList` after deleting a leaf edge `{ℓ, p}`: `adjList T' p` is
`(adjList T p).filter (· ≠ ℓ)`. -/
private theorem adjList_deleteEdge_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {ℓ p : Fin n} (huniq : ∀ x, T.Adj ℓ x → x = p)
    (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj]
    (hT' : ∀ u v, T'.Adj u v ↔ T.Adj u v ∧ s(u, v) ≠ s(ℓ, p)) :
    (∀ u, u ≠ ℓ → u ≠ p → adjList T' u = adjList T u) ∧
    adjList T' p = (adjList T p).filter (fun x => decide (x ≠ ℓ)) := by
  constructor
  · intro u huℓ hup
    rw [adjList_eq_filter]
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide, hT', and_iff_left_iff_imp]
    intro _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  · rw [adjList_eq_filter, adjList_eq_filter]
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hT']
    constructor
    · rintro ⟨hpx, hne⟩; exact ⟨fun hx => hne (by subst hx; exact Sym2.eq_swap), hpx⟩
    · rintro ⟨hne, hpx⟩
      refine ⟨hpx, fun heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hpℓ, _⟩ | ⟨_, rfl⟩
      · exact T.ne_of_adj hpx (huniq x (hpℓ ▸ hpx)).symm
      · exact hne rfl

/-- Helper on a Nodup list `l`: cyclic successor in `l.filter (· ≠ a)` equals cyclic successor
in `l` everywhere except at the predecessor of `a`, where it jumps over `a`. -/
private theorem cyclic_next_filter_ne {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (hlen2 : 2 ≤ l.length) :
    let l' := l.filter (fun x => decide (x ≠ a))
    ∃ (j_a : ℕ) (hj_a : j_a < l.length),
      l[j_a]'hj_a = a ∧
      l[(j_a + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) ≠ a ∧
      l[(j_a + 1) % l.length]'(Nat.mod_lt _ (by omega)) ≠ a ∧
      (∀ (k : ℕ) (hk : k < l'.length),
        let x := l'[k]'hk
        let x_next' := l'[(k + 1) % l'.length]'(Nat.mod_lt _ (by omega))
        ∃ (i : ℕ) (hi : i < l.length),
          l[i]'hi = x ∧
          (x = l[(j_a + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) →
            x_next' = l[(j_a + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∧
          (x ≠ l[(j_a + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) →
            x_next' = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)))) := by
  obtain ⟨j_a, hj_a, hja_eq⟩ := List.getElem_of_mem ha
  let l' := l.filter (fun x => decide (x ≠ a))
  have hl_split : l = l.take j_a ++ [a] ++ l.drop (j_a + 1) := by
    have h1 := (List.take_append_drop j_a l).symm
    have h2 : l.drop j_a = a :: l.drop (j_a + 1) := by
      rw [List.drop_eq_getElem_cons hj_a, hja_eq]
    rw [h2] at h1; simpa [List.append_assoc] using h1
  have hnd_inj : ∀ {p q : ℕ} (hp : p < l.length) (hq : q < l.length),
      l[p]'hp = l[q]'hq → p = q := fun {p q} hp hq h => by
    have heq : (⟨p, hp⟩ : Fin l.length) = ⟨q, hq⟩ := List.nodup_iff_injective_getElem.mp hnd h
    exact congrArg Fin.val heq
  have hnot_take : a ∉ l.take j_a := by
    intro hmem
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
    rw [List.getElem_take] at hteq
    have ht_lt : t < j_a := by rw [List.length_take] at ht; omega
    have : t = j_a := hnd_inj (by omega) hj_a (hteq.trans hja_eq.symm)
    omega
  have hnot_drop : a ∉ l.drop (j_a + 1) := by
    intro hmem
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
    rw [List.getElem_drop] at hteq
    have ht_lt : j_a + 1 + t < l.length := by rw [List.length_drop] at ht; omega
    have : j_a + 1 + t = j_a := hnd_inj ht_lt hj_a (hteq.trans hja_eq.symm)
    omega
  have hl'_eq : l' = l.take j_a ++ l.drop (j_a + 1) := by
    dsimp only [l']
    conv_lhs => rw [hl_split]
    rw [List.filter_append, List.filter_append, List.filter_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
    rw [List.filter_eq_self.mpr (fun x hx => by
          simp only [decide_eq_true_eq]; exact fun h => hnot_take (h ▸ hx)),
      List.filter_eq_self.mpr (fun x hx => by
          simp only [decide_eq_true_eq]; exact fun h => hnot_drop (h ▸ hx))]
  have hl'_len : l'.length = l.length - 1 := by
    rw [hl'_eq, List.length_append, List.length_take, List.length_drop]; omega
  let j_prev := (j_a + l.length - 1) % l.length
  let j_next := (j_a + 1) % l.length
  have hj_p : j_prev < l.length := Nat.mod_lt _ (by omega)
  have hj_n : j_next < l.length := Nat.mod_lt _ (by omega)
  have hjp_ne : j_prev ≠ j_a := by
    dsimp only [j_prev]
    by_cases h0 : j_a = 0
    · subst h0; simp [Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length)]; omega
    · rw [show j_a + l.length - 1 = (j_a - 1) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hjn_ne : j_next ≠ j_a := by
    dsimp only [j_next]
    by_cases hl : j_a + 1 < l.length
    · rw [Nat.mod_eq_of_lt hl]; omega
    · rw [show j_a + 1 = l.length by omega, Nat.mod_self]; omega
  have hlp_ne : l[j_prev]'hj_p ≠ a := fun h => hjp_ne (hnd_inj hj_p hj_a (h.trans hja_eq.symm))
  have hln_ne : l[j_next]'hj_n ≠ a := fun h => hjn_ne (hnd_inj hj_n hj_a (h.trans hja_eq.symm))
  have hl'_get : ∀ (k : ℕ) (hk : k < l'.length),
      l'[k]'hk = if h : k < j_a then l[k]'(by omega) else l[k + 1]'(by omega) := fun k hk => by
    simp only [hl'_eq]
    by_cases h : k < j_a
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      simp [h]
    · rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_drop]
      simp only [h, ↓reduceDIte, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_a)]
      congr 1; omega
  refine ⟨j_a, hj_a, hja_eq, hlp_ne, hln_ne, fun k hk => ?_⟩
  have hk' : k < l'.length := hk
  by_cases hkj : k < j_a
  · refine ⟨k, by omega, by rw [hl'_get k hk]; simp [hkj], fun hprev => ?_, fun hne => ?_⟩
    · have hprev' : l'[k]'hk = l[j_prev]'hj_p := hprev
      rw [hl'_get k hk] at hprev'; simp only [hkj, ↓reduceDIte] at hprev'
      have hk_eq : k = j_prev := hnd_inj (by omega) hj_p hprev'
      have hk1 : k + 1 = j_a := by
        dsimp only [j_prev] at hk_eq
        have hja_pos : 0 < j_a := by omega
        rw [show j_a + l.length - 1 = (j_a - 1) + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hk_eq
        omega
      by_cases hja1 : j_a + 1 < l.length
      · have hmod : (k + 1) % l'.length = j_a := by rw [hk1, Nat.mod_eq_of_lt (by omega)]
        rw [hl'_get _ (Nat.mod_lt _ (by omega))]
        simp only [hmod, lt_irrefl, ↓reduceDIte, Nat.mod_eq_of_lt hja1]
      · have hmod : (k + 1) % l'.length = 0 := by
          rw [hk1, show l'.length = j_a by omega, Nat.mod_self]
        rw [hl'_get _ (Nat.mod_lt _ (by omega))]
        simp only [hmod, show 0 < j_a by omega, ↓reduceDIte,
          show j_a + 1 = l.length by omega, Nat.mod_self]
    · have hk1_lt : k + 1 < j_a := by
        by_contra hge
        have hk1_eq : k + 1 = j_a := by omega
        apply hne
        rw [hl'_get k hk]; simp only [hkj, ↓reduceDIte]
        congr 1
        rw [show j_a + l.length - 1 = k + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (k + 1) % l'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (k + 1) % l.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hl'_get _ (Nat.mod_lt _ (by omega))]
      simp only [hmod1, hmod2, hk1_lt, ↓reduceDIte]
  · refine ⟨k + 1, by omega, by rw [hl'_get k hk]; simp [hkj], fun hprev => ?_, fun hne => ?_⟩
    · have hprev' : l'[k]'hk = l[j_prev]'hj_p := hprev
      rw [hl'_get k hk] at hprev'; simp only [hkj, ↓reduceDIte] at hprev'
      have hk_eq : k + 1 = j_prev := hnd_inj (by omega) hj_p hprev'
      have hja0 : j_a = 0 := by
        by_contra hne0
        dsimp only [j_prev] at hk_eq
        rw [show j_a + l.length - 1 = (j_a - 1) + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hk_eq
        omega
      have hk_last : k + 1 = l'.length := by
        dsimp only [j_prev] at hk_eq; rw [hja0, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)] at hk_eq; omega
      have hmod : (k + 1) % l'.length = 0 := by rw [hk_last, Nat.mod_self]
      rw [hl'_get _ (Nat.mod_lt _ (by omega))]
      simp only [hmod, hja0, lt_irrefl, ↓reduceDIte, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < l.length)]
    · by_cases hlast : k + 1 < l'.length
      · have hmod1 : (k + 1) % l'.length = k + 1 := Nat.mod_eq_of_lt hlast
        have hmod2 : (k + 1 + 1) % l.length = k + 2 := Nat.mod_eq_of_lt (by omega)
        rw [hl'_get _ (Nat.mod_lt _ (by omega))]
        simp only [hmod1, hmod2, show ¬ (k + 1 < j_a) by omega, ↓reduceDIte]
      · have hkl : k + 1 = l'.length := by omega
        have hja_pos : 0 < j_a := by
          by_contra h0
          have hja0 : j_a = 0 := by omega
          apply hne
          rw [hl'_get k hk]; simp only [hkj, ↓reduceDIte]
          congr 1
          rw [hja0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hmod1 : (k + 1) % l'.length = 0 := by rw [hkl, Nat.mod_self]
        have hmod2 : (k + 1 + 1) % l.length = 0 := by
          rw [show k + 1 + 1 = l.length by omega, Nat.mod_self]
        rw [hl'_get _ (Nat.mod_lt _ (by omega))]
        simp only [hmod1, hmod2, hja_pos, ↓reduceDIte]

/-- **Single Euler Orbit Theorem (`eulerSuccD_single_orbit`)**:
On any finite acyclic graph `T`, any two directed edges in the same connected component lie in
the same orbit of `eulerSuccD T`. -/
theorem eulerSuccD_single_orbit {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) :
    ∀ e₁ e₂ : { p : Fin n × Fin n // T.Adj p.1 p.2 },
      T.Reachable e₁.val.1 e₂.val.1 → ∃ k : ℕ, (eulerSuccD T)^[k] e₁ = e₂ := by
  generalize hm : T.edgeFinset.card = m
  induction m generalizing T with
  | zero =>
      intro e₁
      have hmem : s(e₁.val.1, e₁.val.2) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e₁.2
      have hpos : 0 < T.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  | succ k ih =>
      have hne : T.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨ℓ, p, hℓp, huniq⟩ := exists_leaf_of_edgeFinset_nonempty hAcyc hne
      let T' : SimpleGraph (Fin n) := T.deleteEdges {s(ℓ, p)}
      classical
      have hT'_adj : ∀ u v, T'.Adj u v ↔ T.Adj u v ∧ s(u, v) ≠ s(ℓ, p) := fun u v => by
        simp [T', SimpleGraph.deleteEdges_adj]
      have hle : T' ≤ T := SimpleGraph.deleteEdges_le _
      have hAcyc' : T'.IsAcyclic := fun v c hc => hAcyc (c.map (SimpleGraph.Hom.ofLE hle))
        (hc.map (fun _ _ h => h))
      have hcard' : T'.edgeFinset.card = k := by
        have hmem : s(ℓ, p) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hℓp
        have heq : T'.edgeFinset = T.edgeFinset.erase s(ℓ, p) := by
          ext e; simp [T', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]; tauto
        rw [heq, Finset.card_erase_of_mem hmem]; omega
      have hih := ih T' hAcyc' hcard'
      obtain ⟨hlist_other, hlist_p⟩ := adjList_deleteEdge_eq T huniq T' hT'_adj
      have hlist_ℓ : adjList T ℓ = [p] := by
        have hlen : (adjList T ℓ).length = 1 := by
          rw [adjList_length, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hset : T.neighborFinset ℓ = {p} := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            exact ⟨huniq x, fun h => h ▸ hℓp⟩
          rw [hset, Finset.card_singleton]
        cases h : adjList T ℓ with
        | nil => simp [h] at hlen
        | cons a tl =>
            cases tl with
            | nil =>
                have ha : T.Adj ℓ a := (mem_adjList T).mp (by rw [h]; exact List.mem_cons_self)
                rw [huniq a ha]
            | cons _ _ => simp [h] at hlen
      have hreach_T' : ∀ {a b : Fin n}, a ≠ ℓ → b ≠ ℓ → T.Reachable a b → T'.Reachable a b := by
        intro a b ha hb hreach
        obtain ⟨w, hw⟩ := hreach.exists_isPath
        have hgen : ∀ {u v : Fin n} (q : T.Walk u v), q.IsPath → u ≠ ℓ → v ≠ ℓ →
            ℓ ∉ q.support := by
          intro u v q hq hu hv hmem
          induction q with
          | nil => simp at hmem; exact hu hmem.symm
          | @cons u' y v' huy tail ihq =>
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with rfl | hmt
              · exact hu rfl
              · by_cases hyℓ : y = ℓ
                · subst hyℓ
                  cases tail with
                  | nil => exact hv rfl
                  | @cons _ z _ hℓz tail' =>
                      have h1' : u' = p := huniq u' huy.symm
                      have h2' : z = p := huniq z hℓz
                      subst h1'; subst h2'
                      have hnd := hq.support_nodup
                      simp [SimpleGraph.Walk.support_cons] at hnd
                · exact ihq hq.of_cons hyℓ hv hmt
        have hnot_ℓ : ℓ ∉ w.support := hgen w hw ha hb
        have hw' : ∀ e ∈ w.edges, e ≠ s(ℓ, p) := by
          intro e he heq
          subst heq
          exact hnot_ℓ (SimpleGraph.Walk.fst_mem_support_of_mem_edges w he)
        exact ⟨w.transfer T' fun e he => by
          induction e using Sym2.ind with
          | _ x y => exact (hT'_adj x y).mpr ⟨w.adj_of_mem_edges he, hw' s(x, y) he⟩⟩
      let liftE (e : { q : Fin n × Fin n // T'.Adj q.1 q.2 }) :
          { q : Fin n × Fin n // T.Adj q.1 q.2 } := ⟨e.val, hle e.2⟩
      let hℓp_e : { q : Fin n × Fin n // T.Adj q.1 q.2 } := ⟨(ℓ, p), hℓp⟩
      let hpℓ_e : { q : Fin n × Fin n // T.Adj q.1 q.2 } := ⟨(p, ℓ), hℓp.symm⟩
      have hstep_pℓ : eulerSuccD T hpℓ_e = hℓp_e := by
        apply Subtype.ext
        rw [eulerSuccD_apply_eq]
        have h0 : 0 < (adjList T ℓ).length := by rw [hlist_ℓ]; simp
        have hget0 : (adjList T ℓ)[0]'h0 = p := by simp [hlist_ℓ]
        have hn := nextIncD_apply_getElem T ℓ h0
        simpa only [hpℓ_e, hℓp_e, hget0, hlist_ℓ, List.length_singleton, Nat.mod_one,
          List.getElem_cons_zero] using hn
      have hsame_not_p : ∀ e : { q : Fin n × Fin n // T'.Adj q.1 q.2 }, e.val.2 ≠ p →
          eulerSuccD T (liftE e) = liftE (eulerSuccD T' e) := by
        intro ⟨⟨u, v⟩, huv'⟩ hvp
        have hvℓ : v ≠ ℓ := by
          intro h
          have hup : u = p := huniq u (h ▸ (hle huv').symm)
          exact ((hT'_adj u v).mp huv').2 (by rw [hup, h, Sym2.eq_swap])
        have heq_list : adjList T' v = adjList T v := hlist_other v hvℓ hvp
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((mem_adjList T').mpr huv'.symm)
        have hjT : j < (adjList T v).length := by rwa [← heq_list]
        have hjeqT : (adjList T v)[j]'hjT = u := by simpa only [heq_list] using hjeq
        apply Subtype.ext
        have h1 := nextIncD_apply_getElem T v hjT
        have h2 := nextIncD_apply_getElem T' v hj
        change (eulerSuccD T ⟨(u, v), hle huv'⟩).val = (eulerSuccD T' ⟨(u, v), huv'⟩).val
        rw [eulerSuccD_apply_eq, eulerSuccD_apply_eq]
        have hsub1 : (⟨(v, u), (hle huv').symm⟩ : { q : Fin n × Fin n // T.Adj q.1 q.2 }) =
            ⟨(v, (adjList T v)[j]'hjT), (mem_adjList T).mp (List.getElem_mem hjT)⟩ :=
          Subtype.ext (Prod.ext rfl hjeqT.symm)
        have hsub2 : (⟨(v, u), huv'.symm⟩ : { q : Fin n × Fin n // T'.Adj q.1 q.2 }) =
            ⟨(v, (adjList T' v)[j]'hj), (mem_adjList T').mp (List.getElem_mem hj)⟩ :=
          Subtype.ext (Prod.ext rfl hjeq.symm)
        rw [hsub1, hsub2, h1, h2]
        congr 1; simp only [heq_list]
      by_cases hpdeg : (adjList T p).length ≤ 1
      · -- Case 1: deg_T(p) = 1, so {ℓ, p} is an isolated component of T
        have hp_uniq : ∀ x, T.Adj p x → x = ℓ := fun x hpx => by
          have hmem_ℓ : ℓ ∈ adjList T p := (mem_adjList T).mpr hℓp.symm
          have hmem_x : x ∈ adjList T p := (mem_adjList T).mpr hpx
          cases hl : adjList T p with
          | nil => simp [hl] at hmem_ℓ
          | cons a tl =>
              cases tl with
              | nil =>
                  simp only [hl, List.mem_singleton] at hmem_ℓ hmem_x
                  exact hmem_x.trans hmem_ℓ.symm
              | cons _ _ => simp [hl] at hpdeg
        have hstep_ℓp : eulerSuccD T hℓp_e = hpℓ_e := by
          apply Subtype.ext
          rw [eulerSuccD_apply_eq]
          have hlist_p1 : adjList T p = [ℓ] := by
            have hmem : ℓ ∈ adjList T p := (mem_adjList T).mpr hℓp.symm
            cases hl : adjList T p with
            | nil => simp [hl] at hmem
            | cons a tl =>
                cases tl with
                | nil => simp only [hl, List.mem_singleton] at hmem; rw [hmem]
                | cons _ _ => simp [hl] at hpdeg
          have h0 : 0 < (adjList T p).length := by rw [hlist_p1]; simp
          have hget0 : (adjList T p)[0]'h0 = ℓ := by simp [hlist_p1]
          have hn := nextIncD_apply_getElem T p h0
          simpa only [hℓp_e, hpℓ_e, hget0, hlist_p1, List.length_singleton, Nat.mod_one,
            List.getElem_cons_zero] using hn
        intro e₁ e₂ hreach
        by_cases h1 : e₁.val.1 = ℓ ∨ e₁.val.1 = p
        · have he1 : e₁ = hℓp_e ∨ e₁ = hpℓ_e := by
            rcases h1 with h | h
            · left; apply Subtype.ext; exact Prod.ext h (huniq _ (h ▸ e₁.2))
            · right; apply Subtype.ext; exact Prod.ext h (hp_uniq _ (h ▸ e₁.2))
          have h2 : e₂.val.1 = ℓ ∨ e₂.val.1 = p := by
            obtain ⟨w⟩ := hreach
            have hclosed : ∀ {u v : Fin n} (q : T.Walk u v), (u = ℓ ∨ u = p) → (v = ℓ ∨ v = p) := by
              intro u v q hu
              induction q with
              | nil => exact hu
              | @cons x y z hxy _ ihq =>
                  apply ihq
                  rcases hu with rfl | rfl
                  · exact Or.inr (huniq y hxy)
                  · exact Or.inl (hp_uniq y hxy)
            exact hclosed w h1
          have he2 : e₂ = hℓp_e ∨ e₂ = hpℓ_e := by
            rcases h2 with h | h
            · left; apply Subtype.ext; exact Prod.ext h (huniq _ (h ▸ e₂.2))
            · right; apply Subtype.ext; exact Prod.ext h (hp_uniq _ (h ▸ e₂.2))
          rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, hstep_ℓp⟩
          · exact ⟨1, hstep_pℓ⟩
          · exact ⟨0, rfl⟩
        · push Not at h1
          have h2 : e₂.val.1 ≠ ℓ ∧ e₂.val.1 ≠ p := by
            obtain ⟨w⟩ := hreach.symm
            have hclosed : ∀ {u v : Fin n} (q : T.Walk u v), (u = ℓ ∨ u = p) → (v = ℓ ∨ v = p) := by
              intro u v q hu
              induction q with
              | nil => exact hu
              | @cons x y z hxy _ ihq =>
                  apply ihq
                  rcases hu with rfl | rfl
                  · exact Or.inr (huniq y hxy)
                  · exact Or.inl (hp_uniq y hxy)
            exact ⟨fun h => (hclosed w (Or.inl h)).elim h1.1 h1.2,
              fun h => (hclosed w (Or.inr h)).elim h1.1 h1.2⟩
          have he1' : T'.Adj e₁.val.1 e₁.val.2 := (hT'_adj _ _).mpr ⟨e₁.2, by
            rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h1.1 h; exact h1.2 h]⟩
          have he2' : T'.Adj e₂.val.1 e₂.val.2 := (hT'_adj _ _).mpr ⟨e₂.2, by
            rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h2.1 h; exact h2.2 h]⟩
          obtain ⟨r, hr⟩ := hih ⟨e₁.val, he1'⟩ ⟨e₂.val, he2'⟩ (hreach_T' h1.1 h2.1 hreach)
          refine ⟨r, ?_⟩
          have hconj : ∀ (t : ℕ) (e : { q : Fin n × Fin n // T'.Adj q.1 q.2 }),
              (eulerSuccD T)^[t] (liftE e) = liftE ((eulerSuccD T')^[t] e) := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ s ihs =>
                intro e
                have hvp : e.val.2 ≠ p := by
                  intro h
                  have h1 : e.val.1 = ℓ := hp_uniq e.val.1 (h ▸ (hle e.2)).symm
                  exact ((hT'_adj e.val.1 e.val.2).mp e.2).2 (by rw [h1, h])
                simp only [Function.iterate_succ_apply, hsame_not_p e hvp, ihs]
          have := hconj r ⟨e₁.val, he1'⟩
          rw [hr] at this
          exact this
      · -- Case 2: deg_T(p) ≥ 2: splice (p, ℓ) → (ℓ, p) into T''s orbit
        have hlen2 : 2 ≤ (adjList T p).length := by omega
        have hℓ_mem : ℓ ∈ adjList T p := (mem_adjList T).mpr hℓp.symm
        obtain ⟨j_a, hj_a, hja_eq, hlp_ne, hln_ne, hcyc⟩ :=
          cyclic_next_filter_ne (adjList T p) (adjList_nodup T p) ℓ hℓ_mem hlen2
        let j_prev := (j_a + (adjList T p).length - 1) % (adjList T p).length
        let j_next := (j_a + 1) % (adjList T p).length
        have hj_p : j_prev < (adjList T p).length := Nat.mod_lt _ (by omega)
        have hj_n : j_next < (adjList T p).length := Nat.mod_lt _ (by omega)
        let v_prev : Fin n := (adjList T p)[j_prev]'hj_p
        let v_next : Fin n := (adjList T p)[j_next]'hj_n
        have hv_prev_adj : T.Adj p v_prev := (mem_adjList T).mp (List.getElem_mem hj_p)
        have hv_next_adj : T.Adj p v_next := (mem_adjList T).mp (List.getElem_mem hj_n)
        have hv_prev_adj' : T'.Adj v_prev p := (hT'_adj v_prev p).mpr ⟨hv_prev_adj.symm, by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hlp_ne h
          · exact T.ne_of_adj hℓp h.symm⟩
        let e_prev' : { q : Fin n × Fin n // T'.Adj q.1 q.2 } := ⟨(v_prev, p), hv_prev_adj'⟩
        have hstep_prev : eulerSuccD T (liftE e_prev') = hpℓ_e := by
          apply Subtype.ext
          rw [eulerSuccD_apply_eq]
          have hsub : (⟨(p, v_prev), hv_prev_adj⟩ : { q : Fin n × Fin n // T.Adj q.1 q.2 }) =
              ⟨(p, (adjList T p)[j_prev]'hj_p), (mem_adjList T).mp (List.getElem_mem hj_p)⟩ := rfl
          have hn := nextIncD_apply_getElem T p hj_p
          have hmod : (j_prev + 1) % (adjList T p).length = j_a := by
            dsimp only [j_prev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show j_a + (adjList T p).length - 1 + 1 = j_a + (adjList T p).length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj_a]
          simpa only [liftE, e_prev', hpℓ_e, hsub, hmod, hja_eq] using hn
        have hstep_ℓp : eulerSuccD T hℓp_e = ⟨(p, v_next), hv_next_adj⟩ := by
          apply Subtype.ext
          rw [eulerSuccD_apply_eq]
          have hsub : (⟨(p, ℓ), hℓp.symm⟩ : { q : Fin n × Fin n // T.Adj q.1 q.2 }) =
              ⟨(p, (adjList T p)[j_a]'hj_a), (mem_adjList T).mp (List.getElem_mem hj_a)⟩ :=
            Subtype.ext (Prod.ext rfl hja_eq.symm)
          change (nextIncD T ⟨(p, ℓ), hℓp.symm⟩).val = _
          rw [hsub]
          exact nextIncD_apply_getElem T p hj_a
        have hsim_step : ∀ e : { q : Fin n × Fin n // T'.Adj q.1 q.2 },
            ∃ m, (eulerSuccD T)^[m] (liftE e) = liftE (eulerSuccD T' e) := by
          intro e
          by_cases hvp : e.val.2 = p
          · have hmem' : e.val.1 ∈ adjList T' p := (mem_adjList T').mpr (hvp ▸ e.2.symm)
            obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem'
            have hidx_f : idx < ((adjList T p).filter fun x => decide (x ≠ ℓ)).length := by
              rwa [← hlist_p]
            obtain ⟨i, hi, hi_eq, hif_prev, hif_ne⟩ := hcyc idx hidx_f
            have hnext_T' : (eulerSuccD T' e).val =
                (p, (adjList T' p)[(idx + 1) % (adjList T' p).length]'(Nat.mod_lt _
                  (by omega))) := by
              rw [eulerSuccD_apply_eq]
              have hsub : (⟨(e.val.2, e.val.1), e.2.symm⟩ :
                  { q : Fin n × Fin n // T'.Adj q.1 q.2 }) =
                  ⟨(p, (adjList T' p)[idx]'hidx), (mem_adjList T').mp (List.getElem_mem hidx)⟩ :=
                Subtype.ext (Prod.ext hvp hidx_eq.symm)
              rw [hsub]
              exact nextIncD_apply_getElem T' p hidx
            have hcur_eq : ((adjList T p).filter fun x => decide (x ≠ ℓ))[idx]'hidx_f =
                e.val.1 := by
              simpa only [← hlist_p] using hidx_eq
            by_cases hep : e.val.1 = v_prev
            · refine ⟨3, ?_⟩
              have he_eq : e = e_prev' := Subtype.ext (Prod.ext hep hvp)
              subst he_eq
              simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
              rw [hstep_prev, hstep_pℓ, hstep_ℓp]
              apply Subtype.ext
              rw [show (liftE (eulerSuccD T' e_prev')).val = (eulerSuccD T' e_prev').val from rfl,
                hnext_T']
              have hvn := hif_prev (hcur_eq.trans hep)
              exact Prod.ext rfl (by simpa only [← hlist_p] using hvn.symm)
            · refine ⟨1, ?_⟩
              apply Subtype.ext
              rw [Function.iterate_one,
                show (liftE (eulerSuccD T' e)).val = (eulerSuccD T' e).val from rfl, hnext_T',
                eulerSuccD_apply_eq]
              have hsub : (⟨(e.val.2, e.val.1), (hle e.2).symm⟩ :
                  { q : Fin n × Fin n // T.Adj q.1 q.2 }) =
                  ⟨(p, (adjList T p)[i]'hi), (mem_adjList T).mp (List.getElem_mem hi)⟩ :=
                Subtype.ext (Prod.ext hvp (hcur_eq.symm.trans hi_eq.symm))
              change (nextIncD T ⟨(e.val.2, e.val.1), (hle e.2).symm⟩).val = _
              rw [hsub, nextIncD_apply_getElem T p hi]
              have hvn := hif_ne (by rw [hcur_eq]; exact hep)
              congr 1; simpa only [← hlist_p] using hvn.symm
          · exact ⟨1, by rw [Function.iterate_one]; exact hsame_not_p e hvp⟩
        have hsim : ∀ (e₁' e₂' : { q : Fin n × Fin n // T'.Adj q.1 q.2 }),
            T'.Reachable e₁'.val.1 e₂'.val.1 →
            ∃ m, (eulerSuccD T)^[m] (liftE e₁') = liftE e₂' := fun e₁' e₂' hr => by
          obtain ⟨r, hr⟩ := hih e₁' e₂' hr
          obtain ⟨m, hm⟩ := iterate_of_step_iterate (eulerSuccD T) (fun x =>
            if h : T'.Adj x.val.1 x.val.2 then liftE (eulerSuccD T' ⟨x.val, h⟩) else x)
            (fun x => by
              by_cases h : T'.Adj x.val.1 x.val.2
              · simp only [h, ↓reduceDIte]; exact hsim_step ⟨x.val, h⟩
              · simp only [h, ↓reduceDIte]; exact ⟨0, rfl⟩) r (liftE e₁')
          have hiter : ∀ t (x : { q : Fin n × Fin n // T'.Adj q.1 q.2 }),
              (fun z : { q : Fin n × Fin n // T.Adj q.1 q.2 } =>
                if h : T'.Adj z.val.1 z.val.2 then liftE (eulerSuccD T' ⟨z.val, h⟩) else z)^[t]
                (liftE x) = liftE ((eulerSuccD T')^[t] x) := by
            intro t; induction t with
            | zero => intro _; rfl
            | succ s ihs =>
                intro x; simp only [Function.iterate_succ_apply]
                have hx : T'.Adj (liftE x).val.1 (liftE x).val.2 := x.2
                simp only [hx, ↓reduceDIte]; exact ihs _
          rw [hiter r e₁', hr] at hm
          exact ⟨m, hm⟩
        -- Every e ∈ D(T) reaches some liftE e' and is reached from liftE e_prev'
        have hfrom_T : ∀ e : { q : Fin n × Fin n // T.Adj q.1 q.2 },
            ∃ (m : ℕ) (e' : { q : Fin n × Fin n // T'.Adj q.1 q.2 }),
              (eulerSuccD T)^[m] e = liftE e' ∧ T.Reachable e.val.1 e'.val.1 := by
          intro e
          by_cases h : T'.Adj e.val.1 e.val.2
          · exact ⟨0, ⟨e.val, h⟩, rfl, SimpleGraph.Reachable.refl _⟩
          · have hsp : s(e.val.1, e.val.2) = s(ℓ, p) := by
              by_contra hne'; exact h ((hT'_adj _ _).mpr ⟨e.2, hne'⟩)
            have hv_next' : T'.Adj p v_next := (hT'_adj p v_next).mpr ⟨hv_next_adj, by
              rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact T.ne_of_adj hℓp h1.symm
              · exact hln_ne h2⟩
            rw [Sym2.eq_iff] at hsp
            rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have he_eq : e = hℓp_e := Subtype.ext (Prod.ext h1 h2)
              subst he_eq
              exact ⟨1, ⟨(p, v_next), hv_next'⟩, hstep_ℓp, hℓp.reachable⟩
            · have he_eq : e = hpℓ_e := Subtype.ext (Prod.ext h1 h2)
              subst he_eq
              refine ⟨2, ⟨(p, v_next), hv_next'⟩, ?_, SimpleGraph.Reachable.refl _⟩
              simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
                hstep_pℓ, hstep_ℓp]; rfl
        have hto_T : ∀ e : { q : Fin n × Fin n // T.Adj q.1 q.2 },
            ∃ (m : ℕ) (e' : { q : Fin n × Fin n // T'.Adj q.1 q.2 }),
              (eulerSuccD T)^[m] (liftE e') = e ∧ T.Reachable e'.val.1 e.val.1 := by
          intro e
          by_cases h : T'.Adj e.val.1 e.val.2
          · exact ⟨0, ⟨e.val, h⟩, rfl, SimpleGraph.Reachable.refl _⟩
          · have hsp : s(e.val.1, e.val.2) = s(ℓ, p) := by
              by_contra hne'; exact h ((hT'_adj _ _).mpr ⟨e.2, hne'⟩)
            rw [Sym2.eq_iff] at hsp
            rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have he_eq : e = hℓp_e := Subtype.ext (Prod.ext h1 h2)
              subst he_eq
              refine ⟨2, e_prev', ?_, (hv_prev_adj.symm.reachable).trans hℓp.symm.reachable⟩
              simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
                hstep_prev, hstep_pℓ]
            · have he_eq : e = hpℓ_e := Subtype.ext (Prod.ext h1 h2)
              subst he_eq
              exact ⟨1, e_prev', hstep_prev, hv_prev_adj.symm.reachable⟩
        intro e₁ e₂ hreach
        obtain ⟨m1, e₁', hm1, hr1⟩ := hfrom_T e₁
        obtain ⟨m2, e₂', hm2, hr2⟩ := hto_T e₂
        have hne1 : e₁'.val.1 ≠ ℓ := fun h => by
          have : e₁'.val.2 = p := huniq _ (hle (h ▸ e₁'.2))
          exact ((hT'_adj _ _).mp e₁'.2).2 (by rw [h, this])
        have hne2 : e₂'.val.1 ≠ ℓ := fun h => by
          have : e₂'.val.2 = p := huniq _ (hle (h ▸ e₂'.2))
          exact ((hT'_adj _ _).mp e₂'.2).2 (by rw [h, this])
        have hr12 : T'.Reachable e₁'.val.1 e₂'.val.1 :=
          hreach_T' hne1 hne2 (hr1.symm.trans (hreach.trans hr2.symm))
        obtain ⟨m3, hm3⟩ := hsim e₁' e₂' hr12
        refine ⟨m2 + m3 + m1, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hm1, hm3, hm2]

theorem eulerSucc_single_orbit {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hAcyc : T.IsAcyclic) (e₁ e₂ : Fin (2 * T.edgeFinset.card))
    (hreach : T.Reachable (dirEdgeEquiv T e₁).val.1 (dirEdgeEquiv T e₂).val.1) :
    ∃ k : ℕ, (eulerSucc T)^[k] e₁ = e₂ := by
  obtain ⟨k, hk⟩ := eulerSuccD_single_orbit T hAcyc (dirEdgeEquiv T e₁) (dirEdgeEquiv T e₂) hreach
  refine ⟨k, (dirEdgeEquiv T).injective ?_⟩
  rw [eulerSucc_iterate_conj, hk]

end Papers.arxiv_2210_13057
