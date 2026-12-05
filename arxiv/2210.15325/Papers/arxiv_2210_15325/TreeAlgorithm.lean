module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam
public import Papers.arxiv_2210_15325.Trees

/-!
# Geodesic Packing in Graphs: Linear-Time Tree Algorithm

This module formalizes Section 3 (Algorithm 3.1 / `al:tree` / `alg:gt-set-tree` and Theorem 3.5 /
`thm:tree`) of *Geodesic packing in graphs* (Manuel, Brešar, Klavžar, `arXiv:2210.15325v3`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Computable linear-time algorithm (`treeGpackAlgorithm`, `treeGpackPairsFull`)**:
   Operates directly on the canonical computable adjacency-list representation
   `A : SimpleGraph.AdjListGraph n` using explicit state `TreeGpackState n` with lazy smoothed
   adjacency lists, degree and leaf-neighbor counts, queues `deg2Q` and `endSupQ`, accumulated
   endpoint pairs `pairs`, and an explicit operation counter `work`.
2. **Active-tree, packing, and complexity invariants**:
   Proves that degree-`2` smoothing steps preserve `activeGraph.geodesicPackingNum` and lift path
   disjointness, end-support deletion steps decrease `activeGraph.geodesicPackingNum` by `1` while
   emitting disjoint leaf pairs, and total work stays within `21 * n ≤ 32 * n` via the potential
   `work + aliveNbrLen + 10 * rem + 2 * (deg2Q.length + endSupQ.length)`.
3. **Main theorem (`thm:tree`, `treeGpackAlgorithm_spec`, `treeGpackPairsFull_spec`)**:
   Certifies that the returned leaf pairs generate a `gpack`-set of `T` of exact cardinality
   `pairs.length = T.geodesicPackingNum` in `work ≤ 32 * n` operations, illustrated with concrete
   `decide`-verified witnesses on `pathGraph 4` and a `7`-vertex non-star tree.
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Computable State and Linear-Time Tree Algorithm (`al:tree` / `alg:gt-set-tree`) -/

section Algorithm

/-- Explicit mutable-style state for the linear-time tree `gpack`-set algorithm on `Fin n`. -/
structure TreeGpackState (n : ℕ) where
  /-- Membership of each vertex in the current reduced tree. -/
  alive : Fin n → Bool
  /-- Number of currently alive vertices. -/
  rem : ℕ
  /-- Lazy adjacency lists (may retain dead vertices or newly added smoothed edges). -/
  nbrs : Fin n → List (Fin n)
  /-- Current active degree of each alive vertex. -/
  deg : Fin n → ℕ
  /-- Number of alive leaf neighbors of each alive vertex. -/
  leafCnt : Fin n → ℕ
  /-- Queue of candidate degree-`2` vertices to smooth. -/
  deg2Q : List (Fin n)
  /-- Queue of candidate end-support vertices (`deg ≥ 3 ∧ deg ≤ leafCnt + 1`). -/
  endSupQ : List (Fin n)
  /-- Accumulated leaf endpoint pairs representing maximal geodesics. -/
  pairs : List (Fin n × Fin n)
  /-- Explicit operation counter. -/
  work : ℕ

/-- Active graph induced by `s.alive` and symmetric membership in `s.nbrs`. -/
def activeGraph {n : ℕ} (s : TreeGpackState n) :
    SimpleGraph {v : Fin n // s.alive v = true} where
  Adj a b := a ≠ b ∧ (b.1 ∈ s.nbrs a.1 ∧ a.1 ∈ s.nbrs b.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `activeGraph`. -/
@[simp, grind =]
theorem activeGraph_adj {n : ℕ} (s : TreeGpackState n)
    {a b : {v : Fin n // s.alive v = true}} :
    (activeGraph s).Adj a b ↔ a ≠ b ∧ (b.1 ∈ s.nbrs a.1 ∧ a.1 ∈ s.nbrs b.1) :=
  Iff.rfl

/-- Single pass over vertex list `vs` counting leaf neighbors in `A.adj`. -/
def initLeafCntFold {n : ℕ} (A : AdjListGraph n) :
    List (Fin n) → (Fin n → ℕ) → ℕ → (Fin n → ℕ) × ℕ
  | [], lc, w => (lc, w)
  | v :: vs, lc, w =>
    if (A.adj v).length == 1 then
      let res := (A.adj v).foldl
        (fun acc u ↦ (Function.update acc.1 u (acc.1 u + 1), acc.2 + 1)) (lc, w + 1)
      initLeafCntFold A vs res.1 res.2
    else
      initLeafCntFold A vs lc (w + 1)

/-- Initial algorithm state computed in linear time from `A : AdjListGraph n`. -/
def initState {n : ℕ} (A : AdjListGraph n) : TreeGpackState n :=
  let deg := fun v : Fin n ↦ (A.adj v).length
  let lcRes := initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0
  let lc := lcRes.1
  let deg2Q := (List.finRange n).filter (fun v ↦ deg v == 2)
  let endSupQ := (List.finRange n).filter (fun v ↦ 3 ≤ deg v && deg v ≤ lc v + 1)
  { alive := fun _ ↦ true, rem := n, nbrs := A.adj, deg := deg, leafCnt := lc,
    deg2Q := deg2Q, endSupQ := endSupQ, pairs := [], work := lcRes.2 + 3 * n }

/-- Definitional expansion of `initState`. -/
theorem initState_def {n : ℕ} (A : AdjListGraph n) :
    initState A =
      let deg := fun v : Fin n ↦ (A.adj v).length
      let lcRes := initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0
      let lc := lcRes.1
      { alive := fun _ ↦ true, rem := n, nbrs := A.adj, deg := deg, leafCnt := lc,
        deg2Q := (List.finRange n).filter (fun v ↦ deg v == 2),
        endSupQ := (List.finRange n).filter (fun v ↦ 3 ≤ deg v && deg v ≤ lc v + 1),
        pairs := [], work := lcRes.2 + 3 * n } := by rfl

/-- One degree-`2` smoothing step processing vertex `u` popped from `deg2Q` with tail `us`. -/
def smoothStep {n : ℕ} (s : TreeGpackState n) (u : Fin n) (us : List (Fin n)) :
    TreeGpackState n :=
  if s.alive u && s.deg u == 2 then
    let wScan := (s.nbrs u).length + 1
    match (s.nbrs u).filter s.alive with
    | [x, y] =>
      let alive' := Function.update s.alive u false
      let nbrs' := Function.update (Function.update s.nbrs x (y :: s.nbrs x)) y (x :: s.nbrs y)
      let lc₁ := if s.deg x == 1 then Function.update s.leafCnt y (s.leafCnt y + 1) else s.leafCnt
      let lc' := if s.deg y == 1 then Function.update lc₁ x (lc₁ x + 1) else lc₁
      let q₁ := if s.deg x == 1 && 3 ≤ s.deg y && s.deg y ≤ lc' y + 1
        then y :: s.endSupQ else s.endSupQ
      let q' := if s.deg y == 1 && 3 ≤ s.deg x && s.deg x ≤ lc' x + 1
        then x :: q₁ else q₁
      { alive := alive', rem := s.rem - 1, nbrs := nbrs', deg := s.deg, leafCnt := lc',
        deg2Q := us, endSupQ := q', pairs := s.pairs, work := s.work + wScan + 2 }
    | _ => { s with deg2Q := us, work := s.work + wScan }
  else { s with deg2Q := us, work := s.work + 1 }

/-- One end-support deletion step processing vertex `p` popped from `endSupQ` with tail `ps`. -/
def endSupStep {n : ℕ} (s : TreeGpackState n) (p : Fin n) (ps : List (Fin n)) :
    TreeGpackState n :=
  if s.alive p && 3 ≤ s.deg p && s.deg p ≤ s.leafCnt p + 1 then
    let wScan := (s.nbrs p).length + 1
    let active := (s.nbrs p).filter s.alive
    let L := active.filter (fun z ↦ s.deg z == 1)
    let NL := active.filter (fun z ↦ !(s.deg z == 1))
    match L with
    | u₁ :: u₂ :: _ =>
      let alive' := L.foldl (fun f z ↦ Function.update f z false)
        (Function.update s.alive p false)
      let rem' := s.rem - (1 + L.length)
      let pairs' := (u₁, u₂) :: s.pairs
      let wDel := wScan + 1 + L.length
      match NL with
      | [] =>
        { s with alive := alive', rem := rem', endSupQ := ps, pairs := pairs',
                 work := s.work + wDel }
      | [w] =>
        let dw := s.deg w - 1
        let deg' := Function.update s.deg w dw
        if dw == 2 then
          { s with alive := alive', rem := rem', deg := deg', deg2Q := [w], endSupQ := ps,
                   pairs := pairs', work := s.work + wDel + 1 }
        else if dw == 1 then
          let aliveW := (s.nbrs w).filter alive'
          let w' := aliveW.headD w
          let lc' := Function.update s.leafCnt w' (s.leafCnt w' + 1)
          let q' := if 3 ≤ deg' w' && deg' w' ≤ lc' w' + 1 then w' :: ps else ps
          { s with alive := alive', rem := rem', deg := deg', leafCnt := lc', endSupQ := q',
                   pairs := pairs', work := s.work + wDel + (s.nbrs w).length + 1 }
        else
          let q' := if 3 ≤ dw && dw ≤ s.leafCnt w + 1 then w :: ps else ps
          { s with alive := alive', rem := rem', deg := deg', endSupQ := q', pairs := pairs',
                   work := s.work + wDel + 1 }
      | _ =>
        { s with alive := alive', rem := rem', endSupQ := ps, pairs := pairs',
                 work := s.work + wDel }
    | _ => { s with endSupQ := ps, work := s.work + wScan }
  else { s with endSupQ := ps, work := s.work + 1 }

/-- Fuel-bounded main loop of Algorithm `al:tree` (`alg:gt-set-tree`). -/
def treeGpackLoop {n : ℕ} : ℕ → TreeGpackState n → TreeGpackState n
  | 0, s => s
  | fuel + 1, s =>
    match s.deg2Q with
    | u :: us => treeGpackLoop fuel (smoothStep s u us)
    | [] =>
      if 3 ≤ s.rem then
        match s.endSupQ with
        | p :: ps => treeGpackLoop fuel (endSupStep s p ps)
        | [] => s
      else s

/-- Computable linear-time tree `gpack`-set algorithm (`al:tree` / `alg:gt-set-tree`) returning
`(pairs, work)` on an adjacency-list tree representation `A` (`2 ≤ n`; see `SourceRepairs.lean` for
`n = 1`). -/
def treeGpackAlgorithm {n : ℕ} (A : AdjListGraph n) : List (Fin n × Fin n) × ℕ :=
  let s := treeGpackLoop (3 * n + 1) (initState A)
  if s.rem == 2 then
    match (List.finRange n).filter s.alive with
    | [a, b] => ((a, b) :: s.pairs, s.work + n)
    | _ => (s.pairs, s.work + n)
  else (s.pairs, s.work)

/-- Definitional expansion of `treeGpackAlgorithm`. -/
theorem treeGpackAlgorithm_def {n : ℕ} (A : AdjListGraph n) :
    treeGpackAlgorithm A =
      let s := treeGpackLoop (3 * n + 1) (initState A)
      if s.rem == 2 then
        match (List.finRange n).filter s.alive with
        | [a, b] => ((a, b) :: s.pairs, s.work + n)
        | _ => (s.pairs, s.work + n)
      else (s.pairs, s.work) := by rfl

/-- **Repaired tree algorithm** handling `n = 1` (`K₁`, returning `[(0, 0)]` since vertex `0` is not
a leaf and forms the unique singleton maximal geodesic) and delegating `2 ≤ n` to
`treeGpackAlgorithm A`. -/
def treeGpackPairsFull {n : ℕ} (A : AdjListGraph n) : List (Fin n × Fin n) × ℕ :=
  if h : n = 1 then ([(⟨0, by omega⟩, ⟨0, by omega⟩)], 1) else treeGpackAlgorithm A

/-- Definitional expansion of `treeGpackPairsFull`. -/
theorem treeGpackPairsFull_def {n : ℕ} (A : AdjListGraph n) :
    treeGpackPairsFull A =
      if h : n = 1 then ([(⟨0, by omega⟩, ⟨0, by omega⟩)], 1)
      else treeGpackAlgorithm A := by rfl

end Algorithm

/-! ### 2. List, Potential, Smoothing, and End-Support Helpers -/

section Helpers

private lemma foldl_update_false {n : ℕ} (L : List (Fin n)) (a : Fin n → Bool) (v : Fin n) :
    (L.foldl (fun f z ↦ Function.update f z false) a) v = if v ∈ L then false else a v := by
  induction L generalizing a with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons, ih (Function.update a z false)]
    by_cases hvz : v = z <;> simp [hvz, Function.update_of_ne]

private lemma filter_length_disjoint_add_le {α : Type*} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x, ¬(p x = true ∧ q x = true)) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hx := hdisj x; cases hpx : p x <;> cases hqx : q x <;> simp_all <;> omega

private lemma filter_length_partition {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun z ↦ !(p z))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]; cases hpx : p x <;> simp <;> omega

private lemma ncard_setOf_subtype_eq_length {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (P : Fin n → Bool) (S : Set {v : Fin n // P v = true})
    (hiff : ∀ x : Fin n, x ∈ l ↔ ∃ hx : P x = true, ⟨x, hx⟩ ∈ S) :
    S.ncard = l.length := by
  classical
  have himg : Subtype.val '' S = (l.toFinset : Set (Fin n)) := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, Subtype.exists]
    exact ⟨fun ⟨a, ha, hm, heq⟩ ↦ (hiff x).mpr ⟨heq ▸ ha, heq ▸ hm⟩,
      fun hx ↦ let ⟨ha, hm⟩ := (hiff x).mp hx; ⟨x, ha, hm, rfl⟩⟩
  rw [← Set.ncard_image_of_injective S Subtype.val_injective, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hl]

private lemma foldl_inc_spec {n : ℕ} (ls : List (Fin n)) (hnd : ls.Nodup)
    (lc : Fin n → ℕ) (w : ℕ) :
    (∀ x, (ls.foldl (fun acc u ↦ (Function.update acc.1 u (acc.1 u + 1), acc.2 + 1))
        (lc, w)).1 x = lc x + if x ∈ ls then 1 else 0) ∧
      (ls.foldl (fun acc u ↦ (Function.update acc.1 u (acc.1 u + 1), acc.2 + 1))
        (lc, w)).2 = w + ls.length := by
  induction ls generalizing lc w with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    have ⟨ih1, ih2⟩ := ih hnd' (Function.update lc a (lc a + 1)) (w + 1)
    refine ⟨fun x ↦ ?_, by rw [List.foldl_cons, ih2, List.length_cons]; omega⟩
    rw [List.foldl_cons, ih1 x]; by_cases hxa : x = a <;> simp [hxa, ha, Function.update_of_ne]

private lemma filter_alive_nodup {n : ℕ} {a a' : Fin n → Bool} {l : List (Fin n)}
    (hsub : ∀ v, a' v = true → a v = true) (hnd : (l.filter a).Nodup) :
    (l.filter a').Nodup := by
  have heq : l.filter a' = (l.filter a).filter a' := by
    rw [List.filter_filter]; congr 1; funext z
    cases hz : a' z <;> [rfl; simp [hsub z hz]]
  exact heq ▸ hnd.filter _

private lemma initLeafCntFold_spec {n : ℕ} (A : AdjListGraph n) (hnd : ∀ v, (A.adj v).Nodup)
    (vs : List (Fin n)) (hvs : vs.Nodup) (lc : Fin n → ℕ) (w : ℕ) :
    (∀ x, (initLeafCntFold A vs lc w).1 x =
        lc x + (vs.filter (fun v ↦ (A.adj v).length == 1 && decide (x ∈ A.adj v))).length) ∧
      (initLeafCntFold A vs lc w).2 ≤ w + vs.length + ∑ v ∈ vs.toFinset, (A.adj v).length := by
  induction vs generalizing lc w with
  | nil => simp [initLeafCntFold]
  | cons v vs ih =>
    rcases List.nodup_cons.mp hvs with ⟨hv_not, hvs'⟩
    have hsum : ∑ z ∈ (v :: vs).toFinset, (A.adj z).length =
        (A.adj v).length + ∑ z ∈ vs.toFinset, (A.adj z).length := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hv_not)]
    by_cases h1 : (A.adj v).length == 1
    · have ⟨hf1, hf2⟩ := foldl_inc_spec (A.adj v) (hnd v) lc (w + 1)
      let res := (A.adj v).foldl
        (fun acc u ↦ (Function.update acc.1 u (acc.1 u + 1), acc.2 + 1)) (lc, w + 1)
      have ⟨ih1, ih2⟩ := ih hvs' res.1 res.2
      simp only [initLeafCntFold, h1, ↓reduceIte]
      refine ⟨fun x ↦ ?_, (by
        change (initLeafCntFold A vs res.1 res.2).2 ≤ _
        rw [List.length_cons, hsum]; have : res.2 = w + 1 + (A.adj v).length := hf2; omega)⟩
      rw [ih1 x, hf1 x, List.filter_cons]; by_cases hx : x ∈ A.adj v <;> simp [h1, hx]; omega
    · have h1f : ((A.adj v).length == 1) = false := Bool.eq_false_iff.mpr h1
      have ⟨ih1, ih2⟩ := ih hvs' lc (w + 1)
      simp only [initLeafCntFold, h1f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun x ↦ by rw [ih1 x, List.filter_cons]; simp [h1f],
        by rw [List.length_cons, hsum]; omega⟩

private def aliveNbrLen {n : ℕ} (s : TreeGpackState n) : ℕ :=
  ∑ v : Fin n, if s.alive v then (s.nbrs v).length else 0

private lemma aliveNbrLen_smooth_bound {n : ℕ} (s : TreeGpackState n) {u x y : Fin n}
    (hu : s.alive u = true) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) :
    let s' : TreeGpackState n :=
      { s with
        alive := Function.update s.alive u false
        nbrs := Function.update (Function.update s.nbrs x (y :: s.nbrs x)) y (x :: s.nbrs y) }
    aliveNbrLen s' + (s.nbrs u).length ≤ aliveNbrLen s + 2 := by
  dsimp only [aliveNbrLen]
  have hle : ∀ v : Fin n,
      (if (Function.update s.alive u false) v then ((Function.update (Function.update s.nbrs x
        (y :: s.nbrs x)) y (x :: s.nbrs y)) v).length else 0) +
      (if v = u then (s.nbrs u).length else 0) ≤ (if s.alive v then (s.nbrs v).length else 0) +
        (if v = x then 1 else 0) + (if v = y then 1 else 0) := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu; simp [hu, hxu.symm, hyu.symm]
    · by_cases hvx : v = x
      · subst hvx; simp only [Function.update_of_ne hvu, Function.update_of_ne hxy,
          Function.update_self, List.length_cons, ↓reduceIte, hvu, hxy]; cases s.alive v <;> simp
      · by_cases hvy : v = y
        · subst hvy; simp only [Function.update_of_ne hvu, Function.update_self, List.length_cons,
            ↓reduceIte, hvu, hvx]; cases s.alive v <;> simp
        · simp [hvu, hvx, hvy, Function.update_of_ne]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hle v

private lemma aliveNbrLen_delete_bound {n : ℕ} (s : TreeGpackState n) {p : Fin n}
    (hp : s.alive p = true) (alive' : Fin n → Bool)
    (hsub : ∀ v, alive' v = true → s.alive v = true) (hp' : alive' p = false) :
    aliveNbrLen { s with alive := alive' } + (s.nbrs p).length ≤ aliveNbrLen s := by
  dsimp only [aliveNbrLen]
  have hle : ∀ v : Fin n, (if alive' v then (s.nbrs v).length else 0) +
      (if v = p then (s.nbrs p).length else 0) ≤ if s.alive v then (s.nbrs v).length else 0 :=
    fun v ↦ by
      by_cases hvp : v = p
      · subst hvp; simp [hp, hp']
      · simp only [hvp, ↓reduceIte, add_zero]; cases hav : alive' v <;> simp [hsub v, hav]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hle v

private lemma geodesicPackingNum_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.geodesicPackingNum = 0 :=
  have : Finite V := inferInstance
  Nat.eq_zero_of_le_zero ((G.geodesicPackingNum_le_geodesicTransversalNum).trans
    (geodesicTransversalNum_le_of_isGeodesicTransversal
      (S := (∅ : Finset V)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x))

private lemma isLeaf_of_isTree_of_card_eq_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : Nat.card V = 2) (v : V) : T.IsLeaf v := by
  classical
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hT.connected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hvw _ =>
    refine ⟨w, hvw, fun z hvz ↦ ?_⟩; by_contra hzw
    have hnot : v ∉ ({w, z} : Set V) := fun h ↦ h.elim (T.ne_of_adj hvw) (T.ne_of_adj hvz)
    have hsub := Set.ncard_le_ncard (Set.subset_univ ({v, w, z} : Set V)) Set.finite_univ
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem hnot,
      Set.ncard_pair (Ne.symm hzw)] at hsub; omega

private lemma geodesicPackingNum_suppressVertex {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} (hu : (T.neighborSet u).ncard = 2) :
    (T.suppressVertex u).geodesicPackingNum = T.geodesicPackingNum := by
  rw [← geodesicPackingNum_suppressDegTwo_of_isTree (hT.isTree_suppressVertex hu),
    ← (hT.suppressDegTwoIsoSuppressVertex hu).geodesicPackingNum_eq,
    geodesicPackingNum_suppressDegTwo_of_isTree hT]

private lemma ncard_leafNeighbors_suppressVertex_of_ne {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} (hu : (T.neighborSet u).ncard = 2)
    (a : {v : V // v ≠ u}) (hnadj : ¬ T.Adj a.1 u) :
    ((T.suppressVertex u).leafNeighbors a).ncard = (T.leafNeighbors a.1).ncard := by
  classical
  have hu_nl : ¬ T.IsLeaf u := by rw [isLeaf_iff_ncard_neighborSet_eq_one, hu]; omega
  have himg : Subtype.val '' (T.suppressVertex u).leafNeighbors a = T.leafNeighbors a.1 := by
    ext z; simp only [Set.mem_image, mem_leafNeighbors_iff, suppressVertex_adj]
    refine ⟨fun ⟨w, ⟨⟨_, h⟩, hwl⟩, hw⟩ ↦ hw ▸ h.elim
        (fun ha ↦ ⟨ha, (hT.isLeaf_suppressVertex_iff hu w).mp hwl⟩) (fun h' ↦ (hnadj h'.1).elim),
      fun ⟨haz, hzl⟩ ↦ ?_⟩
    have hzu : z ≠ u := fun h ↦ hu_nl (h ▸ hzl)
    exact ⟨⟨z, hzu⟩, ⟨⟨fun h ↦ T.ne_of_adj haz (congrArg Subtype.val h), Or.inl haz⟩,
      (hT.isLeaf_suppressVertex_iff hu ⟨z, hzu⟩).mpr hzl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

private lemma ncard_leafNeighbors_suppressVertex_adj {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u x y : V} (hu : (T.neighborSet u).ncard = 2)
    (hxy : x ≠ y) (hnb : T.neighborSet u = {x, y}) (hx : x ≠ u) :
    ((T.suppressVertex u).leafNeighbors ⟨x, hx⟩).ncard =
      (T.leafNeighbors x).ncard + if (T.neighborSet y).ncard = 1 then 1 else 0 := by
  classical
  have hxu : T.Adj x u := (hnb.symm ▸ Set.mem_insert x _ : x ∈ T.neighborSet u).symm
  have hyu : T.Adj y u := (hnb.symm ▸ Set.mem_insert_of_mem x rfl : y ∈ T.neighborSet u).symm
  have hnadj_xy : ¬ T.Adj x y := fun h ↦
    hT.isAcyclic.cliqueFree_three {x, u, y} (is3Clique_triple_iff.mpr ⟨hxu, h, hyu.symm⟩)
  have hu_nl : ¬ T.IsLeaf u := by rw [isLeaf_iff_ncard_neighborSet_eq_one, hu]; omega
  have hmem : ∀ z : V, z ∈ Subtype.val '' (T.suppressVertex u).leafNeighbors ⟨x, hx⟩ ↔
      (T.Adj x z ∧ T.IsLeaf z) ∨ (z = y ∧ T.IsLeaf y) := fun z ↦ by
    simp only [Set.mem_image, mem_leafNeighbors_iff, suppressVertex_adj]; constructor
    · rintro ⟨w, ⟨⟨hne, hadj | ⟨_, hwu⟩⟩, hwl⟩, rfl⟩
      · exact Or.inl ⟨hadj, (hT.isLeaf_suppressVertex_iff hu w).mp hwl⟩
      · rcases (hnb ▸ (show w.1 ∈ T.neighborSet u from hwu.symm)) with hwx | hwy
        · exact (hne (Subtype.ext hwx.symm)).elim
        · exact Or.inr ⟨hwy, hwy ▸ (hT.isLeaf_suppressVertex_iff hu w).mp hwl⟩
    · rintro (⟨hxz, hzl⟩ | ⟨hzy, hyl⟩)
      · have hzu : z ≠ u := fun h ↦ hu_nl (h ▸ hzl)
        exact ⟨⟨z, hzu⟩, ⟨⟨fun h ↦ T.ne_of_adj hxz (congrArg Subtype.val h), Or.inl hxz⟩,
          (hT.isLeaf_suppressVertex_iff hu ⟨z, hzu⟩).mpr hzl⟩, rfl⟩
      · have hzu : z ≠ u := hzy ▸ T.ne_of_adj hyu
        exact ⟨⟨z, hzu⟩, ⟨⟨fun h ↦ hxy (hzy ▸ congrArg Subtype.val h), Or.inr ⟨hxu, hzy ▸ hyu⟩⟩,
          (hT.isLeaf_suppressVertex_iff hu ⟨z, hzu⟩).mpr (hzy ▸ hyl)⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  by_cases hyl : T.IsLeaf y
  · have himg : Subtype.val '' (T.suppressVertex u).leafNeighbors ⟨x, hx⟩ =
        insert y (T.leafNeighbors x) := by
      ext z; rw [hmem z]; simp only [Set.mem_insert_iff, mem_leafNeighbors_iff]; tauto
    have hnot : y ∉ T.leafNeighbors x := fun h ↦ hnadj_xy (mem_leafNeighbors_iff.mp h).1
    rw [himg, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      isLeaf_iff_ncard_neighborSet_eq_one.mp hyl]; simp
  · have himg : Subtype.val '' (T.suppressVertex u).leafNeighbors ⟨x, hx⟩ = T.leafNeighbors x := by
      ext z; rw [hmem z]; simp only [mem_leafNeighbors_iff]; tauto
    rw [himg]; simp [mt isLeaf_iff_ncard_neighborSet_eq_one.mpr hyl]

private lemma ncard_neighborSet_induce_compl_endSupport_adj {V : Type*} [Finite V]
    {T : SimpleGraph V} {u : V} (a : ((insert u (T.leafNeighbors u))ᶜ : Set V))
    (hau : T.Adj u a.1) :
    ((T.induce (insert u (T.leafNeighbors u))ᶜ).neighborSet a).ncard =
      (T.neighborSet a.1).ncard - 1 := by
  classical
  have himg : Subtype.val '' (T.induce (insert u (T.leafNeighbors u))ᶜ).neighborSet a =
      T.neighborSet a.1 \ {u} := by
    ext z; simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨w, haw, hw⟩ ↦ ⟨hw ▸ haw, fun h ↦ w.2 (Or.inl (hw.trans h))⟩,
      fun ⟨haz, hzu⟩ ↦ ⟨⟨z, fun hm ↦ hm.elim hzu fun ⟨huz, hzl⟩ ↦
        a.2 (Or.inl (hzl.eq_of_adj haz.symm huz.symm))⟩, haz, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have := Set.ncard_sdiff_singleton_add_one (show u ∈ T.neighborSet a.1 from hau.symm)
    (Set.toFinite _)
  omega

private lemma ncard_neighborSet_induce_compl_endSupport_not_adj {V : Type*}
    {T : SimpleGraph V} {u : V} (a : ((insert u (T.leafNeighbors u))ᶜ : Set V))
    (hau : ¬ T.Adj u a.1) :
    ((T.induce (insert u (T.leafNeighbors u))ᶜ).neighborSet a).ncard =
      (T.neighborSet a.1).ncard := by
  classical
  have himg : Subtype.val '' (T.induce (insert u (T.leafNeighbors u))ᶜ).neighborSet a =
      T.neighborSet a.1 := by
    ext z; simp only [Set.mem_image, mem_neighborSet, induce_adj]
    exact ⟨fun ⟨w, haw, hw⟩ ↦ hw ▸ haw, fun haz ↦
      ⟨⟨z, fun hm ↦ hm.elim (fun h ↦ hau (h ▸ haz.symm))
        fun ⟨huz, hzl⟩ ↦ a.2 (Or.inl (hzl.eq_of_adj haz.symm huz.symm))⟩, haz, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

private lemma ncard_leafNeighbors_induce_compl_endSupport {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    {u : V} (hu : T.IsEndSupportVertex u) (a : ((insert u (T.leafNeighbors u))ᶜ : Set V)) :
    ((T.induce (insert u (T.leafNeighbors u))ᶜ).leafNeighbors a).ncard =
      (T.leafNeighbors a.1).ncard := by
  classical
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  obtain ⟨ℓ₀, hℓ₀_adj, hℓ₀_leaf⟩ := (isEndSupportVertex_iff.mp hu).1
  have h3 : 3 ≤ Nat.card V := by
    have hnot : u ∉ ({ℓ₀, a.1} : Set V) :=
      fun h ↦ h.elim (T.ne_of_adj hℓ₀_adj) (fun h' ↦ a.2 (Or.inl h'.symm))
    have hsub := Set.ncard_le_ncard (Set.subset_univ ({u, ℓ₀, a.1} : Set V)) Set.finite_univ
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem hnot,
      Set.ncard_pair (fun (h : ℓ₀ = a.1) ↦ a.2 (Or.inr (h ▸ ⟨hℓ₀_adj, hℓ₀_leaf⟩)))] at hsub
    exact hsub
  have hu_nl : ¬ T.IsLeaf u := ((isSupportVertex_iff.mpr
    (isEndSupportVertex_iff.mp hu).1).isNonLeaf_of_three_le_card hT.connected h3).not_isLeaf
  have himg : Subtype.val '' (T.induce R).leafNeighbors a = T.leafNeighbors a.1 := by
    ext z; simp only [Set.mem_image, mem_leafNeighbors_iff, induce_adj]
    refine ⟨fun ⟨w, ⟨haw, hwl⟩, hwz⟩ ↦
        hwz ▸ ⟨haw, (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu w).mp hwl⟩,
      fun ⟨haz, hzl⟩ ↦ ?_⟩
    have hzR : z ∈ R := fun hm ↦ hm.elim (fun h ↦ hu_nl (h ▸ hzl))
      fun ⟨huz, _⟩ ↦ a.2 (Or.inl (hzl.eq_of_adj haz.symm huz.symm))
    exact ⟨⟨z, hzR⟩,
      ⟨haz, (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu ⟨z, hzR⟩).mpr hzl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

private lemma compl_endSupport_empty_of_neighborSet_subset {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} (hsub : T.neighborSet u ⊆ T.leafNeighbors u) :
    ((insert u (T.leafNeighbors u))ᶜ : Set V) = ∅ := by
  ext z; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_empty_iff_false, iff_false,
    not_not]
  by_cases hzu : z = u
  · exact Or.inl hzu
  · right; cases hp : hT.uniquePath u z with
    | nil => exact absurd rfl hzu
    | @cons _ y _ huy q =>
      cases q with
      | nil => exact hsub huy
      | @cons _ w _ hyw _ =>
        have hnd := hT.uniquePath_isPath u z
        rw [hp, Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hnd
        exact absurd (((hsub huy).2.eq_of_adj hyw huy.symm) ▸
          List.mem_cons_of_mem _ (Walk.start_mem_support _)) hnd.2

private lemma isPath_twoLeafWalk_alg {V : Type*} {T : SimpleGraph V} {u u₁ u₂ : V}
    (hu₁ : T.Adj u u₁) (hu₂ : T.Adj u u₂) (hne : u₁ ≠ u₂) :
    (Walk.cons hu₁.symm (Walk.cons hu₂ Walk.nil) : T.Walk u₁ u₂).IsPath := by
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨Walk.IsPath.nil, fun hm ↦ (T.ne_of_adj hu₂) (List.mem_singleton.mp hm)⟩, ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h1 | h2); exacts [T.ne_of_adj hu₁ h1.symm, hne h2]

private lemma uniquePath_twoLeaf_disjoint_compl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u u₁ u₂ : V} (hu₁ : u₁ ∈ T.leafNeighbors u) (hu₂ : u₂ ∈ T.leafNeighbors u) (hne : u₁ ≠ u₂)
    {R : Set V} (hR_sub : R ⊆ (insert u (T.leafNeighbors u))ᶜ)
    (hTR : (T.induce R).IsTree) (x y : R) :
    ∀ w, w ∈ (hT.uniquePath u₁ u₂).support → w ∉ (hT.uniquePath x.1 y.1).support := by
  have hp₁₂ : Walk.cons hu₁.1.symm (Walk.cons hu₂.1 Walk.nil) = hT.uniquePath u₁ u₂ :=
    hT.uniquePath_eq_of_isPath (isPath_twoLeafWalk_alg hu₁.1 hu₂.1 hne)
  have hmap : ((hTR.uniquePath x y).map (Embedding.induce (G := T) R).toHom) =
      hT.uniquePath x.1 y.1 :=
    hT.uniquePath_eq_of_isPath ((hTR.uniquePath_isPath x y).map Subtype.val_injective)
  intro w hw1 hw2
  have hw2' : w ∈ ((hTR.uniquePath x y).map (Embedding.induce (G := T) R).toHom).support := by
    rwa [hmap]
  rw [Walk.support_map, List.mem_map] at hw2'; obtain ⟨w', _, rfl⟩ := hw2'; rw [← hp₁₂] at hw1
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw1
  rcases hw1 with h | h | h
  · exact hR_sub w'.2 (Or.inr ((show w'.1 = u₁ from h) ▸ hu₁))
  · exact hR_sub w'.2 (Or.inl h)
  · exact hR_sub w'.2 (Or.inr ((show w'.1 = u₂ from h) ▸ hu₂))

private lemma uniquePath_disjoint_of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree) (f : G ↪g H) {a b c d : V}
    (hdisj : ∀ w, w ∈ (hG.uniquePath a b).support → w ∉ (hG.uniquePath c d).support) :
    ∀ w, w ∈ (hH.uniquePath (f a) (f b)).support →
      w ∉ (hH.uniquePath (f c) (f d)).support := by
  have hmap : ∀ x y, (hG.uniquePath x y).map f.toHom = hH.uniquePath (f x) (f y) := fun x y ↦
    hH.uniquePath_eq_of_isPath ((hG.uniquePath_isPath x y).map f.injective)
  intro w hw1 hw2; rw [← hmap, Walk.support_map, List.mem_map] at hw1 hw2
  obtain ⟨w₁, hw₁, rfl⟩ := hw1; obtain ⟨w₂, hw₂, hw₂eq⟩ := hw2
  exact hdisj w₁ hw₁ (f.injective hw₂eq ▸ hw₂)

private lemma ncard_neighborSet_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective]; congr 1; ext w
  simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ e.map_adj_iff.mpr hz,
    fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩

end Helpers

/-! ### 3. Algorithm Invariants and Step Preservation -/

section Invariants

private structure TreeGpackInv {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (s : TreeGpackState n) : Prop where
  rem_eq : s.rem = Fintype.card {v : Fin n // s.alive v = true}
  rem_valid : s.rem = 0 ∨ 2 ≤ s.rem
  nbrs_symm : ∀ ⦃a b : Fin n⦄, s.alive a = true → s.alive b = true → (b ∈ s.nbrs a ↔ a ∈ s.nbrs b)
  nbrs_nodup : ∀ v : Fin n, s.alive v = true → ((s.nbrs v).filter s.alive).Nodup
  nbrs_irrefl : ∀ v : Fin n, s.alive v = true → v ∉ s.nbrs v
  tree_of_pos : 0 < s.rem → (activeGraph s).IsTree
  deg_eq : ∀ v : {v : Fin n // s.alive v = true},
    s.deg v.1 = ((activeGraph s).neighborSet v).ncard
  leafCnt_eq : ∀ v : {v : Fin n // s.alive v = true},
    s.leafCnt v.1 = ((activeGraph s).leafNeighbors v).ncard
  deg2Q_complete : ∀ v : Fin n, s.alive v = true → s.deg v = 2 → v ∈ s.deg2Q
  endSupQ_complete : ∀ v : Fin n, s.alive v = true → 3 ≤ s.deg v →
    s.deg v ≤ s.leafCnt v + 1 → v ∈ s.endSupQ
  leaf_lift : ∀ v : {v : Fin n // s.alive v = true}, (activeGraph s).IsLeaf v → T.IsLeaf v.1
  pairs_spec : ∀ p ∈ s.pairs, T.IsLeaf p.1 ∧ T.IsLeaf p.2 ∧ p.1 ≠ p.2
  pairs_disj : s.pairs.Pairwise
    (fun p q ↦ ∀ w, w ∈ (hT.uniquePath p.1 p.2).support → w ∉ (hT.uniquePath q.1 q.2).support)
  hull_disj : ∀ p ∈ s.pairs, ∀ ⦃x y : Fin n⦄, s.alive x = true → s.alive y = true →
    ∀ w, w ∈ (hT.uniquePath p.1 p.2).support → w ∉ (hT.uniquePath x y).support
  lift_disj : ∀ (hG : (activeGraph s).IsTree),
    ∀ ⦃a b c d : {v : Fin n // s.alive v = true}⦄,
    (∀ w, w ∈ (hG.uniquePath a b).support → w ∉ (hG.uniquePath c d).support) →
    ∀ w, w ∈ (hT.uniquePath a.1 b.1).support → w ∉ (hT.uniquePath c.1 d.1).support
  packing_sum : s.pairs.length + (activeGraph s).geodesicPackingNum = T.geodesicPackingNum
  work_bound :
    s.work + aliveNbrLen s + 10 * s.rem + 2 * (s.deg2Q.length + s.endSupQ.length) ≤ 20 * n

private lemma active_nbrs_spec {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {s : TreeGpackState n} (inv : TreeGpackInv T hT s) {v : Fin n} (hv : s.alive v = true) :
    ((s.nbrs v).filter s.alive).Nodup ∧
      (∀ w : Fin n, w ∈ (s.nbrs v).filter s.alive ↔
        ∃ hw : s.alive w = true, (activeGraph s).Adj ⟨v, hv⟩ ⟨w, hw⟩) ∧
      ((s.nbrs v).filter s.alive).length = s.deg v := by
  have hiff : ∀ w : Fin n, w ∈ (s.nbrs v).filter s.alive ↔
      ∃ hw : s.alive w = true, (activeGraph s).Adj ⟨v, hv⟩ ⟨w, hw⟩ := fun w ↦ by
    simp only [List.mem_filter, activeGraph_adj, ne_eq, Subtype.ext_iff]
    exact ⟨fun ⟨hm, ha⟩ ↦ ⟨ha, fun h ↦ inv.nbrs_irrefl v hv (h ▸ hm), hm,
        (inv.nbrs_symm hv ha).mp hm⟩, fun ⟨ha, _, hvw, _⟩ ↦ ⟨hvw, ha⟩⟩
  refine ⟨inv.nbrs_nodup v hv, hiff, ?_⟩
  rw [inv.deg_eq ⟨v, hv⟩]
  exact (ncard_setOf_subtype_eq_length ((s.nbrs v).filter s.alive) (inv.nbrs_nodup v hv) s.alive
    ((activeGraph s).neighborSet ⟨v, hv⟩) (fun w ↦ by simpa using hiff w)).symm

private lemma initState_inv {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (hn : 2 ≤ n) :
    TreeGpackInv T hT (initState A) := by
  classical
  let s := initState A
  let e₀ : activeGraph s ≃g T :=
    { toFun := fun v ↦ v.1, invFun := fun v ↦ ⟨v, rfl⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change T.Adj a.1 b.1 ↔ (a ≠ b ∧ (b.1 ∈ A.adj a.1 ∧ a.1 ∈ A.adj b.1))
        rw [hA.mem_adj_iff, hA.mem_adj_iff]
        exact ⟨fun h ↦ ⟨fun heq ↦ T.ne_of_adj h (congrArg Subtype.val heq), h, h.symm⟩, (·.2.1)⟩ }
  have hlcs := initLeafCntFold_spec A hA.nodup (List.finRange n) (List.nodup_finRange n)
    (fun _ ↦ 0) 0
  have hdeg_eq : ∀ v : {v : Fin n // s.alive v = true},
      s.deg v.1 = ((activeGraph s).neighborSet v).ncard := fun v ↦ by
    change (A.adj v.1).length = ((activeGraph s).neighborSet v).ncard
    rw [ncard_neighborSet_of_iso e₀ v, ← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      card_neighborFinset_eq_degree, hA.length_adj_eq_degree]; rfl
  have hlc_eq : ∀ v : {v : Fin n // s.alive v = true},
      s.leafCnt v.1 = ((activeGraph s).leafNeighbors v).ncard := fun v ↦ by
    change (initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0).1 v.1 =
      ((activeGraph s).leafNeighbors v).ncard
    rw [hlcs.1 v.1, zero_add, ← Set.ncard_image_of_injective _ e₀.injective,
      e₀.image_leafNeighbors v]
    have himg : ((List.finRange n).filter
        (fun u ↦ (A.adj u).length == 1 && decide (v.1 ∈ A.adj u))).toFinset =
        (T.leafNeighbors (e₀ v)).toFinset := by
      ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Set.mem_toFinset, mem_leafNeighbors_iff]
      rw [hA.length_adj_eq_degree, ← isLeaf_iff_degree_eq_one, hA.mem_adj_iff, adj_comm, and_comm]
      rfl
    rw [Set.ncard_eq_toFinset_card', ← himg,
      List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hsum_adj := hA.sum_adj_length_of_isTree hT
  have hwork : s.work + aliveNbrLen s + 10 * s.rem +
      2 * (s.deg2Q.length + s.endSupQ.length) ≤ 20 * n := by
    have hlc_w : (initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0).2 ≤
        n + ∑ v : Fin n, (A.adj v).length := by simpa using hlcs.2
    have hq_len : s.deg2Q.length + s.endSupQ.length ≤ n := by
      simpa [s, initState] using filter_length_disjoint_add_le (List.finRange n)
        (fun x ↦ (A.adj x).length == 2)
        (fun x ↦ 3 ≤ (A.adj x).length && (A.adj x).length ≤ s.leafCnt x + 1)
        fun x ⟨h1, h2⟩ ↦ by
          simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
    have halive : aliveNbrLen s = ∑ v : Fin n, (A.adj v).length := by
      simp [aliveNbrLen, s, initState]
    change (initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0).2 + 3 * n + aliveNbrLen s +
      10 * n + 2 * (s.deg2Q.length + s.endSupQ.length) ≤ 20 * n; omega
  refine
    { rem_eq := by change n = Fintype.card {v : Fin n // true = true}; simp
      rem_valid := Or.inr hn
      nbrs_symm := fun a b _ _ ↦ by
        change b ∈ A.adj a ↔ a ∈ A.adj b; rw [hA.mem_adj_iff, hA.mem_adj_iff, adj_comm]
      nbrs_nodup := fun v _ ↦ by simpa [initState, List.filter_true] using hA.nodup v
      nbrs_irrefl := fun v _ h ↦ T.loopless.irrefl v ((hA.mem_adj_iff v v).mp h)
      tree_of_pos := fun _ ↦ e₀.isTree_iff.mpr hT, deg_eq := hdeg_eq, leafCnt_eq := hlc_eq
      deg2Q_complete := fun v _ h2 ↦ by dsimp only [initState] at h2 ⊢; simp [h2]
      endSupQ_complete := fun v _ h3 hlc ↦ by dsimp only [initState] at h3 hlc ⊢; simp [h3, hlc]
      leaf_lift := fun v hv ↦ (e₀.isLeaf_iff v).mp hv
      pairs_spec := fun _ hp ↦ by simp [initState] at hp
      pairs_disj := by simp [initState], hull_disj := fun _ hp ↦ by simp [initState] at hp
      lift_disj := fun hG _ _ _ _ ↦ uniquePath_disjoint_of_embedding hG hT e₀.toEmbedding
      packing_sum := by
        change ([] : List (Fin n × Fin n)).length + (activeGraph s).geodesicPackingNum = _
        rw [List.length_nil, zero_add, e₀.geodesicPackingNum_eq]
      work_bound := hwork }

private lemma smoothStep_inv {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {s : TreeGpackState n} (inv : TreeGpackInv T hT s) {u : Fin n} {us : List (Fin n)}
    (hq : s.deg2Q = u :: us) :
    let s' := smoothStep s u us
    TreeGpackInv T hT s' ∧
      s'.rem + s'.deg2Q.length + s'.endSupQ.length + 1 ≤
        s.rem + s.deg2Q.length + s.endSupQ.length := by
  classical
  dsimp only
  by_cases hcond : (s.alive u && s.deg u == 2) = true
  · simp only [smoothStep, hcond, ↓reduceIte]
    have hu : s.alive u = true := (Bool.and_eq_true _ _ ▸ hcond).1
    have hdu : s.deg u = 2 := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hcond).2
    have hpos : 0 < s.rem := by rw [inv.rem_eq]; exact Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
    have hG := inv.tree_of_pos hpos
    obtain ⟨hact_nd, hact_iff, hact_len⟩ := active_nbrs_spec inv hu
    rw [hdu] at hact_len; obtain ⟨x, y, hact_eq⟩ := List.length_eq_two.mp hact_len
    simp only [hact_eq]
    have hnd_xy : ([x, y] : List (Fin n)).Nodup := hact_eq ▸ hact_nd
    have hne_xy : x ≠ y := (List.nodup_cons.mp hnd_xy).1 ∘ List.mem_singleton.mpr
    obtain ⟨hx, hadj_ux⟩ := (hact_iff x).mp (by rw [hact_eq]; simp)
    obtain ⟨hy, hadj_uy⟩ := (hact_iff y).mp (by rw [hact_eq]; simp)
    let u' : {v : Fin n // s.alive v = true} := ⟨u, hu⟩
    let x' : {v : Fin n // s.alive v = true} := ⟨x, hx⟩
    let y' : {v : Fin n // s.alive v = true} := ⟨y, hy⟩
    have hxu : x ≠ u := fun h ↦ ((activeGraph s).ne_of_adj hadj_ux) (Subtype.ext h.symm)
    have hyu : y ≠ u := fun h ↦ ((activeGraph s).ne_of_adj hadj_uy) (Subtype.ext h.symm)
    have hnadj_xy : ¬ (activeGraph s).Adj x' y' := fun h ↦
      hG.isAcyclic.cliqueFree_three {x', u', y'}
        (is3Clique_triple_iff.mpr ⟨hadj_ux.symm, h, hadj_uy⟩)
    have hnb_u' : (activeGraph s).neighborSet u' = {x', y'} := by
      ext z
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun hzx ↦ (Subtype.ext hzx : z = x') ▸ hadj_ux)
        (fun hzy ↦ (Subtype.ext hzy : z = y') ▸ hadj_uy)⟩
      have hz := (hact_iff z.1).mpr ⟨z.2, hadj⟩; rw [hact_eq] at hz; simpa [x', y'] using hz
    have hcard_u' : ((activeGraph s).neighborSet u').ncard = 2 := by rw [← inv.deg_eq u', hdu]
    let alive' := Function.update s.alive u false
    let nbrs' := Function.update (Function.update s.nbrs x (y :: s.nbrs x)) y (x :: s.nbrs y)
    let lc₁ := if s.deg x == 1 then Function.update s.leafCnt y (s.leafCnt y + 1) else s.leafCnt
    let lc' := if s.deg y == 1 then Function.update lc₁ x (lc₁ x + 1) else lc₁
    let q₁ := if s.deg x == 1 && 3 ≤ s.deg y && s.deg y ≤ lc' y + 1
      then y :: s.endSupQ else s.endSupQ
    let q' := if s.deg y == 1 && 3 ≤ s.deg x && s.deg x ≤ lc' x + 1 then x :: q₁ else q₁
    let s' : TreeGpackState n :=
      { alive := alive', rem := s.rem - 1, nbrs := nbrs', deg := s.deg, leafCnt := lc',
        deg2Q := us, endSupQ := q', pairs := s.pairs,
        work := s.work + ((s.nbrs u).length + 1) + 2 }
    change TreeGpackInv T hT s' ∧ _
    have halive'_iff : ∀ v : Fin n, s'.alive v = true ↔ s.alive v = true ∧ v ≠ u := fun v ↦ by
      by_cases hvu : v = u <;> simp [s', alive', hvu, Function.update_of_ne]
    have hrem' : s'.rem = Fintype.card {v : Fin n // s'.alive v = true} := by
      have hcu : Fintype.card {v : {w : Fin n // s.alive w = true} // v ≠ u'} =
          Fintype.card {w : Fin n // s.alive w = true} - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hce := Fintype.card_congr (⟨fun v ↦ ⟨⟨v.1, ((halive'_iff v.1).mp v.2).1⟩,
          fun h ↦ ((halive'_iff v.1).mp v.2).2 (congrArg Subtype.val h)⟩,
        fun w ↦ ⟨w.1.1, (halive'_iff w.1.1).mpr ⟨w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩ :
        {v : Fin n // s'.alive v = true} ≃ {v : {w : Fin n // s.alive w = true} // v ≠ u'})
      have := inv.rem_eq; change s.rem - 1 = _; omega
    have hrem_ge2 : 2 ≤ s'.rem := by
      rw [hrem']; exact Fintype.one_lt_card_iff.mpr ⟨⟨x, (halive'_iff x).mpr ⟨hx, hxu⟩⟩,
        ⟨y, (halive'_iff y).mpr ⟨hy, hyu⟩⟩, fun h ↦ hne_xy (congrArg Subtype.val h)⟩
    have hnbrs'_mem : ∀ {a b : Fin n},
        b ∈ nbrs' a ↔ b ∈ s.nbrs a ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := fun {a b} ↦ by
      by_cases hax : a = x <;> by_cases hay : a = y
      · exact (hne_xy (hax.symm.trans hay)).elim
      · rw [hax]; simp [nbrs', hne_xy, or_comm]
      · rw [hay]; simp [nbrs', hne_xy.symm, or_comm]
      · simp [nbrs', hax, hay]
    have hnbrs_symm' : ∀ ⦃a b : Fin n⦄, s'.alive a = true → s'.alive b = true →
        (b ∈ s'.nbrs a ↔ a ∈ s'.nbrs b) := fun a b ha hb ↦ by
      change b ∈ nbrs' a ↔ a ∈ nbrs' b
      rw [hnbrs'_mem, hnbrs'_mem,
        inv.nbrs_symm ((halive'_iff a).mp ha).1 ((halive'_iff b).mp hb).1]
      tauto
    have hnbrs_nodup' : ∀ v : Fin n, s'.alive v = true → ((s'.nbrs v).filter s'.alive).Nodup := by
      intro v hv
      have hfold := filter_alive_nodup (fun z hz ↦ ((halive'_iff z).mp hz).1)
        (inv.nbrs_nodup v ((halive'_iff v).mp hv).1)
      by_cases hvx : v = x
      · subst hvx; change ((nbrs' v).filter s'.alive).Nodup
        rw [show nbrs' v = y :: s.nbrs v by simp [nbrs', Function.update_of_ne hne_xy],
          List.filter_cons, ite_eq_left_iff.mpr fun h ↦ (h ((halive'_iff y).mpr ⟨hy, hyu⟩)).elim]
        exact List.nodup_cons.mpr ⟨fun hm ↦ hnadj_xy ⟨fun h ↦ hne_xy (congrArg Subtype.val h),
          (List.mem_filter.mp hm).1, (inv.nbrs_symm hx hy).mp (List.mem_filter.mp hm).1⟩, hfold⟩
      · by_cases hvy : v = y
        · subst hvy; change ((nbrs' v).filter s'.alive).Nodup
          rw [show nbrs' v = x :: s.nbrs v by simp [nbrs'], List.filter_cons,
            ite_eq_left_iff.mpr fun h ↦ (h ((halive'_iff x).mpr ⟨hx, hxu⟩)).elim]
          exact List.nodup_cons.mpr ⟨fun hm ↦ hnadj_xy ⟨fun h ↦ hne_xy (congrArg Subtype.val h),
            (inv.nbrs_symm hy hx).mp (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).1⟩, hfold⟩
        · rw [show s'.nbrs v = s.nbrs v by simp [s', nbrs', hvx, hvy]]; exact hfold
    have hnbrs_irrefl' : ∀ v : Fin n, s'.alive v = true → v ∉ s'.nbrs v := fun v hv hm ↦ by
      change v ∈ nbrs' v at hm; rw [hnbrs'_mem] at hm
      rcases hm with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [inv.nbrs_irrefl v ((halive'_iff v).mp hv).1 h, hne_xy h, hne_xy h.symm]
    let e : activeGraph s' ≃g (activeGraph s).suppressVertex u' :=
      { toFun := fun v ↦ ⟨⟨v.1, ((halive'_iff v.1).mp v.2).1⟩,
          fun h ↦ ((halive'_iff v.1).mp v.2).2 (congrArg Subtype.val h)⟩
        invFun := fun w ↦ ⟨w.1.1, (halive'_iff w.1.1).mpr ⟨w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := fun {a b} ↦ by
          have hnu : ∀ z : {v : Fin n // s.alive v = true},
              (activeGraph s).Adj z u' ↔ z.1 = x ∨ z.1 = y := fun z ↦ by
            rw [adj_comm, ← mem_neighborSet, hnb_u']
            simp [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, x', y']
          rw [suppressVertex_adj, hnu, hnu, activeGraph_adj, activeGraph_adj]
          by_cases hab : a = b
          · subst hab; simp
          · have hsym := inv.nbrs_symm ((halive'_iff a.1).mp a.2).1 ((halive'_iff b.1).mp b.2).1
            refine ⟨fun ⟨_, h⟩ ↦ ⟨hab, ?_⟩, fun ⟨_, h1, _⟩ ↦
              ⟨fun h ↦ hab (Subtype.ext (congrArg (fun z ↦ z.1.1) h)), ?_⟩⟩
            · rcases h with ⟨_, h1, h2⟩ | ⟨hax | hay, hbx | hby⟩
              · exact ⟨hnbrs'_mem.mpr (Or.inl h1), hnbrs'_mem.mpr (Or.inl h2)⟩
              · exact absurd (Subtype.ext (hax.trans hbx.symm) : a = b) hab
              · exact ⟨hnbrs'_mem.mpr (Or.inr (Or.inl ⟨hax, hby⟩)),
                  hnbrs'_mem.mpr (Or.inr (Or.inr ⟨hby, hax⟩))⟩
              · exact ⟨hnbrs'_mem.mpr (Or.inr (Or.inr ⟨hay, hbx⟩)),
                  hnbrs'_mem.mpr (Or.inr (Or.inl ⟨hbx, hay⟩))⟩
              · exact absurd (Subtype.ext (hay.trans hby.symm) : a = b) hab
            · rcases hnbrs'_mem.mp h1 with h1' | ⟨hax, hby⟩ | ⟨hay, hbx⟩
              · exact Or.inl ⟨fun h ↦ hab (Subtype.ext
                    (congrArg (fun z : {v : Fin n // s.alive v = true} ↦ z.1) h)),
                  h1', hsym.mp h1'⟩
              exacts [Or.inr ⟨Or.inl hax, Or.inr hby⟩, Or.inr ⟨Or.inr hay, Or.inl hbx⟩] }
    have hG' : (activeGraph s').IsTree := e.isTree_iff.mpr (hG.isTree_suppressVertex hcard_u')
    have hdeg_eq' : ∀ v : {v : Fin n // s'.alive v = true},
        s'.deg v.1 = ((activeGraph s').neighborSet v).ncard := fun v ↦ by
      rw [ncard_neighborSet_of_iso e v, hG.ncard_neighborSet_suppressVertex hcard_u' (e v)]
      exact inv.deg_eq (e v).1
    have hlc_at : ∀ v : Fin n, lc' v = s.leafCnt v + (if v = x ∧ s.deg y = 1 then 1 else 0) +
        (if v = y ∧ s.deg x = 1 then 1 else 0) := fun v ↦ by
      dsimp only [lc', lc₁]
      by_cases hdy1 : s.deg y = 1 <;> by_cases hdx1 : s.deg x = 1 <;>
        by_cases hvx : v = x <;> by_cases hvy : v = y <;>
        simp [hdy1, hdx1, hvx, hvy, Function.update_of_ne, hne_xy, hne_xy.symm]
    have hx'u' : x' ≠ u' := fun h ↦ hxu (congrArg Subtype.val h)
    have hy'u' : y' ≠ u' := fun h ↦ hyu (congrArg Subtype.val h)
    have hlc_eq' : ∀ v : {v : Fin n // s'.alive v = true},
        s'.leafCnt v.1 = ((activeGraph s').leafNeighbors v).ncard := fun v ↦ by
      rw [← Set.ncard_image_of_injective _ e.injective, e.image_leafNeighbors]
      by_cases hvx : v.1 = x
      · rw [show e v = ⟨x', hx'u'⟩ from Subtype.ext (Subtype.ext hvx),
          ncard_leafNeighbors_suppressVertex_adj hG hcard_u'
            (fun h ↦ hne_xy (congrArg Subtype.val h)) hnb_u' hx'u']
        change lc' v.1 = ((activeGraph s).leafNeighbors x').ncard +
          if ((activeGraph s).neighborSet y').ncard = 1 then 1 else 0
        rw [hvx, hlc_at x, ← inv.leafCnt_eq x', ← inv.deg_eq y']; simp [hne_xy, x', y']
      · by_cases hvy : v.1 = y
        · rw [show e v = ⟨y', hy'u'⟩ from Subtype.ext (Subtype.ext hvy),
            ncard_leafNeighbors_suppressVertex_adj hG hcard_u'
              (fun h ↦ hne_xy (congrArg Subtype.val h).symm)
              (by rw [hnb_u', Set.pair_comm]) hy'u']
          change lc' v.1 = ((activeGraph s).leafNeighbors y').ncard +
            if ((activeGraph s).neighborSet x').ncard = 1 then 1 else 0
          rw [hvy, hlc_at y, ← inv.leafCnt_eq y', ← inv.deg_eq x']; simp [hne_xy.symm, x', y']
        · have hnadj : ¬ (activeGraph s).Adj (e v).1 u' := fun h ↦ by
            have hm : (e v).1 ∈ (activeGraph s).neighborSet u' := h.symm
            rw [hnb_u'] at hm
            exact hm.elim (fun h1 ↦ hvx (congrArg Subtype.val h1))
              (fun h2 ↦ hvy (congrArg Subtype.val h2))
          rw [ncard_leafNeighbors_suppressVertex_of_ne hG hcard_u' (e v) hnadj]
          change lc' v.1 = ((activeGraph s).leafNeighbors (e v).1).ncard
          rw [hlc_at v.1, ← inv.leafCnt_eq (e v).1]; simp [hvx, hvy]; rfl
    have hq_sub : ∀ v, v ∈ s.endSupQ → v ∈ q' := fun v hv ↦ by
      have hq1 : v ∈ q₁ := by dsimp only [q₁]; split_ifs <;> simp [hv]
      dsimp only [q']; split_ifs <;> simp [hq1]
    have hq_len' : q'.length ≤ s.endSupQ.length + 1 := by
      dsimp only [q', q₁]; split_ifs with h2 h1
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2; omega
      all_goals simp
    have hwork' : s'.work + aliveNbrLen s' + 10 * s'.rem +
        2 * (s'.deg2Q.length + s'.endSupQ.length) ≤ 20 * n := by
      have hanl' : aliveNbrLen s' + (s.nbrs u).length ≤ aliveNbrLen s + 2 :=
        aliveNbrLen_smooth_bound s hu hne_xy hxu hyu
      have hw_old := inv.work_bound; rw [hq, List.length_cons] at hw_old
      change s.work + ((s.nbrs u).length + 1) + 2 + aliveNbrLen s' + 10 * (s.rem - 1) +
        2 * (us.length + q'.length) ≤ 20 * n; omega
    refine ⟨{ rem_eq := hrem', rem_valid := Or.inr hrem_ge2, nbrs_symm := hnbrs_symm',
              nbrs_nodup := hnbrs_nodup', nbrs_irrefl := hnbrs_irrefl',
              tree_of_pos := fun _ ↦ hG', deg_eq := hdeg_eq', leafCnt_eq := hlc_eq',
              deg2Q_complete := fun v hv hd ↦ (List.mem_cons.mp
                (hq ▸ inv.deg2Q_complete v ((halive'_iff v).mp hv).1 hd)).resolve_left
                fun h ↦ ((halive'_iff v).mp hv).2 h
              endSupQ_complete := fun v hv h3 hlc ↦ by
                change v ∈ q'; change 3 ≤ s.deg v at h3; change s.deg v ≤ lc' v + 1 at hlc
                by_cases hxc : v = x ∧ s.deg y = 1
                · rcases hxc with ⟨rfl, hdy1⟩; dsimp only [q']
                  rw [ite_eq_left_iff.mpr fun h ↦ (h (by simp [hdy1, h3, hlc])).elim]
                  exact List.mem_cons_self
                · by_cases hyc : v = y ∧ s.deg x = 1
                  · rcases hyc with ⟨rfl, hdx1⟩; have hm1 : v ∈ q₁ := by
                      dsimp only [q₁]; rw [ite_eq_left_iff.mpr fun h ↦
                        (h (by simp [hdx1, h3, hlc])).elim]; exact List.mem_cons_self
                    dsimp only [q']; split_ifs <;> simp [hm1]
                  · exact hq_sub v (inv.endSupQ_complete v ((halive'_iff v).mp hv).1 h3
                      ((by simp [hlc_at v, hxc, hyc] : lc' v = s.leafCnt v) ▸ hlc))
              leaf_lift := fun v hv ↦ inv.leaf_lift (e v).1
                ((hG.isLeaf_suppressVertex_iff hcard_u' (e v)).mp ((e.isLeaf_iff v).mp hv))
              pairs_spec := inv.pairs_spec, pairs_disj := inv.pairs_disj
              hull_disj := fun p hp a b ha hb ↦
                inv.hull_disj p hp ((halive'_iff a).mp ha).1 ((halive'_iff b).mp hb).1
              lift_disj := fun hGs' _ _ _ _ hdisj ↦ inv.lift_disj hG
                (hG.disjoint_uniquePath_of_suppressVertex hcard_u'
                  (uniquePath_disjoint_of_embedding hGs' (hG.isTree_suppressVertex hcard_u')
                    e.toEmbedding hdisj))
              packing_sum := by
                change s.pairs.length + (activeGraph s').geodesicPackingNum = _
                rw [e.geodesicPackingNum_eq, geodesicPackingNum_suppressVertex hG hcard_u']
                exact inv.packing_sum
              work_bound := hwork' }, by
      change (s.rem - 1) + us.length + q'.length + 1 ≤ s.rem + s.deg2Q.length + s.endSupQ.length
      rw [hq, List.length_cons]; omega⟩
  · simp only [smoothStep, hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬(s.alive u = true ∧ s.deg u = 2) := fun ⟨h1, h2⟩ ↦ by simp [h1, h2] at hcond
    refine ⟨{ inv with
      deg2Q_complete := fun v hv hd ↦ by
        have hm := inv.deg2Q_complete v hv hd; rw [hq, List.mem_cons] at hm
        exact hm.resolve_left (fun h ↦ hnot (h ▸ ⟨hv, hd⟩))
      work_bound := by
        have hw := inv.work_bound; dsimp only [aliveNbrLen] at hw ⊢
        rw [hq, List.length_cons] at hw; omega }, by rw [hq, List.length_cons]; omega⟩

private lemma endSupStep_inv {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {s : TreeGpackState n} (inv : TreeGpackInv T hT s) (hd2 : s.deg2Q = []) (h3 : 3 ≤ s.rem)
    {p : Fin n} {ps : List (Fin n)} (hq : s.endSupQ = p :: ps) :
    let s' := endSupStep s p ps
    TreeGpackInv T hT s' ∧
      s'.rem + s'.deg2Q.length + s'.endSupQ.length + 1 ≤
        s.rem + s.deg2Q.length + s.endSupQ.length := by
  classical
  dsimp only
  by_cases hcond : (s.alive p && 3 ≤ s.deg p && s.deg p ≤ s.leafCnt p + 1) = true
  · have hcond' := hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
    obtain ⟨⟨hp, hp_deg⟩, hp_lc⟩ := hcond'
    let p' : {v : Fin n // s.alive v = true} := ⟨p, hp⟩
    have hpos : 0 < s.rem := by rw [inv.rem_eq]; exact Fintype.card_pos_iff.mpr ⟨p'⟩
    have hG := inv.tree_of_pos hpos
    have hdeg2_G : ∀ v : {v : Fin n // s.alive v = true},
        ((activeGraph s).neighborSet v).ncard ≠ 2 := fun v h ↦
      List.not_mem_nil (hd2 ▸ inv.deg2Q_complete v.1 v.2 ((inv.deg_eq v).trans h))
    have h3_G : 3 ≤ Nat.card {v : Fin n // s.alive v = true} := by
      rwa [Nat.card_eq_fintype_card, ← inv.rem_eq]
    obtain ⟨hact_nd, hact_iff, hact_len⟩ := active_nbrs_spec inv hp
    let active := (s.nbrs p).filter s.alive
    let L := active.filter (fun z ↦ s.deg z == 1)
    let NL := active.filter (fun z ↦ !(s.deg z == 1))
    have hL_nd : L.Nodup := hact_nd.filter _
    have hL_iff : ∀ z : Fin n, z ∈ L ↔
        ∃ hz : s.alive z = true, ⟨z, hz⟩ ∈ (activeGraph s).leafNeighbors p' := fun z ↦ by
      dsimp only [L, active]; rw [List.mem_filter, hact_iff, beq_iff_eq]
      exact ⟨fun ⟨⟨hz, hadj⟩, hdz⟩ ↦ ⟨hz, hadj, isLeaf_iff_ncard_neighborSet_eq_one.mpr
          ((inv.deg_eq ⟨z, hz⟩).symm.trans hdz)⟩,
        fun ⟨hz, hadj, hleaf⟩ ↦ ⟨⟨hz, hadj⟩, (inv.deg_eq ⟨z, hz⟩).trans
          (isLeaf_iff_ncard_neighborSet_eq_one.mp hleaf)⟩⟩
    have hL_len : L.length = s.leafCnt p := by
      rw [inv.leafCnt_eq p']
      exact (ncard_setOf_subtype_eq_length L hL_nd s.alive ((activeGraph s).leafNeighbors p')
        hL_iff).symm
    have hpart : L.length + NL.length = s.deg p := by
      simpa [L, NL, active, hact_len] using filter_length_partition active (fun z ↦ s.deg z == 1)
    have hNL_le1 : NL.length ≤ 1 := by omega
    have hL_ge2 : 2 ≤ L.length := by omega
    have hp_es : (activeGraph s).IsEndSupportVertex p' := by
      rw [isEndSupportVertex_iff]
      obtain ⟨z₀, hzm⟩ := List.exists_mem_of_ne_nil L (fun h ↦ by simp [h] at hL_ge2)
      obtain ⟨hz₀, hadj₀, hleaf₀⟩ := (hL_iff z₀).mp hzm
      refine ⟨⟨⟨z₀, hz₀⟩, hadj₀, hleaf₀⟩, fun a ha b hb ↦ ?_⟩
      have mem_nl : ∀ {v : {z : Fin n // s.alive z = true}},
          v ∈ (activeGraph s).neighborSet p' \ (activeGraph s).leafSet → v.1 ∈ NL := fun hv ↦ by
        dsimp only [NL, active]; rw [List.mem_filter, hact_iff]
        refine ⟨⟨_, hv.1⟩, ?_⟩
        rw [Bool.not_eq_true', beq_eq_false_iff_ne, inv.deg_eq _]
        exact mt isLeaf_iff_ncard_neighborSet_eq_one.mpr hv.2
      have ha_nl := mem_nl ha; have hb_nl := mem_nl hb; apply Subtype.ext
      rcases hNL : NL with _ | ⟨x, _ | _⟩
      · simp [hNL] at ha_nl
      · simp [hNL] at ha_nl hb_nl; exact ha_nl.trans hb_nl.symm
      · simp [hNL] at hNL_le1
    rcases hL_eq : L with _ | ⟨u₁, _ | ⟨u₂, Lrest⟩⟩
    · simp [hL_eq] at hL_ge2
    · simp [hL_eq] at hL_ge2
    · obtain ⟨hu₁, hadj_u₁, hleaf_u₁⟩ := (hL_iff u₁).mp (by rw [hL_eq]; simp)
      obtain ⟨hu₂, hadj_u₂, hleaf_u₂⟩ := (hL_iff u₂).mp (by rw [hL_eq]; simp)
      have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by
        rw [hL_eq, List.nodup_cons] at hL_nd; exact hL_nd.1 (h ▸ List.mem_cons_self)
      let u₁' : {v : Fin n // s.alive v = true} := ⟨u₁, hu₁⟩
      let u₂' : {v : Fin n // s.alive v = true} := ⟨u₂, hu₂⟩
      have hu₁' : u₁' ∈ (activeGraph s).leafNeighbors p' := ⟨hadj_u₁, hleaf_u₁⟩
      have hu₂' : u₂' ∈ (activeGraph s).leafNeighbors p' := ⟨hadj_u₂, hleaf_u₂⟩
      have hu₁₂' : u₁' ≠ u₂' := fun h ↦ hu₁₂ (congrArg Subtype.val h)
      let alive' := L.foldl (fun f z ↦ Function.update f z false)
        (Function.update s.alive p false)
      let rem' := s.rem - (1 + L.length)
      let pairs' := (u₁, u₂) :: s.pairs
      let R : Set {v : Fin n // s.alive v = true} :=
        (insert p' ((activeGraph s).leafNeighbors p'))ᶜ
      have halive'_iff : ∀ v : Fin n, alive' v = true ↔ s.alive v = true ∧ v ≠ p ∧ v ∉ L := by
        intro v; dsimp only [alive']; rw [foldl_update_false]
        by_cases hvL : v ∈ L <;> by_cases hvp : v = p <;> simp [hvL, hvp, Function.update_of_ne]
      have halive'_sub : ∀ v, alive' v = true → s.alive v = true := fun v hv ↦
        ((halive'_iff v).mp hv).1
      have halive'_p : alive' p = false := by
        dsimp only [alive']; rw [foldl_update_false]; split_ifs <;> simp
      have halive'_R : ∀ v : Fin n, alive' v = true ↔ ∃ hv : s.alive v = true, ⟨v, hv⟩ ∈ R := by
        intro v; rw [halive'_iff]
        exact ⟨fun ⟨hv, hvp, hvL⟩ ↦ ⟨hv, fun hm ↦ hm.elim (fun h ↦ hvp (congrArg Subtype.val h))
            fun h ↦ hvL ((hL_iff v).mpr ⟨hv, h⟩)⟩,
          fun ⟨hv, hvR⟩ ↦ ⟨hv, fun h ↦ hvR (Or.inl (Subtype.ext h)),
            fun h ↦ let ⟨_, hl⟩ := (hL_iff v).mp h; hvR (Or.inr hl)⟩⟩
      have hcard_sum : Fintype.card {v : Fin n // alive' v = true} + (1 + L.length) = s.rem := by
        have hp_not_L : p ∉ L.toFinset := fun h ↦ inv.nbrs_irrefl p hp
          (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1).1
        have hdisj : Disjoint (Finset.univ.filter fun v ↦ alive' v = true)
            (insert p L.toFinset) := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, halive'_iff,
            Finset.mem_insert, List.mem_toFinset] at hvA hvB; exact hvB.elim hvA.2.1 hvA.2.2
        have hunion : Finset.univ.filter (fun v ↦ alive' v = true) ∪ insert p L.toFinset =
            Finset.univ.filter (fun v ↦ s.alive v = true) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, List.mem_toFinset, halive'_iff]
          exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1)
              (fun h' ↦ h'.elim (fun hvp ↦ hvp.symm ▸ hp) (fun hl ↦ ((hL_iff v).mp hl).1)),
            fun hv ↦ if hvp : v = p then Or.inr (Or.inl hvp)
              else if hvL : v ∈ L then Or.inr (Or.inr hvL) else Or.inl ⟨hv, hvp, hvL⟩⟩
        have hsum := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_L,
          List.toFinset_card_of_nodup hL_nd] at hsum
        simp only [← Fintype.card_subtype] at hsum; have := inv.rem_eq; omega
      have hpairs_spec' : ∀ q ∈ pairs', T.IsLeaf q.1 ∧ T.IsLeaf q.2 ∧ q.1 ≠ q.2 := fun q hm ↦ by
        rw [List.mem_cons] at hm; rcases hm with rfl | hm
        · exact ⟨inv.leaf_lift u₁' hleaf_u₁, inv.leaf_lift u₂' hleaf_u₂, hu₁₂⟩
        · exact inv.pairs_spec q hm
      have hpairs_disj' : pairs'.Pairwise (fun q₁ q₂ ↦ ∀ w,
          w ∈ (hT.uniquePath q₁.1 q₁.2).support → w ∉ (hT.uniquePath q₂.1 q₂.2).support) :=
        List.pairwise_cons.mpr ⟨fun q hq_mem w hw1 hw2 ↦
          inv.hull_disj q hq_mem hu₁ hu₂ w hw2 hw1, inv.pairs_disj⟩
      have hgp_red := geodesicPackingNum_eraseEndSupport hG hdeg2_G h3_G hp_es hu₁' hu₂' hu₁₂'
      rcases hNL_eq : NL with _ | ⟨w, _ | ⟨w₂, NLrest⟩⟩
      · let s' : TreeGpackState n :=
          { s with
            alive := alive', rem := rem', endSupQ := ps, pairs := pairs',
            work := s.work + ((s.nbrs p).length + 1 + 1 + L.length) }
        have hs'_eq : endSupStep s p ps = s' := by
          simp only [endSupStep, hcond, ↓reduceIte]
          change (match L with | u₁ :: u₂ :: _ => _ | _ => _) = _
          rw [hL_eq, show (active.filter (fun z ↦ !(s.deg z == 1))) = [] from hNL_eq]
        rw [hs'_eq]
        have hsub_R : (activeGraph s).neighborSet p' ⊆ (activeGraph s).leafNeighbors p' := by
          intro z hz; have hz_act : z.1 ∈ active := (hact_iff z.1).mpr ⟨z.2, hz⟩
          by_cases hdz1 : s.deg z.1 = 1
          · exact ((hL_iff z.1).mp (List.mem_filter.mpr ⟨hz_act, beq_iff_eq.mpr hdz1⟩)).2
          · have hm : z.1 ∈ NL := List.mem_filter.mpr ⟨hz_act, by simp [hdz1]⟩
            simp [hNL_eq] at hm
        have hR_empty : R = ∅ := compl_endSupport_empty_of_neighborSet_subset hG hsub_R
        have hEmpty' : IsEmpty {v : Fin n // alive' v = true} := ⟨fun ⟨v, hv⟩ ↦ by
          obtain ⟨_, hvR⟩ := (halive'_R v).mp hv; rw [hR_empty] at hvR; exact hvR⟩
        have hrem'_zero : rem' = 0 := by
          have hc0 : Fintype.card {v : Fin n // alive' v = true} = 0 := Fintype.card_eq_zero
          omega
        have hanl : aliveNbrLen s' + (s.nbrs p).length ≤ aliveNbrLen s :=
          aliveNbrLen_delete_bound s hp alive' halive'_sub halive'_p
        have hpack' :
            pairs'.length + (activeGraph s').geodesicPackingNum = T.geodesicPackingNum := by
          have : IsEmpty R := Set.isEmpty_coe_sort.mpr hR_empty
          have hgp1 : (activeGraph s).geodesicPackingNum = 1 := by
            rw [hgp_red.1, geodesicPackingNum_of_isEmpty _]
          dsimp only [pairs']; rw [List.length_cons, geodesicPackingNum_of_isEmpty _, add_zero]
          have := inv.packing_sum; rw [hgp1] at this; omega
        refine ⟨
          { rem_eq := by simp [s', hrem'_zero], rem_valid := Or.inl hrem'_zero
            nbrs_symm := fun a _ ha ↦ (hEmpty'.false ⟨a, ha⟩).elim
            nbrs_nodup := fun v hv ↦ (hEmpty'.false ⟨v, hv⟩).elim
            nbrs_irrefl := fun v hv ↦ (hEmpty'.false ⟨v, hv⟩).elim
            tree_of_pos := fun h ↦ by simp [s', hrem'_zero] at h
            deg_eq := fun v ↦ (hEmpty'.false v).elim, leafCnt_eq := fun v ↦ (hEmpty'.false v).elim
            deg2Q_complete := fun v hv ↦ (hEmpty'.false ⟨v, hv⟩).elim
            endSupQ_complete := fun v hv ↦ (hEmpty'.false ⟨v, hv⟩).elim
            leaf_lift := fun v ↦ (hEmpty'.false v).elim, pairs_spec := hpairs_spec'
            pairs_disj := hpairs_disj', hull_disj := fun _ _ x _ hx ↦ (hEmpty'.false ⟨x, hx⟩).elim
            lift_disj := fun _ a ↦ (hEmpty'.false a).elim, packing_sum := hpack'
            work_bound := by
              have hw_old := inv.work_bound; rw [hq, List.length_cons] at hw_old
              change s.work + ((s.nbrs p).length + 1 + 1 + L.length) + aliveNbrLen s' +
                10 * rem' + 2 * (s.deg2Q.length + ps.length) ≤ 20 * n; omega }, ?_⟩
        change rem' + s.deg2Q.length + ps.length + 1 ≤ s.rem + s.deg2Q.length + s.endSupQ.length
        rw [hq, List.length_cons]; omega
      · have hw_filt := List.mem_filter.mp (hNL_eq ▸ List.mem_cons_self : w ∈ NL)
        have hw_ne1 : s.deg w ≠ 1 := by simpa using hw_filt.2
        obtain ⟨hw_alive, hadj_pw⟩ := (hact_iff w).mp hw_filt.1
        let w' : {v : Fin n // s.alive v = true} := ⟨w, hw_alive⟩
        have hw_ne2 : s.deg w ≠ 2 := fun h ↦
          List.not_mem_nil (hd2 ▸ inv.deg2Q_complete w hw_alive h)
        have hw_pos : 0 < s.deg w := by
          rw [inv.deg_eq w']; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p', hadj_pw.symm⟩
        have hw_ge3 : 3 ≤ s.deg w := by omega
        let dw := s.deg w - 1; let deg' := Function.update s.deg w dw
        let deg2Q' := if dw == 2 then [w] else []
        let endSupQ' := if dw == 2 then ps else if 3 ≤ dw && dw ≤ s.leafCnt w + 1
          then w :: ps else ps
        let s' : TreeGpackState n :=
          { s with
            alive := alive', rem := rem', deg := deg', deg2Q := deg2Q', endSupQ := endSupQ',
            pairs := pairs', work := s.work + ((s.nbrs p).length + 1 + 1 + L.length) + 1 }
        have hs'_eq : endSupStep s p ps = s' := by
          simp only [endSupStep, hcond, ↓reduceIte]
          change (match L with | u₁ :: u₂ :: _ => _ | _ => _) = _
          rw [hL_eq, show (active.filter (fun z ↦ !(s.deg z == 1))) = [w] from hNL_eq]
          dsimp only [s', deg2Q', endSupQ', dw, deg', pairs', rem', alive', L, active]
          by_cases h3w : s.deg w = 3 <;> simp [h3w, hw_ne2, hd2]
        rw [hs'_eq]
        have hs'_qlen : s'.deg2Q.length + s'.endSupQ.length ≤ ps.length + 1 := by
          dsimp only [s', deg2Q', endSupQ']; split_ifs <;> simp; omega
        have hwR : w' ∈ R := fun hm ↦ hm.elim
          (fun h ↦ (activeGraph s).ne_of_adj hadj_pw (Subtype.ext (congrArg Subtype.val h).symm))
          (fun h ↦ hw_ne1 ((inv.deg_eq w').trans (isLeaf_iff_ncard_neighborSet_eq_one.mp h.2)))
        have hTR : ((activeGraph s).induce R).IsTree :=
          hG.isTree_induce_compl_endSupport hp_es ⟨w', hwR⟩
        let e : activeGraph s' ≃g (activeGraph s).induce R :=
          { toFun := fun v ↦ ⟨⟨v.1, ((halive'_iff v.1).mp v.2).1⟩, ((halive'_R v.1).mp v.2).2⟩
            invFun := fun z ↦ ⟨z.1.1, (halive'_R z.1.1).mpr ⟨z.1.2, z.2⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := fun {a b} ↦ by
              simp only [induce_adj, activeGraph_adj]
              refine and_congr (not_congr
                ⟨fun h ↦ Subtype.ext ?_, fun h ↦ Subtype.ext ?_⟩) Iff.rfl
              · exact congrArg (fun z : {v : Fin n // s.alive v = true} ↦ z.1) h
              · exact congrArg (fun z : {v : Fin n // s'.alive v = true} ↦ z.1) h }
        have hG' : (activeGraph s').IsTree := e.isTree_iff.mpr hTR
        have hrem'_eq : s'.rem = Fintype.card {v : Fin n // s'.alive v = true} := by
          change s.rem - (1 + L.length) = Fintype.card {v : Fin n // alive' v = true}; omega
        have hw_alive' : s'.alive w = true := (halive'_R w).mpr ⟨hw_alive, hwR⟩
        have hdeg_eq' : ∀ v : {v : Fin n // s'.alive v = true},
            s'.deg v.1 = ((activeGraph s').neighborSet v).ncard := fun v ↦ by
          rw [ncard_neighborSet_of_iso e v]
          by_cases hvw : v.1 = w
          · have hadj' : (activeGraph s).Adj p' (e v).1 :=
              (Subtype.ext hvw : (e v).1 = w') ▸ hadj_pw
            rw [ncard_neighborSet_induce_compl_endSupport_adj (e v) hadj', ← inv.deg_eq (e v).1]
            change deg' v.1 = s.deg v.1 - 1; dsimp only [deg']; rw [hvw, Function.update_self]
          · have hnadj' : ¬ (activeGraph s).Adj p' (e v).1 := fun hadj ↦ by
              have hv_act : v.1 ∈ active := (hact_iff v.1).mpr ⟨(e v).1.2, hadj⟩
              have hv_nl : v.1 ∈ NL := List.mem_filter.mpr ⟨hv_act, by
                simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
                intro hd1; exact (e v).2 (Or.inr ((hL_iff v.1).mp (List.mem_filter.mpr
                  ⟨hv_act, beq_iff_eq.mpr hd1⟩)).2)⟩
              rw [hNL_eq, List.mem_singleton] at hv_nl; exact hvw hv_nl
            rw [ncard_neighborSet_induce_compl_endSupport_not_adj (e v) hnadj',
              ← inv.deg_eq (e v).1]
            change deg' v.1 = s.deg v.1; dsimp only [deg']; rw [Function.update_of_ne hvw]
        have hrem'_ge2 : 2 ≤ s'.rem := by
          have hdw := hdeg_eq' ⟨w, hw_alive'⟩
          change deg' w = _ at hdw; dsimp only [deg'] at hdw; rw [Function.update_self] at hdw
          obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp
            (by omega : 0 < ((activeGraph s').neighborSet ⟨w, hw_alive'⟩).ncard)
          rw [hrem'_eq]; exact Fintype.one_lt_card_iff.mpr
            ⟨⟨w, hw_alive'⟩, z, (activeGraph s').ne_of_adj hz⟩
        have hanl : aliveNbrLen s' + (s.nbrs p).length ≤ aliveNbrLen s :=
          aliveNbrLen_delete_bound s hp alive' halive'_sub halive'_p
        have hwork' : s'.work + aliveNbrLen s' + 10 * s'.rem +
            2 * (s'.deg2Q.length + s'.endSupQ.length) ≤ 20 * n := by
          have hw_old := inv.work_bound; rw [hq, List.length_cons] at hw_old
          change s.work + ((s.nbrs p).length + 1 + 1 + L.length) + 1 + aliveNbrLen s' +
            10 * (s.rem - (1 + L.length)) + 2 * (s'.deg2Q.length + s'.endSupQ.length) ≤ 20 * n
          omega
        refine ⟨
          { rem_eq := hrem'_eq, rem_valid := Or.inr hrem'_ge2
            nbrs_symm := fun a b ha hb ↦ inv.nbrs_symm (halive'_sub a ha) (halive'_sub b hb)
            nbrs_nodup := fun v hv ↦
              filter_alive_nodup halive'_sub (inv.nbrs_nodup v (halive'_sub v hv))
            nbrs_irrefl := fun v hv ↦ inv.nbrs_irrefl v (halive'_sub v hv)
            tree_of_pos := fun _ ↦ hG', deg_eq := hdeg_eq'
            leafCnt_eq := fun v ↦ by
              rw [← Set.ncard_image_of_injective _ e.injective, e.image_leafNeighbors,
                ncard_leafNeighbors_induce_compl_endSupport hG hdeg2_G hp_es (e v),
                ← inv.leafCnt_eq (e v).1]; rfl
            deg2Q_complete := fun v hv hdv ↦ by
              change deg' v = 2 at hdv; dsimp only [deg'] at hdv; by_cases hvw : v = w
              · rw [hvw, Function.update_self] at hdv; simp [s', deg2Q', hvw, beq_iff_eq.mpr hdv]
              · rw [Function.update_of_ne hvw] at hdv
                exact absurd (hd2 ▸ inv.deg2Q_complete v (halive'_sub v hv) hdv) List.not_mem_nil
            endSupQ_complete := fun v hv h3d hld ↦ by
              change 3 ≤ deg' v at h3d; change deg' v ≤ s.leafCnt v + 1 at hld
              dsimp only [deg'] at h3d hld; by_cases hvw : v = w
              · rw [hvw, Function.update_self] at h3d hld
                simp [s', endSupQ', hvw, beq_false_of_ne (by omega : dw ≠ 2), h3d, hld]
              · rw [Function.update_of_ne hvw] at h3d hld
                have hm := inv.endSupQ_complete v (halive'_sub v hv) h3d hld
                rw [hq, List.mem_cons] at hm
                have hvp : v ∈ ps := hm.resolve_left fun h ↦
                  Bool.false_ne_true (by change alive' v = true at hv; rwa [h, halive'_p] at hv)
                dsimp only [s', endSupQ']; split_ifs <;> simp [hvp]
            leaf_lift := fun v hv ↦ inv.leaf_lift (e v).1
              ((hG.isLeaf_induce_compl_endSupport_iff hdeg2_G hp_es (e v)).mp
                ((e.isLeaf_iff v).mp hv))
            pairs_spec := hpairs_spec', pairs_disj := hpairs_disj'
            hull_disj := fun q hq_mem x y hx hy ↦ by
              dsimp only [s', pairs'] at hq_mem; rw [List.mem_cons] at hq_mem
              rcases hq_mem with rfl | hq_old
              · exact inv.lift_disj hG (uniquePath_twoLeaf_disjoint_compl hG hu₁' hu₂' hu₁₂'
                  Set.Subset.rfl hTR (e ⟨x, hx⟩) (e ⟨y, hy⟩))
              · exact inv.hull_disj q hq_old (halive'_sub x hx) (halive'_sub y hy)
            lift_disj := fun hGs' _ _ _ _ hdisj ↦ inv.lift_disj hG
              (uniquePath_disjoint_of_embedding hTR hG (Embedding.induce R)
                (uniquePath_disjoint_of_embedding hGs' hTR e.toEmbedding hdisj))
            packing_sum := by
              have := inv.packing_sum; rw [hgp_red.1, ← e.geodesicPackingNum_eq] at this
              change ((u₁, u₂) :: s.pairs).length + (activeGraph s').geodesicPackingNum = _
              rw [List.length_cons]; omega
            work_bound := hwork' }, ?_⟩
        have hrem_dec : s'.rem + 3 ≤ s.rem := by dsimp only [s', rem']; omega
        rw [hq, List.length_cons, show s.deg2Q.length = 0 by simp [hd2]]; omega
      · simp [hNL_eq] at hNL_le1
  · have hcf : (s.alive p && 3 ≤ s.deg p && s.deg p ≤ s.leafCnt p + 1) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [endSupStep, hcf, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬(s.alive p = true ∧ 3 ≤ s.deg p ∧ s.deg p ≤ s.leafCnt p + 1) :=
      fun ⟨h1, h2, h3'⟩ ↦ by simp [h1, h2, h3'] at hcond
    refine ⟨{ inv with
      endSupQ_complete := fun v hv h3' hlc ↦ by
        have hm := inv.endSupQ_complete v hv h3' hlc; rw [hq, List.mem_cons] at hm
        exact hm.resolve_left (fun h ↦ hnot (h ▸ ⟨hv, h3', hlc⟩))
      work_bound := by
        have hw := inv.work_bound; dsimp only [aliveNbrLen] at hw ⊢
        rw [hq, List.length_cons] at hw; omega }, by rw [hq, List.length_cons]; omega⟩

private lemma treeGpackLoop_inv {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree} :
    ∀ (fuel : ℕ) (s : TreeGpackState n),
      TreeGpackInv T hT s → s.rem + s.deg2Q.length + s.endSupQ.length ≤ fuel →
      let s' := treeGpackLoop fuel s
      TreeGpackInv T hT s' ∧ s'.deg2Q = [] ∧ (s'.rem = 0 ∨ s'.rem = 2) := by
  intro fuel; induction fuel with
  | zero =>
    intro s inv hfuel; dsimp only [treeGpackLoop]
    exact ⟨inv, List.eq_nil_of_length_eq_zero (by omega), Or.inl (by omega)⟩
  | succ fuel ih =>
    intro s inv hfuel
    cases hq2 : s.deg2Q with
    | cons u us =>
      simp only [treeGpackLoop, hq2]; have ⟨inv', _⟩ := smoothStep_inv inv hq2
      exact ih (smoothStep s u us) inv' (by omega)
    | nil =>
      by_cases h3 : 3 ≤ s.rem
      · cases hqes : s.endSupQ with
        | cons p ps =>
          simp only [treeGpackLoop, hq2, h3, ↓reduceIte, hqes]
          have ⟨inv', _⟩ := endSupStep_inv inv hq2 h3 hqes
          exact ih (endSupStep s p ps) inv' (by omega)
        | nil =>
          exfalso; classical
          have hG := inv.tree_of_pos (by omega)
          have h3_G : 3 ≤ Nat.card {v : Fin n // s.alive v = true} := by
            rwa [Nat.card_eq_fintype_card, ← inv.rem_eq]
          obtain ⟨p', hp'_es⟩ := hG.exists_isEndSupportVertex (by omega)
          have hdeg2_G : ∀ v : {v : Fin n // s.alive v = true},
              ((activeGraph s).neighborSet v).ncard ≠ 2 := fun v h ↦
            List.not_mem_nil (hq2 ▸ inv.deg2Q_complete v.1 v.2 ((inv.deg_eq v).trans h))
          have hsub_u : (activeGraph s).neighborSet p' ⊆ (activeGraph s).leafNeighbors p' ∪
              ((activeGraph s).neighborSet p' \ (activeGraph s).leafSet) := fun z hz ↦
            if hzl : (activeGraph s).IsLeaf z then Or.inl ⟨hz, hzl⟩ else Or.inr ⟨hz, hzl⟩
          have := Set.ncard_le_one_iff_subsingleton.mpr (isEndSupportVertex_iff.mp hp'_es).2
          have := Set.ncard_le_ncard hsub_u (Set.toFinite _)
          have := Set.ncard_union_le ((activeGraph s).leafNeighbors p')
            ((activeGraph s).neighborSet p' \ (activeGraph s).leafSet)
          have := two_le_ncard_leafNeighbors_of_isEndSupportVertex hG hdeg2_G h3_G hp'_es
          have hsub_ln : (activeGraph s).leafNeighbors p' ⊆ (activeGraph s).neighborSet p' :=
            fun _ hz ↦ (mem_leafNeighbors_iff.mp hz).1
          have := Set.ncard_le_ncard hsub_ln (Set.toFinite _); have := hdeg2_G p'
          exact List.not_mem_nil (hqes ▸ inv.endSupQ_complete p'.1 p'.2
            (by rw [inv.deg_eq p']; omega) (by rw [inv.deg_eq p', inv.leafCnt_eq p']; omega))
      · have hs'_eq : treeGpackLoop (fuel + 1) s = s := by
          simp only [treeGpackLoop, hq2, h3, ↓reduceIte]
        dsimp only; rw [hs'_eq]
        exact ⟨inv, hq2, by rcases inv.rem_valid with h0 | h2 <;> [exact Or.inl h0; omega]⟩

end Invariants

/-! ### 4. Main Correctness & Complexity Theorem (`thm:tree`) and Concrete Witnesses -/

section MainTheorem

private lemma isGpackSet_of_pairs {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (pairs : List (Fin n × Fin n))
    (hspec : ∀ p ∈ pairs, T.IsLeaf p.1 ∧ T.IsLeaf p.2 ∧ p.1 ≠ p.2)
    (hdisj : pairs.Pairwise
      (fun p q ↦ ∀ w, w ∈ (hT.uniquePath p.1 p.2).support → w ∉ (hT.uniquePath q.1 q.2).support))
    (hcard : pairs.length = T.geodesicPackingNum) :
    let f : Fin n × Fin n → Σ x y : Fin n, T.Walk x y := fun p ↦ ⟨p.1, p.2, hT.uniquePath p.1 p.2⟩
    let ℱ := (pairs.map f).toFinset
    IsGpackSet T ℱ ∧ ℱ.card = pairs.length := by
  classical
  intro f ℱ
  have hp_nd : (pairs.map f).Nodup := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
    (hdisj.imp fun {a b} h hab ↦ h a.1 (Walk.start_mem_support _)
      (by rw [show a.1 = b.1 from congrArg Sigma.fst hab]; exact Walk.start_mem_support _)))
  have hℱ_card : ℱ.card = pairs.length := by
    rw [List.toFinset_card_of_nodup hp_nd, List.length_map]
  have hpack : T.IsGeodesicPacking (ℱ : Set _) := by
    refine ⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hne w hw₁ hw₂ ↦ ?_⟩
    · simp only [ℱ, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hP
      obtain ⟨p, hp, rfl⟩ := hP; obtain ⟨h1, h2, hne⟩ := hspec p hp
      exact hT.isMaximalGeodesic_uniquePath_of_isLeaf h1 h2 hne
    · simp only [ℱ, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hP₁ hP₂
      obtain ⟨p₁, hp₁, rfl⟩ := hP₁; obtain ⟨p₂, hp₂, rfl⟩ := hP₂
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp₁
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp₂
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (List.pairwise_iff_getElem.mp hdisj i j hi hj hij) w hw₁ hw₂
      · exact hne rfl
      · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hji) w hw₂ hw₁
  exact ⟨(isGpackSet_iff T ℱ).mpr ⟨hpack, hℱ_card.trans hcard⟩, hℱ_card⟩

/-- **Theorem `thm:tree` (`treeGpackAlgorithm_spec`)**: for every `n ≥ 2`, tree `T` on `Fin n`,
and adjacency-list representation `A.Represents T`, `treeGpackAlgorithm A` returns leaf endpoint
pairs defining a `gpack`-set `ℱ` of `T` with `ℱ.card = pairs.length` in `work ≤ 32 * n`. -/
theorem treeGpackAlgorithm_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (hn : 2 ≤ n) :
    let res := treeGpackAlgorithm A
    let pairs := res.1
    let work := res.2
    let ℱ : Finset (Σ u v : Fin n, T.Walk u v) :=
      (pairs.map fun (u, v) ↦ ⟨u, v, hT.uniquePath u v⟩).toFinset
    (∀ p ∈ pairs, p.1 ≠ p.2 ∧ T.IsLeaf p.1 ∧ T.IsLeaf p.2) ∧
      IsGpackSet T ℱ ∧ ℱ.card = pairs.length ∧ work ≤ 32 * n := by
  classical
  have hinit := initState_inv hA hT hn
  have hfuel : (initState A).rem + (initState A).deg2Q.length + (initState A).endSupQ.length ≤
      3 * n + 1 := by
    have hq_le := filter_length_disjoint_add_le (List.finRange n) (fun v ↦ (A.adj v).length == 2)
      (fun v ↦ 3 ≤ (A.adj v).length &&
        (A.adj v).length ≤ (initLeafCntFold A (List.finRange n) (fun _ ↦ 0) 0).1 v + 1)
      fun x ⟨h1, h2⟩ ↦ by
        simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
    rw [List.length_finRange] at hq_le; rw [initState_def]; dsimp only; omega
  obtain ⟨inv, _, hrem_end⟩ := treeGpackLoop_inv (3 * n + 1) (initState A) hinit hfuel
  let s := treeGpackLoop (3 * n + 1) (initState A); change TreeGpackInv T hT s at inv
  rcases hrem_end with h0 | h2
  · have hEmpty : IsEmpty {v : Fin n // s.alive v = true} :=
      Fintype.card_eq_zero_iff.mp (by rw [← inv.rem_eq, h0])
    have hcard : s.pairs.length = T.geodesicPackingNum := by
      have := inv.packing_sum; rw [geodesicPackingNum_of_isEmpty _, add_zero] at this; exact this
    have ⟨hgpack, hfc⟩ := isGpackSet_of_pairs hT s.pairs inv.pairs_spec inv.pairs_disj hcard
    rw [show treeGpackAlgorithm A = (s.pairs, s.work) by simp [treeGpackAlgorithm_def, s, h0]]
    exact ⟨fun p hp ↦ let ⟨h1, h2, hne⟩ := inv.pairs_spec p hp; ⟨hne, h1, h2⟩,
      hgpack, hfc, by have := inv.work_bound; omega⟩
  · change s.rem = 2 at h2; let abList := (List.finRange n).filter s.alive
    have hab_nd : abList.Nodup := (List.nodup_finRange n).filter _
    have hab_len : abList.length = 2 := by
      have hcard_ab := ncard_setOf_subtype_eq_length abList hab_nd s.alive Set.univ
        (fun x ↦ by simp [abList])
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← inv.rem_eq, h2] at hcard_ab
      exact hcard_ab.symm
    obtain ⟨a, b, hab_eq⟩ := List.length_eq_two.mp hab_len
    have ha : s.alive a = true := (List.mem_filter.mp (show a ∈ abList by rw [hab_eq]; simp)).2
    have hb : s.alive b = true := (List.mem_filter.mp (show b ∈ abList by rw [hab_eq]; simp)).2
    have hab_ne : a ≠ b := fun h ↦ by
      rw [hab_eq, List.nodup_cons] at hab_nd; exact hab_nd.1 (h ▸ List.mem_cons_self)
    have hG := inv.tree_of_pos (by omega)
    have hcard_G : Nat.card {v : Fin n // s.alive v = true} = 2 := by
      rw [Nat.card_eq_fintype_card, ← inv.rem_eq, h2]
    have hspec' : ∀ p ∈ (a, b) :: s.pairs, T.IsLeaf p.1 ∧ T.IsLeaf p.2 ∧ p.1 ≠ p.2 := by
      intro p hp; rw [List.mem_cons] at hp; rcases hp with rfl | hp
      · exact ⟨inv.leaf_lift ⟨a, ha⟩ (isLeaf_of_isTree_of_card_eq_two hG hcard_G _),
          inv.leaf_lift ⟨b, hb⟩ (isLeaf_of_isTree_of_card_eq_two hG hcard_G _), hab_ne⟩
      · exact inv.pairs_spec p hp
    have hdisj' : ((a, b) :: s.pairs).Pairwise (fun p q ↦ ∀ w,
        w ∈ (hT.uniquePath p.1 p.2).support → w ∉ (hT.uniquePath q.1 q.2).support) :=
      List.pairwise_cons.mpr ⟨fun q hq w hw1 hw2 ↦ inv.hull_disj q hq ha hb w hw2 hw1,
        inv.pairs_disj⟩
    have hcard' : ((a, b) :: s.pairs).length = T.geodesicPackingNum := by
      have := inv.packing_sum; rw [geodesicPackingNum_eq_one_of_card_eq_two hG hcard_G] at this
      simpa [List.length_cons] using this
    have ⟨hgpack, hfc⟩ := isGpackSet_of_pairs hT ((a, b) :: s.pairs) hspec' hdisj' hcard'
    rw [show treeGpackAlgorithm A = ((a, b) :: s.pairs, s.work + n) by
      simp [treeGpackAlgorithm_def, s, h2, abList, hab_eq]]
    exact ⟨fun p hp ↦ let ⟨h1, h2, hne⟩ := hspec' p hp; ⟨hne, h1, h2⟩,
      hgpack, hfc, by have := inv.work_bound; rw [h2] at this; omega⟩

/-- Full correctness and linear-time bound of `treeGpackPairsFull A` for all finite trees `T` on
`Fin n` (including `n = 1`). -/
theorem treeGpackPairsFull_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) :
    let res := treeGpackPairsFull A
    let pairs := res.1
    let work := res.2
    let ℱ : Finset (Σ u v : Fin n, T.Walk u v) :=
      (pairs.map fun (u, v) ↦ ⟨u, v, hT.uniquePath u v⟩).toFinset
    IsGpackSet T ℱ ∧ ℱ.card = pairs.length ∧ work ≤ 32 * n := by
  have _ : Nonempty (Fin n) := hT.connected.nonempty
  have hn_pos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  by_cases hn1 : n = 1
  · subst hn1
    have hmax : (hT.uniquePath (0 : Fin 1) 0).IsMaximalGeodesic := by
      rw [hT.uniquePath_self, Walk.isMaximalGeodesic_iff_forall_adj]
      exact ⟨Walk.isGeodesic_nil, fun w _ ↦ by rw [Subsingleton.elim w 0],
        fun w _ ↦ by rw [Subsingleton.elim w 0]⟩
    have hgp1 := (geodesicPackingNum_and_transversalNum_of_card_eq_one hT (by simp)).1
    simp only [treeGpackPairsFull_def, ↓reduceDIte, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    refine ⟨(isGpackSet_iff T _).mpr ⟨Finset.coe_singleton _ ▸ isGeodesicPacking_singleton hmax,
      by simp [hgp1]⟩, by simp, by omega⟩
  · simp only [treeGpackPairsFull_def, hn1, ↓reduceDIte]
    exact (treeGpackAlgorithm_spec hA hT (by omega)).2

/-- Concrete `decide`-verified execution on `pathGraph 4` (`P₄`). -/
theorem treeGpackAlgorithm_pathGraph_four :
    treeGpackAlgorithm (pathGraphAdjList 4) = ([(0, 3)], 33) ∧ 33 ≤ 32 * 4 := by
  decide

/-- Concrete `decide`-verified execution on `pathGraph 1` (`K₁`, returning empty list `[]`). -/
theorem treeGpackAlgorithm_pathGraph_one :
    treeGpackAlgorithm (pathGraphAdjList 1) = ([], 4) := by
  decide

/-- Computable adjacency list for a `7`-vertex non-star tree (`0-1, 0-2, 0-3, 3-4, 4-5, 4-6`). -/
def treeSevenAdjList : AdjListGraph 7 where
  adj | 0 => [1, 2, 3] | 1 => [0] | 2 => [0] | 3 => [0, 4] | 4 => [3, 5, 6] | 5 => [4] | 6 => [4]

/-- Definitional expansion of `treeSevenAdjList`. -/
theorem treeSevenAdjList_def (i : Fin 7) :
    treeSevenAdjList.adj i = match i with
      | 0 => [1, 2, 3] | 1 => [0] | 2 => [0] | 3 => [0, 4]
      | 4 => [3, 5, 6] | 5 => [4] | 6 => [4] := by
  fin_cases i <;> rfl

/-- The `7`-vertex non-star tree corresponding to `treeSevenAdjList`. -/
def treeSevenGraph : SimpleGraph (Fin 7) where
  Adj a b := b ∈ treeSevenAdjList.adj a
  symm := ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> revert h <;> decide⟩

/-- Definitional expansion of `treeSevenGraph`. -/
theorem treeSevenGraph_def (a b : Fin 7) :
    treeSevenGraph.Adj a b ↔ b ∈ treeSevenAdjList.adj a := Iff.rfl

private instance instDecidableRelTreeSevenGraphAdj : DecidableRel treeSevenGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (b ∈ treeSevenAdjList.adj a))

/-- Concrete `decide`-verified witness on `treeSevenGraph` exercising initial smoothing,
end-support deletion, post-deletion `3 → 2` degree drop, secondary smoothing, and `rem = 2`
termination. -/
theorem treeGpackAlgorithm_seven_witness :
    treeGpackAlgorithm treeSevenAdjList = ([(5, 6), (1, 2)], 60) ∧
      ∃ ℱ : Finset (Σ u v : Fin 7, treeSevenGraph.Walk u v),
        IsGpackSet treeSevenGraph ℱ ∧ ℱ.card = 2 := by
  have hrep : treeSevenAdjList.Represents treeSevenGraph :=
    fun u ↦ ⟨by fin_cases u <;> decide, fun _ ↦ Iff.rfl⟩
  have htree : treeSevenGraph.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨Connected.mk fun a b ↦ ?_, ?_⟩
    · have to3 : treeSevenGraph.Reachable 0 3 := Adj.reachable (by decide)
      have to4 : treeSevenGraph.Reachable 0 4 := to3.trans (Adj.reachable (by decide))
      have to0 : ∀ x : Fin 7, treeSevenGraph.Reachable 0 x := fun x ↦ by
        fin_cases x <;> first
          | exact .refl 0 | exact Adj.reachable (by decide)
          | exact to3.trans (Adj.reachable (by decide))
          | exact to4.trans (Adj.reachable (by decide))
      exact (to0 a).symm.trans (to0 b)
    · rw [show Nat.card treeSevenGraph.edgeSet = treeSevenGraph.edgeFinset.card by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset],
        Nat.card_fin]; decide
  have hspec := treeGpackAlgorithm_spec hrep htree (by omega)
  have heval : treeGpackAlgorithm treeSevenAdjList = ([(5, 6), (1, 2)], 60) := by decide
  refine ⟨heval, _, hspec.2.1, ?_⟩; rw [hspec.2.2.1, heval]; rfl

end MainTheorem

end Papers.arxiv_2210_15325
