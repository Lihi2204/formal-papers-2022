module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Intersection
public import Papers.arxiv_2212_00508.RankOracles
public import Papers.arxiv_2212_00508.DijkstraRelax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Rank-Oracle BFS and Cunningham's Distance Bound for Unweighted Matroid Intersection

This module provides the `O(n log n)` rank-oracle breadth-first search (`unweightedBfsProg`)
over the unweighted exchange digraph `H(M₁, M₂, I)` and Cunningham's layer-cut distance bound
(`cunningham_gap_bound`), supporting the `O(n √r log n)` unweighted matroid intersection
algorithm of Chakrabarty et al. (2019) and Cunningham (1986) cited in Section 2
(`main.tex:288-295`) of Ta-Wei Tu, *Subquadratic Weighted Matroid Intersection Under Rank
Oracles* (`arXiv:2212.00508`).

## Main definitions

* `filterIndepInsert`: filters candidates `x ∉ I` with `insert x I ∈ I_M` via rank queries.
* `BfsState`, `bfsStep`, `bfsLoop`, `unweightedBfsProg`: `O(n log n)` rank-oracle BFS.
* `BfsValid`: layer distance validity (sources at `0`, parity, 1-Lipschitz arcs, exactness).

## Main results

* `unweightedBfsProg_spec`: correctness and `≤ 4 * vs.length * (Nat.log 2 vs.length + 1)`
  query bound of `unweightedBfsProg`.
* `cunningham_gap_bound`: if every `X₁(I)`-to-`X₂(I)` walk has `≥ 2k` arcs (`k ≥ 1`), then
  every common independent set `J ⊆ V` satisfies `k * (J.card - I.card) ≤ I.card`.
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib Cslib.Algorithms.Lean.Matroid

section BfsProgram

/-- Filter candidates `cands` (assumed disjoint from `I`) to those with `insert x I` independent
in the matroid accessed by `RankQuery α`, using `cands.length` rank queries. -/
def filterIndepInsert {α : Type} [DecidableEq α] (I : Finset α) :
    List α → FreeM (RankQuery α) (List α)
  | [] => pure []
  | x :: xs => do
    let r ← RankQuery.ask (insert x I)
    let rest ← filterIndepInsert I xs
    pure (if r == I.card + 1 then x :: rest else rest)

/-- State of the flat-loop rank-oracle BFS over `H(M₁, M₂, I)`. -/
structure BfsState (α : Type) where
  /-- Remaining vertices in the current BFS layer `depth`. -/
  cur : List α
  /-- Newly discovered vertices in layer `depth + 1`. -/
  next : List α
  /-- Index of the current BFS layer. -/
  depth : ℕ
  /-- Unvisited vertices inside `I`. -/
  unvI : List α
  /-- Unvisited vertices outside `I`. -/
  unvO : List α
  /-- Assigned BFS distance from `X₁(I)`. -/
  dist : α → Option ℕ

/-- Single step of `bfsLoop`: either advances to the next layer (`0` queries) or makes one
`findExchange` call (`≤ Nat.log 2 n + 1` queries) discovering a vertex or finishing the head
of `cur`. -/
def bfsStep {α : Type} [DecidableEq α] (I : Finset α) (st : BfsState α) :
    FreeM (RankPairQuery α) (BfsState α × Bool) :=
  match st.cur with
  | [] =>
    match st.next with
    | [] => pure (st, false)
    | _ :: _ => pure ({ st with cur := st.next, next := [], depth := st.depth + 1 }, true)
  | u :: us =>
    if st.depth % 2 = 0 then do
      let v? ← RankPairQuery.liftRight (findExchangeIn I st.unvI u (fun _ ↦ (0 : ℕ)))
      match v? with
      | some v =>
        pure ({ st with
          next := v :: st.next
          unvI := st.unvI.erase v
          dist := Function.update st.dist v (some (st.depth + 1)) }, true)
      | none => pure ({ st with cur := us }, true)
    else do
      let v? ← RankPairQuery.liftLeft (findExchangeOut I st.unvO u (fun _ ↦ (0 : ℕ)))
      match v? with
      | some v =>
        pure ({ st with
          next := v :: st.next
          unvO := st.unvO.erase v
          dist := Function.update st.dist v (some (st.depth + 1)) }, true)
      | none => pure ({ st with cur := us }, true)

/-- Bounded-fuel BFS loop over `H(M₁, M₂, I)`. -/
def bfsLoop {α : Type} [DecidableEq α] (I : Finset α) :
    ℕ → BfsState α → FreeM (RankPairQuery α) (BfsState α)
  | 0, st => pure st
  | fuel + 1, st => do
    let (st', cont) ← bfsStep I st
    if cont then bfsLoop I fuel st' else pure st'

/-- Compute the minimum `Option ℕ` distance assigned to any vertex in `sinks`. -/
def minSinkDist {α : Type*} (dist : α → Option ℕ) : List α → Option ℕ
  | [] => none
  | t :: ts =>
    match dist t, minSinkDist dist ts with
    | none, acc => acc
    | some d, none => some d
    | some d, some a => some (min d a)

/-- Full `O(n log n)` rank-oracle BFS over `H(M₁, M₂, I)`. Returns `(X₁, X₂, dist, minDist)`. -/
def unweightedBfsProg {α : Type} [DecidableEq α] (vs : List α) (I : Finset α) :
    FreeM (RankPairQuery α) (List α × List α × (α → Option ℕ) × Option ℕ) := do
  let outI := vs.filter (fun x ↦ decide (x ∉ I))
  let x1 ← RankPairQuery.liftLeft (filterIndepInsert I outI)
  let x2 ← RankPairQuery.liftRight (filterIndepInsert I outI)
  let initDist : α → Option ℕ := fun x ↦ if x ∈ x1 then some 0 else none
  let st₀ : BfsState α :=
    { cur := x1
      next := []
      depth := 0
      unvI := vs.filter (fun x ↦ decide (x ∈ I))
      unvO := outI.filter (fun x ↦ decide (x ∉ x1))
      dist := initDist }
  let st ← bfsLoop I (3 * vs.length + 1) st₀
  pure (x1, x2, st.dist, minSinkDist st.dist x2)

end BfsProgram

section BfsProof

variable {α : Type} [DecidableEq α]

private lemma indep_insert_iff_rk_eq {M : Matroid α} {I : Finset α} {x : α}
    (hxI : x ∉ I) :
    M.Indep ((insert x I : Finset α) : Set α) ↔
      (M.eRk ((insert x I : Finset α) : Set α)).toNat = I.card + 1 := by
  have hfin : ((insert x I : Finset α) : Set α).Finite := (insert x I).finite_toSet
  have hlt : M.eRk ((insert x I : Finset α) : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite hfin).eRk_lt_top.ne
  rw [M.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_insert_of_notMem hxI, ← ENat.natCast_inj, ENat.natCast_toNat hlt]

private theorem filterIndepInsert_spec {M : Matroid α} {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM : RankQuery.ImplementsMatroid oracle M) (I : Finset α) :
    ∀ cands : List α, cands.Nodup → (∀ x ∈ cands, x ∉ I) →
      let res := (filterIndepInsert I cands).eval oracle
      res.Nodup ∧
      (∀ x, x ∈ res ↔ x ∈ cands ∧ M.Indep ((insert x I : Finset α) : Set α)) ∧
      (filterIndepInsert I cands).countQueries oracle = cands.length := by
  intro cands
  induction cands with
  | nil =>
    intro _ _
    simp [filterIndepInsert]
  | cons x xs ih =>
    intro hnd hnotI
    obtain ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hxI : x ∉ I := hnotI x List.mem_cons_self
    obtain ⟨hih_nd, hih_mem, hih_q⟩ :=
      ih hnd_xs (fun z hz ↦ hnotI z (List.mem_cons_of_mem x hz))
    have hq_val : oracle (RankQuery.rank (insert x I)) =
        (M.eRk ((insert x I : Finset α) : Set α)).toNat := hM (insert x I)
    simp only [filterIndepInsert, FreeM.eval_bind, RankQuery.eval_ask, FreeM.eval_pure,
      FreeM.countQueries_bind, RankQuery.countQueries_ask, FreeM.countQueries_pure,
      add_zero, hq_val]
    have hiff := indep_insert_iff_rk_eq (M := M) hxI
    refine ⟨?_, ?_, by rw [hih_q]; simp [Nat.add_comm]⟩
    · split_ifs
      · exact List.nodup_cons.mpr ⟨fun hxres ↦ hx_not_xs ((hih_mem x).mp hxres).1, hih_nd⟩
      · exact hih_nd
    · intro z
      split_ifs with hr
      · have hxind : M.Indep ((insert x I : Finset α) : Set α) := hiff.mpr (beq_iff_eq.mp hr)
        simp only [List.mem_cons, hih_mem]
        constructor
        · rintro (rfl | ⟨hzxs, hzind⟩)
          · exact ⟨Or.inl rfl, hxind⟩
          · exact ⟨Or.inr hzxs, hzind⟩
        · rintro ⟨rfl | hzxs, hzind⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzxs, hzind⟩
      · have hxnot : ¬ M.Indep ((insert x I : Finset α) : Set α) := fun h ↦
          hr (beq_iff_eq.mpr (hiff.mp h))
        rw [hih_mem]
        constructor
        · rintro ⟨hzxs, hzind⟩; exact ⟨List.mem_cons_of_mem x hzxs, hzind⟩
        · rintro ⟨hzmem, hzind⟩
          rcases List.mem_cons.mp hzmem with rfl | hzxs
          · exact absurd hzind hxnot
          · exact ⟨hzxs, hzind⟩

/-- Exactness and 1-Lipschitz validity of a BFS distance function `dist` on `H(M₁, M₂, I)`. -/
def BfsValid (M₁ M₂ : Matroid α) (V I : Finset α) (dist : α → Option ℕ) : Prop :=
  (∀ x, dist x = some 0 ↔ IsExchSource M₁ V I x) ∧
  (∀ x k, dist x = some k →
    x ∈ V ∧ (k % 2 = 0 ↔ x ∉ I) ∧
    ∃ p : List α, ∃ hne : p ≠ [],
      IsExchSource M₁ V I (p.head hne) ∧ p.getLast hne = x ∧
      IsExchWalk M₁ M₂ V I p ∧ p.length = k + 1) ∧
  (∀ u v k, IsExchArc M₁ M₂ V I u v → dist u = some k →
    ∃ j, dist v = some j ∧ j ≤ k + 1)

theorem bfsValid_iff {M₁ M₂ : Matroid α} {V I : Finset α} {dist : α → Option ℕ} :
    BfsValid M₁ M₂ V I dist ↔
      (∀ x, dist x = some 0 ↔ IsExchSource M₁ V I x) ∧
      (∀ x k, dist x = some k →
        x ∈ V ∧ (k % 2 = 0 ↔ x ∉ I) ∧
        ∃ p : List α, ∃ hne : p ≠ [],
          IsExchSource M₁ V I (p.head hne) ∧ p.getLast hne = x ∧
          IsExchWalk M₁ M₂ V I p ∧ p.length = k + 1) ∧
      (∀ u v k, IsExchArc M₁ M₂ V I u v → dist u = some k →
        ∃ j, dist v = some j ∧ j ≤ k + 1) := Iff.rfl

/-- Any walk from `X₁(I)` to `x` has length `≥ d + 1` where `dist x = some d`. -/
theorem BfsValid.walk_dist_le {M₁ M₂ : Matroid α} {V I : Finset α} {dist : α → Option ℕ}
    (hb : BfsValid M₁ M₂ V I dist) :
    ∀ p : List α, ∀ hne : p ≠ [],
      IsExchSource M₁ V I (p.head hne) → IsExchWalk M₁ M₂ V I p →
      ∃ d, dist (p.getLast hne) = some d ∧ d + 1 ≤ p.length := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton p y ih =>
    intro hne hsrc hwalk
    by_cases hp : p = []
    · subst hp
      simp only [List.nil_append, List.head_cons, List.getLast_singleton, List.length_singleton]
        at hsrc ⊢
      exact ⟨0, hb.1 y |>.mpr hsrc, le_rfl⟩
    · have hsrc_p : IsExchSource M₁ V I (p.head hp) := by
        rwa [List.head_append_of_ne_nil hp] at hsrc
      have hchain_app : List.IsChain (IsExchArc M₁ M₂ V I) (p ++ [y]) := hwalk.2
      have hchain_p : List.IsChain (IsExchArc M₁ M₂ V I) p := by
        rw [List.isChain_append] at hchain_app; exact hchain_app.1
      have hwalk_p : IsExchWalk M₁ M₂ V I p :=
        ⟨fun z hz ↦ hwalk.1 z (List.mem_append_left _ hz), hchain_p⟩
      obtain ⟨dp, hdp, hdp_le⟩ := ih hp hsrc_p hwalk_p
      have harc : IsExchArc M₁ M₂ V I (p.getLast hp) y := by
        rw [List.isChain_append] at hchain_app
        exact hchain_app.2.2 (p.getLast hp) (by simp [List.getLast?_eq_some_getLast hp])
          y (by simp)
      obtain ⟨dy, hdy, hdy_le⟩ := hb.2.2 (p.getLast hp) y dp harc hdp
      refine ⟨dy, by simpa using hdy, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega

private structure BfsInv (M₁ M₂ : Matroid α) (V I : Finset α) (st : BfsState α) : Prop where
  hcur_nd : st.cur.Nodup
  hnext_nd : st.next.Nodup
  hunvI_nd : st.unvI.Nodup
  hunvO_nd : st.unvO.Nodup
  hcur_dist : ∀ u ∈ st.cur, st.dist u = some st.depth
  hnext_dist : ∀ u ∈ st.next, st.dist u = some (st.depth + 1)
  hdist_le : ∀ u k, st.dist u = some k → k ≤ st.depth + 1
  hdist_eq_next : ∀ u, st.dist u = some (st.depth + 1) → u ∈ st.next
  hunvI_iff : ∀ u, u ∈ st.unvI ↔ u ∈ I ∧ st.dist u = none
  hunvO_iff : ∀ u, u ∈ st.unvO ↔ u ∈ V \ I ∧ st.dist u = none
  hsrc : ∀ u, st.dist u = some 0 ↔ IsExchSource M₁ V I u
  hreach : ∀ u k, st.dist u = some k →
    u ∈ V ∧ (k % 2 = 0 ↔ u ∉ I) ∧
    ∃ p : List α, ∃ hne : p ≠ [],
      IsExchSource M₁ V I (p.head hne) ∧ p.getLast hne = u ∧
      IsExchWalk M₁ M₂ V I p ∧ p.length = k + 1
  hclosed : ∀ u v k, IsExchArc M₁ M₂ V I u v → st.dist u = some k →
    (k < st.depth ∨ (k = st.depth ∧ u ∉ st.cur)) →
    ∃ j, st.dist v = some j ∧ j ≤ k + 1

private def bfsFuelPot (st : BfsState α) : ℕ :=
  3 * (st.unvI.length + st.unvO.length) + 2 * st.next.length + st.cur.length

private def bfsQueryPot (st : BfsState α) : ℕ :=
  2 * (st.unvI.length + st.unvO.length) + st.next.length + st.cur.length

private lemma append_arc_walk {M₁ M₂ : Matroid α} {V I : Finset α} {u v : α} {p : List α}
    (hne : p ≠ []) (hsrc : IsExchSource M₁ V I (p.head hne)) (hlast : p.getLast hne = u)
    (hwalk : IsExchWalk M₁ M₂ V I p) (hvV : v ∈ V) (harc : IsExchArc M₁ M₂ V I u v) :
    ∃ q : List α, ∃ hqne : q ≠ [],
      IsExchSource M₁ V I (q.head hqne) ∧ q.getLast hqne = v ∧
      IsExchWalk M₁ M₂ V I q ∧ q.length = p.length + 1 := by
  refine ⟨p ++ [v], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil v []), ?_, ?_, ?_, ?_⟩
  · rwa [List.head_append_of_ne_nil hne]
  · simp
  · refine ⟨fun z hz ↦ (List.mem_append.mp hz).elim (hwalk.1 z)
      (fun hzv ↦ List.mem_singleton.mp hzv ▸ hvV), ?_⟩
    refine List.IsChain.append hwalk.2 (List.isChain_singleton v) ?_
    intro x hx y hy
    rw [Option.mem_def, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hx
    simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
    subst hx hy; rwa [hlast]
  · simp

private theorem bfsStep_spec {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {V I : Finset α} (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hI : IsCommonIndep M₁ M₂ I) (hIV : I ⊆ V) (st : BfsState α)
    (hinv : BfsInv M₁ M₂ V I st) :
    let res := (bfsStep I st).eval oracle
    (res.2 = false →
      res.1 = st ∧ BfsValid M₁ M₂ V I st.dist ∧
      (bfsStep I st).countQueries oracle = 0) ∧
    (res.2 = true →
      BfsInv M₁ M₂ V I res.1 ∧
      bfsFuelPot res.1 + 1 ≤ bfsFuelPot st ∧
      (bfsStep I st).countQueries oracle + bfsQueryPot res.1 * (Nat.log 2 V.card + 1) ≤
        bfsQueryPot st * (Nat.log 2 V.card + 1)) := by
  have hunvI_len : st.unvI.length ≤ V.card :=
    list_length_le_card_of_nodup hinv.hunvI_nd (fun x hx ↦ hIV ((hinv.hunvI_iff x).mp hx).1)
  have hunvO_len : st.unvO.length ≤ V.card :=
    list_length_le_card_of_nodup hinv.hunvO_nd
      (fun x hx ↦ (Finset.mem_sdiff.mp ((hinv.hunvO_iff x).mp hx).1).1)
  cases hcur : st.cur with
  | nil =>
    cases hnext : st.next with
    | nil =>
      have hstep : bfsStep I st = pure (st, false) := by unfold bfsStep; rw [hcur, hnext]
      refine ⟨fun _ ↦ ⟨by simp [hstep], ?_, by simp [hstep]⟩, fun ht ↦ by simp [hstep] at ht⟩
      refine bfsValid_iff.mpr ⟨hinv.hsrc, hinv.hreach, fun u v k harc hdu ↦ ?_⟩
      have hkle : k ≤ st.depth + 1 := hinv.hdist_le u k hdu
      have hne_succ : k ≠ st.depth + 1 := fun hk ↦ by
        have := hinv.hdist_eq_next u (hk ▸ hdu); rw [hnext] at this; cases this
      have hcond : k < st.depth ∨ (k = st.depth ∧ u ∉ st.cur) := by
        rw [hcur]; by_cases hlt : k < st.depth
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, List.not_mem_nil⟩
      exact hinv.hclosed u v k harc hdu hcond
    | cons y ys =>
      let st' : BfsState α := { st with cur := st.next, next := [], depth := st.depth + 1 }
      have hstep : bfsStep I st = pure (st', true) := by
        unfold bfsStep; rw [hcur, hnext]; simp [st', hnext]
      refine ⟨fun hf ↦ by simp [hstep] at hf, fun _ ↦ ?_⟩
      simp only [hstep, FreeM.eval_pure, FreeM.countQueries_pure, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨hinv.hnext_nd, List.nodup_nil, hinv.hunvI_nd, hinv.hunvO_nd,
          hinv.hnext_dist, fun _ h ↦ absurd h List.not_mem_nil,
          fun u k hk ↦ Nat.le_succ_of_le (hinv.hdist_le u k hk),
          fun u hu ↦ by
            have := hinv.hdist_le u (st.depth + 1 + 1) hu
            omega,
          hinv.hunvI_iff, hinv.hunvO_iff, hinv.hsrc, hinv.hreach, ?_⟩
        intro u v k harc hdu hcond
        have hcond_old : k < st.depth ∨ (k = st.depth ∧ u ∉ st.cur) := by
          dsimp only [st'] at hcond
          rcases hcond with hlt | ⟨heq, hnot⟩
          · rw [hcur]
            by_cases hlt2 : k < st.depth
            · exact Or.inl hlt2
            · exact Or.inr ⟨by omega, List.not_mem_nil⟩
          · exfalso
            have hdu' : st.dist u = some (st.depth + 1) := heq ▸ hdu
            exact hnot (hinv.hdist_eq_next u hdu')
        exact hinv.hclosed u v k harc hdu hcond_old
      · unfold bfsFuelPot; dsimp only [st']; rw [hcur, hnext]; simp
      · unfold bfsQueryPot; dsimp only [st']; rw [hcur, hnext]; simp [Nat.add_comm]
  | cons u us =>
    have hu_mem : u ∈ st.cur := hcur ▸ List.mem_cons_self
    have hu_dist : st.dist u = some st.depth := hinv.hcur_dist u hu_mem
    obtain ⟨huV, hu_par, hupath⟩ := hinv.hreach u st.depth hu_dist
    have hcur_nd' : u ∉ us ∧ us.Nodup := List.nodup_cons.mp (hcur ▸ hinv.hcur_nd)
    by_cases hpar : st.depth % 2 = 0
    · -- Even layer: expand `M₂`-arcs from `u ∉ I` into `st.unvI ⊆ I`.
      have huNotI : u ∉ I := hu_par.mp hpar
      have huE₂ : u ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr huV
      have hfe := lemma_find_exchange_in (bs := st.unvI) hM₂ (fun _ ↦ (0 : ℕ)) hI.indep_right
        huE₂ huNotI
      have hstep_eq : bfsStep I st =
          (do
            let v? ← RankPairQuery.liftRight (findExchangeIn I st.unvI u (fun _ ↦ (0 : ℕ)))
            match v? with
            | some v =>
              pure ({ st with
                next := v :: st.next
                unvI := st.unvI.erase v
                dist := Function.update st.dist v (some (st.depth + 1)) }, true)
            | none => pure ({ st with cur := us }, true)) := by
        unfold bfsStep; rw [hcur]; simp only [hpar, ↓reduceIte]
      have hq_le : (bfsStep I st).countQueries oracle ≤ Nat.log 2 V.card + 1 := by
        rw [hstep_eq, FreeM.countQueries_bind, RankPairQuery.countQueries_liftRight]
        have hq2 : FreeM.countQueries oracle
            (match (RankPairQuery.liftRight (findExchangeIn I st.unvI u (fun _ ↦ (0 : ℕ)))).eval
                oracle with
             | some v =>
                 pure ({ st with
                   next := v :: st.next
                   unvI := st.unvI.erase v
                   dist := Function.update st.dist v (some (st.depth + 1)) }, true)
             | none => pure ({ st with cur := us }, true)) = 0 := by
          cases (RankPairQuery.liftRight (findExchangeIn I st.unvI u (fun _ ↦ (0 : ℕ)))).eval
              oracle <;> simp
        rw [hq2, add_zero]
        have hfe2 := hfe.2
        have hlog := Nat.log_mono_right (b := 2) hunvI_len
        split_ifs at hfe2 <;> omega
      cases hv : (findExchangeIn I st.unvI u (fun _ ↦ (0 : ℕ))).eval
          (RankPairQuery.right oracle) with
      | some v =>
        have hfe1 := hfe.1; rw [hv] at hfe1
        obtain ⟨hv_unvI, hv_ind, -⟩ := hfe1
        obtain ⟨hvI, hv_none⟩ := (hinv.hunvI_iff v).mp hv_unvI
        have hvV : v ∈ V := hIV hvI
        have harc_uv : IsExchArc M₁ M₂ V I u v :=
          Or.inr ⟨Finset.mem_sdiff.mpr ⟨huV, huNotI⟩, hvI, hv_ind⟩
        let st' : BfsState α :=
          { st with
            next := v :: st.next
            unvI := st.unvI.erase v
            dist := Function.update st.dist v (some (st.depth + 1)) }
        have heval : (bfsStep I st).eval oracle = (st', true) := by
          rw [hstep_eq, FreeM.eval_bind, RankPairQuery.eval_liftRight, hv]; simp [st']
        refine ⟨fun hf ↦ by simp [heval] at hf, fun _ ↦ ?_⟩
        rw [heval]; dsimp only
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hcur_nd,
            List.nodup_cons.mpr ⟨(fun hvnext ↦ by
              have := hinv.hnext_dist v hvnext; rw [hv_none] at this; cases this), hinv.hnext_nd⟩,
            hinv.hunvI_nd.erase v, hinv.hunvO_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hxv : x ≠ v := fun h ↦ by
              have := hinv.hcur_dist x hx; rw [h, hv_none] at this; cases this
            simp only [st', Function.update_of_ne hxv]; exact hinv.hcur_dist x hx
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [st']
            · have hxv : x ≠ v := fun h ↦ by
                have := hinv.hnext_dist x hx'; rw [h, hv_none] at this; cases this
              simp only [st', Function.update_of_ne hxv]; exact hinv.hnext_dist x hx'
          · intro x k hk
            by_cases hxv : x = v
            · subst hxv; simp only [st', Function.update_self, Option.some.injEq] at hk
              dsimp only [st']; omega
            · simp only [st', Function.update_of_ne hxv] at hk; exact hinv.hdist_le x k hk
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; exact List.mem_cons_self
            · simp only [st', Function.update_of_ne hxv] at hx
              exact List.mem_cons_of_mem v (hinv.hdist_eq_next x hx)
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', hinv.hunvI_nd.mem_erase_iff, ne_eq, not_true_eq_false, false_and,
                Function.update_self, reduceCtorEq, and_false]
            · simp [st', hinv.hunvI_nd.mem_erase_iff, hxv, hinv.hunvI_iff]
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', Finset.mem_sdiff, hvI, not_true_eq_false, and_false, false_and,
                iff_false]
              intro hxO; exact (Finset.mem_sdiff.mp ((hinv.hunvO_iff x).mp hxO).1).2 hvI
            · simp only [st', Function.update_of_ne hxv, hinv.hunvO_iff]
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', Function.update_self, Option.some.injEq, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, false_iff]
              intro hsrc; exact (Finset.mem_sdiff.mp hsrc.1).2 hvI
            · simp only [st', Function.update_of_ne hxv, hinv.hsrc]
          · intro x k hk
            by_cases hxv : x = v
            · subst hxv; simp only [st', Function.update_self, Option.some.injEq] at hk
              subst hk
              obtain ⟨p, hpne, hpsrc, hplast, hpwalk, hplen⟩ := hupath
              refine ⟨hvV, ⟨fun h0 ↦ by omega, fun hnot ↦ absurd hvI hnot⟩,
                append_arc_walk hpne hpsrc hplast hpwalk hvV harc_uv |> fun ⟨q, hqne, hq⟩ ↦
                  ⟨q, hqne, hq.1, hq.2.1, hq.2.2.1, by omega⟩⟩
            · simp only [st', Function.update_of_ne hxv] at hk; exact hinv.hreach x k hk
          · intro x y k harc hdx hcond
            have hxv : x ≠ v := fun h ↦ by
              subst h; simp only [st', Function.update_self, Option.some.injEq] at hdx
              dsimp only [st'] at hcond; omega
            simp only [st', Function.update_of_ne hxv] at hdx
            obtain ⟨j, hdy, hjle⟩ := hinv.hclosed x y k harc hdx hcond
            by_cases hyv : y = v
            · subst hyv; rw [hv_none] at hdy; cases hdy
            · exact ⟨j, by simp only [st', Function.update_of_ne hyv]; exact hdy, hjle⟩
        · have her := List.length_erase_of_mem hv_unvI
          have hpos : 1 ≤ st.unvI.length := List.length_pos_of_mem hv_unvI
          unfold bfsFuelPot; dsimp only [st']; rw [List.length_cons, her]; omega
        · have her := List.length_erase_of_mem hv_unvI
          have hpos : 1 ≤ st.unvI.length := List.length_pos_of_mem hv_unvI
          have hpot : bfsQueryPot st' + 1 = bfsQueryPot st := by
            unfold bfsQueryPot; dsimp only [st']; rw [List.length_cons, her]; omega
          rw [← hpot, Nat.add_mul, one_mul]; omega
      | none =>
        have hfe1 := hfe.1; rw [hv] at hfe1
        let st' : BfsState α := { st with cur := us }
        have heval : (bfsStep I st).eval oracle = (st', true) := by
          rw [hstep_eq, FreeM.eval_bind, RankPairQuery.eval_liftRight, hv]; simp [st']
        refine ⟨fun hf ↦ by simp [heval] at hf, fun _ ↦ ?_⟩
        rw [heval]; dsimp only
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hcur_nd'.2, hinv.hnext_nd, hinv.hunvI_nd, hinv.hunvO_nd,
            fun x hx ↦ hinv.hcur_dist x (hcur ▸ List.mem_cons_of_mem u hx),
            hinv.hnext_dist, hinv.hdist_le, hinv.hdist_eq_next,
            hinv.hunvI_iff, hinv.hunvO_iff, hinv.hsrc, hinv.hreach, ?_⟩
          intro x y k harc hdx hcond
          by_cases hxu : x = u
          · subst hxu
            have hkd : k = st.depth := Option.some.inj (hdx.symm.trans hu_dist)
            subst hkd
            rcases harc with ⟨hxI, -, -⟩ | ⟨-, hyI, hyind⟩
            · exact absurd hxI huNotI
            · cases hdy : st.dist y with
              | some j => exact ⟨j, rfl, hinv.hdist_le y j hdy⟩
              | none =>
                exact absurd hyind (hfe1 y ((hinv.hunvI_iff y).mpr ⟨hyI, hdy⟩))
          · have hcond_old : k < st.depth ∨ (k = st.depth ∧ x ∉ st.cur) := by
              rcases hcond with hlt | ⟨heq, hnot⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, by rw [hcur, List.mem_cons]; push Not; exact ⟨hxu, hnot⟩⟩
            exact hinv.hclosed x y k harc hdx hcond_old
        · unfold bfsFuelPot; dsimp only [st']; rw [hcur, List.length_cons]; omega
        · have hpot : bfsQueryPot st' + 1 = bfsQueryPot st := by
            unfold bfsQueryPot; dsimp only [st']; rw [hcur, List.length_cons]; omega
          rw [← hpot, Nat.add_mul, one_mul]; omega
    · -- Odd layer: expand `M₁`-arcs from `u ∈ I` into `st.unvO ⊆ V \ I`.
      have huI : u ∈ I := not_not.mp (fun hnot ↦ hpar (hu_par.mpr hnot))
      have hunvO_E : ∀ b ∈ st.unvO, b ∈ M₁.E := fun b hb ↦
        hV₁ ▸ Finset.mem_coe.mpr (Finset.mem_sdiff.mp ((hinv.hunvO_iff b).mp hb).1).1
      have hunvO_notI : ∀ b ∈ st.unvO, b ∉ I := fun b hb ↦
        (Finset.mem_sdiff.mp ((hinv.hunvO_iff b).mp hb).1).2
      have hfe := lemma_find_exchange_out hM₁ (fun _ ↦ (0 : ℕ)) hI.indep_left huI hunvO_E hunvO_notI
      have hstep_eq : bfsStep I st =
          (do
            let v? ← RankPairQuery.liftLeft (findExchangeOut I st.unvO u (fun _ ↦ (0 : ℕ)))
            match v? with
            | some v =>
              pure ({ st with
                next := v :: st.next
                unvO := st.unvO.erase v
                dist := Function.update st.dist v (some (st.depth + 1)) }, true)
            | none => pure ({ st with cur := us }, true)) := by
        unfold bfsStep; rw [hcur]; simp only [hpar, ↓reduceIte]
      have hq_le : (bfsStep I st).countQueries oracle ≤ Nat.log 2 V.card + 1 := by
        rw [hstep_eq, FreeM.countQueries_bind, RankPairQuery.countQueries_liftLeft]
        have hq2 : FreeM.countQueries oracle
            (match (RankPairQuery.liftLeft (findExchangeOut I st.unvO u (fun _ ↦ (0 : ℕ)))).eval
                oracle with
             | some v =>
                 pure ({ st with
                   next := v :: st.next
                   unvO := st.unvO.erase v
                   dist := Function.update st.dist v (some (st.depth + 1)) }, true)
             | none => pure ({ st with cur := us }, true)) = 0 := by
          cases (RankPairQuery.liftLeft (findExchangeOut I st.unvO u (fun _ ↦ (0 : ℕ)))).eval
              oracle <;> simp
        rw [hq2, add_zero]
        have hfe2 := hfe.2
        have hlog := Nat.log_mono_right (b := 2) hunvO_len
        split_ifs at hfe2 <;> omega
      cases hv : (findExchangeOut I st.unvO u (fun _ ↦ (0 : ℕ))).eval
          (RankPairQuery.left oracle) with
      | some v =>
        have hfe1 := hfe.1; rw [hv] at hfe1
        obtain ⟨hv_unvO, hv_ind, -⟩ := hfe1
        obtain ⟨hvVI, hv_none⟩ := (hinv.hunvO_iff v).mp hv_unvO
        have hvV : v ∈ V := (Finset.mem_sdiff.mp hvVI).1
        have hvNotI : v ∉ I := (Finset.mem_sdiff.mp hvVI).2
        have harc_uv : IsExchArc M₁ M₂ V I u v := Or.inl ⟨huI, hvVI, hv_ind⟩
        let st' : BfsState α :=
          { st with
            next := v :: st.next
            unvO := st.unvO.erase v
            dist := Function.update st.dist v (some (st.depth + 1)) }
        have heval : (bfsStep I st).eval oracle = (st', true) := by
          rw [hstep_eq, FreeM.eval_bind, RankPairQuery.eval_liftLeft, hv]; simp [st']
        refine ⟨fun hf ↦ by simp [heval] at hf, fun _ ↦ ?_⟩
        rw [heval]; dsimp only
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hinv.hcur_nd,
            List.nodup_cons.mpr ⟨(fun hvnext ↦ by
              have := hinv.hnext_dist v hvnext; rw [hv_none] at this; cases this), hinv.hnext_nd⟩,
            hinv.hunvI_nd, hinv.hunvO_nd.erase v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hxv : x ≠ v := fun h ↦ by
              have := hinv.hcur_dist x hx; rw [h, hv_none] at this; cases this
            simp only [st', Function.update_of_ne hxv]; exact hinv.hcur_dist x hx
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [st']
            · have hxv : x ≠ v := fun h ↦ by
                have := hinv.hnext_dist x hx'; rw [h, hv_none] at this; cases this
              simp only [st', Function.update_of_ne hxv]; exact hinv.hnext_dist x hx'
          · intro x k hk
            by_cases hxv : x = v
            · subst hxv; simp only [st', Function.update_self, Option.some.injEq] at hk
              dsimp only [st']; omega
            · simp only [st', Function.update_of_ne hxv] at hk; exact hinv.hdist_le x k hk
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; exact List.mem_cons_self
            · simp only [st', Function.update_of_ne hxv] at hx
              exact List.mem_cons_of_mem v (hinv.hdist_eq_next x hx)
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', hvNotI, false_and, iff_false]
              intro hxI; exact hvNotI ((hinv.hunvI_iff x).mp hxI).1
            · simp only [st', Function.update_of_ne hxv, hinv.hunvI_iff]
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', hinv.hunvO_nd.mem_erase_iff, ne_eq, not_true_eq_false, false_and,
                Function.update_self, reduceCtorEq, and_false]
            · simp [st', hinv.hunvO_nd.mem_erase_iff, hxv, hinv.hunvO_iff]
          · intro x
            by_cases hxv : x = v
            · subst hxv
              simp only [st', Function.update_self, Option.some.injEq, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, false_iff]
              intro hsrc
              have := (hinv.hsrc x).mpr hsrc; rw [hv_none] at this; cases this
            · simp only [st', Function.update_of_ne hxv, hinv.hsrc]
          · intro x k hk
            by_cases hxv : x = v
            · subst hxv; simp only [st', Function.update_self, Option.some.injEq] at hk
              subst hk
              obtain ⟨p, hpne, hpsrc, hplast, hpwalk, hplen⟩ := hupath
              refine ⟨hvV, ⟨fun _ ↦ hvNotI, fun _ ↦ by omega⟩,
                append_arc_walk hpne hpsrc hplast hpwalk hvV harc_uv |> fun ⟨q, hqne, hq⟩ ↦
                  ⟨q, hqne, hq.1, hq.2.1, hq.2.2.1, by omega⟩⟩
            · simp only [st', Function.update_of_ne hxv] at hk; exact hinv.hreach x k hk
          · intro x y k harc hdx hcond
            have hxv : x ≠ v := fun h ↦ by
              subst h; simp only [st', Function.update_self, Option.some.injEq] at hdx
              dsimp only [st'] at hcond; omega
            simp only [st', Function.update_of_ne hxv] at hdx
            obtain ⟨j, hdy, hjle⟩ := hinv.hclosed x y k harc hdx hcond
            by_cases hyv : y = v
            · subst hyv; rw [hv_none] at hdy; cases hdy
            · exact ⟨j, by simp only [st', Function.update_of_ne hyv]; exact hdy, hjle⟩
        · have her := List.length_erase_of_mem hv_unvO
          have hpos : 1 ≤ st.unvO.length := List.length_pos_of_mem hv_unvO
          unfold bfsFuelPot; dsimp only [st']; rw [List.length_cons, her]; omega
        · have her := List.length_erase_of_mem hv_unvO
          have hpos : 1 ≤ st.unvO.length := List.length_pos_of_mem hv_unvO
          have hpot : bfsQueryPot st' + 1 = bfsQueryPot st := by
            unfold bfsQueryPot; dsimp only [st']; rw [List.length_cons, her]; omega
          rw [← hpot, Nat.add_mul, one_mul]; omega
      | none =>
        have hfe1 := hfe.1; rw [hv] at hfe1
        let st' : BfsState α := { st with cur := us }
        have heval : (bfsStep I st).eval oracle = (st', true) := by
          rw [hstep_eq, FreeM.eval_bind, RankPairQuery.eval_liftLeft, hv]; simp [st']
        refine ⟨fun hf ↦ by simp [heval] at hf, fun _ ↦ ?_⟩
        rw [heval]; dsimp only
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hcur_nd'.2, hinv.hnext_nd, hinv.hunvI_nd, hinv.hunvO_nd,
            fun x hx ↦ hinv.hcur_dist x (hcur ▸ List.mem_cons_of_mem u hx),
            hinv.hnext_dist, hinv.hdist_le, hinv.hdist_eq_next,
            hinv.hunvI_iff, hinv.hunvO_iff, hinv.hsrc, hinv.hreach, ?_⟩
          intro x y k harc hdx hcond
          by_cases hxu : x = u
          · subst hxu
            have hkd : k = st.depth := Option.some.inj (hdx.symm.trans hu_dist)
            subst hkd
            rcases harc with ⟨-, hyVI, hyind⟩ | ⟨hxVI, -, -⟩
            · cases hdy : st.dist y with
              | some j => exact ⟨j, rfl, hinv.hdist_le y j hdy⟩
              | none =>
                exact absurd hyind (hfe1 y ((hinv.hunvO_iff y).mpr ⟨hyVI, hdy⟩))
            · exact absurd huI (Finset.mem_sdiff.mp hxVI).2
          · have hcond_old : k < st.depth ∨ (k = st.depth ∧ x ∉ st.cur) := by
              rcases hcond with hlt | ⟨heq, hnot⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, by rw [hcur, List.mem_cons]; push Not; exact ⟨hxu, hnot⟩⟩
            exact hinv.hclosed x y k harc hdx hcond_old
        · unfold bfsFuelPot; dsimp only [st']; rw [hcur, List.length_cons]; omega
        · have hpot : bfsQueryPot st' + 1 = bfsQueryPot st := by
            unfold bfsQueryPot; dsimp only [st']; rw [hcur, List.length_cons]; omega
          rw [← hpot, Nat.add_mul, one_mul]; omega

private theorem bfsLoop_spec {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {V I : Finset α} (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hI : IsCommonIndep M₁ M₂ I) (hIV : I ⊆ V) :
    ∀ fuel st, BfsInv M₁ M₂ V I st → bfsFuelPot st < fuel →
      BfsValid M₁ M₂ V I ((bfsLoop I fuel st).eval oracle).dist ∧
      (bfsLoop I fuel st).countQueries oracle ≤ bfsQueryPot st * (Nat.log 2 V.card + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ f ih =>
    intro st hinv hlt
    have hstep := bfsStep_spec hM₁ hM₂ hV₁ hV₂ hI hIV st hinv
    set res := (bfsStep I st).eval oracle
    cases hcont : res.2 with
    | false =>
      obtain ⟨hreq, hval, hq0⟩ := hstep.1 hcont
      have hev : (bfsLoop I (f + 1) st).eval oracle = res.1 := by
        conv_lhs => unfold bfsLoop
        rw [FreeM.eval_bind]
        change FreeM.eval oracle (if res.2 then bfsLoop I f res.1 else pure res.1) = _
        simp [hcont]
      have hcq : (bfsLoop I (f + 1) st).countQueries oracle =
          (bfsStep I st).countQueries oracle := by
        conv_lhs => unfold bfsLoop
        rw [FreeM.countQueries_bind]
        change _ + FreeM.countQueries oracle (if res.2 then bfsLoop I f res.1 else pure res.1) = _
        simp [hcont]
      rw [hev, hcq, hreq, hq0]
      exact ⟨hval, Nat.zero_le _⟩
    | true =>
      obtain ⟨hinv', hfuel', hq'⟩ := hstep.2 hcont
      obtain ⟨hval_end, hq_end⟩ := ih res.1 hinv' (by omega)
      have hev : (bfsLoop I (f + 1) st).eval oracle = (bfsLoop I f res.1).eval oracle := by
        conv_lhs => unfold bfsLoop
        rw [FreeM.eval_bind]
        change FreeM.eval oracle (if res.2 then bfsLoop I f res.1 else pure res.1) = _
        simp [hcont]
      have hcq : (bfsLoop I (f + 1) st).countQueries oracle =
          (bfsStep I st).countQueries oracle + (bfsLoop I f res.1).countQueries oracle := by
        conv_lhs => unfold bfsLoop
        rw [FreeM.countQueries_bind]
        change _ + FreeM.countQueries oracle (if res.2 then bfsLoop I f res.1 else pure res.1) = _
        simp [hcont]
      rw [hev, hcq]
      exact ⟨hval_end, by omega⟩

omit [DecidableEq α] in
private theorem minSinkDist_none_iff {dist : α → Option ℕ} {sinks : List α} :
    minSinkDist dist sinks = none ↔ ∀ t ∈ sinks, dist t = none := by
  induction sinks with
  | nil => simp [minSinkDist]
  | cons t ts ih =>
    simp only [minSinkDist, List.mem_cons, forall_eq_or_imp]
    cases hdt : dist t with
    | none => simpa [hdt] using ih
    | some d =>
      cases minSinkDist dist ts with
      | none => simp
      | some a => simp

omit [DecidableEq α] in
private theorem minSinkDist_some_spec {dist : α → Option ℕ} {sinks : List α} {d : ℕ}
    (h : minSinkDist dist sinks = some d) :
    (∃ t ∈ sinks, dist t = some d) ∧ (∀ t ∈ sinks, ∀ k, dist t = some k → d ≤ k) := by
  induction sinks generalizing d with
  | nil => simp [minSinkDist] at h
  | cons t ts ih =>
    simp only [minSinkDist] at h
    cases hdt : dist t with
    | none =>
      rw [hdt] at h; dsimp only at h
      obtain ⟨⟨t', ht', hd'⟩, hmin⟩ := ih h
      exact ⟨⟨t', List.mem_cons_of_mem t ht', hd'⟩, fun u hu k hdu ↦
        (List.mem_cons.mp hu).elim (fun htu ↦ by rw [htu, hdt] at hdu; cases hdu)
          (fun huts ↦ hmin u huts k hdu)⟩
    | some dt =>
      rw [hdt] at h
      cases hts : minSinkDist dist ts with
      | none =>
        rw [hts] at h; dsimp only at h
        have heq : dt = d := Option.some.inj h; subst heq
        have hall := minSinkDist_none_iff.mp hts
        refine ⟨⟨t, List.mem_cons_self, hdt⟩, fun u hu k hdu ↦ ?_⟩
        rcases List.mem_cons.mp hu with rfl | huts
        · exact le_of_eq (Option.some.inj (hdt.symm.trans hdu))
        · rw [hall u huts] at hdu; cases hdu
      | some a =>
        rw [hts] at h; dsimp only at h
        have heq : min dt a = d := Option.some.inj h
        obtain ⟨⟨t', ht', ha'⟩, hmin⟩ := ih hts
        refine ⟨?_, fun u hu k hdu ↦ ?_⟩
        · by_cases hle : dt ≤ a
          · rw [min_eq_left hle] at heq; subst heq; exact ⟨t, List.mem_cons_self, hdt⟩
          · rw [min_eq_right (le_of_not_ge hle)] at heq; subst heq
            exact ⟨t', List.mem_cons_of_mem t ht', ha'⟩
        · rw [← heq]
          rcases List.mem_cons.mp hu with rfl | huts
          · have hkd : k = dt := Option.some.inj (hdu.symm.trans hdt)
            subst hkd; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hmin u huts k hdu)

/-- **Specification of `unweightedBfsProg`**: computes `X₁(I)`, `X₂(I)`, exact BFS distances
`BfsValid`, and the minimum sink distance `minDist` in `≤ 4 * vs.length * (Nat.log 2 vs.length + 1)`
rank queries (when `vs ≠ []`, and `0` when `vs = []`). -/
theorem unweightedBfsProg_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} {I : Finset α} (hnd : vs.Nodup)
    (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α))
    (hI : IsCommonIndep M₁ M₂ I) (hIV : I ⊆ vs.toFinset) :
    let res := (unweightedBfsProg vs I).eval oracle
    let x1 := res.1; let x2 := res.2.1; let dist := res.2.2.1; let md := res.2.2.2
    x1.Nodup ∧ (∀ x, x ∈ x1 ↔ IsExchSource M₁ vs.toFinset I x) ∧
    x2.Nodup ∧ (∀ x, x ∈ x2 ↔ IsExchSink M₂ vs.toFinset I x) ∧
    BfsValid M₁ M₂ vs.toFinset I dist ∧
    (match md with
     | none => ¬ ∃ p : List α, IsExchAugWalk M₁ M₂ vs.toFinset I p
     | some d =>
         d % 2 = 0 ∧
         (∃ p : List α, IsExchAugWalk M₁ M₂ vs.toFinset I p ∧ p.length = d + 1) ∧
         (∀ p : List α, IsExchAugWalk M₁ M₂ vs.toFinset I p → d + 1 ≤ p.length) ∧
         (∀ t, IsExchSink M₂ vs.toFinset I t → ∀ k, dist t = some k → d ≤ k)) ∧
    (unweightedBfsProg vs I).countQueries oracle ≤
      4 * vs.length * (Nat.log 2 vs.length + 1) := by
  set V := vs.toFinset
  have hVcard : V.card = vs.length := List.toFinset_card_of_nodup hnd
  set outI := vs.filter (fun x ↦ decide (x ∉ I))
  have houtI_nd : outI.Nodup := hnd.filter _
  have houtI_notI : ∀ x ∈ outI, x ∉ I := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have houtI_mem : ∀ x, x ∈ outI ↔ x ∈ V \ I := fun x ↦ by
    simp [outI, V, Finset.mem_sdiff]
  have hf1 := filterIndepInsert_spec hM₁ I outI houtI_nd houtI_notI
  have hf2 := filterIndepInsert_spec hM₂ I outI houtI_nd houtI_notI
  set x1 := (filterIndepInsert I outI).eval (RankPairQuery.left oracle)
  set x2 := (filterIndepInsert I outI).eval (RankPairQuery.right oracle)
  have hx1_iff : ∀ x, x ∈ x1 ↔ IsExchSource M₁ V I x := fun x ↦ by
    rw [hf1.2.1 x, houtI_mem x]; rfl
  have hx2_iff : ∀ x, x ∈ x2 ↔ IsExchSink M₂ V I x := fun x ↦ by
    rw [hf2.2.1 x, houtI_mem x]; rfl
  let initDist : α → Option ℕ := fun x ↦ if x ∈ x1 then some 0 else none
  let st₀ : BfsState α :=
    { cur := x1, next := [], depth := 0,
      unvI := vs.filter (fun x ↦ decide (x ∈ I)),
      unvO := outI.filter (fun x ↦ decide (x ∉ x1)),
      dist := initDist }
  have hinv₀ : BfsInv M₁ M₂ V I st₀ := by
    refine ⟨hf1.1, List.nodup_nil, hnd.filter _, houtI_nd.filter _,
      fun u hu ↦ by simp [st₀, initDist, hu], fun _ h ↦ absurd h List.not_mem_nil,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u k hk; dsimp only [st₀, initDist] at hk
      by_cases hu1 : u ∈ x1
      · simp only [hu1, ↓reduceIte, Option.some.injEq] at hk; omega
      · simp only [hu1, ↓reduceIte, reduceCtorEq] at hk
    · intro u hu; dsimp only [st₀, initDist] at hu
      by_cases hu1 : u ∈ x1 <;> simp [hu1] at hu
    · intro u; simp only [st₀, initDist, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨huV, huI⟩
        have hnot1 : u ∉ x1 := fun h ↦ (Finset.mem_sdiff.mp ((hx1_iff u).mp h).1).2 huI
        exact ⟨huI, by simp [hnot1]⟩
      · rintro ⟨huI, -⟩; exact ⟨List.mem_toFinset.mp (hIV huI), huI⟩
    · intro u; simp only [st₀, initDist, List.mem_filter, houtI_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨huVI, hu1⟩; exact ⟨huVI, by simp [hu1]⟩
      · rintro ⟨huVI, hnone⟩
        refine ⟨huVI, fun hu1 ↦ by simp [hu1] at hnone⟩
    · intro u; dsimp only [st₀, initDist]
      rw [← hx1_iff u]; by_cases h : u ∈ x1 <;> simp [h]
    · intro u k hk; dsimp only [st₀, initDist] at hk
      by_cases hu1 : u ∈ x1
      · simp only [hu1, ↓reduceIte, Option.some.injEq] at hk; subst hk
        have hsrc := (hx1_iff u).mp hu1
        refine ⟨(Finset.mem_sdiff.mp hsrc.1).1,
          ⟨fun _ ↦ (Finset.mem_sdiff.mp hsrc.1).2, fun _ ↦ rfl⟩,
          [u], List.cons_ne_nil u [], hsrc, rfl,
          ⟨fun z hz ↦ List.mem_singleton.mp hz ▸ (Finset.mem_sdiff.mp hsrc.1).1,
           List.isChain_singleton u⟩, rfl⟩
      · simp only [hu1, ↓reduceIte, reduceCtorEq] at hk
    · intro u v k _ hdu hcond
      dsimp only [st₀, initDist] at hdu hcond
      rcases hcond with hlt | ⟨-, hnot⟩
      · omega
      · by_cases hu1 : u ∈ x1
        · exact absurd hu1 hnot
        · simp only [hu1, ↓reduceIte, reduceCtorEq] at hdu
  -- Fuel and query potentials of `st₀`.
  have hsum_len : st₀.unvI.length + st₀.unvO.length + st₀.cur.length = vs.length := by
    have hdisj1 : Disjoint st₀.unvI.toFinset st₀.unvO.toFinset := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hzI : z ∈ I := ((hinv₀.hunvI_iff z).mp (List.mem_toFinset.mp h1)).1
      have hzO : z ∉ I := (Finset.mem_sdiff.mp ((hinv₀.hunvO_iff z).mp
        (List.mem_toFinset.mp h2)).1).2
      exact hzO hzI
    have hdisj2 : Disjoint (st₀.unvI.toFinset ∪ st₀.unvO.toFinset) st₀.cur.toFinset := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hz1 : z ∈ x1 := List.mem_toFinset.mp h2
      rcases Finset.mem_union.mp h1 with hI1 | hO1
      · exact (Finset.mem_sdiff.mp ((hx1_iff z).mp hz1).1).2
          ((hinv₀.hunvI_iff z).mp (List.mem_toFinset.mp hI1)).1
      · have hnone := ((hinv₀.hunvO_iff z).mp (List.mem_toFinset.mp hO1)).2
        simp [st₀, initDist, hz1] at hnone
    have hunion : (st₀.unvI.toFinset ∪ st₀.unvO.toFinset) ∪ st₀.cur.toFinset = V := by
      ext z; simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro ((hI1 | hO1) | h1)
        · exact hIV ((hinv₀.hunvI_iff z).mp hI1).1
        · exact (Finset.mem_sdiff.mp ((hinv₀.hunvO_iff z).mp hO1).1).1
        · exact (Finset.mem_sdiff.mp ((hx1_iff z).mp h1).1).1
      · intro hzV
        by_cases hzI : z ∈ I
        · exact Or.inl (Or.inl ((hinv₀.hunvI_iff z).mpr
            ⟨hzI, by simp [st₀, initDist, show z ∉ x1 from fun h ↦
              (Finset.mem_sdiff.mp ((hx1_iff z).mp h).1).2 hzI]⟩))
        · by_cases hz1 : z ∈ x1
          · exact Or.inr hz1
          · exact Or.inl (Or.inr ((hinv₀.hunvO_iff z).mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzV, hzI⟩, by simp [st₀, initDist, hz1]⟩))
    have hcard_eq : st₀.unvI.toFinset.card + st₀.unvO.toFinset.card + st₀.cur.toFinset.card =
        V.card := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
    rw [List.toFinset_card_of_nodup hinv₀.hunvI_nd,
      List.toFinset_card_of_nodup hinv₀.hunvO_nd,
      List.toFinset_card_of_nodup hinv₀.hcur_nd, hVcard] at hcard_eq
    exact hcard_eq
  have hfuel : bfsFuelPot st₀ < 3 * vs.length + 1 := by
    unfold bfsFuelPot; rw [show st₀.next = [] from rfl, List.length_nil]; omega
  obtain ⟨hval, hq_bfs⟩ := bfsLoop_spec hM₁ hM₂ hV₁ hV₂ hI hIV (3 * vs.length + 1) st₀ hinv₀ hfuel
  set stEnd := (bfsLoop I (3 * vs.length + 1) st₀).eval oracle
  simp only [unweightedBfsProg, FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftLeft,
    RankPairQuery.eval_liftRight, FreeM.countQueries_bind, FreeM.countQueries_pure,
    RankPairQuery.countQueries_liftLeft, RankPairQuery.countQueries_liftRight, add_zero]
  refine ⟨hf1.1, hx1_iff, hf2.1, hx2_iff, hval, ?_, ?_⟩
  · cases hmd : minSinkDist stEnd.dist x2 with
    | none =>
      have hall := minSinkDist_none_iff.mp hmd
      rintro ⟨p, hne, hsrc, hsink, hwalk⟩
      obtain ⟨d, hd, -⟩ := hval.walk_dist_le p hne hsrc hwalk
      have hnone := hall (p.getLast hne) ((hx2_iff _).mpr hsink)
      rw [hnone] at hd; cases hd
    | some d =>
      obtain ⟨⟨t, ht_x2, hdt⟩, hmin⟩ := minSinkDist_some_spec hmd
      have htsink : IsExchSink M₂ V I t := (hx2_iff t).mp ht_x2
      obtain ⟨-, hpar_t, p, hpne, hpsrc, hplast, hpwalk, hplen⟩ := hval.2.1 t d hdt
      have hdeven : d % 2 = 0 := hpar_t.mpr (Finset.mem_sdiff.mp htsink.1).2
      refine ⟨hdeven, ⟨p, ⟨hpne, hpsrc, hplast.symm ▸ htsink, hpwalk⟩, hplen⟩, ?_, ?_⟩
      · rintro q ⟨hqne, hqsrc, hqsink, hqwalk⟩
        obtain ⟨dq, hdq, hdq_le⟩ := hval.walk_dist_le q hqne hqsrc hqwalk
        have hle := hmin (q.getLast hqne) ((hx2_iff _).mpr hqsink) dq hdq
        omega
      · intro u hu k hdu
        exact hmin u ((hx2_iff u).mpr hu) k hdu
  · have hout_le : outI.length ≤ vs.length := List.length_filter_le _ _
    have hqpot : bfsQueryPot st₀ ≤ 2 * vs.length := by
      unfold bfsQueryPot; rw [show st₀.next = [] from rfl, List.length_nil]; omega
    have hq1 : (filterIndepInsert I outI).countQueries (RankPairQuery.left oracle) = outI.length :=
      hf1.2.2
    have hq2 : (filterIndepInsert I outI).countQueries (RankPairQuery.right oracle) = outI.length :=
      hf2.2.2
    have hq3 : (bfsLoop I (3 * vs.length + 1) st₀).countQueries oracle ≤
        2 * vs.length * (Nat.log 2 vs.length + 1) := by
      rw [hVcard] at hq_bfs
      exact le_trans hq_bfs (Nat.mul_le_mul_right _ hqpot)
    have hmul_ge : 2 * vs.length ≤ 2 * vs.length * (Nat.log 2 vs.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : 4 * vs.length * (Nat.log 2 vs.length + 1) =
        2 * vs.length * (Nat.log 2 vs.length + 1) + 2 * vs.length * (Nat.log 2 vs.length + 1) := by
      rw [show 4 * vs.length = 2 * vs.length + 2 * vs.length by omega, Nat.add_mul]
    change (filterIndepInsert I outI).countQueries (RankPairQuery.left oracle) +
        ((filterIndepInsert I outI).countQueries (RankPairQuery.right oracle) +
          (bfsLoop I (3 * vs.length + 1) st₀).countQueries oracle) ≤ _
    omega

/-- **Cunningham's distance-to-gap bound (1986)**: if `dist` is a valid BFS distance function on
`H(M₁, M₂, I)` and every sink `t ∈ X₂(I)` reachable from `X₁(I)` has `dist t ≥ 2k` (`k ≥ 1`), then
every common independent set `J ⊆ V` satisfies `k * (J.card - I.card) ≤ I.card`. -/
theorem cunningham_gap_bound {M₁ M₂ : Matroid α} {V I J : Finset α} {dist : α → Option ℕ} {k : ℕ}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hIV : I ⊆ V) (hI : IsCommonIndep M₁ M₂ I)
    (hJV : J ⊆ V) (hJ : IsCommonIndep M₁ M₂ J)
    (hb : BfsValid M₁ M₂ V I dist)
    (hmin : ∀ t, IsExchSink M₂ V I t → ∀ d, dist t = some d → 2 * k ≤ d) :
    k * (J.card - I.card) ≤ I.card := by
  classical
  let U : ℕ → Finset α := fun j ↦ V.filter fun x ↦
    match dist x with
    | some d => 2 * j + 2 ≤ d
    | none => True
  let B : ℕ → Finset α := fun j ↦ I.filter fun x ↦ dist x = some (2 * j + 1)
  have hstep : ∀ j ∈ Finset.range k, J.card - I.card ≤ (B j).card := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    -- Show `U j ⊆ M₁.closure ((I ∩ U j) ∪ B j)`.
    have hcl₁ : ((U j : Finset α) : Set α) ⊆
        M₁.closure ((((I ∩ U j) ∪ B j : Finset α) : Set α)) := by
      intro y hy
      have hyU : y ∈ U j := Finset.mem_coe.mp hy
      have hyV : y ∈ V := (Finset.mem_filter.mp hyU).1
      have hy_dist : match dist y with | some d => 2 * j + 2 ≤ d | none => True :=
        (Finset.mem_filter.mp hyU).2
      have hbase_ground : ((((I ∩ U j) ∪ B j : Finset α) : Set α)) ⊆ M₁.E := by
        intro z hz; rw [hV₁]; simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_inter,
          B, Finset.mem_filter] at hz
        rcases hz with ⟨hzI, _⟩ | ⟨hzI, _⟩ <;> exact hIV hzI
      by_cases hyI : y ∈ I
      · exact M₁.subset_closure_of_subset' Set.Subset.rfl hbase_ground
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyI, hyU⟩)))
      · have hy_not_ind : ¬ M₁.Indep ((insert y I : Finset α) : Set α) := by
          intro hind
          have hd0 := (hb.1 y).mpr ⟨Finset.mem_sdiff.mpr ⟨hyV, hyI⟩, hind⟩
          rw [hd0] at hy_dist; omega
        have hy_clI : y ∈ M₁.closure (I : Set α) := by
          have hyE : y ∈ M₁.E := hV₁ ▸ Finset.mem_coe.mpr hyV
          by_contra hnot
          have hind : M₁.Indep (insert y (I : Set α)) :=
            hI.indep_left.insert_indep_iff.mpr (Or.inl ⟨hyE, hnot⟩)
          exact hy_not_ind (by simpa [Finset.coe_insert] using hind)
        have hC_sub : M₁.fundCircuit y (I : Set α) \ {y} ⊆
            ((((I ∩ U j) ∪ B j : Finset α) : Set α)) := by
          intro x hx
          have hxC : x ∈ M₁.fundCircuit y (I : Set α) := hx.1
          have hxy : x ≠ y := hx.2
          have hxI : x ∈ I := by
            have := M₁.fundCircuit_subset_insert y (I : Set α) hxC
            rcases Set.mem_insert_iff.mp this with rfl | hmem
            · exact absurd rfl hxy
            · exact Finset.mem_coe.mp hmem
          have hx_ex : M₁.Indep ((insert y (I.erase x) : Finset α) : Set α) := by
            rw [hI.indep_left.mem_fundCircuit_iff hy_clI hyI] at hxC
            have hcoe : ((insert y (I.erase x) : Finset α) : Set α) =
                insert y (I : Set α) \ {x} := by
              ext z; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
              constructor
              · rintro (rfl | ⟨hzI, hne⟩)
                · exact ⟨Or.inl rfl, fun h ↦ hyI (h ▸ hxI)⟩
                · exact ⟨Or.inr hzI, hne⟩
              · rintro ⟨rfl | hzI, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hzI, hne⟩
            rwa [hcoe]
          have harc : IsExchArc M₁ M₂ V I x y :=
            Or.inl ⟨hxI, Finset.mem_sdiff.mpr ⟨hyV, hyI⟩, hx_ex⟩
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_inter, U, B, Finset.mem_filter]
          cases hdx : dist x with
          | none => exact Or.inl ⟨hxI, hIV hxI, trivial⟩
          | some dx =>
            obtain ⟨dy, hdy, hdyle⟩ := hb.2.2 x y dx harc hdx
            rw [hdy] at hy_dist
            by_cases hdx_eq : dx = 2 * j + 1
            · exact Or.inr ⟨hxI, by rw [hdx_eq]⟩
            · exact Or.inl ⟨hxI, hIV hxI, by omega⟩
        have hC := hI.indep_left.fundCircuit_isCircuit hy_clI hyI
        exact M₁.closure_subset_closure hC_sub
          (hC.mem_closure_sdiff_singleton_of_mem (M₁.mem_fundCircuit y (I : Set α)))
    -- Show `V \ U j ⊆ M₂.closure (I ∩ (V \ U j))`.
    have hcl₂ : ((V \ U j : Finset α) : Set α) ⊆
        M₂.closure (((I ∩ (V \ U j) : Finset α) : Set α)) := by
      intro y hy
      have hyVU : y ∈ V \ U j := Finset.mem_coe.mp hy
      have hyV : y ∈ V := (Finset.mem_sdiff.mp hyVU).1
      have hyNotU : y ∉ U j := (Finset.mem_sdiff.mp hyVU).2
      have hbase_ground : ((I ∩ (V \ U j) : Finset α) : Set α) ⊆ M₂.E := by
        intro z hz; rw [hV₂]; exact hIV (Finset.mem_inter.mp (Finset.mem_coe.mp hz)).1
      by_cases hyI : y ∈ I
      · exact M₂.subset_closure_of_subset' Set.Subset.rfl hbase_ground
          (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hyI, hyVU⟩))
      · cases hdy : dist y with
        | none =>
          exfalso; exact hyNotU (Finset.mem_filter.mpr ⟨hyV, by simp [hdy]⟩)
        | some dy =>
          have hdy_lt : dy < 2 * j + 2 := by
            by_contra hge
            exact hyNotU (Finset.mem_filter.mpr ⟨hyV, by simp [hdy]; omega⟩)
          have hdy_even : dy % 2 = 0 := (hb.2.1 y dy hdy).2.1.mpr hyI
          have hdy_le : dy ≤ 2 * j := by omega
          have hy_not_ind : ¬ M₂.Indep ((insert y I : Finset α) : Set α) := by
            intro hind
            have hge := hmin y ⟨Finset.mem_sdiff.mpr ⟨hyV, hyI⟩, hind⟩ dy hdy
            omega
          have hy_clI : y ∈ M₂.closure (I : Set α) := by
            have hyE : y ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr hyV
            by_contra hnot
            have hind : M₂.Indep (insert y (I : Set α)) :=
              hI.indep_right.insert_indep_iff.mpr (Or.inl ⟨hyE, hnot⟩)
            exact hy_not_ind (by simpa [Finset.coe_insert] using hind)
          have hC_sub : M₂.fundCircuit y (I : Set α) \ {y} ⊆
              ((I ∩ (V \ U j) : Finset α) : Set α) := by
            intro x hx
            have hxC : x ∈ M₂.fundCircuit y (I : Set α) := hx.1
            have hxy : x ≠ y := hx.2
            have hxI : x ∈ I := by
              have := M₂.fundCircuit_subset_insert y (I : Set α) hxC
              rcases Set.mem_insert_iff.mp this with rfl | hmem
              · exact absurd rfl hxy
              · exact Finset.mem_coe.mp hmem
            have hx_ex : M₂.Indep ((insert y (I.erase x) : Finset α) : Set α) := by
              rw [hI.indep_right.mem_fundCircuit_iff hy_clI hyI] at hxC
              have hcoe : ((insert y (I.erase x) : Finset α) : Set α) =
                  insert y (I : Set α) \ {x} := by
                ext z; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                  Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
                constructor
                · rintro (rfl | ⟨hzI, hne⟩)
                  · exact ⟨Or.inl rfl, fun h ↦ hyI (h ▸ hxI)⟩
                  · exact ⟨Or.inr hzI, hne⟩
                · rintro ⟨rfl | hzI, hne⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hzI, hne⟩
              rwa [hcoe]
            have harc : IsExchArc M₁ M₂ V I y x :=
              Or.inr ⟨Finset.mem_sdiff.mpr ⟨hyV, hyI⟩, hxI, hx_ex⟩
            obtain ⟨dx, hdx, hdx_le⟩ := hb.2.2 y x dy harc hdy
            refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hxI, Finset.mem_sdiff.mpr
              ⟨hIV hxI, fun hxU ↦ ?_⟩⟩)
            have hge := (Finset.mem_filter.mp hxU).2
            rw [hdx] at hge; omega
          have hC := hI.indep_right.fundCircuit_isCircuit hy_clI hyI
          exact M₂.closure_subset_closure hC_sub
            (hC.mem_closure_sdiff_singleton_of_mem (M₂.mem_fundCircuit y (I : Set α)))
    -- Bound ranks and apply `card_le_rk_add_rk`.
    have hrk₁ : (M₁.eRk ((U j : Finset α) : Set α)).toNat ≤ (I ∩ U j).card + (B j).card := by
      have h1 : M₁.eRk ((U j : Finset α) : Set α) ≤
          M₁.eRk ((((I ∩ U j) ∪ B j : Finset α) : Set α)) := by
        calc M₁.eRk ((U j : Finset α) : Set α)
            ≤ M₁.eRk (M₁.closure ((((I ∩ U j) ∪ B j : Finset α) : Set α))) := M₁.eRk_mono hcl₁
          _ = M₁.eRk ((((I ∩ U j) ∪ B j : Finset α) : Set α)) := M₁.eRk_closure_eq _
      have h2 : M₁.eRk ((((I ∩ U j) ∪ B j : Finset α) : Set α)) ≤
          (((I ∩ U j) ∪ B j).card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]; exact M₁.eRk_le_encard _
      have h3 : (M₁.eRk ((U j : Finset α) : Set α)).toNat ≤ ((I ∩ U j) ∪ B j).card :=
        ENat.toNat_le_of_le_natCast (h1.trans h2)
      exact le_trans h3 (Finset.card_union_le _ _)
    have hrk₂ : (M₂.eRk ((V \ U j : Finset α) : Set α)).toNat ≤ (I ∩ (V \ U j)).card := by
      have h1 : M₂.eRk ((V \ U j : Finset α) : Set α) ≤
          M₂.eRk (((I ∩ (V \ U j) : Finset α) : Set α)) := by
        calc M₂.eRk ((V \ U j : Finset α) : Set α)
            ≤ M₂.eRk (M₂.closure (((I ∩ (V \ U j) : Finset α) : Set α))) := M₂.eRk_mono hcl₂
          _ = M₂.eRk (((I ∩ (V \ U j) : Finset α) : Set α)) := M₂.eRk_closure_eq _
      have h2 : M₂.eRk (((I ∩ (V \ U j) : Finset α) : Set α)) ≤
          ((I ∩ (V \ U j)).card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]; exact M₂.eRk_le_encard _
      exact ENat.toNat_le_of_le_natCast (h1.trans h2)
    have hJle := hJ.card_le_rk_add_rk hJV (U j)
    have hI_split : (I ∩ U j).card + (I ∩ (V \ U j)).card = I.card := by
      have hdisj : Disjoint (I ∩ U j) (I ∩ (V \ U j)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hun : (I ∩ U j) ∪ (I ∩ (V \ U j)) = I := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hzI ↦
          if h : z ∈ U j then Or.inl ⟨hzI, h⟩ else Or.inr ⟨hzI, hIV hzI, h⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    omega
  have hsum_le : k * (J.card - I.card) ≤ ∑ j ∈ Finset.range k, (B j).card := by
    calc k * (J.card - I.card)
        = ∑ _j ∈ Finset.range k, (J.card - I.card) := by simp
      _ ≤ ∑ j ∈ Finset.range k, (B j).card := Finset.sum_le_sum hstep
  have hdisj : Set.PairwiseDisjoint ((Finset.range k : Finset ℕ) : Set ℕ) B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (Finset.mem_filter.mp hxi).2
    have h2 := (Finset.mem_filter.mp hxj).2
    have := Option.some.inj (h1.symm.trans h2)
    omega
  have hbi_eq : ∑ j ∈ Finset.range k, (B j).card = ((Finset.range k).biUnion B).card :=
    (Finset.card_biUnion hdisj).symm
  have hbi_sub : (Finset.range k).biUnion B ⊆ I := by
    intro x hx; obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxj).1
  exact le_trans hsum_le (hbi_eq ▸ Finset.card_le_card hbi_sub)

end BfsProof

end Papers.arxiv_2212_00508
