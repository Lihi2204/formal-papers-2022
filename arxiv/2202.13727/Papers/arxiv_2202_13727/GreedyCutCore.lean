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

public import Papers.arxiv_2202_13727.Decomposition
import Mathlib.Tactic.Linarith

/-!
# Core Component-Coloring Primitives for Linear-Time Greedy Cut Extension

This module implements and verifies the `O(n + m)` per-component routines used in `GreedyCut.lean`
(Theorem 1, Lemma 2, and Lemma 3 of `arXiv:2202.13727`) and `EvenCycleFreeCut.lean` (Lemma 4):

## Main definitions

* `buildCompId`: assigns each vertex `v ∈ comps[k].verts` its component index `k` in `O(n)` ticks.
* `colorCompStep` and `colorCompLoop`: linear-time push-time DFS 2-coloring of a connected
  bipartite component `{v | compId[v] = k}` using a shared global `visited` vector.
* `countCrossEdges` and `flipCompVerts`: counts cut/uncut cross-edges to later components and
  optionally flips a component's 2-coloring.
* `extendOneComp`: colors one bipartite component and orients it to cut at least half of its
  cross-edges to `strictSuffixVerts`.

## Main results

* `buildCompId_time_le` and `buildCompId_spec`.
* `colorCompLoop_spec` and `extendOneComp_spec`.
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

/-- Assigns each vertex `v ∈ comps[k].verts` its component index `k` in `O(n)` ticks. -/
def buildCompId {n : ℕ} (comps : List (TBDComp n)) : TimeM ℕ (Vector ℕ n) := do
  let init ← vinit n comps.length
  let res ← listFoldM comps (init, 0) fun st comp => do
    let cid' ← listFoldM comp.verts st.1 fun vmap v => vset vmap v st.2
    pure (cid', st.2 + 1)
  pure res.1

/-- Time bound for `buildCompId`. -/
theorem buildCompId_time_le {n : ℕ} (comps : List (TBDComp n)) :
    (buildCompId comps).time ≤
      n + 2 * (comps.map fun c => c.verts.length).sum + 2 * comps.length + 3 := by
  let outerStep : (Vector ℕ n × ℕ) → TBDComp n → TimeM ℕ (Vector ℕ n × ℕ) := fun st comp => do
    let cid' ← listFoldM comp.verts st.1 fun vmap v => vset vmap v st.2
    pure (cid', st.2 + 1)
  have hfold : ∀ (L : List (TBDComp n)) (s : Vector ℕ n × ℕ),
      (listFoldM L s outerStep).time ≤
        2 * (L.map fun c => c.verts.length).sum + 2 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro s; simp
    | cons c cs ih =>
      intro s
      simp only [listFoldM_cons_time, List.map_cons,
        List.sum_cons, List.length_cons]
      have h1 : (outerStep s c).time ≤ 2 * c.verts.length + 1 := by
        simp only [outerStep, TimeM.time_bind, TimeM.time_pure]
        have := listFoldM_time_le c.verts s.1 (fun vmap v => vset vmap v s.2) 1
          (fun _ _ => by simp)
        omega
      have h2 := ih (outerStep s c).ret
      omega
  have hbuild_t : (buildCompId comps).time =
      (vinit n comps.length).time +
        (listFoldM comps ((vinit n comps.length).ret, 0) outerStep).time := by
    simp [buildCompId, outerStep]
  have hinit : (vinit n comps.length).time = n + 1 := rfl
  have hf := hfold comps ((vinit n comps.length).ret, 0)
  omega

/-- Correctness of `buildCompId`: for pairwise-disjoint components, every vertex `v ∈ comps[k]`
gets `compId[v] = k`. -/
theorem buildCompId_spec {n : ℕ} (comps : List (TBDComp n))
    (hdisj : comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset) :
    ∀ (k : ℕ) (hk : k < comps.length) (v : Fin n),
      v ∈ (comps[k]'hk).verts → (buildCompId comps).ret[v] = k := by
  let outerStep : (Vector ℕ n × ℕ) → TBDComp n → TimeM ℕ (Vector ℕ n × ℕ) := fun st comp => do
    let cid' ← listFoldM comp.verts st.1 fun vmap v => vset vmap v st.2
    pure (cid', st.2 + 1)
  have hinner : ∀ (L : List (Fin n)) (cid : Vector ℕ n) (idx : ℕ) (v : Fin n),
      (listFoldM L cid fun vmap w => vset vmap w idx).ret[v] =
        if v ∈ L then idx else cid[v] := by
    intro L
    induction L with
    | nil => intro cid idx v; simp
    | cons x xs ih =>
      intro cid idx v
      simp only [listFoldM_cons_ret]
      rw [ih]
      by_cases hvxs : v ∈ xs
      · simp [hvxs]
      · simp only [hvxs, ↓reduceIte, List.mem_cons, or_false]
        by_cases hvx : v = x
        · subst hvx
          simp only [↓reduceIte]
          change (cid.set v idx)[v] = idx
          exact vec_get_set_eq cid v idx
        · simp only [hvx, ↓reduceIte]
          change (cid.set x idx)[v] = cid[v]
          exact vec_get_set_ne cid hvx idx
  have houter : ∀ (L : List (TBDComp n)) (cid : Vector ℕ n) (base : ℕ),
      L.Pairwise (fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset) →
      let res := (listFoldM L (cid, base) outerStep).ret
      (∀ (k : ℕ) (hk : k < L.length) (v : Fin n), v ∈ (L[k]'hk).verts → res.1[v] = base + k) ∧
      (∀ v : Fin n, (∀ c ∈ L, v ∉ c.verts) → res.1[v] = cid[v]) := by
    intro L
    induction L with
    | nil =>
      intro cid base _
      exact ⟨fun _ hk => by simp at hk, fun v _ => by simp ⟩
    | cons c cs ih =>
      intro cid base hpw
      obtain ⟨hdisj_c, hpw_cs⟩ := List.pairwise_cons.mp hpw
      let cid1 := (listFoldM c.verts cid fun vmap w => vset vmap w base).ret
      obtain ⟨ih_mem, ih_out⟩ := ih cid1 (base + 1) hpw_cs
      have hres_eq : (listFoldM (c :: cs) (cid, base) outerStep).ret =
          (listFoldM cs (cid1, base + 1) outerStep).ret := by
        simp only [listFoldM_cons_ret, outerStep, TimeM.ret_bind, TimeM.ret_pure, cid1]
      dsimp only
      rw [hres_eq]
      refine ⟨fun k hk v hv => ?_, fun v hv => ?_⟩
      · cases k with
        | zero =>
          have hvc : v ∈ c.verts := hv
          have hv_not : ∀ c' ∈ cs, v ∉ c'.verts := fun c' hc' hvc' =>
            Finset.disjoint_left.mp (hdisj_c c' hc') (List.mem_toFinset.mpr hvc)
              (List.mem_toFinset.mpr hvc')
          rw [ih_out v hv_not, hinner]
          simp [hvc]
        | succ k' =>
          have hlt' := Nat.lt_of_succ_lt_succ hk
          have := ih_mem k' hlt' v hv
          omega
      · rw [ih_out v (fun c' hc' => hv c' (List.mem_cons_of_mem c hc')), hinner]
        have hvc : v ∉ c.verts := hv c List.mem_cons_self
        simp [hvc]
  intro k hk v hv
  have hret : (buildCompId comps).ret =
      (listFoldM comps ((vinit n comps.length).ret, 0) outerStep).ret.1 := by
    simp [buildCompId, outerStep]
  rw [hret]
  simpa using (houter comps (vinit n comps.length).ret 0 hdisj).1 k hk v hv

/-- Single neighbor step in `colorCompStep`. -/
private def colorCompNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (cu : Bool)
    (st : Vector Bool n × Vector Bool n × List (Fin n)) (w : Fin n) :
    TimeM ℕ (Vector Bool n × Vector Bool n × List (Fin n)) := do
  let cw ← vget compId w
  if cw == k then
    let vw ← vget st.1 w
    if vw then pure st
    else do
      let vis' ← vset st.1 w true
      let c' ← vset st.2.1 w (!cu)
      pure (vis', c', w :: st.2.2)
  else pure st

/-- One push-time DFS expansion step on vertex `u` inside component `k`: discovers all unvisited
neighbors `w` with `compId[w] = k`, colors them `!col[u]`, marks them visited, and pushes them. -/
def colorCompStep {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (visited : Vector Bool n) (col : Vector Bool n) (u : Fin n) (rest : List (Fin n)) :
    TimeM ℕ (Vector Bool n × Vector Bool n × List (Fin n)) := do
  let cu ← vget col u
  let nbrs ← vget adj u
  listFoldM nbrs (visited, col, rest) (colorCompNbr compId k cu)

/-- Iterative push-time DFS loop 2-coloring the connected bipartite component `{v | compId[v] = k}`
with explicit `fuel`. -/
def colorCompLoop {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ) :
    ℕ → Vector Bool n → Vector Bool n → List (Fin n) →
    TimeM ℕ (Vector Bool n × Vector Bool n)
  | 0, vis, col, _ => pure (vis, col)
  | _ + 1, vis, col, [] => pure (vis, col)
  | fuel + 1, vis, col, u :: rest => do
    TimeM.tick 1
    let res ← colorCompStep adj compId k vis col u rest
    colorCompLoop adj compId k fuel res.1 res.2.1 res.2.2

/-- Single neighbor step in `countCrossEdges`. -/
private def countCrossNbr {n : ℕ} (compId : Vector ℕ n) (col : Vector Bool n) (k : ℕ) (cu : Bool)
    (acc : ℕ × ℕ) (w : Fin n) : TimeM ℕ (ℕ × ℕ) := do
  let cw ← vget compId w
  if k < cw then
    let cwCol ← vget col w
    if cu != cwCol then pure (acc.1 + 1, acc.2) else pure (acc.1, acc.2 + 1)
  else pure acc

/-- Counts cross-edges from component `k` (`verts`) to later components (`compId[w] > k`) that are
cut under `col` (`ret.1`) versus cut under flipping `col` on `verts` (`ret.2`). -/
def countCrossEdges {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (col : Vector Bool n) (k : ℕ) (verts : List (Fin n)) : TimeM ℕ (ℕ × ℕ) :=
  listFoldM verts (0, 0) fun acc u => do
    let cu ← vget col u
    let nbrs ← vget adj u
    listFoldM nbrs acc (countCrossNbr compId col k cu)

/-- Flips the Boolean color of every vertex in `verts`. -/
def flipCompVerts {n : ℕ} (col : Vector Bool n) (verts : List (Fin n)) :
    TimeM ℕ (Vector Bool n) :=
  listFoldM verts col fun c u => do
    let cu ← vget c u
    vset c u (!cu)

/-- Colors one bipartite component `k` (`verts`) and chooses whichever of its two proper
2-colorings cuts at least half of its edges to later components (`compId[w] > k`). -/
def extendOneComp {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (verts : List (Fin n)) (vis : Vector Bool n) (col : Vector Bool n) :
    TimeM ℕ (Vector Bool n × Vector Bool n) :=
  match verts with
  | [] => pure (vis, col)
  | r :: _ => do
    let vis1 ← vset vis r true
    let col1 ← vset col r false
    let res2 ← colorCompLoop adj compId k verts.length vis1 col1 [r]
    let cnt ← countCrossEdges adj compId res2.2 k verts
    if cnt.1 < cnt.2 then
      let col3 ← flipCompVerts res2.2 verts
      pure (res2.1, col3)
    else
      pure res2

/-- Remaining-vertex set for the potential function of `colorCompLoop`. -/
def compRemSet {n : ℕ} (S : Finset (Fin n)) (vis : Vector Bool n) (stk : List (Fin n)) :
    Finset (Fin n) :=
  S.filter fun v => vis[v] = false ∨ v ∈ stk

/-- Amortized degree potential for `colorCompLoop` on component `S`. -/
def compPot {n : ℕ} (adj : Vector (List (Fin n)) n) (S : Finset (Fin n))
    (vis : Vector Bool n) (stk : List (Fin n)) : ℕ :=
  ∑ v ∈ compRemSet S vis stk, (5 * (adj[v]).length + 4)

private theorem bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_not_ne_not {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

private theorem colorCompNbr_time_le {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (cu : Bool)
    (st : Vector Bool n × Vector Bool n × List (Fin n)) (w : Fin n) :
    (colorCompNbr compId k cu st w).time ≤ 4 := by
  simp only [colorCompNbr, vget_bind, vset_bind]
  split_ifs <;> simp

private theorem colorCompNbr_ret {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (cu : Bool)
    (st : Vector Bool n × Vector Bool n × List (Fin n)) (w : Fin n) :
    (colorCompNbr compId k cu st w).ret =
      if compId[w] == k then
        if st.1[w] then st else (st.1.set w true, st.2.1.set w (!cu), w :: st.2.2)
      else st := by
  simp only [colorCompNbr, vget_bind, vset_bind]
  split_ifs <;> simp

private theorem colorCompStep_fold_spec {n : ℕ} {G : SimpleGraph (Fin n)} (compId : Vector ℕ n)
    (k : ℕ) (S : Finset (Fin n))
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (cTrue : Fin n → Bool)
    (hcTrue : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → cTrue a ≠ cTrue b)
    (vis col : Vector Bool n) (u : Fin n)
    (huS : u ∈ S) (hu_col : col[u] = cTrue u) :
    ∀ (L : List (Fin n)) (v0 c0 : Vector Bool n) (stk0 : List (Fin n)),
      (∀ w ∈ L, G.Adj u w) →
      (∀ w : Fin n, w ∉ S → v0[w] = vis[w] ∧ c0[w] = col[w]) →
      (∀ w : Fin n, vis[w] = true → v0[w] = true ∧ c0[w] = col[w]) →
      stk0.Nodup →
      (∀ w ∈ stk0, w ∈ S ∧ v0[w] = true) →
      (∀ w ∈ S, v0[w] = true → c0[w] = cTrue w) →
      let r := (listFoldM L (v0, c0, stk0) (colorCompNbr compId k col[u])).ret
      (∀ w : Fin n, w ∉ S → r.1[w] = vis[w] ∧ r.2.1[w] = col[w]) ∧
      (∀ w : Fin n, v0[w] = true → r.1[w] = true ∧ r.2.1[w] = c0[w]) ∧
      (∀ w ∈ S, r.1[w] = true ↔ v0[w] = true ∨ w ∈ L) ∧
      (∀ w : Fin n, w ∈ r.2.2 ↔ w ∈ stk0 ∨ (w ∈ S ∧ w ∈ L ∧ v0[w] = false)) ∧
      r.2.2.Nodup ∧
      (∀ w ∈ r.2.2, w ∈ S ∧ r.1[w] = true) ∧
      (∀ w ∈ S, r.1[w] = true → r.2.1[w] = cTrue w) := by
  intro L
  induction L with
  | nil =>
    intro v0 c0 stk0 _ hout hmon hnd hstk hca
    dsimp only; rw [listFoldM_nil_ret]
    exact ⟨hout, fun _ hw => ⟨hw, rfl⟩, fun _ _ => by simp, fun _ => by simp, hnd, hstk, hca⟩
  | cons z zs ih =>
    intro v0 c0 stk0 hL hout hmon hnd hstk hca
    have huz : G.Adj u z := hL z List.mem_cons_self
    have hzs : ∀ w ∈ zs, G.Adj u w := fun w hw => hL w (List.mem_cons_of_mem z hw)
    have hcons : (listFoldM (z :: zs) (v0, c0, stk0) (colorCompNbr compId k col[u])).ret =
        (listFoldM zs (colorCompNbr compId k col[u] (v0, c0, stk0) z).ret
          (colorCompNbr compId k col[u])).ret := by
      simp
    dsimp only
    rw [hcons, colorCompNbr_ret]
    by_cases hzS : z ∈ S
    · have hcz : (compId[z] == k) = true := beq_iff_eq.mpr ((hcid z).mpr hzS)
      simp only [hcz, ↓reduceIte]
      cases hvz : v0[z] with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih v0 c0 stk0 hzs hout hmon hnd hstk hca
        refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · rw [i3 w hwS, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl hvz
            · exact Or.inr h
        · rw [i4 w, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
          · rintro (h | ⟨h1, rfl | h2, h3⟩)
            · exact Or.inl h
            · rw [hvz] at h3; cases h3
            · exact Or.inr ⟨h1, h2, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let v1 := v0.set z true
        let c1 := c0.set z (!col[u])
        have hz_not_stk : z ∉ stk0 := fun h => by
          have := (hstk z h).2; rw [hvz] at this; cases this
        have hcu_z : (!col[u]) = cTrue z := by
          rw [hu_col]
          exact bool_not_eq_of_ne (hcTrue u z huS hzS huz)
        have hout1 : ∀ w : Fin n, w ∉ S → v1[w] = vis[w] ∧ c1[w] = col[w] := fun w hw => by
          have hne : w ≠ z := fun h => hw (h ▸ hzS)
          rw [vec_get_set_ne v0 hne, vec_get_set_ne c0 hne]; exact hout w hw
        have hmon1 : ∀ w : Fin n, vis[w] = true → v1[w] = true ∧ c1[w] = col[w] := fun w hw => by
          have hne : w ≠ z := fun h => by
            subst h; have := (hmon w hw).1; rw [hvz] at this; cases this
          rw [vec_get_set_ne v0 hne, vec_get_set_ne c0 hne]; exact hmon w hw
        have hmon01 : ∀ w : Fin n, v0[w] = true → v1[w] = true ∧ c1[w] = c0[w] := fun w hw => by
          have hne : w ≠ z := fun h => by subst h; rw [hvz] at hw; cases hw
          rw [vec_get_set_ne _ hne, vec_get_set_ne _ hne]; exact ⟨hw, rfl⟩
        have hstk1 : ∀ w ∈ z :: stk0, w ∈ S ∧ v1[w] = true := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hzS, vec_get_set_eq v0 w true⟩
          · exact ⟨(hstk w hw').1, (hmon01 w (hstk w hw').2).1⟩
        have hca1 : ∀ w ∈ S, v1[w] = true → c1[w] = cTrue w := fun w hwS hwv => by
          by_cases hwz : w = z
          · subst hwz; rw [vec_get_set_eq]; exact hcu_z
          · rw [vec_get_set_ne _ hwz] at hwv ⊢; exact hca w hwS hwv
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
          ih v1 c1 (z :: stk0) hzs hout1 hmon1 (List.nodup_cons.mpr ⟨hz_not_stk, hnd⟩) hstk1 hca1
        refine ⟨i1, fun w hw => ?_, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · obtain ⟨hv1, hc1⟩ := hmon01 w hw
          obtain ⟨hv2, hc2⟩ := i2 w hv1
          exact ⟨hv2, hc2.trans hc1⟩
        · rw [i3 w hwS, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz
            have h1t : v1[w] = true := vec_get_set_eq v0 w true
            simp [h1t]
          · rw [vec_get_set_ne _ hwz]
            simp [hwz]
        · rw [i4 w, List.mem_cons, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz
            have h1t : v1[w] = true := vec_get_set_eq v0 w true
            simp [h1t, hzS, hvz]
          · rw [vec_get_set_ne _ hwz]
            simp [hwz]
    · have hcz : (compId[z] == k) = false := beq_false_of_ne fun h => hzS ((hcid z).mp h)
      simp only [hcz, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih v0 c0 stk0 hzs hout hmon hnd hstk hca
      refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
      · rw [i3 w hwS, List.mem_cons]
        have hwz : w ≠ z := fun h => hzS (h ▸ hwS)
        simp [hwz]
      · rw [i4 w, List.mem_cons]
        constructor
        · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
        · rintro (h | ⟨h1, rfl | h2, h3⟩)
          · exact Or.inl h
          · exact absurd h1 hzS
          · exact Or.inr ⟨h1, h2, h3⟩

private theorem colorCompStep_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (S : Finset (Fin n))
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (cTrue : Fin n → Bool)
    (hcTrue : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → cTrue a ≠ cTrue b)
    (vis col : Vector Bool n) (u : Fin n) (rest : List (Fin n))
    (huS : u ∈ S) (hu_col : col[u] = cTrue u)
    (hrest_nd : rest.Nodup)
    (hrest_S : ∀ w ∈ rest, w ∈ S ∧ vis[w] = true)
    (hcol_agree : ∀ w ∈ S, vis[w] = true → col[w] = cTrue w)
    (hfront : ∀ x ∈ S, vis[x] = true → x ∉ u :: rest → ∀ y ∈ S, G.Adj x y → vis[y] = true) :
    let res := (colorCompStep A.adj compId k vis col u rest).ret
    let vis' := res.1
    let col' := res.2.1
    let stk' := res.2.2
    (∀ w : Fin n, w ∉ S → vis'[w] = vis[w] ∧ col'[w] = col[w]) ∧
    (∀ w : Fin n, vis[w] = true → vis'[w] = true ∧ col'[w] = col[w]) ∧
    (∀ w ∈ S, vis'[w] = true ↔ vis[w] = true ∨ G.Adj u w) ∧
    (∀ w : Fin n, w ∈ stk' ↔ w ∈ rest ∨ (w ∈ S ∧ G.Adj u w ∧ vis[w] = false)) ∧
    stk'.Nodup ∧
    (∀ w ∈ stk', w ∈ S ∧ vis'[w] = true) ∧
    (∀ w ∈ S, vis'[w] = true → col'[w] = cTrue w) ∧
    (∀ x ∈ S, vis'[x] = true → x ∉ stk' → ∀ y ∈ S, G.Adj x y → vis'[y] = true) ∧
    (colorCompStep A.adj compId k vis col u rest).time ≤ 5 * (A.adj[u]).length + 3 := by
  have hret_eq : (colorCompStep A.adj compId k vis col u rest).ret =
      (listFoldM A.adj[u] (vis, col, rest) (colorCompNbr compId k col[u])).ret := by
    simp [colorCompStep]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ :=
    colorCompStep_fold_spec compId k S hcid cTrue hcTrue vis col u huS hu_col A.adj[u] vis col rest
      (fun w hw => (A.mem_iff u w).mp hw) (fun _ _ => ⟨rfl, rfl⟩) (fun _ h => ⟨h, rfl⟩)
      hrest_nd hrest_S hcol_agree
  have htime : (colorCompStep A.adj compId k vis col u rest).time ≤ 5 * (A.adj[u]).length + 3 := by
    unfold colorCompStep
    rw [TimeM.time_bind, TimeM.time_bind]
    have t1 : (vget col u).time = 1 := rfl
    have t2 : (vget A.adj u).time = 1 := rfl
    have t3 := listFoldM_time_le A.adj[u] (vis, col, rest) (colorCompNbr compId k col[u]) 4
      (fun b a _ => colorCompNbr_time_le compId k col[u] b a)
    change (vget col u).time + ((vget A.adj u).time +
      (listFoldM A.adj[u] (vis, col, rest) (colorCompNbr compId k col[u])).time) ≤ _
    omega
  dsimp only
  rw [hret_eq]
  refine ⟨f1, f2, fun w hwS => ?_, fun w => ?_, f5, f6, f7, fun x hxS hxv hx_not y hyS hxy => ?_,
    htime⟩
  · rw [f3 w hwS, A.mem_iff]
  · rw [f4 w, A.mem_iff]
  · by_cases hxu : x = u
    · subst hxu
      exact (f3 y hyS).mpr (Or.inr ((A.mem_iff x y).mpr hxy))
    · have hxv0 : vis[x] = true := by
        cases h0 : vis[x] with
        | true => rfl
        | false =>
          have hmem := (f3 x hxS).mp hxv
          rcases hmem with h | h
          · rw [h0] at h; cases h
          · exact absurd ((f4 x).mpr (Or.inr ⟨hxS, h, h0⟩)) hx_not
      have hx_not_ur : x ∉ u :: rest := by
        rw [List.mem_cons]
        rintro (rfl | hx_r)
        · exact hxu rfl
        · exact hx_not ((f4 x).mpr (Or.inl hx_r))
      exact (f2 y (hfront x hxS hxv0 hx_not_ur y hyS hxy)).1

/-- Full correctness and amortized `O(∑_{v ∈ S} (1 + deg(v)))` time bound for `colorCompLoop`. -/
theorem colorCompLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (S : Finset (Fin n))
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (cTrue : Fin n → Bool)
    (hcTrue : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → cTrue a ≠ cTrue b) :
    ∀ (fuel : ℕ) (vis col : Vector Bool n) (stk : List (Fin n)),
      (compRemSet S vis stk).card ≤ fuel →
      stk.Nodup →
      (∀ w ∈ stk, w ∈ S ∧ vis[w] = true) →
      (∀ w ∈ S, vis[w] = true → col[w] = cTrue w) →
      (∀ x ∈ S, vis[x] = true → x ∉ stk → ∀ y ∈ S, G.Adj x y → vis[y] = true) →
      let res := (colorCompLoop A.adj compId k fuel vis col stk).ret
      (∀ w : Fin n, w ∉ S → res.1[w] = vis[w] ∧ res.2[w] = col[w]) ∧
      (∀ w : Fin n, vis[w] = true → res.1[w] = true ∧ res.2[w] = col[w]) ∧
      (∀ w ∈ S, res.1[w] = true → res.2[w] = cTrue w) ∧
      (∀ x ∈ S, res.1[x] = true → ∀ y ∈ S, G.Adj x y → res.1[y] = true) ∧
      (colorCompLoop A.adj compId k fuel vis col stk).time ≤ compPot A.adj S vis stk := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis col stk hfuel _ hstk hca hfront
    have hemp : compRemSet S vis stk = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    have hstk_nil : stk = [] := by
      cases stk with
      | nil => rfl
      | cons u rest =>
        have hu := (hstk u List.mem_cons_self).1
        have hmem : u ∈ compRemSet S vis (u :: rest) :=
          Finset.mem_filter.mpr ⟨hu, Or.inr List.mem_cons_self⟩
        rw [hemp] at hmem; cases hmem
    subst hstk_nil
    dsimp only [colorCompLoop, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => ⟨h, rfl⟩, hca,
      fun x hxS hxv y hyS hxy => hfront x hxS hxv (by simp) y hyS hxy, Nat.zero_le _⟩
  | succ fuel ih =>
    intro vis col stk hfuel hnd hstk hca hfront
    cases stk with
    | nil =>
      dsimp only [colorCompLoop, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => ⟨h, rfl⟩, hca,
        fun x hxS hxv y hyS hxy => hfront x hxS hxv (by simp) y hyS hxy, Nat.zero_le _⟩
    | cons u rest =>
      obtain ⟨hu_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨huS, hu_vis⟩ := hstk u List.mem_cons_self
      have hrest_S : ∀ w ∈ rest, w ∈ S ∧ vis[w] = true := fun w hw =>
        hstk w (List.mem_cons_of_mem u hw)
      have hst := colorCompStep_spec A compId k S hcid cTrue hcTrue vis col u rest
        huS (hca u huS hu_vis) hrest_nd hrest_S hca hfront
      set stepRes := (colorCompStep A.adj compId k vis col u rest).ret
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, stime⟩ := hst
      have hrem_eq : compRemSet S stepRes.1 stepRes.2.2 =
          (compRemSet S vis (u :: rest)).erase u := by
        ext w
        simp only [compRemSet, Finset.mem_erase, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hwS, hwf | hws⟩
          · have hwf0 : vis[w] = false := by
              cases h0 : vis[w] with
              | false => rfl
              | true => have := (s2 w h0).1; rw [hwf] at this; cases this
            have hne : w ≠ u := fun h => by subst h; rw [hu_vis] at hwf0; cases hwf0
            exact ⟨hne, hwS, Or.inl hwf0⟩
          · rcases (s4 w).mp hws with hwr | ⟨_, _, hwf0⟩
            · have hne : w ≠ u := fun h => hu_not_rest (h ▸ hwr)
              exact ⟨hne, hwS, Or.inr (Or.inr hwr)⟩
            · have hne : w ≠ u := fun h => by subst h; rw [hu_vis] at hwf0; cases hwf0
              exact ⟨hne, hwS, Or.inl hwf0⟩
        · rintro ⟨hwu, hwS, hwf0 | rfl | hwr⟩
          · cases h1 : stepRes.1[w] with
            | false => exact ⟨hwS, Or.inl rfl⟩
            | true =>
              rcases (s3 w hwS).mp h1 with ht | hadj
              · rw [hwf0] at ht; cases ht
              · exact ⟨hwS, Or.inr ((s4 w).mpr (Or.inr ⟨hwS, hadj, hwf0⟩))⟩
          · exact absurd rfl hwu
          · exact ⟨hwS, Or.inr ((s4 w).mpr (Or.inl hwr))⟩
      have hu_in_rem : u ∈ compRemSet S vis (u :: rest) :=
        Finset.mem_filter.mpr ⟨huS, Or.inr List.mem_cons_self⟩
      have hcard_drop : (compRemSet S stepRes.1 stepRes.2.2).card + 1 =
          (compRemSet S vis (u :: rest)).card := by
        rw [hrem_eq, Finset.card_erase_add_one hu_in_rem]
      have hpot_drop : compPot A.adj S stepRes.1 stepRes.2.2 + (5 * (A.adj[u]).length + 4) =
          compPot A.adj S vis (u :: rest) := by
        unfold compPot
        rw [hrem_eq, Finset.sum_erase_add _ _ hu_in_rem]
      obtain ⟨i1, i2, i3, i4, itime⟩ :=
        ih stepRes.1 stepRes.2.1 stepRes.2.2 (by omega) s5 s6 s7 s8
      have hret_eq : (colorCompLoop A.adj compId k (fuel + 1) vis col (u :: rest)).ret =
          (colorCompLoop A.adj compId k fuel stepRes.1 stepRes.2.1 stepRes.2.2).ret := by
        simp [colorCompLoop, stepRes]
      have htime_eq : (colorCompLoop A.adj compId k (fuel + 1) vis col (u :: rest)).time =
          1 + (colorCompStep A.adj compId k vis col u rest).time +
            (colorCompLoop A.adj compId k fuel stepRes.1 stepRes.2.1 stepRes.2.2).time := by
        simp only [colorCompLoop, TimeM.time_bind, TimeM.time_tick, stepRes]
        omega
      dsimp only
      rw [hret_eq, htime_eq]
      refine ⟨fun w hw => ?_, fun w hw => ?_, i3, i4, by omega⟩
      · obtain ⟨hv1, hc1⟩ := s1 w hw
        obtain ⟨hv2, hc2⟩ := i1 w hw
        exact ⟨hv2.trans hv1, hc2.trans hc1⟩
      · obtain ⟨hv1, hc1⟩ := s2 w hw
        obtain ⟨hv2, hc2⟩ := i2 w hv1
        exact ⟨hv2, hc2.trans hc1⟩

private theorem countCrossNbr_ret {n : ℕ} (compId : Vector ℕ n) (col : Vector Bool n) (k : ℕ)
    (cu : Bool) (acc : ℕ × ℕ) (w : Fin n) :
    (countCrossNbr compId col k cu acc w).ret =
      if k < compId[w] then
        if cu != col[w] then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)
      else acc := by
  simp only [countCrossNbr, vget_bind]
  split_ifs <;> simp

private theorem countCrossNbr_time_le {n : ℕ} (compId : Vector ℕ n) (col : Vector Bool n) (k : ℕ)
    (cu : Bool) (acc : ℕ × ℕ) (w : Fin n) :
    (countCrossNbr compId col k cu acc w).time ≤ 2 := by
  simp only [countCrossNbr, vget_bind]
  split_ifs <;> simp

private theorem countCrossEdges_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (compId : Vector ℕ n) (col : Vector Bool n) (k : ℕ) (verts : List (Fin n))
    (hnd : verts.Nodup) (T : Finset (Fin n))
    (hdisj : Disjoint verts.toFinset T)
    (hT : ∀ w : Fin n, k < compId[w] ↔ w ∈ T) :
    let res := (countCrossEdges A.adj compId col k verts).ret
    res.1 = ((edgesBetween G verts.toFinset T).filter fun e =>
      e.lift ⟨fun a b => decide (col[a] ≠ col[b]), by intro a b; simp [ne_comm]⟩ = true).card ∧
    res.2 = ((edgesBetween G verts.toFinset T).filter fun e =>
      e.lift ⟨fun a b => decide (col[a] = col[b]), by intro a b; simp [eq_comm]⟩ = true).card ∧
    res.1 + res.2 = (edgesBetween G verts.toFinset T).card ∧
    (countCrossEdges A.adj compId col k verts).time ≤
      3 * (∑ u ∈ verts.toFinset, (A.adj[u]).length) + 4 * verts.length + 1 := by
  have hinner_ret : ∀ (u : Fin n) (L : List (Fin n)) (acc : ℕ × ℕ),
      (listFoldM L acc (countCrossNbr compId col k col[u])).ret =
        (acc.1 + (L.filter fun w => decide (k < compId[w]) && (col[u] != col[w])).length,
         acc.2 + (L.filter fun w => decide (k < compId[w]) && (col[u] == col[w])).length) := by
    intro u L
    induction L with
    | nil => intro acc; simp
    | cons w ws ih =>
      intro acc
      have hcons : (listFoldM (w :: ws) acc (countCrossNbr compId col k col[u])).ret =
          (listFoldM ws (countCrossNbr compId col k col[u] acc w).ret
            (countCrossNbr compId col k col[u])).ret := by
        simp
      rw [hcons, countCrossNbr_ret]
      by_cases hkw : k < compId[w]
      · have hkwt : decide (k < compId[w]) = true := decide_eq_true hkw
        simp only [hkw, ↓reduceIte]
        cases hcol : (col[u] != col[w]) with
        | true =>
          have hceq : (col[u] == col[w]) = false := by
            cases h1 : col[u] <;> cases h2 : col[w] <;> simp_all
          simp only [↓reduceIte, ih, List.filter_cons, hkwt, hcol, hceq, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, List.length_cons]
          ext
          · dsimp only; omega
          · rfl
        | false =>
          have hceq : (col[u] == col[w]) = true := by
            cases h1 : col[u] <;> cases h2 : col[w] <;> simp_all
          simp only [Bool.false_eq_true, ↓reduceIte, ih, List.filter_cons, hkwt, hcol, hceq,
            Bool.and_true, Bool.and_false, List.length_cons]
          ext
          · rfl
          · dsimp only; omega
      · simp only [hkw, ↓reduceIte, ih, List.filter_cons, decide_false, Bool.false_and,
          Bool.false_eq_true]
  let outerStep : (ℕ × ℕ) → Fin n → TimeM ℕ (ℕ × ℕ) := fun acc u => do
    let cu ← vget col u
    let nbrs ← vget A.adj u
    listFoldM nbrs acc (countCrossNbr compId col k cu)
  have houter : ∀ (L : List (Fin n)) (acc : ℕ × ℕ), L.Nodup →
      (listFoldM L acc outerStep).ret =
        (acc.1 + ∑ u ∈ L.toFinset,
            (A.adj[u].filter fun w => decide (k < compId[w]) && (col[u] != col[w])).length,
         acc.2 + ∑ u ∈ L.toFinset,
            (A.adj[u].filter fun w => decide (k < compId[w]) && (col[u] == col[w])).length) ∧
      (listFoldM L acc outerStep).time ≤
        3 * (∑ u ∈ L.toFinset, (A.adj[u]).length) + 4 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons u us ih =>
      intro acc hndL
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hndL
      have hu_not_f : u ∉ us.toFinset := by simpa using hu_not
      have hst_ret : (outerStep acc u).ret =
          (acc.1 + (A.adj[u].filter fun w => decide (k < compId[w]) && (col[u] != col[w])).length,
           acc.2 +
             (A.adj[u].filter fun w => decide (k < compId[w]) && (col[u] == col[w])).length) := by
        simpa [outerStep] using hinner_ret u A.adj[u] acc
      have hst_t : (outerStep acc u).time ≤ 3 * (A.adj[u]).length + 3 := by
        unfold outerStep
        rw [TimeM.time_bind, TimeM.time_bind]
        have t1 : (vget col u).time = 1 := rfl
        have t2 : (vget A.adj u).time = 1 := rfl
        have t3 := listFoldM_time_le A.adj[u] acc (countCrossNbr compId col k col[u]) 2
          (fun b a _ => countCrossNbr_time_le compId col k col[u] b a)
        change (vget col u).time + ((vget A.adj u).time +
          (listFoldM A.adj[u] acc (countCrossNbr compId col k col[u])).time) ≤ _
        omega
      have hcons_r : (listFoldM (u :: us) acc outerStep).ret =
          (listFoldM us (outerStep acc u).ret outerStep).ret := by simp
      have hcons_t : (listFoldM (u :: us) acc outerStep).time =
          1 + (outerStep acc u).time + (listFoldM us (outerStep acc u).ret outerStep).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ih_r, ih_t⟩ := ih (outerStep acc u).ret hus_nd
      have htime_step : (listFoldM (u :: us) acc outerStep).time ≤
          3 * (∑ x ∈ (u :: us).toFinset, (A.adj[x]).length) + 4 * (u :: us).length + 1 := by
        rw [hcons_t, List.toFinset_cons, Finset.sum_insert hu_not_f, List.length_cons]
        omega
      refine ⟨?_, htime_step⟩
      rw [hcons_r, ih_r, hst_ret, List.toFinset_cons, Finset.sum_insert hu_not_f,
        Finset.sum_insert hu_not_f]
      ext <;> dsimp only <;> omega
  have hbij : ∀ (P : Bool → Bool → Bool) (hPsym : ∀ a b, P a b = P b a),
      (∑ u ∈ verts.toFinset,
          (A.adj[u].filter fun w => decide (k < compId[w]) && P col[u] col[w]).length) =
        ((edgesBetween G verts.toFinset T).filter fun e =>
          e.lift ⟨fun a b => P col[a] col[b], fun a b => hPsym _ _⟩ = true).card := by
    intro P hPsym
    let S := verts.toFinset
    let pairs := S.biUnion fun u =>
      ((A.adj[u].filter fun w => decide (k < compId[w]) && P col[u] col[w]).toFinset).image
        fun w => (u, w)
    have hcard_pairs : pairs.card =
        ∑ u ∈ S, (A.adj[u].filter fun w => decide (k < compId[w]) && P col[u] col[w]).length := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          List.toFinset_card_of_nodup ((A.nodup u).filter _)]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hcard_pairs]
    refine Finset.card_bij (fun (p : Fin n × Fin n) _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨u, huS, hp'⟩ := hp
      rw [Finset.mem_image] at hp'
      obtain ⟨w, hw, rfl⟩ := hp'
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw
      rw [Finset.mem_filter, mem_edgesBetween, Sym2.lift_mk]
      exact ⟨⟨SimpleGraph.mem_edgeFinset.mpr ((A.mem_iff u w).mp hw.1),
        u, huS, w, (hT w).mp hw.2.1, rfl⟩, hw.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_biUnion] at hp₁ hp₂
      obtain ⟨u₁, hu1, hp1'⟩ := hp₁
      obtain ⟨u₂, hu2, hp2'⟩ := hp₂
      rw [Finset.mem_image] at hp1' hp2'
      obtain ⟨w₁, hw1, rfl⟩ := hp1'
      obtain ⟨w₂, hw2, rfl⟩ := hp2'
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw1 hw2
      have hw1T : w₁ ∈ T := (hT w₁).mp hw1.2.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hw1T (Finset.disjoint_left.mp hdisj hu2)
    · intro e he
      rw [Finset.mem_filter, mem_edgesBetween] at he
      obtain ⟨⟨hadj, u, huS, w, hwT, rfl⟩, hP⟩ := he
      rw [Sym2.lift_mk] at hP
      refine ⟨(u, w), ?_, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨u, huS, Finset.mem_image.mpr ⟨w, ?_, rfl⟩⟩
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(A.mem_iff u w).mpr (SimpleGraph.mem_edgeFinset.mp hadj), (hT w).mpr hwT, hP⟩
  obtain ⟨hret, htime⟩ := houter verts (0, 0) hnd
  have h1 : (countCrossEdges A.adj compId col k verts).ret.1 =
      ((edgesBetween G verts.toFinset T).filter fun e =>
        e.lift ⟨fun a b => decide (col[a] ≠ col[b]),
          by intro a b; simp [ne_comm]⟩ = true).card := by
    have hr : (countCrossEdges A.adj compId col k verts).ret = _ := hret
    rw [hr]
    have hP := hbij (fun a b => a != b) (by intro a b; cases a <;> cases b <;> rfl)
    dsimp only at hP ⊢
    rw [Nat.zero_add, hP]
    congr 1
  have h2 : (countCrossEdges A.adj compId col k verts).ret.2 =
      ((edgesBetween G verts.toFinset T).filter fun e =>
        e.lift ⟨fun a b => decide (col[a] = col[b]),
          by intro a b; simp [eq_comm]⟩ = true).card := by
    have hr : (countCrossEdges A.adj compId col k verts).ret = _ := hret
    rw [hr]
    have hP := hbij (fun a b => a == b) (by intro a b; cases a <;> cases b <;> rfl)
    dsimp only at hP ⊢
    rw [Nat.zero_add, hP]
    congr 1
  have hsum : (countCrossEdges A.adj compId col k verts).ret.1 +
      (countCrossEdges A.adj compId col k verts).ret.2 =
      (edgesBetween G verts.toFinset T).card := by
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      refine Sym2.ind (fun a b => ?_) e
      simp only [Finset.mem_union, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq]
      tauto
    · rw [Finset.disjoint_left]
      intro e he1 he2
      refine Sym2.ind (fun a b h1' h2' => ?_) e he1 he2
      simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1' h2'
      exact h1'.2 h2'.2
  exact ⟨h1, h2, hsum, htime⟩

private theorem flipCompVerts_spec {n : ℕ} (col : Vector Bool n) (verts : List (Fin n))
    (hnd : verts.Nodup) :
    (∀ u : Fin n, (flipCompVerts col verts).ret[u] = if u ∈ verts then !col[u] else col[u]) ∧
    (flipCompVerts col verts).time ≤ 3 * verts.length + 1 := by
  have hret : ∀ (L : List (Fin n)) (c : Vector Bool n), L.Nodup →
      ∀ u : Fin n, (flipCompVerts c L).ret[u] = if u ∈ L then !c[u] else c[u] := by
    intro L
    induction L with
    | nil => intro c _ u; simp [flipCompVerts]
    | cons x xs ih =>
      intro c hndL u
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hndL
      have hstep : (flipCompVerts c (x :: xs)).ret =
          (flipCompVerts (c.set x (!c[x])) xs).ret := by
        simp [flipCompVerts]
      rw [hstep, ih _ hxs_nd]
      by_cases hux : u = x
      · subst hux
        simp [hx_not]
      · simp [hux, vec_get_set_ne _ hux]
  have ht := listFoldM_time_le verts col (fun c u => do let cu ← vget c u; vset c u (!cu)) 2
    (fun c u _ => by simp)
  exact ⟨hret verts col hnd, by rw [flipCompVerts]; omega⟩

/-- Correctness and amortized `O(∑_{v ∈ S} (1 + deg(v)))` time bound for `extendOneComp`. -/
theorem extendOneComp_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n))
    (vis col : Vector Bool n)
    (hnd : verts.Nodup) (hne : verts ≠ [])
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ verts.toFinset)
    (hvis_clean : ∀ v ∈ verts.toFinset, vis[v] = false)
    (hconn : (G.induce (verts.toFinset : Set (Fin n))).Connected)
    (hbip : (G.induce (verts.toFinset : Set (Fin n))).IsBipartite)
    (T : Finset (Fin n)) (hdisj : Disjoint verts.toFinset T)
    (hT : ∀ w : Fin n, k < compId[w] ↔ w ∈ T) :
    let res := (extendOneComp A.adj compId k verts vis col).ret
    (∀ w : Fin n, w ∉ verts.toFinset → res.1[w] = vis[w] ∧ res.2[w] = col[w]) ∧
    (∀ a b : Fin n, a ∈ verts.toFinset → b ∈ verts.toFinset → G.Adj a b →
      res.2[a] ≠ res.2[b]) ∧
    (edgesBetween G verts.toFinset T).card ≤
      2 * ((edgesBetween G verts.toFinset T).filter fun e =>
        e.lift ⟨fun a b => decide (res.2[a] ≠ res.2[b]),
          by intro a b; simp [ne_comm]⟩ = true).card ∧
    (extendOneComp A.adj compId k verts vis col).time ≤
      8 * (∑ u ∈ verts.toFinset, (A.adj[u]).length) + 11 * verts.length + 10 := by
  classical
  cases hverts : verts with
  | nil => exact absurd hverts hne
  | cons r rs =>
    subst hverts
    set S := (r :: rs).toFinset
    have hrS : r ∈ S := List.mem_toFinset.mpr List.mem_cons_self
    obtain ⟨fcol⟩ := hbip
    let baseC : Fin n → Bool := fun v =>
      if hv : v ∈ S then decide (fcol ⟨v, Finset.mem_coe.mpr hv⟩ = 0) else false
    let cTrue : Fin n → Bool := fun v => if baseC r then !baseC v else baseC v
    have hcTrue_r : cTrue r = false := by
      simp only [cTrue]; cases baseC r <;> rfl
    have hcTrue_prop : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → cTrue a ≠ cTrue b := by
      intro a b ha hb hab
      have hne_f : fcol ⟨a, Finset.mem_coe.mpr ha⟩ ≠ fcol ⟨b, Finset.mem_coe.mpr hb⟩ :=
        fcol.valid hab
      have hne_base : baseC a ≠ baseC b := by
        simp only [baseC, ha, hb, ↓reduceDIte, ne_eq, decide_eq_decide]
        have ha2 : (fcol ⟨a, Finset.mem_coe.mpr ha⟩).val < 2 := (fcol _).isLt
        have hb2 : (fcol ⟨b, Finset.mem_coe.mpr hb⟩).val < 2 := (fcol _).isLt
        intro hiff
        apply hne_f
        apply Fin.ext
        have h0a : fcol ⟨a, Finset.mem_coe.mpr ha⟩ = 0 ↔
            (fcol ⟨a, Finset.mem_coe.mpr ha⟩).val = 0 := Fin.ext_iff
        have h0b : fcol ⟨b, Finset.mem_coe.mpr hb⟩ = 0 ↔
            (fcol ⟨b, Finset.mem_coe.mpr hb⟩).val = 0 := Fin.ext_iff
        omega
      simp only [cTrue]
      cases baseC r <;> cases h1 : baseC a <;> cases h2 : baseC b <;> simp_all
    let vis1 := vis.set r true
    let col1 := col.set r false
    have hrem1 : compRemSet S vis1 [r] = S := by
      ext w
      simp only [compRemSet, Finset.mem_filter, List.mem_singleton, and_iff_left_iff_imp]
      intro hwS
      by_cases hwr : w = r
      · exact Or.inr hwr
      · left; rw [vec_get_set_ne _ hwr]; exact hvis_clean w hwS
    have hcard1 : (compRemSet S vis1 [r]).card = (r :: rs).length := by
      rw [hrem1, List.toFinset_card_of_nodup hnd]
    have hpot1 : compPot A.adj S vis1 [r] =
        5 * (∑ u ∈ S, (A.adj[u]).length) + 4 * (r :: rs).length := by
      unfold compPot
      rw [hrem1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hnd]
      ring
    have hloop := colorCompLoop_spec A compId k S hcid cTrue hcTrue_prop (r :: rs).length vis1 col1
      [r] (by omega) (List.nodup_singleton r)
      (fun w hw => by
        rw [List.mem_singleton] at hw; subst hw; exact ⟨hrS, vec_get_set_eq vis w true⟩)
      (fun w hwS hwv => by
        by_cases hwr : w = r
        · subst hwr; rw [vec_get_set_eq]; exact hcTrue_r.symm
        · rw [vec_get_set_ne _ hwr, hvis_clean w hwS] at hwv; cases hwv)
      (fun x hxS hxv hx_not => by
        rw [List.mem_singleton] at hx_not
        rw [vec_get_set_ne _ hx_not, hvis_clean x hxS] at hxv; cases hxv)
    set loopRes := (colorCompLoop A.adj compId k (r :: rs).length vis1 col1 [r]).ret
    obtain ⟨hl_out, hl_mon, hl_col, hl_cl, hl_time⟩ := hloop
    have hl_all_vis : ∀ w ∈ S, loopRes.1[w] = true := by
      intro w hwS
      obtain ⟨p⟩ := hconn ⟨r, Finset.mem_coe.mpr hrS⟩ ⟨w, Finset.mem_coe.mpr hwS⟩
      have hwalk : ∀ {a b : {x : Fin n // x ∈ (S : Set (Fin n))}}
          (q : (G.induce (S : Set (Fin n))).Walk a b),
          loopRes.1[a.1] = true → loopRes.1[b.1] = true := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y _ hxy _ ihw =>
          intro hx; exact ihw (hl_cl x.1 (Finset.mem_coe.mp x.2) hx y.1 (Finset.mem_coe.mp y.2) hxy)
      exact hwalk p (hl_mon r (vec_get_set_eq vis r true)).1
    have hl_prop : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → loopRes.2[a] ≠ loopRes.2[b] := by
      intro a b ha hb hab
      rw [hl_col a ha (hl_all_vis a ha), hl_col b hb (hl_all_vis b hb)]
      exact hcTrue_prop a b ha hb hab
    have hl_out' : ∀ w : Fin n, w ∉ S → loopRes.1[w] = vis[w] ∧ loopRes.2[w] = col[w] := by
      intro w hw
      have hne : w ≠ r := fun h => hw (h ▸ hrS)
      obtain ⟨hv, hc⟩ := hl_out w hw
      exact ⟨hv.trans (vec_get_set_ne vis hne true), hc.trans (vec_get_set_ne col hne false)⟩
    obtain ⟨hcs, hcf, hsum, hcnt_t⟩ :=
      countCrossEdges_spec A compId loopRes.2 k (r :: rs) hnd T hdisj hT
    set cs := (countCrossEdges A.adj compId loopRes.2 k (r :: rs)).ret.1
    set cf := (countCrossEdges A.adj compId loopRes.2 k (r :: rs)).ret.2
    have htime_all : (extendOneComp A.adj compId k (r :: rs) vis col).time ≤
        8 * (∑ u ∈ S, (A.adj[u]).length) + 11 * (r :: rs).length + 10 := by
      have ht_eq : (extendOneComp A.adj compId k (r :: rs) vis col).time =
          1 + 1 + (colorCompLoop A.adj compId k (r :: rs).length vis1 col1 [r]).time +
            (countCrossEdges A.adj compId loopRes.2 k (r :: rs)).time +
            (if cs < cf then
              (do let col3 ← flipCompVerts loopRes.2 (r :: rs); pure (loopRes.1, col3))
            else pure loopRes).time := by
        simp only [extendOneComp, TimeM.time_bind]
        have hv1 : (vset vis r true).ret = vis1 := rfl
        have hc1 : (vset col r false).ret = col1 := rfl
        have tv1 : (vset vis r true).time = 1 := rfl
        have tc1 : (vset col r false).time = 1 := rfl
        rw [hv1, hc1, tv1, tc1]
        dsimp only [loopRes, cs, cf]
        omega
      have tbranch : (if cs < cf then
            (do let col3 ← flipCompVerts loopRes.2 (r :: rs); pure (loopRes.1, col3))
          else pure loopRes).time ≤ 3 * (r :: rs).length + 1 := by
        split_ifs
        · simp only [TimeM.time_bind, TimeM.time_pure]
          have tflip := (flipCompVerts_spec loopRes.2 (r :: rs) hnd).2
          omega
        · simp only [TimeM.time_pure]; omega
      rw [ht_eq]
      dsimp only [S] at hl_time hpot1 ⊢
      omega
    have hret_eq : (extendOneComp A.adj compId k (r :: rs) vis col).ret =
        if cs < cf then (loopRes.1, (flipCompVerts loopRes.2 (r :: rs)).ret) else loopRes := by
      simp only [extendOneComp, vset_ret, TimeM.ret_bind, vis1, col1, loopRes, cs, cf]
      split_ifs <;> simp
    dsimp only
    suffices hgoal : ∀ res : Vector Bool n × Vector Bool n,
        res = (if cs < cf then (loopRes.1, (flipCompVerts loopRes.2 (r :: rs)).ret)
          else loopRes) →
        (∀ w : Fin n, w ∉ S → res.1[w] = vis[w] ∧ res.2[w] = col[w]) ∧
        (∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → res.2[a] ≠ res.2[b]) ∧
        (edgesBetween G S T).card ≤
          2 * ((edgesBetween G S T).filter fun e =>
            e.lift ⟨fun a b => decide (res.2[a] ≠ res.2[b]),
              by intro a b; simp [ne_comm]⟩ = true).card ∧
        (extendOneComp A.adj compId k (r :: rs) vis col).time ≤
          8 * (∑ u ∈ S, (A.adj[u]).length) + 11 * (r :: rs).length + 10 from
      hgoal _ hret_eq
    rintro _ rfl
    by_cases hlt : cs < cf
    · simp only [hlt, ↓reduceIte]
      have hfl := (flipCompVerts_spec loopRes.2 (r :: rs) hnd).1
      refine ⟨fun w hw => ?_, fun a b ha hb hab => ?_, ?_, htime_all⟩
      · have hwL : w ∉ r :: rs := by simpa [S] using hw
        simp only [hfl w, hwL, ↓reduceIte]
        exact hl_out' w hw
      · have haL : a ∈ r :: rs := List.mem_toFinset.mp ha
        have hbL : b ∈ r :: rs := List.mem_toFinset.mp hb
        simp only [hfl a, haL, ↓reduceIte, hfl b, hbL]
        exact bool_not_ne_not (hl_prop a b ha hb hab)
      · have hfilt_eq :
            ((edgesBetween G S T).filter fun e =>
              e.lift ⟨fun a b => decide ((flipCompVerts loopRes.2 (r :: rs)).ret[a] ≠
                (flipCompVerts loopRes.2 (r :: rs)).ret[b]),
                by intro a b; simp [ne_comm]⟩ = true) =
            ((edgesBetween G S T).filter fun e =>
              e.lift ⟨fun a b => decide (loopRes.2[a] = loopRes.2[b]),
                by intro a b; simp [eq_comm]⟩ = true) := by
          ext e
          refine Sym2.ind (fun a b => ?_) e
          simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq, and_congr_right_iff]
          intro he
          rw [mem_edgesBetween] at he
          obtain ⟨_, u, huS, w, hwT, heq⟩ := he
          have hwNotS : w ∉ S := fun h' => Finset.disjoint_left.mp hdisj h' hwT
          have huL : u ∈ r :: rs := List.mem_toFinset.mp huS
          have hwL : w ∉ r :: rs := by simpa [S] using hwNotS
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [hfl a, huL, ↓reduceIte, hfl b, hwL]
            cases loopRes.2[a] <;> cases loopRes.2[b] <;> decide
          · simp only [hfl a, hwL, ↓reduceIte, hfl b, huL]
            cases loopRes.2[a] <;> cases loopRes.2[b] <;> decide
        rw [hfilt_eq, ← hcf]
        dsimp only [S] at hsum ⊢
        omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨hl_out', hl_prop, by rw [← hcs]; dsimp only [S] at hsum ⊢; omega, htime_all⟩

end Papers.arxiv_2202_13727
