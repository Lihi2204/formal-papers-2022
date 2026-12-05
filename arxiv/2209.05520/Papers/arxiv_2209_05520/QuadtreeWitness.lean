module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arora–Asano Gluing Completeness and Inductive Tree Witnesses

Proves combinatorial completeness of wall contraction (`contractAll`) and single-color gluing
(`glueColorStep`) on disjoint path systems and single cycles, and defines the inductive
`ColorTreeWitness` structure bridging 2D dissection patching (`QuadtreePatch.lean`) to bottom-up
DP optimality (`QuadtreeDP.lean`):

- `IsChain`, `IsPathDecomp`, `contractAll_complete_paths`: completeness of `contractAll` on
  any vertex-disjoint path system across shared-wall portals.
- `IsCycleDecomp`, `contractAll_complete_cycle`: completeness of `contractAll` on any single
  closed cycle crossing the shared wall.
- `glueColorStep_complete_{zero,closed_left,closed_right,paths,cycle}`: completeness wrappers
  for `glueColorStep`.
- `ColorTreeWitness`, `ColorTreeWitness.edgeCount_le`: inductive single-color dissection tree
  witness with leaf edge-count bound.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Combinatorial Completeness of `contractAll` on Path Systems and Single Cycles -/

/-- Undirected equality of two endpoint pairs `{u, v} = {u', v'}`. -/
@[expose] def undirEq (e₁ e₂ : GlueEnd × GlueEnd) : Prop :=
  e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)

/-- Canonical undirected edge representation of a path/cycle segment sequence:
`IsChain u v internals es` means `es` has length `internals.length + 1` and its edges connect
`u — (0, k₀) — (0, k₁) — ... — (0, k_{m-1}) — v` up to individual edge orientation. -/
@[expose] def IsChain : GlueEnd → GlueEnd → List ℕ → List (GlueEnd × GlueEnd) → Prop
  | u, v, [], es => ∃ e, es = [e] ∧ undirEq e (u, v)
  | u, v, k :: ks, es =>
    ∃ e es', es = e :: es' ∧ undirEq e (u, (0, k)) ∧ IsChain (0, k) v ks es'

/-- A path-system decomposition of an edge list `es` on internal vertices `{t, t+1, ..., a-1}`:
every internal vertex `t ≤ k < a` appears once as an internal node of a unique path, all path
endpoints are outer (`> 0`), and the flattened path edges permute to `es`. -/
@[expose] def IsPathDecomp (t a : ℕ) (es : List (GlueEnd × GlueEnd))
    (outerPairs : List (ℕ × ℕ)) : Prop :=
  ∃ paths : List ((GlueEnd × GlueEnd) × List ℕ × List (GlueEnd × GlueEnd)),
    (∀ P ∈ paths, 0 < P.1.1.1 ∧ 0 < P.1.2.1 ∧ IsChain P.1.1 P.1.2 P.2.1 P.2.2) ∧
    (paths.map fun P => (P.1.1.2, P.1.2.2)) = outerPairs ∧
    (paths.flatMap fun P => P.2.1).Perm ((List.range (a - t)).map (· + t)) ∧
    (paths.flatMap fun P => P.2.2).Perm es

private theorem isChain_mem_endpoint {u v : GlueEnd} {ks : List ℕ}
    {es : List (GlueEnd × GlueEnd)} (hc : IsChain u v ks es)
    {e : GlueEnd × GlueEnd} (he : e ∈ es) :
    (e.1 = u ∨ e.1 = v ∨ ∃ k ∈ ks, e.1 = (0, k)) ∧
    (e.2 = u ∨ e.2 = v ∨ ∃ k ∈ ks, e.2 = (0, k)) := by
  induction ks generalizing u es with
  | nil =>
    obtain ⟨e0, rfl, hu⟩ := hc
    simp only [List.mem_singleton] at he; subst he
    rcases hu with rfl | rfl <;> simp
  | cons k ks ih =>
    obtain ⟨e0, es', rfl, hu, hrest⟩ := hc
    rcases List.mem_cons.mp he with rfl | he'
    · rcases hu with rfl | rfl <;> simp
    · obtain ⟨h1, h2⟩ := ih hrest he'
      constructor
      · rcases h1 with h | h | ⟨j, hj, h⟩
        · exact Or.inr (Or.inr ⟨k, List.mem_cons_self, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j, List.mem_cons_of_mem k hj, h⟩)
      · rcases h2 with h | h | ⟨j, hj, h⟩
        · exact Or.inr (Or.inr ⟨k, List.mem_cons_self, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j, List.mem_cons_of_mem k hj, h⟩)

private theorem isChain_not_touch {u v : GlueEnd} {ks : List ℕ} {k : ℕ}
    {es : List (GlueEnd × GlueEnd)} (hc : IsChain u v ks es)
    (hu : u ≠ (0, k)) (hv : v ≠ (0, k)) (hk : k ∉ ks) :
    ∀ e ∈ es, e.1 ≠ (0, k) ∧ e.2 ≠ (0, k) := by
  intro e he
  obtain ⟨h1, h2⟩ := isChain_mem_endpoint hc he
  constructor
  · intro heq; rcases h1 with h | h | ⟨j, hj, h⟩
    · exact hu (h.symm.trans heq)
    · exact hv (h.symm.trans heq)
    · have : k = j := by rw [heq] at h; exact (Prod.mk.inj h).2
      exact hk (this ▸ hj)
  · intro heq; rcases h2 with h | h | ⟨j, hj, h⟩
    · exact hu (h.symm.trans heq)
    · exact hv (h.symm.trans heq)
    · have : k = j := by rw [heq] at h; exact (Prod.mk.inj h).2
      exact hk (this ▸ hj)

private theorem filter_map_fst_glueSeg (p : GlueEnd × GlueEnd → Bool) (edges : List GlueSeg) :
    (edges.filter fun e => p e.1).map Prod.fst = (edges.map Prod.fst).filter p := by
  induction edges with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases p x.1 <;> simp [ih]

private theorem isChain_split_at {u v : GlueEnd} {k : ℕ} {ks₁ ks₂ : List ℕ}
    {es : List (GlueEnd × GlueEnd)} (hc : IsChain u v (ks₁ ++ k :: ks₂) es)
    (hu : u ≠ (0, k)) (hv : v ≠ (0, k)) (hk1 : k ∉ ks₁) (hk2 : k ∉ ks₂) :
    ∃ (es₁ : List (GlueEnd × GlueEnd)) (e1 e2 : GlueEnd × GlueEnd)
      (es₂ : List (GlueEnd × GlueEnd)) (a b : GlueEnd),
      es = es₁ ++ [e1, e2] ++ es₂ ∧
      a ≠ (0, k) ∧ b ≠ (0, k) ∧
      undirEq e1 (a, (0, k)) ∧ undirEq e2 ((0, k), b) ∧
      (∀ e ∈ es₁, e.1 ≠ (0, k) ∧ e.2 ≠ (0, k)) ∧
      (∀ e ∈ es₂, e.1 ≠ (0, k) ∧ e.2 ≠ (0, k)) ∧
      (∀ e12 : GlueEnd × GlueEnd, undirEq e12 (a, b) →
        IsChain u v (ks₁ ++ ks₂) (es₁ ++ e12 :: es₂)) := by
  induction ks₁ generalizing u es with
  | nil =>
    obtain ⟨e1, es', rfl, hu1, hc'⟩ := hc
    cases ks₂ with
    | nil =>
      obtain ⟨e2, rfl, hv2⟩ := hc'
      refine ⟨[], e1, e2, [], u, v, rfl, hu, hv, hu1, hv2, by simp, by simp, fun e12 he12 => ?_⟩
      exact ⟨e12, rfl, he12⟩
    | cons k2 ks2' =>
      obtain ⟨e2, es₂, rfl, hv2, hc''⟩ := hc'
      have hk2_ne : (0, k2) ≠ (0, k) := fun h => hk2 (by
        have : k2 = k := (Prod.mk.inj h).2; simp [this])
      have hnot2 : k ∉ ks2' := fun h => hk2 (List.mem_cons_of_mem k2 h)
      refine ⟨[], e1, e2, es₂, u, (0, k2), rfl, hu, hk2_ne, hu1, hv2, by simp,
        isChain_not_touch hc'' hk2_ne hv hnot2, fun e12 he12 => ?_⟩
      exact ⟨e12, es₂, rfl, he12, hc''⟩
  | cons k1 ks1' ih =>
    obtain ⟨e0, es', rfl, hu0, hc'⟩ := hc
    have hk1_ne : (0, k1) ≠ (0, k) := fun h => hk1 (by
      have : k1 = k := (Prod.mk.inj h).2; simp [this])
    have hk1' : k ∉ ks1' := fun h => hk1 (List.mem_cons_of_mem k1 h)
    obtain ⟨es₁, e1, e2, es₂, a, b, hes', ha, hb, he1, he2, hnt1, hnt2, hrep⟩ :=
      ih hc' hk1_ne hk1'
    have he0_nt : e0.1 ≠ (0, k) ∧ e0.2 ≠ (0, k) := by
      rcases hu0 with rfl | rfl
      · exact ⟨hu, hk1_ne⟩
      · exact ⟨hk1_ne, hu⟩
    refine ⟨e0 :: es₁, e1, e2, es₂, a, b, by simp [hes'], ha, hb, he1, he2, ?_, hnt2,
      fun e12 he12 => ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact he0_nt
      · exact hnt1 e he'
    · exact ⟨e0, es₁ ++ e12 :: es₂, rfl, hu0, hrep e12 he12⟩

private theorem filter_perm_two {α : Type*} {p : α → Bool} {l rest : List α} {x y : α}
    (hperm : l.Perm (x :: y :: rest))
    (hx : p x = true) (hy : p y = true) (hrest : ∀ z ∈ rest, p z = false) :
    (l.filter p).Perm [x, y] ∧ (l.filter fun z => !p z).Perm rest := by
  have h1 := hperm.filter p
  have h2 := hperm.filter (fun z => !p z)
  have hrest_f : rest.filter p = [] := List.filter_eq_nil_iff.mpr fun z hz => by
    rw [hrest z hz]; simp
  have hrest_t : (rest.filter fun z => !p z) = rest := List.filter_eq_self.mpr fun z hz => by
    rw [hrest z hz]; rfl
  simp only [List.filter_cons, hx, hy, ↓reduceIte, hrest_f, Bool.not_true,
    Bool.false_eq_true, hrest_t] at h1 h2
  exact ⟨h1, h2⟩

private theorem perm_mid_two {α : Type*} (l₁ l₂ : List α) (x y : α) :
    (l₁ ++ [x, y] ++ l₂).Perm (x :: y :: (l₁ ++ l₂)) := by
  have h1 : (l₁ ++ (x :: y :: l₂)).Perm (x :: (l₁ ++ y :: l₂)) := List.perm_middle
  have h2 : (x :: (l₁ ++ y :: l₂)).Perm (x :: y :: (l₁ ++ l₂)) := List.perm_middle.cons x
  simpa [List.append_assoc] using h1.trans h2

private theorem contractOne_pathDecomp {t a : ℕ} (hta : t < a) {edges : List GlueSeg}
    {outerPairs : List (ℕ × ℕ)} (hpd : IsPathDecomp t a (edges.map Prod.fst) outerPairs) :
    ∃ edges', contractOne t (Sum.inl edges) = some (Sum.inl edges') ∧
      IsPathDecomp (t + 1) a (edges'.map Prod.fst) outerPairs := by
  obtain ⟨paths, hvalid, houter, hks_perm, hes_perm⟩ := hpd
  have ht_mem : t ∈ paths.flatMap fun P => P.2.1 :=
    hks_perm.mem_iff.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by omega⟩)
  obtain ⟨P, hP_mem, ht_P⟩ := List.mem_flatMap.mp ht_mem
  obtain ⟨pL, pR, rfl⟩ := List.append_of_mem hP_mem
  have hnodup_all : ((pL ++ P :: pR).flatMap fun Q => Q.2.1).Nodup :=
    hks_perm.nodup_iff.mpr ((List.nodup_range).map fun _ _ h => by omega)
  obtain ⟨kL, kR, hP_ks⟩ := List.append_of_mem ht_P
  have hP_val := hvalid P (by simp)
  have hnodup_P : P.2.1.Nodup := by
    have hsub : P.2.1.Sublist ((pL ++ P :: pR).flatMap fun Q => Q.2.1) := by
      rw [List.flatMap_append, List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact hnodup_all.sublist hsub
  rw [hP_ks] at hnodup_P
  have ht_kL : t ∉ kL := fun h => by
    have := (List.nodup_append.mp hnodup_P).2.2 t h t List.mem_cons_self
    exact this rfl
  have ht_kR : t ∉ kR := (List.nodup_cons.mp (List.nodup_append.mp hnodup_P).2.1).1
  have hu_ne : P.1.1 ≠ (0, t) := fun h => by have := hP_val.1; rw [h] at this; omega
  have hv_ne : P.1.2 ≠ (0, t) := fun h => by have := hP_val.2.1; rw [h] at this; omega
  have hP_chain : IsChain P.1.1 P.1.2 (kL ++ t :: kR) P.2.2 := by
    rw [← hP_ks]; exact hP_val.2.2
  obtain ⟨es₁, e1, e2, es₂, aEnd, bEnd, hP_es, ha_ne, hb_ne, he1_u, he2_u, hnt1, hnt2, hrep⟩ :=
    isChain_split_at hP_chain hu_ne hv_ne ht_kL ht_kR
  have hnt_other : ∀ Q ∈ pL ++ pR, ∀ e ∈ Q.2.2, e.1 ≠ (0, t) ∧ e.2 ≠ (0, t) := by
    intro Q hQ
    have hQ_mem : Q ∈ pL ++ P :: pR := by
      rcases List.mem_append.mp hQ with h | h <;> simp [h]
    have hQv := hvalid Q hQ_mem
    have ht_notQ : t ∉ Q.2.1 := by
      intro htQ
      rw [List.flatMap_append, List.flatMap_cons] at hnodup_all
      rcases List.mem_append.mp hQ with hQl | hQr
      · have h1 : t ∈ pL.flatMap fun R => R.2.1 := List.mem_flatMap.mpr ⟨Q, hQl, htQ⟩
        have h2 : t ∈ P.2.1 ++ pR.flatMap fun R => R.2.1 := List.mem_append_left _ ht_P
        exact (List.nodup_append.mp hnodup_all).2.2 t h1 t h2 rfl
      · have h1 : t ∈ pR.flatMap fun R => R.2.1 := List.mem_flatMap.mpr ⟨Q, hQr, htQ⟩
        exact (List.nodup_append.mp (List.nodup_append.mp hnodup_all).2.1).2.2 t ht_P t h1 rfl
    exact isChain_not_touch hQv.2.2 (fun h => by have := hQv.1; rw [h] at this; omega)
      (fun h => by have := hQv.2.1; rw [h] at this; omega) ht_notQ
  set restFst := es₁ ++ es₂ ++ (pL ++ pR).flatMap fun Q => Q.2.2
  have hperm_all : (edges.map Prod.fst).Perm (e1 :: e2 :: restFst) := by
    refine hes_perm.symm.trans ?_
    have h1 : ((pL ++ P :: pR).flatMap fun Q => Q.2.2).Perm
        (P.2.2 ++ (pL ++ pR).flatMap fun Q => Q.2.2) := by
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_append, ← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc])
    refine h1.trans ?_
    rw [hP_es]
    exact (perm_mid_two es₁ es₂ e1 e2).append_right _
  let touchEnd : GlueEnd × GlueEnd → Bool := fun p => decide (p.1 = (0, t) ∨ p.2 = (0, t))
  have ht_e1 : touchEnd e1 = true := by
    simp only [touchEnd, decide_eq_true_eq]; rcases he1_u with rfl | rfl <;> simp
  have ht_e2 : touchEnd e2 = true := by
    simp only [touchEnd, decide_eq_true_eq]; rcases he2_u with rfl | rfl <;> simp
  have ht_rest : ∀ e ∈ restFst, touchEnd e = false := by
    intro e he
    simp only [touchEnd, decide_eq_false_iff_not, not_or]
    rcases List.mem_append.mp he with h12 | hother
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hnt1 e h1
      · exact hnt2 e h2
    · obtain ⟨Q, hQ, heQ⟩ := List.mem_flatMap.mp hother
      exact hnt_other Q hQ e heQ
  obtain ⟨hinc_perm, hrest_perm⟩ := filter_perm_two hperm_all ht_e1 ht_e2 ht_rest
  set touch : GlueSeg → Bool := fun e => touchEnd e.1
  have hinc_map : (edges.filter touch).map Prod.fst = (edges.map Prod.fst).filter touchEnd :=
    filter_map_fst_glueSeg touchEnd edges
  have hrest_map : (edges.filter fun e => !touch e).map Prod.fst =
      (edges.map Prod.fst).filter fun p => !touchEnd p :=
    filter_map_fst_glueSeg (fun p => !touchEnd p) edges
  have hinc_len : (edges.filter touch).length = 2 := by
    have := hinc_perm.length_eq
    rw [← hinc_map, List.length_map] at this; exact this
  rcases List.length_eq_two.mp hinc_len with ⟨s1, s2, hinc_eq⟩
  rcases s1 with ⟨⟨u1, v1⟩, w1⟩
  rcases s2 with ⟨⟨u2, v2⟩, w2⟩
  rw [hinc_eq] at hinc_map
  simp only [List.map_cons, List.map_nil] at hinc_map
  rw [← hinc_map] at hinc_perm
  have hor := List.perm_pair.mp hinc_perm
  have hnot_bad : ¬ ((u1 = (0, t) ∧ v1 = (0, t)) ∨ (u2 = (0, t) ∧ v2 = (0, t))) := by
    rcases hor with h | h <;> (
      simp only [List.cons.injEq, and_true] at h
      rcases h with ⟨h1, h2⟩
      rcases he1_u with he1 | he1 <;> rcases he2_u with he2 | he2 <;>
        (simp only [he1, he2, Prod.mk.injEq] at h1 h2;
         rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩;
         simp [ha_ne, hb_ne]))
  let aw := if v1 = (0, t) then (u1, w1) else (v1, w1.reverse)
  let bw := if u2 = (0, t) then (v2, w2) else (u2, w2.reverse)
  refine ⟨((aw.1, bw.1), aw.2 ++ bw.2) :: (edges.filter fun e => !touch e), ?_, ?_⟩
  · rw [contractOne_inl]
    dsimp only
    change (match edges.filter touch with
      | [((u, v), w)] =>
        if u = (0, t) ∧ v = (0, t) ∧ (edges.filter fun e => !touch e).isEmpty then
          some (Sum.inr w)
        else none
      | [((u1, v1), w1), ((u2, v2), w2)] =>
        if (u1 = (0, t) ∧ v1 = (0, t)) ∨ (u2 = (0, t) ∧ v2 = (0, t)) then none
        else
          let (a, wa) := if v1 = (0, t) then (u1, w1) else (v1, w1.reverse)
          let (b, wb) := if u2 = (0, t) then (v2, w2) else (u2, w2.reverse)
          some (Sum.inl (((a, b), wa ++ wb) :: (edges.filter fun e => !touch e)))
      | _ => none) = _
    rw [hinc_eq]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_bad)]
  · have hab_undir : undirEq (aw.1, bw.1) (aEnd, bEnd) := by
      dsimp only [aw, bw, undirEq]
      rcases hor with h | h <;> (
        simp only [List.cons.injEq, and_true] at h
        rcases h with ⟨h1, h2⟩
        rcases he1_u with he1 | he1 <;> rcases he2_u with he2 | he2 <;>
          (simp only [he1, he2, Prod.mk.injEq] at h1 h2;
           rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩;
           simp [ha_ne, hb_ne]))
    let P' : (GlueEnd × GlueEnd) × List ℕ × List (GlueEnd × GlueEnd) :=
      (P.1, kL ++ kR, es₁ ++ (aw.1, bw.1) :: es₂)
    refine ⟨pL ++ P' :: pR, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      simp only [List.mem_append, List.mem_cons] at hQ
      rcases hQ with hQl | rfl | hQr
      · exact hvalid Q (by simp [hQl])
      · exact ⟨hP_val.1, hP_val.2.1, hrep (aw.1, bw.1) hab_undir⟩
      · exact hvalid Q (by simp [hQr])
    · rw [← houter]
      simp [P']
    · have hks1 : ((pL ++ P :: pR).flatMap fun Q => Q.2.1).Perm
          (t :: ((pL ++ P' :: pR).flatMap fun Q => Q.2.1)) := by
        simp only [List.flatMap_append, List.flatMap_cons, P', hP_ks]
        simpa only [List.append_assoc, List.cons_append] using
          (List.perm_middle (l₁ := (pL.flatMap fun Q => Q.2.1) ++ kL) (a := t)
            (l₂ := kR ++ pR.flatMap fun Q => Q.2.1))
      have hrng : ((List.range (a - t)).map (· + t)) =
          t :: ((List.range (a - (t + 1))).map (· + (t + 1))) := by
        have hsub : a - t = (a - (t + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [zero_add, List.cons.injEq, true_and]
        refine List.map_congr_left fun x _ => by simp only [Function.comp_apply]; omega
      have h2 := hks1.symm.trans hks_perm
      rw [hrng] at h2
      exact (List.perm_cons t).mp h2
    · simp only [List.map_cons, hrest_map]
      have h1 : ((pL ++ P' :: pR).flatMap fun Q => Q.2.2).Perm ((aw.1, bw.1) :: restFst) := by
        simp only [List.flatMap_append, List.flatMap_cons, P', restFst]
        have ha1 : ((pL.flatMap fun Q => Q.2.2) ++ (es₁ ++ (aw.1, bw.1) :: es₂) ++
              (pR.flatMap fun Q => Q.2.2)).Perm
            (((es₁ ++ (aw.1, bw.1) :: es₂) ++ (pL.flatMap fun Q => Q.2.2)) ++
              (pR.flatMap fun Q => Q.2.2)) :=
          List.perm_append_comm.append_right _
        have ha2 : (((es₁ ++ (aw.1, bw.1) :: es₂) ++ (pL.flatMap fun Q => Q.2.2)) ++
              (pR.flatMap fun Q => Q.2.2)) =
            (es₁ ++ (aw.1, bw.1) :: es₂) ++ ((pL ++ pR).flatMap fun Q => Q.2.2) := by
          rw [List.append_assoc, List.flatMap_append]
        have ha3 : ((es₁ ++ (aw.1, bw.1) :: es₂) ++ ((pL ++ pR).flatMap fun Q => Q.2.2)).Perm
            (((aw.1, bw.1) :: (es₁ ++ es₂)) ++ ((pL ++ pR).flatMap fun Q => Q.2.2)) :=
          List.perm_middle.append_right _
        have ha := ha1.trans (ha2 ▸ ha3)
        simpa only [List.append_assoc, List.cons_append, List.flatMap_append] using ha
      exact h1.trans (hrest_perm.symm.cons _)

theorem contractAll_complete_paths {a : ℕ} {edges : List GlueSeg} {outerPairs : List (ℕ × ℕ)}
    (hpd : IsPathDecomp 0 a (edges.map Prod.fst) outerPairs) :
    ∃ finalSegs, contractAll a edges = some (Sum.inl finalSegs) ∧
      (∀ s ∈ finalSegs, 0 < s.1.1.1 ∧ 0 < s.1.2.1) ∧
      ((finalSegs.map fun s => (s.1.1.2, s.1.2.2)).map canonPair).Perm
        (outerPairs.map canonPair) := by
  suffices h : ∀ t ≤ a, ∃ cur,
      (List.range t).foldl (fun st k => st.bind (contractOne k)) (some (Sum.inl edges)) =
        some (Sum.inl cur) ∧
      IsPathDecomp t a (cur.map Prod.fst) outerPairs by
    obtain ⟨finalSegs, hcon, hpdA⟩ := h a (le_refl a)
    refine ⟨finalSegs, hcon, ?_, ?_⟩
    · obtain ⟨paths, hval, _, hks, hes⟩ := hpdA
      have hks_nil : (paths.flatMap fun P => P.2.1) = [] := by
        rw [Nat.sub_self] at hks; exact List.Perm.eq_nil hks
      intro s hs
      have hs_mem : s.1 ∈ paths.flatMap fun P => P.2.2 :=
        hes.symm.mem_iff.mp (List.mem_map_of_mem hs)
      obtain ⟨P, hP, hse⟩ := List.mem_flatMap.mp hs_mem
      have hPks : P.2.1 = [] := by
        cases hq : P.2.1 with
        | nil => rfl
        | cons x xs =>
          have : x ∈ paths.flatMap fun P => P.2.1 := List.mem_flatMap.mpr ⟨P, hP, by simp [hq]⟩
          rw [hks_nil] at this; simp at this
      have hPv := hval P hP
      have hch : IsChain P.1.1 P.1.2 [] P.2.2 := by rw [← hPks]; exact hPv.2.2
      obtain ⟨e0, he0, hu⟩ := hch
      rw [he0, List.mem_singleton] at hse
      rw [hse]
      rcases hu with rfl | rfl
      · exact ⟨hPv.1, hPv.2.1⟩
      · exact ⟨hPv.2.1, hPv.1⟩
    · obtain ⟨paths, hval, houter, hks, hes⟩ := hpdA
      have hks_nil : (paths.flatMap fun P => P.2.1) = [] := by
        rw [Nat.sub_self] at hks; exact List.Perm.eq_nil hks
      have hcanon_eq : ∀ P ∈ paths,
          (P.2.2.map fun e => canonPair (e.1.2, e.2.2)) = [canonPair (P.1.1.2, P.1.2.2)] := by
        intro P hP
        have hPks : P.2.1 = [] := by
          cases hq : P.2.1 with
          | nil => rfl
          | cons x xs =>
            have : x ∈ paths.flatMap fun P => P.2.1 := List.mem_flatMap.mpr ⟨P, hP, by simp [hq]⟩
            rw [hks_nil] at this; simp at this
        have hch : IsChain P.1.1 P.1.2 [] P.2.2 := by rw [← hPks]; exact (hval P hP).2.2
        obtain ⟨e0, he0, hu⟩ := hch
        rw [he0]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rcases hu with rfl | rfl
        · rfl
        · rw [canonPair_eq, canonPair_eq]; dsimp only; split_ifs <;>
            first | rfl | exact Prod.ext (by omega) (by omega)
      have h1 : ((finalSegs.map fun s => (s.1.1.2, s.1.2.2)).map canonPair) =
          (finalSegs.map Prod.fst).map fun e => canonPair (e.1.2, e.2.2) := by
        simp [List.map_map]
      rw [h1]
      refine (hes.symm.map fun e => canonPair (e.1.2, e.2.2)).trans ?_
      rw [← houter, List.map_map]
      clear h1 hes hks houter
      induction paths with
      | nil => simp
      | cons P Ps ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, Function.comp_apply]
        rw [hcanon_eq P List.mem_cons_self]
        have hks_tail : (Ps.flatMap fun Q => Q.2.1) = [] := by
          rw [List.flatMap_cons, List.append_eq_nil_iff] at hks_nil; exact hks_nil.2
        exact (ih (fun Q hQ => hval Q (List.mem_cons_of_mem P hQ)) hks_tail
          (fun Q hQ => hcanon_eq Q (List.mem_cons_of_mem P hQ))).cons _
  intro t ht
  induction t with
  | zero => exact ⟨edges, rfl, hpd⟩
  | succ k ih =>
    obtain ⟨cur, hfold, hpd_k⟩ := ih (by omega)
    obtain ⟨cur', hstep, hpd_k1⟩ := contractOne_pathDecomp (by omega) hpd_k
    refine ⟨cur', ?_, hpd_k1⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
    exact hstep

/-- A single-cycle decomposition of an edge list `es` on internal vertices `{t, ..., a - 1}`
(`t < a`): `es` permutes to a cycle through a permutation `vs` of `[t, ..., a - 1]`. -/
@[expose] def IsCycleDecomp (t a : ℕ) (es : List (GlueEnd × GlueEnd)) : Prop :=
  ∃ (v0 : ℕ) (vs : List ℕ) (ces : List (GlueEnd × GlueEnd)),
    (v0 :: vs).Perm ((List.range (a - t)).map (· + t)) ∧
    IsChain (0, v0) (0, v0) vs ces ∧
    ces.Perm es

private theorem isChain_rotate {v0 : ℕ} {ks₁ ks₂ : List ℕ} {k : ℕ}
    {ces : List (GlueEnd × GlueEnd)}
    (hc : IsChain (0, v0) (0, v0) (ks₁ ++ k :: ks₂) ces) :
    ∃ ces', ces'.Perm ces ∧ IsChain (0, k) (0, k) (ks₂ ++ v0 :: ks₁) ces' := by
  have hsplit : ∀ {u v : GlueEnd} (l₁ l₂ : List ℕ) (es : List (GlueEnd × GlueEnd)),
      IsChain u v (l₁ ++ k :: l₂) es →
      ∃ es₁ es₂, es = es₁ ++ es₂ ∧ IsChain u (0, k) l₁ es₁ ∧ IsChain (0, k) v l₂ es₂ := by
    intro u v l₁
    induction l₁ generalizing u with
    | nil =>
      intro l₂ es h
      obtain ⟨e, es', rfl, hu, hrest⟩ := h
      exact ⟨[e], es', rfl, ⟨e, rfl, hu⟩, hrest⟩
    | cons x xs ih =>
      intro l₂ es h
      obtain ⟨e, es', rfl, hu, hrest⟩ := h
      obtain ⟨es₁, es₂, rfl, h1, h2⟩ := ih l₂ es' hrest
      exact ⟨e :: es₁, es₂, rfl, ⟨e, es₁, rfl, hu, h1⟩, h2⟩
  have hconcat : ∀ {u v : GlueEnd} (l₁ l₂ : List ℕ) (es₁ es₂ : List (GlueEnd × GlueEnd)),
      IsChain u (0, v0) l₁ es₁ → IsChain (0, v0) v l₂ es₂ →
      IsChain u v (l₁ ++ v0 :: l₂) (es₁ ++ es₂) := by
    intro u v l₁
    induction l₁ generalizing u with
    | nil =>
      intro l₂ es₁ es₂ h1 h2
      obtain ⟨e, rfl, hu⟩ := h1
      exact ⟨e, es₂, rfl, hu, h2⟩
    | cons x xs ih =>
      intro l₂ es₁ es₂ h1 h2
      obtain ⟨e, es', rfl, hu, hrest⟩ := h1
      exact ⟨e, es' ++ es₂, rfl, hu, ih l₂ es' es₂ hrest h2⟩
  obtain ⟨es₁, es₂, rfl, h1, h2⟩ := hsplit ks₁ ks₂ ces hc
  exact ⟨es₂ ++ es₁, List.perm_append_comm, hconcat ks₂ ks₁ es₂ es₁ h2 h1⟩

private theorem contractOne_cycleDecomp_step {t a : ℕ} (hta : t + 1 < a) {edges : List GlueSeg}
    (hcd : IsCycleDecomp t a (edges.map Prod.fst)) :
    ∃ edges', contractOne t (Sum.inl edges) = some (Sum.inl edges') ∧
      IsCycleDecomp (t + 1) a (edges'.map Prod.fst) := by
  obtain ⟨v0, vs, ces, hvs_perm, hchain, hces_perm⟩ := hcd
  have hnodup : (v0 :: vs).Nodup :=
    hvs_perm.nodup_iff.mpr ((List.nodup_range).map fun _ _ h => by omega)
  have ht_mem : t ∈ v0 :: vs :=
    hvs_perm.mem_iff.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by omega⟩)
  have hlen_ge : 2 ≤ (v0 :: vs).length := by
    rw [hvs_perm.length_eq, List.length_map, List.length_range]; omega
  have hrot : ∃ (w0 : ℕ) (ws : List ℕ) (ces' : List (GlueEnd × GlueEnd)),
      w0 ≠ t ∧ t ∈ ws ∧ (w0 :: ws).Perm ((List.range (a - t)).map (· + t)) ∧
      IsChain (0, w0) (0, w0) ws ces' ∧ ces'.Perm (edges.map Prod.fst) := by
    by_cases hv0 : v0 = t
    · cases vs with
      | nil => simp at hlen_ge
      | cons v1 vs' =>
        have hv1_ne : v1 ≠ t := fun h => (List.nodup_cons.mp hnodup).1 (by simp [hv0, h])
        obtain ⟨ces', hcp, hch'⟩ := isChain_rotate (ks₁ := []) (k := v1) (ks₂ := vs') hchain
        refine ⟨v1, vs' ++ [v0], ces', hv1_ne, by simp [hv0], ?_, hch', hcp.trans hces_perm⟩
        have hp : (v1 :: (vs' ++ [v0])).Perm (v0 :: v1 :: vs') := by
          have hp1 : (vs' ++ [v0]).Perm (v0 :: vs') := List.perm_append_comm
          exact (hp1.cons v1).trans (List.Perm.swap v0 v1 vs')
        exact hp.trans hvs_perm
    · exact ⟨v0, vs, ces, hv0, (List.mem_cons.mp ht_mem).resolve_left (Ne.symm hv0),
        hvs_perm, hchain, hces_perm⟩
  obtain ⟨w0, ws, ces', hw0_ne, ht_ws, hws_perm, hch', hces'_perm⟩ := hrot
  have hnodup' : (w0 :: ws).Nodup :=
    hws_perm.nodup_iff.mpr ((List.nodup_range).map fun _ _ h => by omega)
  obtain ⟨kL, kR, rfl⟩ := List.append_of_mem ht_ws
  have hnodup_ws : (kL ++ t :: kR).Nodup := (List.nodup_cons.mp hnodup').2
  have ht_kL : t ∉ kL := fun h =>
    (List.nodup_append.mp hnodup_ws).2.2 t h t List.mem_cons_self rfl
  have ht_kR : t ∉ kR := (List.nodup_cons.mp (List.nodup_append.mp hnodup_ws).2.1).1
  have hw0_end : (0, w0) ≠ (0, t) := fun h => hw0_ne (Prod.mk.inj h).2
  obtain ⟨es₁, e1, e2, es₂, aEnd, bEnd, hces_eq, ha_ne, hb_ne, he1_u, he2_u, hnt1, hnt2, hrep⟩ :=
    isChain_split_at hch' hw0_end hw0_end ht_kL ht_kR
  set restFst := es₁ ++ es₂
  have hperm_all : (edges.map Prod.fst).Perm (e1 :: e2 :: restFst) := by
    refine hces'_perm.symm.trans ?_
    rw [hces_eq]
    exact perm_mid_two es₁ es₂ e1 e2
  let touchEnd : GlueEnd × GlueEnd → Bool := fun p => decide (p.1 = (0, t) ∨ p.2 = (0, t))
  have ht_e1 : touchEnd e1 = true := by
    simp only [touchEnd, decide_eq_true_eq]; rcases he1_u with rfl | rfl <;> simp
  have ht_e2 : touchEnd e2 = true := by
    simp only [touchEnd, decide_eq_true_eq]; rcases he2_u with rfl | rfl <;> simp
  have ht_rest : ∀ e ∈ restFst, touchEnd e = false := by
    intro e he
    simp only [touchEnd, decide_eq_false_iff_not, not_or]
    rcases List.mem_append.mp he with h1 | h2
    · exact hnt1 e h1
    · exact hnt2 e h2
  obtain ⟨hinc_perm, hrest_perm⟩ := filter_perm_two hperm_all ht_e1 ht_e2 ht_rest
  set touch : GlueSeg → Bool := fun e => touchEnd e.1
  have hinc_map : (edges.filter touch).map Prod.fst = (edges.map Prod.fst).filter touchEnd :=
    filter_map_fst_glueSeg touchEnd edges
  have hrest_map : (edges.filter fun e => !touch e).map Prod.fst =
      (edges.map Prod.fst).filter fun p => !touchEnd p :=
    filter_map_fst_glueSeg (fun p => !touchEnd p) edges
  have hinc_len : (edges.filter touch).length = 2 := by
    have := hinc_perm.length_eq
    rw [← hinc_map, List.length_map] at this; exact this
  rcases List.length_eq_two.mp hinc_len with ⟨s1, s2, hinc_eq⟩
  rcases s1 with ⟨⟨u1, v1⟩, w1⟩
  rcases s2 with ⟨⟨u2, v2⟩, w2⟩
  rw [hinc_eq] at hinc_map
  simp only [List.map_cons, List.map_nil] at hinc_map
  rw [← hinc_map] at hinc_perm
  have hor := List.perm_pair.mp hinc_perm
  have hnot_bad : ¬ ((u1 = (0, t) ∧ v1 = (0, t)) ∨ (u2 = (0, t) ∧ v2 = (0, t))) := by
    rcases hor with h | h <;> (
      simp only [List.cons.injEq, and_true] at h
      rcases h with ⟨h1, h2⟩
      rcases he1_u with he1 | he1 <;> rcases he2_u with he2 | he2 <;>
        (simp only [he1, he2, Prod.mk.injEq] at h1 h2;
         rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩;
         simp [ha_ne, hb_ne]))
  let aw := if v1 = (0, t) then (u1, w1) else (v1, w1.reverse)
  let bw := if u2 = (0, t) then (v2, w2) else (u2, w2.reverse)
  refine ⟨((aw.1, bw.1), aw.2 ++ bw.2) :: (edges.filter fun e => !touch e), ?_, ?_⟩
  · rw [contractOne_inl]; dsimp only
    change (match edges.filter touch with
      | [((u, v), w)] =>
        if u = (0, t) ∧ v = (0, t) ∧ (edges.filter fun e => !touch e).isEmpty then
          some (Sum.inr w)
        else none
      | [((u1, v1), w1), ((u2, v2), w2)] =>
        if (u1 = (0, t) ∧ v1 = (0, t)) ∨ (u2 = (0, t) ∧ v2 = (0, t)) then none
        else
          let (a, wa) := if v1 = (0, t) then (u1, w1) else (v1, w1.reverse)
          let (b, wb) := if u2 = (0, t) then (v2, w2) else (u2, w2.reverse)
          some (Sum.inl (((a, b), wa ++ wb) :: (edges.filter fun e => !touch e)))
      | _ => none) = _
    rw [hinc_eq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_bad)]
  · have hab_undir : undirEq (aw.1, bw.1) (aEnd, bEnd) := by
      dsimp only [aw, bw, undirEq]
      rcases hor with h | h <;> (
        simp only [List.cons.injEq, and_true] at h
        rcases h with ⟨h1, h2⟩
        rcases he1_u with he1 | he1 <;> rcases he2_u with he2 | he2 <;>
          (simp only [he1, he2, Prod.mk.injEq] at h1 h2;
           rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩;
           simp [ha_ne, hb_ne]))
    refine ⟨w0, kL ++ kR, es₁ ++ (aw.1, bw.1) :: es₂, ?_, hrep (aw.1, bw.1) hab_undir, ?_⟩
    · have hp1 : (w0 :: (kL ++ t :: kR)).Perm (t :: w0 :: (kL ++ kR)) :=
        (List.perm_middle.cons w0).trans (List.Perm.swap t w0 _)
      have hrng : ((List.range (a - t)).map (· + t)) =
          t :: ((List.range (a - (t + 1))).map (· + (t + 1))) := by
        have hsub : a - t = (a - (t + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [zero_add, List.cons.injEq, true_and]
        refine List.map_congr_left fun x _ => by simp only [Function.comp_apply]; omega
      have h2 := hp1.symm.trans hws_perm
      rw [hrng] at h2
      exact (List.perm_cons t).mp h2
    · simp only [List.map_cons, hrest_map]
      exact List.perm_middle.trans (hrest_perm.symm.cons _)

theorem contractAll_complete_cycle {a : ℕ} (ha : 0 < a) {edges : List GlueSeg}
    (hcd : IsCycleDecomp 0 a (edges.map Prod.fst)) :
    ∃ w, contractAll a edges = some (Sum.inr w) := by
  have hsteps : ∀ t < a, ∃ cur,
      (List.range t).foldl (fun st k => st.bind (contractOne k)) (some (Sum.inl edges)) =
        some (Sum.inl cur) ∧
      IsCycleDecomp t a (cur.map Prod.fst) := by
    intro t ht
    induction t with
    | zero => exact ⟨edges, rfl, hcd⟩
    | succ k ih =>
      obtain ⟨cur, hfold, hcd_k⟩ := ih (by omega)
      obtain ⟨cur', hstep, hcd_k1⟩ := contractOne_cycleDecomp_step (by omega) hcd_k
      refine ⟨cur', ?_, hcd_k1⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
      exact hstep
  obtain ⟨cur, hfold, hcd_last⟩ := hsteps (a - 1) (by omega)
  obtain ⟨v0, vs, ces, hvs_perm, hchain, hces_perm⟩ := hcd_last
  have hrng1 : (List.range (a - (a - 1))).map (· + (a - 1)) = [a - 1] := by
    have : a - (a - 1) = 1 := by omega
    rw [this]; simp
  rw [hrng1] at hvs_perm
  have hv_eq : v0 :: vs = [a - 1] := List.Perm.eq_singleton hvs_perm
  simp only [List.cons.injEq] at hv_eq
  obtain ⟨rfl, rfl⟩ := hv_eq
  obtain ⟨e0, rfl, hu⟩ := hchain
  have he0_eq : e0 = ((0, a - 1), (0, a - 1)) := by rcases hu with rfl | rfl <;> rfl
  subst he0_eq
  have hcur_map : cur.map Prod.fst = [((0, a - 1), (0, a - 1))] :=
    List.Perm.eq_singleton hces_perm.symm
  rcases List.length_eq_one_iff.mp (by simpa using congrArg List.length hcur_map) with ⟨s0, rfl⟩
  rcases s0 with ⟨⟨u0, v0⟩, w0⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hcur_map
  obtain ⟨rfl, rfl⟩ := hcur_map
  refine ⟨w0, ?_⟩
  rw [contractAll_eq]
  have ha_eq : a = (a - 1) + 1 := by omega
  conv_lhs => rw [ha_eq]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
  simp [Option.bind, contractOne_inl]

/-! ### `glueColorStep` Completeness Wrappers and `ColorTreeWitness` -/

/-- Canonical dummy walks matching the segment count of a `ColorState`. -/
@[expose] def dummyWalks (st : ColorState) : List (List (Option ℕ)) :=
  if st.1.1.1 = 1 then [[]]
  else List.replicate st.1.2.length []

theorem dummyWalks_eq (st : ColorState) :
    dummyWalks st = if st.1.1.1 = 1 then [[]] else List.replicate st.1.2.length [] := rfl

theorem dummyWalks_length (st : ColorState) (h : st.1.1.1 ≠ 1) :
    (dummyWalks st).length = st.1.2.length := by
  unfold dummyWalks
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  simp

theorem glueColorStep_complete_zero (m0 rSide maxDem : ℕ) (isVert : Bool) :
    (((0, false), []), 0) ∈
      (glueColorStep m0 rSide maxDem isVert
        ((((0, false), []), 0), []) ((((0, false), []), 0), [])).map Prod.fst := by
  simp [glueColorStep_eq]

theorem glueColorStep_complete_closed_left (m0 rSide maxDem : ℕ) (isVert : Bool)
    {d1 : ℕ} (hd : d1 ≤ maxDem) :
    (((1, true), []), d1) ∈
      (glueColorStep m0 rSide maxDem isVert
        ((((1, true), []), d1), [[]]) ((((0, false), []), 0), [])).map Prod.fst := by
  simp [glueColorStep_eq, hd]

theorem glueColorStep_complete_closed_right (m0 rSide maxDem : ℕ) (isVert : Bool)
    {d2 : ℕ} (hd : d2 ≤ maxDem) :
    (((1, true), []), d2) ∈
      (glueColorStep m0 rSide maxDem isVert
        ((((0, false), []), 0), []) ((((1, true), []), d2), [[]])).map Prod.fst := by
  simp [glueColorStep_eq, hd]

/-- Endpoint tagging of child1/child2 portal pairs into `GlueEnd × GlueEnd` for a wall permutation
`π`, matching the exact edge skeleton of `glueColorStep`. -/
@[expose] def glueSkeleton (m0 : ℕ) (isVert : Bool) (pairs1 pairs2 : List (ℕ × ℕ))
    (π : List ℕ) : List (GlueEnd × GlueEnd) :=
  let raw1 := pairs1.map fun p => (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)
  let raw2 := pairs2.map fun p => (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)
  let segs1 := raw1.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw1.take i).flatMap fun x =>
      (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1 with
      | some (Sum.inl _) => (0, 0 + wPrev)
      | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
      | none => (0, 0)
    let wInc := match e.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.2 with
      | some (Sum.inl _) => (0, 0 + wPrev + wInc)
      | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
      | none => (0, 0)
    (e1, e2)
  let oOff2 := 2 * raw1.length
  let segs2 := raw2.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw2.take i).flatMap fun x =>
      (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1 with
      | some (Sum.inl _) => (0, π.idxOf wPrev)
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
      | none => (0, 0)
    let wInc := match e.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.2 with
      | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
      | none => (0, 0)
    (e1, e2)
  segs1 ++ segs2

/-- Helper extracting wall portal indices directly from lifted pairs. -/
@[expose] def liftedWalls (m0 : ℕ) (isVert : Bool) (isFirst : Bool)
    (pairs : List (ℕ × ℕ)) : List ℕ :=
  (pairs.map fun p =>
    if isFirst then (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)
    else (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)).flatMap fun e =>
      (match e.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.2 with | some (Sum.inl w) => [w] | _ => [])

theorem liftedWalls_eq (m0 : ℕ) (isVert : Bool) (isFirst : Bool) (pairs : List (ℕ × ℕ)) :
    liftedWalls m0 isVert isFirst pairs =
      (pairs.map fun p =>
        if isFirst then (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)
        else (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)).flatMap fun e =>
          (match e.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.2 with | some (Sum.inl w) => [w] | _ => []) := rfl

private abbrev stepGlueSegs
    (raw1 raw2 : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ)))
    (π : List ℕ) : List GlueSeg :=
  (raw1.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw1.take i).flatMap fun x =>
      (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1.1 with
      | some (Sum.inl _) => (0, 0 + wPrev)
      | some (Sum.inr pP) => (1 + 0 + 2 * i, pP) | none => (0, 0)
    let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.1.2 with
      | some (Sum.inl _) => (0, 0 + wPrev + wInc)
      | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP) | none => (0, 0)
    ((e1, e2), e.2)) ++
  (raw2.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw2.take i).flatMap fun x =>
      (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1.1 with
      | some (Sum.inl _) => (0, π.idxOf wPrev)
      | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i, pP) | none => (0, 0)
    let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.1.2 with
      | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
      | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i + 1, pP) | none => (0, 0)
    ((e1, e2), e.2))

private theorem map_fst_liftRaw {α : Type*} (f : ℕ → α) (pairs : List (ℕ × ℕ)) :
    (((pairs.zip (List.replicate pairs.length ([] : List (Option ℕ)))).map fun e =>
        ((f e.1.1, f e.1.2), e.2)).map Prod.fst) =
      pairs.map fun p => (f p.1, f p.2) := by
  simp only [List.map_map]
  change (pairs.zip (List.replicate pairs.length ([] : List (Option ℕ)))).map
    ((fun p : ℕ × ℕ => (f p.1, f p.2)) ∘ Prod.fst) = _
  rw [← List.map_map, List.map_fst_zip (by simp)]

private theorem glueSkeleton_matches_step (m0 : ℕ) (isVert : Bool)
    (pairs1 pairs2 : List (ℕ × ℕ)) (π : List ℕ) :
    let w1 := List.replicate pairs1.length ([] : List (Option ℕ))
    let w2 := List.replicate pairs2.length ([] : List (Option ℕ))
    let raw1 := (pairs1.zip w1).map fun e =>
      ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
    let raw2 := (pairs2.zip w2).map fun e =>
      ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
    let segs1 : List GlueSeg := raw1.zipIdx.map fun pe =>
      let i := pe.2; let e := pe.1
      let wPrev := ((raw1.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
      let e1 : GlueEnd := match e.1.1 with
        | some (Sum.inl _) => (0, 0 + wPrev)
        | some (Sum.inr pP) => (1 + 0 + 2 * i, pP) | none => (0, 0)
      let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
      let e2 : GlueEnd := match e.1.2 with
        | some (Sum.inl _) => (0, 0 + wPrev + wInc)
        | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP) | none => (0, 0)
      ((e1, e2), e.2)
    let segs2 : List GlueSeg := raw2.zipIdx.map fun pe =>
      let i := pe.2; let e := pe.1
      let wPrev := ((raw2.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
      let e1 : GlueEnd := match e.1.1 with
        | some (Sum.inl _) => (0, π.idxOf wPrev)
        | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i, pP) | none => (0, 0)
      let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
      let e2 : GlueEnd := match e.1.2 with
        | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
        | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i + 1, pP) | none => (0, 0)
      ((e1, e2), e.2)
    (segs1 ++ segs2).map Prod.fst = glueSkeleton m0 isVert pairs1 pairs2 π := by
  intro w1 w2 raw1 raw2 segs1 segs2
  have h1 : raw1.map Prod.fst =
      pairs1.map fun p => (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal1 m0 isVert) pairs1
  have h2 : raw2.map Prod.fst =
      pairs2.map fun p => (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal2 m0 isVert) pairs2
  have hlen1 : raw1.length = pairs1.length := by simpa using congrArg List.length h1
  have hlen2 : raw2.length = pairs2.length := by simpa using congrArg List.length h2
  unfold glueSkeleton
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp [segs1, hlen1]
    · intro i hi1 hi2
      simp only [segs1, List.length_map, List.length_zipIdx] at hi1 hi2
      have hi2' : i < (pairs1.map fun p =>
          (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)).length := by simpa using hi2
      have he : (raw1[i]'hi1).1 =
          (pairs1.map fun p => (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2))[i]'hi2' := by
        have h' := congrArg (fun l => l[i]?) h1
        rw [List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem hi2',
          List.getElem_map] at h'
        exact Option.some.inj h'
      have hwp : ((raw1.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
          (((pairs1.map fun p =>
              (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)).take i).flatMap fun x =>
            (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
            (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
        conv_rhs => rw [← h1, ← List.map_take, List.flatMap_map]
      simp only [segs1, List.getElem_map, List.getElem_zipIdx, zero_add]
      rw [he, hwp]
      simp only [List.getElem_map]; rfl
  · apply List.ext_getElem
    · simp [segs2, hlen2]
    · intro i hi1 hi2
      simp only [segs2, List.length_map, List.length_zipIdx] at hi1 hi2
      have hi2' : i < (pairs2.map fun p =>
          (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)).length := by simpa using hi2
      have he : (raw2[i]'hi1).1 =
          (pairs2.map fun p => (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2))[i]'hi2' := by
        have h' := congrArg (fun l => l[i]?) h2
        rw [List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem hi2',
          List.getElem_map] at h'
        exact Option.some.inj h'
      have hwp : ((raw2.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
          (((pairs2.map fun p =>
              (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)).take i).flatMap fun x =>
            (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
            (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
        conv_rhs => rw [← h2, ← List.map_take, List.flatMap_map]
      simp only [segs2, List.getElem_map, List.getElem_zipIdx, zero_add]
      rw [he, hwp]
      simp only [hlen1, List.length_map, List.getElem_map]; rfl

theorem glueColorStep_complete_paths {m0 rSide maxDem : ℕ} {isVert : Bool}
    {m1 m2 : ℕ} {hd1 hd2 : Bool} {pairs1 pairs2 pairsP : List (ℕ × ℕ)} {d1 d2 : ℕ}
    {π : List ℕ}
    (hm1 : m1 = 0 ∨ m1 = 2) (hm2 : m2 = 0 ∨ m2 = 2) (hne00 : ¬ (m1 = 0 ∧ m2 = 0))
    (hdem : d1 + d2 ≤ maxDem)
    (hsome1 : ∀ p ∈ pairs1,
      (liftPortal1 m0 isVert p.1).isSome ∧ (liftPortal1 m0 isVert p.2).isSome)
    (hsome2 : ∀ p ∈ pairs2,
      (liftPortal2 m0 isVert p.1).isSome ∧ (liftPortal2 m0 isVert p.2).isSome)
    (hwall_len : (liftedWalls m0 isVert false pairs2).length =
      (liftedWalls m0 isVert true pairs1).length)
    (ha_le : (liftedWalls m0 isVert true pairs1).length ≤ rSide)
    (hπ_perm : π.Perm (List.range (liftedWalls m0 isVert true pairs1).length))
    (hπ_wall : ∀ k < (liftedWalls m0 isVert true pairs1).length,
      (liftedWalls m0 isVert true pairs1).getD k 0 =
      (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0)
    (hpd : IsPathDecomp 0 (liftedWalls m0 isVert true pairs1).length
      (glueSkeleton m0 isVert pairs1 pairs2 π) pairsP)
    (hcanonP : ∀ p ∈ pairsP, p.1 ≤ p.2)
    (hpwP : pairsP.Pairwise pairLexLe)
    (hvP : validPairs m0 rSide pairsP = true) :
    (((2, hd1 || hd2), pairsP), d1 + d2) ∈
      (glueColorStep m0 rSide maxDem isVert
        ((((m1, hd1), pairs1), d1), dummyWalks (((m1, hd1), pairs1), d1))
        ((((m2, hd2), pairs2), d2), dummyWalks (((m2, hd2), pairs2), d2))).map Prod.fst := by
  have h1_ne : m1 ≠ 1 := by omega
  have h2_ne : m2 ≠ 1 := by omega
  have hdw1 : dummyWalks (((m1, hd1), pairs1), d1) = List.replicate pairs1.length [] := by
    unfold dummyWalks; rw [ite_eq_right_of_eq_false _ _ (eq_false h1_ne)]
  have hdw2 : dummyWalks (((m2, hd2), pairs2), d2) = List.replicate pairs2.length [] := by
    unfold dummyWalks; rw [ite_eq_right_of_eq_false _ _ (eq_false h2_ne)]
  rw [hdw1, hdw2]
  rw [glueColorStep_eq]
  dsimp only
  have hndem : ¬ maxDem < d1 + d2 := by omega
  have hn10 : ¬ (m1 = 1 ∧ m2 = 0) := by omega
  have hn01 : ¬ (m1 = 0 ∧ m2 = 1) := by omega
  have hn1or : ¬ (m1 = 1 ∨ m2 = 1) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hndem),
    ite_eq_right_of_eq_false _ _ (eq_false hne00),
    ite_eq_right_of_eq_false _ _ (eq_false hn10),
    ite_eq_right_of_eq_false _ _ (eq_false hn01),
    ite_eq_right_of_eq_false _ _ (eq_false hn1or)]
  set w1 := List.replicate pairs1.length ([] : List (Option ℕ))
  set w2 := List.replicate pairs2.length ([] : List (Option ℕ))
  set raw1 := (pairs1.zip w1).map fun e =>
    ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
  set raw2 := (pairs2.zip w2).map fun e =>
    ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
  have hraw1_fst : raw1.map Prod.fst =
      pairs1.map fun p => (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal1 m0 isVert) pairs1
  have hraw2_fst : raw2.map Prod.fst =
      pairs2.map fun p => (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal2 m0 isVert) pairs2
  have hall1 : (raw1.all fun e => e.1.1.isSome && e.1.2.isSome) = true := by
    rw [List.all_eq_true]; intro e he
    have he' : e.1 ∈ raw1.map Prod.fst := List.mem_map_of_mem he
    rw [hraw1_fst, List.mem_map] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    rw [← hpe]; simp [(hsome1 p hp).1, (hsome1 p hp).2]
  have hall2 : (raw2.all fun e => e.1.1.isSome && e.1.2.isSome) = true := by
    rw [List.all_eq_true]; intro e he
    have he' : e.1 ∈ raw2.map Prod.fst := List.mem_map_of_mem he
    rw [hraw2_fst, List.mem_map] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    rw [← hpe]; simp [(hsome2 p hp).1, (hsome2 p hp).2]
  have hnot_badSome : ¬ ((!(raw1.all fun e => e.1.1.isSome && e.1.2.isSome)) ||
      (!(raw2.all fun e => e.1.1.isSome && e.1.2.isSome))) = true := by
    simp [hall1, hall2]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_badSome)]
  have hw1_eq : (raw1.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) =
      liftedWalls m0 isVert true pairs1 := by
    unfold liftedWalls; simp only [↓reduceIte, ← hraw1_fst, List.flatMap_map]; rfl
  have hw2_eq : (raw2.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) =
      liftedWalls m0 isVert false pairs2 := by
    unfold liftedWalls; simp only [Bool.false_eq_true, ↓reduceIte, ← hraw2_fst, List.flatMap_map]
    rfl
  set a := (liftedWalls m0 isVert true pairs1).length
  have hnot_badA : ¬ ((liftedWalls m0 isVert false pairs2).length ≠ a ∨ rSide < a) := by omega
  erw [hw1_eq, hw2_eq, ite_eq_right_of_eq_false _ _ (eq_false hnot_badA)]
  rw [List.mem_map]
  have hπ_mem : π ∈ (permsTable rSide).getD a [] := by
    have ha_lt : a < (permsTable rSide).length := by simp [permsTable_eq]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, Option.getD_some]
    simp only [permsTable_eq, List.getElem_map, List.getElem_range, permsOfLen_eq]
    exact (mem_allPermsList_iff _ _).mpr hπ_perm
  have hskel := glueSkeleton_matches_step m0 isVert pairs1 pairs2 π
  dsimp only at hskel
  have hpd' : IsPathDecomp 0 a ((stepGlueSegs raw1 raw2 π).map Prod.fst) pairsP := by
    rw [hskel]; exact hpd
  obtain ⟨finalSegs, hcon, hout, hperm_out⟩ := contractAll_complete_paths hpd'
  have hsort_eq : (sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))).map Prod.fst =
      pairsP := by
    have hcanon_id : pairsP.map canonPair = pairsP :=
      (List.map_congr_left fun p hp => by rw [canonPair_eq]; simp [hcanonP p hp]).trans
        (List.map_id _)
    have hp1 : ((sortPairSegs (finalSegs.map fun s =>
        ((s.1.1.2, s.1.2.2), s.2))).map Prod.fst).Perm pairsP := by
      have h1 := sortPairSegs_map_fst_perm (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
      have h2 : (((finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2)).map Prod.fst).map
          canonPair) = (finalSegs.map fun s => (s.1.1.2, s.1.2.2)).map canonPair := by
        simp [List.map_map]
      rw [h2] at h1
      exact h1.trans (by rw [← hcanon_id]; exact hperm_out)
    exact pairwise_perm_eq hp1 (sortPairSegs_pairwise _) hpwP
  refine ⟨((((2, hd1 || hd2), pairsP), d1 + d2),
    (sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))).map Prod.snd), ?_, rfl⟩
  rw [List.mem_filterMap]
  refine ⟨π, hπ_mem, ?_⟩
  have hok : ((List.range a).all fun k =>
      decide ((liftedWalls m0 isVert true pairs1).getD k 0 =
        (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0)) = true := by
    rw [List.all_eq_true]; intro k hk
    exact decide_eq_true (hπ_wall k (List.mem_range.mp hk))
  have hnot_ok : ¬ (!((List.range a).all fun k =>
      decide ((liftedWalls m0 isVert true pairs1).getD k 0 =
        (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0))) = true := by
    rw [hok]; simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ok)]
  erw [hcon]
  dsimp only
  have hallOut : (finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) = true := by
    rw [List.all_eq_true]; intro s hs; exact decide_eq_true (hout s hs)
  have hnot_out : ¬ (!(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true := by
    rw [hallOut]; simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_out)]
  rw [hsort_eq, ite_eq_left_of_eq_true _ _ (eq_true hvP)]

theorem glueColorStep_complete_cycle {m0 rSide maxDem : ℕ} {isVert : Bool}
    {m1 m2 : ℕ} {hd1 hd2 : Bool} {pairs1 pairs2 : List (ℕ × ℕ)} {d1 d2 : ℕ}
    {π : List ℕ}
    (hm1 : m1 = 0 ∨ m1 = 2) (hm2 : m2 = 0 ∨ m2 = 2) (hne00 : ¬ (m1 = 0 ∧ m2 = 0))
    (hhd : (hd1 || hd2) = true)
    (hdem : d1 + d2 ≤ maxDem)
    (hsome1 : ∀ p ∈ pairs1,
      (liftPortal1 m0 isVert p.1).isSome ∧ (liftPortal1 m0 isVert p.2).isSome)
    (hsome2 : ∀ p ∈ pairs2,
      (liftPortal2 m0 isVert p.1).isSome ∧ (liftPortal2 m0 isVert p.2).isSome)
    (ha_pos : 0 < (liftedWalls m0 isVert true pairs1).length)
    (hwall_len : (liftedWalls m0 isVert false pairs2).length =
      (liftedWalls m0 isVert true pairs1).length)
    (ha_le : (liftedWalls m0 isVert true pairs1).length ≤ rSide)
    (hπ_perm : π.Perm (List.range (liftedWalls m0 isVert true pairs1).length))
    (hπ_wall : ∀ k < (liftedWalls m0 isVert true pairs1).length,
      (liftedWalls m0 isVert true pairs1).getD k 0 =
      (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0)
    (hcd : IsCycleDecomp 0 (liftedWalls m0 isVert true pairs1).length
      (glueSkeleton m0 isVert pairs1 pairs2 π)) :
    (((1, true), []), d1 + d2) ∈
      (glueColorStep m0 rSide maxDem isVert
        ((((m1, hd1), pairs1), d1), dummyWalks (((m1, hd1), pairs1), d1))
        ((((m2, hd2), pairs2), d2), dummyWalks (((m2, hd2), pairs2), d2))).map Prod.fst := by
  have h1_ne : m1 ≠ 1 := by omega
  have h2_ne : m2 ≠ 1 := by omega
  have hdw1 : dummyWalks (((m1, hd1), pairs1), d1) = List.replicate pairs1.length [] := by
    unfold dummyWalks; rw [ite_eq_right_of_eq_false _ _ (eq_false h1_ne)]
  have hdw2 : dummyWalks (((m2, hd2), pairs2), d2) = List.replicate pairs2.length [] := by
    unfold dummyWalks; rw [ite_eq_right_of_eq_false _ _ (eq_false h2_ne)]
  rw [hdw1, hdw2]
  rw [glueColorStep_eq]
  dsimp only
  have hndem : ¬ maxDem < d1 + d2 := by omega
  have hn10 : ¬ (m1 = 1 ∧ m2 = 0) := by omega
  have hn01 : ¬ (m1 = 0 ∧ m2 = 1) := by omega
  have hn1or : ¬ (m1 = 1 ∨ m2 = 1) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hndem),
    ite_eq_right_of_eq_false _ _ (eq_false hne00),
    ite_eq_right_of_eq_false _ _ (eq_false hn10),
    ite_eq_right_of_eq_false _ _ (eq_false hn01),
    ite_eq_right_of_eq_false _ _ (eq_false hn1or)]
  set w1 := List.replicate pairs1.length ([] : List (Option ℕ))
  set w2 := List.replicate pairs2.length ([] : List (Option ℕ))
  set raw1 := (pairs1.zip w1).map fun e =>
    ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
  set raw2 := (pairs2.zip w2).map fun e =>
    ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
  have hraw1_fst : raw1.map Prod.fst =
      pairs1.map fun p => (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal1 m0 isVert) pairs1
  have hraw2_fst : raw2.map Prod.fst =
      pairs2.map fun p => (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2) :=
    map_fst_liftRaw (liftPortal2 m0 isVert) pairs2
  have hall1 : (raw1.all fun e => e.1.1.isSome && e.1.2.isSome) = true := by
    rw [List.all_eq_true]; intro e he
    have he' : e.1 ∈ raw1.map Prod.fst := List.mem_map_of_mem he
    rw [hraw1_fst, List.mem_map] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    rw [← hpe]; simp [(hsome1 p hp).1, (hsome1 p hp).2]
  have hall2 : (raw2.all fun e => e.1.1.isSome && e.1.2.isSome) = true := by
    rw [List.all_eq_true]; intro e he
    have he' : e.1 ∈ raw2.map Prod.fst := List.mem_map_of_mem he
    rw [hraw2_fst, List.mem_map] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    rw [← hpe]; simp [(hsome2 p hp).1, (hsome2 p hp).2]
  have hnot_badSome : ¬ ((!(raw1.all fun e => e.1.1.isSome && e.1.2.isSome)) ||
      (!(raw2.all fun e => e.1.1.isSome && e.1.2.isSome))) = true := by
    simp [hall1, hall2]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_badSome)]
  have hw1_eq : (raw1.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) =
      liftedWalls m0 isVert true pairs1 := by
    unfold liftedWalls; simp only [↓reduceIte, ← hraw1_fst, List.flatMap_map]; rfl
  have hw2_eq : (raw2.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) =
      liftedWalls m0 isVert false pairs2 := by
    unfold liftedWalls; simp only [Bool.false_eq_true, ↓reduceIte, ← hraw2_fst, List.flatMap_map]
    rfl
  set a := (liftedWalls m0 isVert true pairs1).length
  have hnot_badA : ¬ ((liftedWalls m0 isVert false pairs2).length ≠ a ∨ rSide < a) := by omega
  erw [hw1_eq, hw2_eq, ite_eq_right_of_eq_false _ _ (eq_false hnot_badA)]
  rw [List.mem_map]
  have hπ_mem : π ∈ (permsTable rSide).getD a [] := by
    have ha_lt : a < (permsTable rSide).length := by simp [permsTable_eq]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, Option.getD_some]
    simp only [permsTable_eq, List.getElem_map, List.getElem_range, permsOfLen_eq]
    exact (mem_allPermsList_iff _ _).mpr hπ_perm
  have hskel := glueSkeleton_matches_step m0 isVert pairs1 pairs2 π
  dsimp only at hskel
  have hcd' : IsCycleDecomp 0 a ((stepGlueSegs raw1 raw2 π).map Prod.fst) := by
    rw [hskel]; exact hcd
  obtain ⟨wOut, hcon⟩ := contractAll_complete_cycle ha_pos hcd'
  refine ⟨((((1, true), []), d1 + d2), [wOut]), ?_, rfl⟩
  rw [List.mem_filterMap]
  refine ⟨π, hπ_mem, ?_⟩
  have hok : ((List.range a).all fun k =>
      decide ((liftedWalls m0 isVert true pairs1).getD k 0 =
        (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0)) = true := by
    rw [List.all_eq_true]; intro k hk
    exact decide_eq_true (hπ_wall k (List.mem_range.mp hk))
  have hnot_ok : ¬ (!((List.range a).all fun k =>
      decide ((liftedWalls m0 isVert true pairs1).getD k 0 =
        (liftedWalls m0 isVert false pairs2).getD (π.getD k 0) 0))) = true := by
    rw [hok]; simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ok)]
  erw [hcon]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hhd)]

/-! ### Inductive Single-Color Dissection Tree Witness (`ColorTreeWitness`) -/

/-- Exact real scaled-coordinate cost of routing a leaf cell `b` with portal pairs `pairs` and
nonempty interior visit flag `vis : Bool` (minimum over detouring one segment through the leaf
center `gridCenterScaled m0 b.1`). -/
@[expose] noncomputable def leafPairsRealCost (m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ))
    (vis : Bool) : ℝ :=
  let direct := (pairs.map fun p =>
    dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))).sum
  if !vis then direct
  else
    let c := natPtToPlane (gridCenterScaled m0 b.1)
    let detours := pairs.map fun p =>
      dist (natPtToPlane (portalPt m0 b p.1)) c + dist c (natPtToPlane (portalPt m0 b p.2)) -
        dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))
    direct + detours.foldl min (detours.headD 0)

theorem leafPairsRealCost_eq (m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ)) (vis : Bool) :
    leafPairsRealCost m0 b pairs vis =
      let direct := (pairs.map fun p =>
        dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))).sum
      if !vis then direct
      else
        let c := natPtToPlane (gridCenterScaled m0 b.1)
        let detours := pairs.map fun p =>
          dist (natPtToPlane (portalPt m0 b p.1)) c + dist c (natPtToPlane (portalPt m0 b p.2)) -
            dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))
        direct + detours.foldl min (detours.headD 0) := rfl

/-- Inductive single-color dissection tree witness for a valid box `b`, tracking:
- `st : ColorState`: the single-color DP state at box `b`,
- `vis : List (Option ℕ)`: terminals and depot visits covered inside `b`,
- `realCost : ℝ`: upper bound on real scaled-coordinate length inside `b`,
- `edgeCount : ℕ`: upper bound on the number of leaf edges scored by `natDistUpper`. -/
inductive ColorTreeWitness (m0 rSide maxDem : ℕ) (ptMap : Option ℕ → ℕ × ℕ) (demMap : ℕ → ℕ) :
    DBox → ColorState → List (Option ℕ) → ℝ → ℕ → Prop where
  | leafZero {b : DBox} (hleaf : b.isLeaf = true) :
      ColorTreeWitness m0 rSide maxDem ptMap demMap b (((0, false), []), 0) [] 0 0
  | leafClosed {b : DBox} (hleaf : b.isLeaf = true) {vis : List (Option ℕ)} {d : ℕ}
      (hloc : ∀ o ∈ vis, ptMap o = b.1)
      (hdep : vis.any Option.isNone = true)
      (hdem : d = ((vis.filterMap id).map demMap).sum)
      (hdle : d ≤ maxDem) :
      ColorTreeWitness m0 rSide maxDem ptMap demMap b (((1, true), []), d) vis 0 0
  | leafOpen {b : DBox} (hleaf : b.isLeaf = true) {pairs : List (ℕ × ℕ)}
      {vis : List (Option ℕ)} {d : ℕ} {cost : ℝ}
      (hpairs : pairs ∈ allValidPairs m0 rSide)
      (hloc : ∀ o ∈ vis, ptMap o = b.1)
      (hdem : d = ((vis.filterMap id).map demMap).sum)
      (hdle : d ≤ maxDem)
      (hcost : leafPairsRealCost m0 b pairs (!vis.isEmpty) ≤ cost) :
      ColorTreeWitness m0 rSide maxDem ptMap demMap b
        (((2, vis.any Option.isNone), pairs), d) vis cost (pairs.length + 1)
  | node {b : DBox} (hnot : b.isLeaf = false)
      {st1 st2 stP : ColorState} {vis1 vis2 : List (Option ℕ)} {c1 c2 : ℝ} {e1 e2 : ℕ}
      (w1 : ColorTreeWitness m0 rSide maxDem ptMap demMap b.child1 st1 vis1 c1 e1)
      (w2 : ColorTreeWitness m0 rSide maxDem ptMap demMap b.child2 st2 vis2 c2 e2)
      (hglue : stP ∈ (glueColorStep m0 rSide maxDem b.isVert
        (st1, dummyWalks st1) (st2, dummyWalks st2)).map Prod.fst) :
      ColorTreeWitness m0 rSide maxDem ptMap demMap b stP (vis1 ++ vis2) (c1 + c2) (e1 + e2)

theorem ColorTreeWitness.edgeCount_le {m0 rSide maxDem : ℕ} {ptMap : Option ℕ → ℕ × ℕ}
    {demMap : ℕ → ℕ} {b : DBox} (hv : b.Valid) {st : ColorState} {vis : List (Option ℕ)}
    {c : ℝ} {e : ℕ}
    (w : ColorTreeWitness m0 rSide maxDem ptMap demMap b st vis c e) :
    e ≤ b.2.1 * b.2.2 * (2 * rSide + 1) := by
  induction w with
  | leafZero => simp
  | leafClosed => simp
  | @leafOpen b hleaf pairs _ _ _ hpairs _ _ _ _ =>
    have hvalid := (List.mem_filter.mp hpairs).2
    rw [validPairs_eq] at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have hpos : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    have hle1 : b.2.1 ≤ 1 ∧ b.2.2 ≤ 1 := by
      rw [DBox.isLeaf_eq] at hleaf
      simp only [decide_eq_true_eq] at hleaf; exact hleaf
    have hw1 : b.2.1 = 1 := by omega
    have hh1 : b.2.2 = 1 := by omega
    rw [hw1, hh1]
    have := hvalid.1.1.2; omega
  | @node b hnot _ _ _ _ _ _ _ e1 e2 w1 w2 _ ih1 ih2 =>
    obtain ⟨hv1, hv2, _, _⟩ := DBox.valid_children hv hnot
    have h1 := ih1 hv1
    have h2 := ih2 hv2
    have harea : b.child1.2.1 * b.child1.2.2 + b.child2.2.1 * b.child2.2.2 ≤ b.2.1 * b.2.2 := by
      rw [DBox.child1_eq, DBox.child2_eq]
      split_ifs
      · have hdiv : 2 * (b.2.1 / 2) ≤ b.2.1 := Nat.mul_div_le b.2.1 2
        calc (b.2.1 / 2) * b.2.2 + (b.2.1 / 2) * b.2.2
            = (2 * (b.2.1 / 2)) * b.2.2 := by ring
          _ ≤ b.2.1 * b.2.2 := Nat.mul_le_mul_right b.2.2 hdiv
      · have hdiv : 2 * (b.2.2 / 2) ≤ b.2.2 := Nat.mul_div_le b.2.2 2
        calc b.2.1 * (b.2.2 / 2) + b.2.1 * (b.2.2 / 2)
            = b.2.1 * (2 * (b.2.2 / 2)) := by ring
          _ ≤ b.2.1 * b.2.2 := Nat.mul_le_mul_left b.2.1 hdiv
    calc e1 + e2
        ≤ b.child1.2.1 * b.child1.2.2 * (2 * rSide + 1) +
          b.child2.2.1 * b.child2.2.2 * (2 * rSide + 1) := Nat.add_le_add h1 h2
      _ = (b.child1.2.1 * b.child1.2.2 + b.child2.2.1 * b.child2.2.2) * (2 * rSide + 1) := by ring
      _ ≤ b.2.1 * b.2.2 * (2 * rSide + 1) := Nat.mul_le_mul_right _ harea

end Papers.arxiv_2209_05520
