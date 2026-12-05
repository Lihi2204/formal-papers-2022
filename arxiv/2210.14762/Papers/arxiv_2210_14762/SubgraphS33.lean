module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
   word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
   https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14762.Defs
public import Papers.arxiv_2210_14762.SemiTransitive

/-!
# Figure 2 Induced Subgraph `S` of `S(3, 3)` and Sound Semi-Transitivity Refutation Checker

This module defines the 17-vertex induced subgraph $S$ of $S(3, 3)$ depicted in Figure 2 of
Petyuk, *On word-representability of simplified de Bruijn graphs* (arXiv:2210.14762), proves its
induced-subgraph embedding into `simplifiedDeBruijnGraph 3 3`, and establishes a sound refutation
tree checker mirroring the exact four operations of the Appendix proof:

- `branch u v l r`: branch on the orientation of an edge $uv$ of $S$ (`B u->v (Copy Z)` / `MC`);
- `forceTri a b c next`: orient $a \to c$ from $a \to b \to c$ by triangle acyclicity (`O a->c`);
- `forceCycle cyc dir next`: orient the remaining edges of a non-clique cycle of length $\ge 4$
  by Lemma 6 (`lemma_nonCliqueCycle_orientation_forward`/`_backward`);
- `shortcut path`: derive a contradiction from a directed path of length $\ge 3$ with shortcutting
  chord whose vertices do not induce a clique in $S$ (`S: v_0-...-v_k`).

Vertices `0..16 : Fin 17` correspond to the paper's technical labels `1..17` (shifted by `-1`).
-/

namespace Papers.arxiv_2210_14762

public section

/-- The 17 ternary length-3 words of Figure 2, indexed by `0..16 : Fin 17` (representing the
paper's technical labels `1..17` shifted by `-1`). -/
@[expose] def graphSTriple (u : Fin 17) : Fin 3 × Fin 3 × Fin 3 :=
  match u.1 with
  | 0  => (1, 0, 2) -- label 1:  102
  | 1  => (2, 1, 0) -- label 2:  210
  | 2  => (0, 2, 1) -- label 3:  021
  | 3  => (1, 2, 1) -- label 4:  121
  | 4  => (2, 1, 2) -- label 5:  212
  | 5  => (2, 2, 1) -- label 6:  221
  | 6  => (0, 2, 2) -- label 7:  022
  | 7  => (2, 0, 2) -- label 8:  202
  | 8  => (2, 2, 0) -- label 9:  220
  | 9  => (2, 2, 2) -- label 10: 222
  | 10 => (1, 2, 2) -- label 11: 122
  | 11 => (1, 1, 2) -- label 12: 112
  | 12 => (2, 1, 1) -- label 13: 211
  | 13 => (1, 1, 1) -- label 14: 111
  | 14 => (0, 1, 1) -- label 15: 011
  | 15 => (1, 1, 0) -- label 16: 110
  | _  => (1, 0, 1) -- label 17: 101

/-- Vertex map embedding `Fin 17` into `DeBruijnVertex (Fin 3) 3` according to Figure 2. -/
def graphSVertex (u : Fin 17) : DeBruijnVertex (Fin 3) 3 :=
  let (a, b, c) := graphSTriple u
  DeBruijnVertex.mk [a, b, c] rfl

/-- Decidable boolean adjacency relation of the 17-vertex induced subgraph `S` of `S(3, 3)`. -/
@[expose] def graphSAdjBool (u v : Fin 17) : Bool :=
  u != v &&
    let (a₁, a₂, a₃) := graphSTriple u
    let (b₁, b₂, b₃) := graphSTriple v
    ((a₂ == b₁ && a₃ == b₂) || (b₂ == a₁ && b₃ == a₂))

/-- Symmetry of `graphSAdjBool`. -/
lemma graphSAdjBool_symm (u v : Fin 17) : graphSAdjBool u v = graphSAdjBool v u := by
  decide +revert

/-- Irreflexivity of `graphSAdjBool`. -/
lemma graphSAdjBool_irrefl (u : Fin 17) : graphSAdjBool u u = false := by
  decide +revert

/-- The 17-vertex induced subgraph `S` of `S(3, 3)` shown in Figure 2. -/
def graphS : SimpleGraph (Fin 17) where
  Adj u v := graphSAdjBool u v = true
  symm := ⟨fun u v h ↦ by rwa [graphSAdjBool_symm]⟩
  loopless := ⟨fun u h ↦ by rw [graphSAdjBool_irrefl] at h; cases h⟩

/-- Characterization of adjacency in `graphS`. -/
@[simp]
lemma graphS_adj (u v : Fin 17) : graphS.Adj u v ↔ graphSAdjBool u v = true := by
  rfl

/-- Figure 2: `graphS` embeds as an induced subgraph of `S(3, 3)`. -/
def graphSEmbeddingS33 : graphS ↪g simplifiedDeBruijnGraph 3 3 where
  toFun := graphSVertex
  inj' := by
    decide
  map_rel_iff' := by
    intro u v
    change (deBruijnGraph (Fin 3) 3).Adj (graphSVertex u) (graphSVertex v) ↔
      graphSAdjBool u v = true
    revert u v
    decide

/-- Evaluating `graphSEmbeddingS33` on a vertex of `graphS`. -/
@[simp]
lemma graphSEmbeddingS33_apply (u : Fin 17) : graphSEmbeddingS33 u = graphSVertex u := by
  rfl

/-- The six initial directed arcs forced when vertex 13 (`12 : Fin 17`, word `211`) is a source:
`13 → 3`, `13 → 4`, `13 → 6`, `13 → 12`, `13 → 14`, `13 → 16` (0-indexed: `12 → 2,3,5,11,13,15`). -/
@[expose] def initSource13Arcs : List (Fin 17 × Fin 17) :=
  [(12, 2), (12, 3), (12, 5), (12, 11), (12, 13), (12, 15)]

/-- If `D` is an orientation of `graphS` with source `12` (label 13), then every arc in
`initSource13Arcs` is present in `D`. -/
lemma initSource13Arcs_sound {D : Digraph (Fin 17)}
    (hD : D.IsOrientationOf graphS) (hsrc : D.IsSource 12) :
    ∀ e ∈ initSource13Arcs, D.Adj e.1 e.2 := by
  intro e he
  simp only [initSource13Arcs, List.mem_cons, List.not_mem_nil, or_false] at he
  have hadj_bool : graphSAdjBool e.1 e.2 = true := by
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hadj : graphS.Adj e.1 e.2 := (graphS_adj e.1 e.2).mpr hadj_bool
  have he1 : e.1 = 12 := by
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases orientation_adj_or hD hadj with h | h
  · exact h
  · rw [he1] at h
    exact False.elim (hsrc.not_adj e.2 h)

/-- Inductive refutation tree encoding the Appendix proof of non-semi-transitivity of `S`.
Every constructor corresponds directly to an instruction in the Appendix:
- `branch u v l r`: branch on edge `uv` (`B u->v (Copy Z)` / `MC`);
- `forceTri a b c next`: triangle acyclicity forcing `a → c` from `a → b` and `b → c`;
- `forceCycle cyc dir next`: Lemma 6 forcing remaining cycle edges opposite to `dir`;
- `shortcut path`: shortcut contradiction along `path` with chord `path[0] → path.getLast`. -/
inductive RefutationTree where
  | branch (u v : Fin 17) (left right : RefutationTree)
  | forceTri (a b c : Fin 17) (next : RefutationTree)
  | forceCycle (cyc : List (Fin 17)) (dir : Bool) (next : RefutationTree)
  | shortcut (path : List (Fin 17))

/-- The `i`-th cyclic edge `(cyc[i], cyc[(i + 1) % m])` of a nonempty vertex list `cyc`. -/
@[expose] def cyclePair (cyc : List (Fin 17)) (h : 0 < cyc.length) (i : Fin cyc.length) :
    Fin 17 × Fin 17 :=
  (cyc[i.1]'i.2, cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ h))

/-- Boolean check and edge-forcing step for Lemma 6 on a cycle `cyc` in direction `dir`. -/
@[expose] def checkCycle (known : List (Fin 17 × Fin 17)) (cyc : List (Fin 17)) (dir : Bool) :
    Option (List (Fin 17 × Fin 17)) :=
  if hlen : 4 ≤ cyc.length then
    let hm0 : 0 < cyc.length := by omega
    let idxs := List.finRange cyc.length
    if cyc.Nodup &&
       idxs.all (fun i ↦ graphSAdjBool (cyclePair cyc hm0 i).1 (cyclePair cyc hm0 i).2) &&
       cyc.any (fun u ↦ cyc.any (fun v ↦ u != v && !graphSAdjBool u v)) then
      let hasArc (i : Fin cyc.length) : Bool :=
        let (u, v) := cyclePair cyc hm0 i
        if dir then known.elem (u, v) else known.elem (v, u)
      let knownIdx := idxs.filter hasArc
      if cyc.length - 2 ≤ knownIdx.length then
        let added := (idxs.filter (fun i ↦ !hasArc i)).map fun i ↦
          let (u, v) := cyclePair cyc hm0 i
          if dir then (v, u) else (u, v)
        some (added ++ known)
      else none
    else none
  else none

/-- Boolean check for a shortcut along `path`: `path.length ≥ 4`, `path.Nodup`, every consecutive
pair and the chord `(path[0], path[path.length - 1])` are in `known`, and `path` is not a clique
in `graphS`. -/
@[expose] def checkShortcut (known : List (Fin 17 × Fin 17)) (path : List (Fin 17)) : Bool :=
  if hlen : 4 ≤ path.length then
    path.Nodup &&
    (List.finRange (path.length - 1)).all (fun i ↦
      known.elem (path[i.1]'(by omega), path[i.1 + 1]'(by omega))) &&
    known.elem (path[0]'(by omega), path[path.length - 1]'(by omega)) &&
    path.any (fun u ↦ path.any (fun v ↦ u != v && !graphSAdjBool u v))
  else false

/-- Decidable verifier for a `RefutationTree` starting from a list `known` of established arcs. -/
@[expose] def checkTree (known : List (Fin 17 × Fin 17)) : RefutationTree → Bool
  | .branch u v l r =>
    graphSAdjBool u v && checkTree ((u, v) :: known) l && checkTree ((v, u) :: known) r
  | .forceTri a b c next =>
    graphSAdjBool a c && known.elem (a, b) && known.elem (b, c) &&
      checkTree ((a, c) :: known) next
  | .forceCycle cyc dir next =>
    match checkCycle known cyc dir with
    | some known' => checkTree known' next
    | none => false
  | .shortcut path =>
    checkShortcut known path

/-- Helper: `l.elem x = true` implies `x ∈ l`. -/
private lemma mem_of_list_elem_eq_true {α : Type*} [DecidableEq α] {x : α} {l : List α}
    (h : l.elem x = true) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.elem_cons] at h
    cases hxa : (x == a)
    · rw [hxa] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [beq_iff_eq.mp hxa]
      exact List.mem_cons_self ..

/-- Soundness of `checkCycle`: every newly inferred arc holds in `D`. -/
private lemma checkCycle_sound {D : Digraph (Fin 17)}
    (hD : D.IsSemiTransitiveOrientationOf graphS)
    {known known' : List (Fin 17 × Fin 17)} {cyc : List (Fin 17)} {dir : Bool}
    (hknown : ∀ e ∈ known, D.Adj e.1 e.2)
    (hcheck : checkCycle known cyc dir = some known') :
    ∀ e ∈ known', D.Adj e.1 e.2 := by
  unfold checkCycle at hcheck
  by_cases hlen : 4 ≤ cyc.length
  · simp only [hlen, ↓reduceDIte] at hcheck
    have hm0 : 0 < cyc.length := by omega
    by_cases hvalid :
        ((decide cyc.Nodup &&
            (List.finRange cyc.length).all
              (fun i ↦ graphSAdjBool (cyclePair cyc hm0 i).1 (cyclePair cyc hm0 i).2)) &&
          cyc.any (fun u ↦ cyc.any (fun v ↦ u != v && !graphSAdjBool u v))) = true
    · simp only [hvalid, ↓reduceIte] at hcheck
      let hasArc (i : Fin cyc.length) : Bool :=
        let (u, v) := cyclePair cyc hm0 i
        if dir then known.elem (u, v) else known.elem (v, u)
      let knownIdx : List (Fin cyc.length) := (List.finRange cyc.length).filter hasArc
      by_cases hcnt : cyc.length - 2 ≤ knownIdx.length
      · simp only [hasArc, knownIdx] at hcnt
        simp only [hcnt, ↓reduceIte, Option.some.injEq] at hcheck
        subst hcheck
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
          bne_iff_ne, Bool.not_eq_true'] at hvalid
        obtain ⟨⟨hnodup, hadj_cyc⟩, ⟨u₀, hu₀, v₀, hv₀, huv_ne, hnot_adj⟩⟩ := hvalid
        let m : ℕ := cyc.length
        have hm : 4 ≤ m := hlen
        let x : Fin m → Fin 17 := fun i ↦ cyc[i.1]'i.2
        have hcp : ∀ i : Fin m, cyclePair cyc hm0 i = (x i, x (cycleNext hm0 i)) := by
          intro i
          simp [cyclePair, x, cycleNext_val, m]
        have hinj : Function.Injective x := List.nodup_iff_injective_getElem.mp hnodup
        have hcyc : ∀ i : Fin m, graphS.Adj (x i) (x (cycleNext hm0 i)) := by
          intro i
          rw [graphS_adj]
          have h := hadj_cyc i (List.mem_finRange i)
          rwa [hcp i] at h
        have hnotClique : ¬ graphS.IsClique (Set.range x) := by
          intro hclq
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu₀
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv₀
          have hmem_i : cyc[i] ∈ Set.range x := ⟨⟨i, hi⟩, rfl⟩
          have hmem_j : cyc[j] ∈ Set.range x := ⟨⟨j, hj⟩, rfl⟩
          have hadj : graphS.Adj cyc[i] cyc[j] := hclq hmem_i hmem_j huv_ne
          rw [graphS_adj, hnot_adj] at hadj
          cases hadj
        have hknown_nodup : knownIdx.Nodup := (List.nodup_finRange m).filter hasArc
        let S : Finset (Fin m) := knownIdx.toFinset
        have hcard : m - 2 ≤ S.card := by
          rw [List.toFinset_card_of_nodup hknown_nodup]
          exact hcnt
        intro e he
        rcases List.mem_append.mp he with he_add | he_old
        · rw [List.mem_map] at he_add
          obtain ⟨j, hj_mem, rfl⟩ := he_add
          rw [List.mem_filter] at hj_mem
          have hj_not_has : hasArc j = false := by
            simpa [hasArc] using hj_mem.2
          have hj_not_S : j ∉ S := by
            intro hmem
            have hmem' : j ∈ knownIdx := List.mem_toFinset.mp hmem
            have htrue : hasArc j = true := (List.mem_filter.mp hmem').2
            rw [hj_not_has] at htrue
            cases htrue
          cases dir with
          | true =>
            have hS : ∀ i ∈ S, D.Adj (x i) (x (cycleNext hm0 i)) := by
              intro i hi
              have hi' : i ∈ knownIdx := List.mem_toFinset.mp hi
              have htrue : hasArc i = true := (List.mem_filter.mp hi').2
              have hmem_k : cyclePair cyc hm0 i ∈ known := mem_of_list_elem_eq_true htrue
              have h := hknown _ hmem_k
              rwa [hcp i] at h
            have hres := lemma_nonCliqueCycle_orientation_forward hD hm x hinj hcyc hnotClique S
              hcard hS j hj_not_S
            simpa only [↓reduceIte, hcp j] using hres
          | false =>
            have hS : ∀ i ∈ S, D.Adj (x (cycleNext hm0 i)) (x i) := by
              intro i hi
              have hi' : i ∈ knownIdx := List.mem_toFinset.mp hi
              have htrue : hasArc i = true := (List.mem_filter.mp hi').2
              have hmem_k : ((cyclePair cyc hm0 i).2, (cyclePair cyc hm0 i).1) ∈ known :=
                mem_of_list_elem_eq_true htrue
              have h := hknown _ hmem_k
              rwa [hcp i] at h
            have hres := lemma_nonCliqueCycle_orientation_backward hD hm x hinj hcyc hnotClique S
              hcard hS j hj_not_S
            simpa only [Bool.false_eq_true, ↓reduceIte, hcp j] using hres
        · exact hknown e he_old
      · simp only [hasArc, knownIdx] at hcnt
        simp only [hcnt, ↓reduceIte] at hcheck
        cases hcheck
    · simp only [hvalid] at hcheck
      cases hcheck
  · simp only [hlen, ↓reduceDIte] at hcheck
    cases hcheck

/-- Soundness of `checkShortcut`: a passing shortcut check contradicts `D.IsSemiTransitive`. -/
private lemma checkShortcut_sound {D : Digraph (Fin 17)}
    (hD : D.IsSemiTransitiveOrientationOf graphS)
    {known : List (Fin 17 × Fin 17)} {path : List (Fin 17)}
    (hknown : ∀ e ∈ known, D.Adj e.1 e.2)
    (hcheck : checkShortcut known path = true) : False := by
  unfold checkShortcut at hcheck
  by_cases hlen : 4 ≤ path.length
  · simp only [hlen, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcheck
    obtain ⟨⟨⟨hnodup, hsteps⟩, hchord⟩, ⟨u₀, hu₀, v₀, hv₀, huv_ne, hnot_adj⟩⟩ := hcheck
    let a : Fin path.length → Fin 17 := fun i ↦ path[i.1]'i.2
    have ha_inj : Function.Injective a := List.nodup_iff_injective_getElem.mp hnodup
    have hchain : ∀ (i : ℕ) (hi : i + 1 < path.length),
        D.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩) := by
      intro i hi
      have hmem : (path[i]'(by omega), path[i + 1]'hi) ∈ known :=
        mem_of_list_elem_eq_true (hsteps ⟨i, by omega⟩ (List.mem_finRange _))
      exact hknown _ hmem
    have hshort : D.Adj (a ⟨0, by omega⟩) (a ⟨path.length - 1, by omega⟩) :=
      hknown _ (mem_of_list_elem_eq_true hchord)
    have hall := hD.isShortcutFree path.length hlen a ha_inj hchain hshort
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hu₀
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hv₀
    let fi : Fin path.length := ⟨i, hi⟩
    let fj : Fin path.length := ⟨j, hj⟩
    have hij_ne : fi ≠ fj := by
      intro h
      apply huv_ne
      have hval : i = j := congrArg Fin.val h
      subst hval
      rw [← hi_eq, ← hj_eq]
    have hadj : graphS.Adj u₀ v₀ := by
      rw [← hi_eq, ← hj_eq]
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact orientation_graph_adj hD.isOrientationOf (hall fi fj hlt)
      · exact (orientation_graph_adj hD.isOrientationOf (hall fj fi hgt)).symm
    rw [graphS_adj, hnot_adj] at hadj
    cases hadj
  · simp only [hlen, ↓reduceDIte] at hcheck
    cases hcheck

/-- **Soundness of `RefutationTree`**: if `D` is a semi-transitive orientation of `graphS`
extending `known` and `checkTree known t = true`, then `False`. -/
theorem RefutationTree.sound {D : Digraph (Fin 17)}
    (hD : D.IsSemiTransitiveOrientationOf graphS)
    {known : List (Fin 17 × Fin 17)} (hknown : ∀ e ∈ known, D.Adj e.1 e.2)
    (t : RefutationTree) (hcheck : checkTree known t = true) : False := by
  induction t generalizing known with
  | branch u v l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at hcheck
    obtain ⟨⟨hadj, hl⟩, hr⟩ := hcheck
    rcases orientation_adj_or hD.isOrientationOf ((graphS_adj u v).mpr hadj) with huv | hvu
    · exact ihl (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact huv
        · exact hknown e he) hl
    · exact ihr (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hvu
        · exact hknown e he) hr
  | forceTri a b c next ih =>
    simp only [checkTree, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨hadj, hab⟩, hbc⟩, hnext⟩ := hcheck
    have hd_ab : D.Adj a b := hknown _ (mem_of_list_elem_eq_true hab)
    have hd_bc : D.Adj b c := hknown _ (mem_of_list_elem_eq_true hbc)
    have hd_ac : D.Adj a c := by
      rcases orientation_adj_or hD.isOrientationOf ((graphS_adj a c).mpr hadj) with hac | hca
      · exact hac
      · exfalso
        have hloop : Relation.TransGen D.Adj a a :=
          Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single hd_ab) hd_bc) hca
        exact hD.isAcyclic a hloop
    exact ih (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd_ac
      · exact hknown e he) hnext
  | forceCycle cyc dir next ih =>
    simp only [checkTree] at hcheck
    cases hc : checkCycle known cyc dir with
    | none => rw [hc] at hcheck; cases hcheck
    | some known' =>
      rw [hc] at hcheck
      exact ih (checkCycle_sound hD hknown hc) hcheck
  | shortcut path =>
    exact checkShortcut_sound hD hknown hcheck

end

end Papers.arxiv_2210_14762
