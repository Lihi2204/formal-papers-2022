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

public import Papers.arxiv_2209_05520.QuadtreeSliceGeom
public import Papers.arxiv_2209_05520.QuadtreeSliceRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge from Box Runs to `glueSkeleton` Segments (`QuadtreeSliceBridge`)

Connects step-index `BoxRun` lists (`QuadtreeSliceRuns`) and exact portal coordinates
(`QuadtreeSliceGeom`) to the dissection glue skeleton (`QuadtreeWitness`):

- `sortPairs`, `runPair`, `boxPairs`: rotation-invariant canonical sorted portal-pair lists.
- `boxPairs_valid`: verifies `validPairs m0 (r0 + 4)` from crossing-bounded multigraphs.
- `glueSkeleton_block_bridge`: exact wall-slot permutation `π` (via step-index `idxOf`) matching
  every child run to its segment in `glueSkeleton m0 b.isVert pairs1 pairs2 π`.
- `altBlocks_to_isChain`, `pair_blocks_with_segments`: converts alternating child-run blocks into
  `IsChain` sequences for `QuadtreeSlice`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### List, Permutation, `idxOf`, `IsChain.reverse`, and `sortPairs` Helpers -/

theorem exists_perm_map_eq {α β : Type*} {f : α → β} :
    ∀ {l₁ : List α} {l₂ : List β}, (l₁.map f).Perm l₂ →
      ∃ l₁' : List α, l₁'.Perm l₁ ∧ l₁'.map f = l₂
  | l₁, [], hp => by
    have hnil : l₁.map f = [] := (List.Perm.nil_eq hp.symm).symm
    have hl1 : l₁ = [] := List.map_eq_nil_iff.mp hnil
    exact ⟨[], by rw [hl1], rfl⟩
  | l₁, b :: bs, hp => by
    have hb : b ∈ l₁.map f := hp.symm.mem_iff.mp List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨pL, pR, rfl⟩ := List.append_of_mem ha
    have hmid : (pL ++ a :: pR).Perm (a :: (pL ++ pR)) := List.perm_middle
    have hpm : ((pL ++ pR).map f).Perm bs := by
      have h1 : (f a :: (pL ++ pR).map f).Perm (f a :: bs) :=
        ((hmid.map f).symm).trans hp
      exact (List.perm_cons (f a)).mp h1
    obtain ⟨rest', hrest_p, hrest_m⟩ := exists_perm_map_eq hpm
    refine ⟨a :: rest', (hrest_p.cons a).trans hmid.symm, ?_⟩
    simp [hrest_m]

private theorem perm_idxOf_map [DecidableEq ℕ] {l₁ l₂ : List ℕ}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup) (hp : l₁.Perm l₂) :
    let π := l₁.map fun x => l₂.idxOf x
    π.Perm (List.range l₁.length) ∧
    (∀ k < l₁.length, l₂.getD (π.getD k 0) 0 = l₁.getD k 0) ∧
    (∀ x ∈ l₁, π.idxOf (l₂.idxOf x) = l₁.idxOf x) := by
  intro π
  have hlen : l₁.length = l₂.length := hp.length_eq
  have hlenπ : π.length = l₁.length := by simp [π]
  have hπ_lt : ∀ i ∈ π, i < l₁.length := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    rw [hlen]; exact List.idxOf_lt_length_iff.mpr (hp.mem_iff.mp hx)
  have hπ_nd : π.Nodup := by
    refine List.Nodup.map_on ?_ hnd1
    intro x hx y hy hidx
    have hx2 : x ∈ l₂ := hp.mem_iff.mp hx
    have hy2 : y ∈ l₂ := hp.mem_iff.mp hy
    have hgx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx2)
    have hgy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy2)
    rw [← hgx, ← hgy]; simp [hidx]
  have hπ_perm : π.Perm (List.range l₁.length) := by
    refine (List.perm_ext_iff_of_nodup hπ_nd List.nodup_range).mpr fun i => ?_
    constructor
    · intro hi; exact List.mem_range.mpr (hπ_lt i hi)
    · intro hi
      have hi2 : i < l₂.length := hlen ▸ List.mem_range.mp hi
      refine List.mem_map.mpr ⟨l₂[i]'hi2, hp.symm.mem_iff.mp (List.getElem_mem hi2), ?_⟩
      exact List.Nodup.idxOf_getElem hnd2 i hi2
  have hget : ∀ k (hk : k < l₁.length), l₂.getD (π.getD k 0) 0 = l₁.getD k 0 := by
    intro k hk
    have hkπ : k < π.length := by omega
    have hπk : π.getD k 0 = l₂.idxOf (l₁[k]'hk) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkπ, Option.getD_some]
      simp only [π, List.getElem_map]
    rw [hπk]
    have hmem2 : l₁[k]'hk ∈ l₂ := hp.mem_iff.mp (List.getElem_mem hk)
    have hidx_lt : l₂.idxOf (l₁[k]'hk) < l₂.length := List.idxOf_lt_length_iff.mpr hmem2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
      List.getElem_idxOf hidx_lt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
  have hinv : ∀ x ∈ l₁, π.idxOf (l₂.idxOf x) = l₁.idxOf x := by
    intro x hx
    have hk : l₁.idxOf x < l₁.length := List.idxOf_lt_length_iff.mpr hx
    have hkπ : l₁.idxOf x < π.length := by omega
    have hval : π[l₁.idxOf x]'hkπ = l₂.idxOf x := by
      simp only [π, List.getElem_map, List.getElem_idxOf hk]
    rw [← hval]
    exact List.Nodup.idxOf_getElem hπ_nd (l₁.idxOf x) hkπ
  exact ⟨hπ_perm, hget, hinv⟩

private theorem undirEq_symm {e₁ e₂ : GlueEnd × GlueEnd} (h : undirEq e₁ e₂) :
    undirEq e₁ (e₂.2, e₂.1) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem isChain_append_single {u w : GlueEnd} {ks : List ℕ} {k : ℕ}
    {es : List (GlueEnd × GlueEnd)} {e : GlueEnd × GlueEnd}
    (hc : IsChain u (0, k) ks es) (he : undirEq e ((0, k), w)) :
    IsChain u w (ks ++ [k]) (es ++ [e]) := by
  induction ks generalizing u es with
  | nil =>
    obtain ⟨e0, rfl, hu⟩ := hc
    exact ⟨e0, [e], rfl, hu, ⟨e, rfl, he⟩⟩
  | cons j js ih =>
    obtain ⟨e0, es', rfl, hu, hrest⟩ := hc
    exact ⟨e0, es' ++ [e], rfl, hu, ih hrest⟩

theorem isChain_reverse {u v : GlueEnd} {ks : List ℕ} {es : List (GlueEnd × GlueEnd)}
    (hc : IsChain u v ks es) : IsChain v u ks.reverse es.reverse := by
  induction ks generalizing u es with
  | nil =>
    obtain ⟨e0, rfl, hu⟩ := hc
    exact ⟨e0, rfl, undirEq_symm hu⟩
  | cons k ks ih =>
    obtain ⟨e0, es', rfl, hu, hrest⟩ := hc
    simp only [List.reverse_cons]
    exact isChain_append_single (ih hrest) (undirEq_symm hu)

/-- Canonical lexicographically sorted list of canonical portal pairs. -/
@[expose] def sortPairs (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (sortPairSegs (ps.map fun p => (p, []))).map Prod.fst

theorem sortPairs_eq (ps : List (ℕ × ℕ)) :
    sortPairs ps = (sortPairSegs (ps.map fun p => (p, []))).map Prod.fst := rfl

theorem sortPairs_perm (ps : List (ℕ × ℕ)) : (sortPairs ps).Perm (ps.map canonPair) := by
  unfold sortPairs
  have h1 := sortPairSegs_map_fst_perm (ps.map fun p => (p, []))
  simpa [List.map_map, Function.comp_def] using h1

theorem sortPairs_pairwise (ps : List (ℕ × ℕ)) : (sortPairs ps).Pairwise pairLexLe :=
  sortPairSegs_pairwise _

theorem sortPairs_canon_le (ps : List (ℕ × ℕ)) : ∀ p ∈ sortPairs ps, p.1 ≤ p.2 :=
  sortPairSegs_canon_le _

theorem sortPairs_eq_of_perm {ps₁ ps₂ : List (ℕ × ℕ)} (hp : ps₁.Perm ps₂) :
    sortPairs ps₁ = sortPairs ps₂ :=
  pairwise_perm_eq
    ((sortPairs_perm ps₁).trans ((hp.map canonPair).trans (sortPairs_perm ps₂).symm))
    (sortPairs_pairwise ps₁) (sortPairs_pairwise ps₂)

/-- Raw portal-index pair `(inPortal, outPortal)` of a `BoxRun` on box `b`. -/
@[expose] noncomputable def runPair (m0 : ℕ) (b : DBox) (R : BoxRun GVert) : ℕ × ℕ :=
  (boxPortalIdx m0 b R.inEdge.2, boxPortalIdx m0 b R.outEdge.2)

theorem runPair_eq (m0 : ℕ) (b : DBox) (R : BoxRun GVert) :
    runPair m0 b R = (boxPortalIdx m0 b R.inEdge.2, boxPortalIdx m0 b R.outEdge.2) := rfl

/-- Canonical sorted portal pairs for a list of runs on box `b`. -/
@[expose] noncomputable def boxPairs (m0 : ℕ) (b : DBox) (runs : List (BoxRun GVert)) :
    List (ℕ × ℕ) :=
  sortPairs (runs.map (runPair m0 b))

theorem boxPairs_eq (m0 : ℕ) (b : DBox) (runs : List (BoxRun GVert)) :
    boxPairs m0 b runs = sortPairs (runs.map (runPair m0 b)) := rfl

/-- Oriented crossing-edge pair matching `canonPair (runPair m0 b R)`. -/
@[expose] noncomputable def orientedRunEdges (m0 : ℕ) (b : DBox) (R : BoxRun GVert) :
    (ℕ × (GVert × GVert)) × (ℕ × (GVert × GVert)) :=
  if boxPortalIdx m0 b R.inEdge.2 ≤ boxPortalIdx m0 b R.outEdge.2 then
    (R.inEdge, R.outEdge)
  else
    (R.outEdge, R.inEdge)

/-- Tests whether an indexed edge has both endpoints inside `b` (i.e., crosses the internal wall
between `b.child1` and `b.child2` when it crosses a child boundary). -/
@[expose] def isWallEdge (b : DBox) (t : ℕ × (GVert × GVert)) : Bool :=
  b.contains t.2.1.cell && b.contains t.2.2.cell

theorem isWallEdge_eq (b : DBox) (t : ℕ × (GVert × GVert)) :
    isWallEdge b t = (b.contains t.2.1.cell && b.contains t.2.2.cell) := rfl

/-! ### `validPairs` Verification from Crossing-Bounded Multigraphs -/

/-- Flat-mapping a function over permuted lists yields permuted results. -/
theorem perm_flatMap_left {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (f : α → List β) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => simpa only [List.flatMap_cons] using ih.append_left (f a)
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm (l₁ := f b) (l₂ := f a)).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Reversing the endpoints of a valid grid edge preserves `IsValidGridEdge`. -/
theorem isValidGridEdge_symm {L : ℕ} {e : GVert × GVert}
    (h : IsValidGridEdge L e) : IsValidGridEdge L (e.2, e.1) := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with hcell | ⟨u, cy, y, hu, hvb | hvb⟩ | ⟨cx, v, x, hv, hhb | hhb⟩
  · exact Or.inl hcell.symm
  · exact Or.inr (Or.inl ⟨u, cy, y, hu, Or.inr (by rw [hvb]; rfl)⟩)
  · exact Or.inr (Or.inl ⟨u, cy, y, hu, Or.inl (by rw [hvb]; rfl)⟩)
  · exact Or.inr (Or.inr ⟨cx, v, x, hv, Or.inr (by rw [hhb]; rfl)⟩)
  · exact Or.inr (Or.inr ⟨cx, v, x, hv, Or.inl (by rw [hhb]; rfl)⟩)

private theorem sideCrossCount_eq_filter_flatMap (m0 : ℕ) (runs : List (BoxRun GVert)) (b : DBox)
    (s : ℕ) :
    sideCrossCount m0 (boxPairs m0 b runs) s =
      ((runs.flatMap fun R => [R.inEdge, R.outEdge]).filter
        fun t => decide (boxPortalIdx m0 b t.2 / sidePortals m0 = s)).length := by
  rw [sideCrossCount_eq, boxPairs_eq]
  have hperm := sortPairs_perm (runs.map (runPair m0 b))
  have hfl : ((sortPairs (runs.map (runPair m0 b))).flatMap fun p => [p.1, p.2]).Perm
      ((runs.flatMap fun R => [R.inEdge, R.outEdge]).map fun t => boxPortalIdx m0 b t.2) := by
    have h1 := perm_flatMap_left hperm (fun p : ℕ × ℕ => [p.1, p.2])
    refine h1.trans ?_
    clear h1 hperm
    induction runs with
    | nil => simp
    | cons R rs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, runPair]
      rw [canonPair_eq]; dsimp only
      split_ifs
      · exact (ih.cons _).cons _
      · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
  rw [(hfl.filter _).length_eq]
  clear hfl
  set l := runs.flatMap fun R => [R.inEdge, R.outEdge]
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.filter_cons]
    split_ifs <;> simp [ih]

theorem boxPairs_valid {h r0 m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox} (ha : b.Aligned h)
    {H : List (GVert × GVert)} (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hport : IsPortalAligned m0 h H) (hcb : IsCrossingBounded r0 h H)
    {es : List (ℕ × (GVert × GVert))}
    (heul_perm : ((es.map Prod.snd).map undirected).Perm (H.map undirected))
    {runs : List (BoxRun GVert)} (hruns_ne : runs ≠ [])
    (hcross_perm : (runs.flatMap fun R => [R.inEdge, R.outEdge]).Perm
      (es.filter fun t => boxCrosses b t.2)) :
    validPairs m0 (r0 + 4) (boxPairs m0 b runs) = true := by
  have hval_e : ∀ t ∈ es, IsValidGridEdge (2 ^ h) t.2 := by
    intro t ht
    have hmem : undirected t.2 ∈ H.map undirected :=
      heul_perm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem ht))
    obtain ⟨e, heH, heq⟩ := List.mem_map.mp hmem
    simp only [undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : t.2 = e := Prod.ext h1.symm h2.symm
      rw [this]; exact hvalid e heH
    · have : t.2 = (e.2, e.1) := Prod.ext h2.symm h1.symm
      rw [this]; exact isValidGridEdge_symm (hvalid e heH)
  have hport_e : ∀ t ∈ es,
      (∀ u cy y, IsVBridgeAt u cy y t.2 →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ)) ∧
      (∀ cx v x, IsHBridgeAt cx v x t.2 →
        ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ))) := by
    intro t ht
    have hmem : undirected t.2 ∈ H.map undirected :=
      heul_perm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem ht))
    obtain ⟨e, heH, heq⟩ := List.mem_map.mp hmem
    simp only [undirected, Sym2.eq_iff] at heq
    constructor
    · intro u cy y hvb
      have he_vb : IsVBridgeAt u cy y e := by
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : e = t.2 := Prod.ext h1 h2; rw [this]; exact hvb
        · have : e = (t.2.2, t.2.1) := Prod.ext h1 h2; rw [this]
          rcases hvb with ⟨hu1, h | h⟩
          · exact ⟨hu1, Or.inr (by rw [h]; rfl)⟩
          · exact ⟨hu1, Or.inl (by rw [h]; rfl)⟩
      exact hport.1 e heH u cy y he_vb
    · intro cx v x hhb
      have he_hb : IsHBridgeAt cx v x e := by
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : e = t.2 := Prod.ext h1 h2; rw [this]; exact hhb
        · have : e = (t.2.2, t.2.1) := Prod.ext h1 h2; rw [this]
          rcases hhb with ⟨hv1, h | h⟩
          · exact ⟨hv1, Or.inr (by rw [h]; rfl)⟩
          · exact ⟨hv1, Or.inl (by rw [h]; rfl)⟩
      exact hport.2 e heH cx v x he_hb
  have hside_le : ∀ s < 4, sideCrossCount m0 (boxPairs m0 b runs) s ≤ r0 + 4 := by
    intro s hs
    rw [sideCrossCount_eq_filter_flatMap, (hcross_perm.filter _).length_eq]
    have hflt_eq : ((es.filter fun t => boxCrosses b t.2).filter fun t =>
        decide (boxPortalIdx m0 b t.2 / sidePortals m0 = s)).length =
        (es.filter fun t => boxCrosses b t.2 && decide (boxCrossSide b t.2 = s)).length := by
      rw [List.filter_filter]
      congr 1
      refine List.filter_congr fun t ht => ?_
      cases hc : boxCrosses b t.2 with
      | false => simp
      | true =>
        simp only [Bool.true_and, Bool.and_true]
        have hp := (boxPortalIdx_spec hm0 ha (hval_e t ht)
          (hport_e t ht).1 (hport_e t ht).2 hc).1
        rw [hp]
    rw [hflt_eq]
    -- Count on `es` equals count on `H` by symmetry of `boxCrosses` and `boxCrossSide`!
    let ind : GVert × GVert → ℕ := fun e =>
      if boxCrosses b e && decide (boxCrossSide b e = s) then 1 else 0
    have hind_symm : ∀ u v, ind (u, v) = ind (v, u) := fun u v => by
      dsimp only [ind]
      rw [show (v, u) = ((u, v).2, (u, v).1) from rfl, boxCrosses_symm, boxCrossSide_symm]
    have hsum_flt : ∀ (l : List (GVert × GVert)),
        (l.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)).length =
          (l.map ind).sum := by
      intro l; induction l with
      | nil => simp
      | cons e es' ih =>
        have hind_e : ind e =
            if (boxCrosses b e && decide (boxCrossSide b e = s)) = true then 1 else 0 := rfl
        simp only [List.filter_cons, List.map_cons, List.sum_cons, hind_e]
        cases h : (boxCrosses b e && decide (boxCrossSide b e = s)) with
        | true => simp only [↓reduceIte, List.length_cons, ih, Nat.add_comm]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    have h1 : (es.filter fun t => boxCrosses b t.2 && decide (boxCrossSide b t.2 = s)).length =
        ((es.map Prod.snd).filter fun e =>
          boxCrosses b e && decide (boxCrossSide b e = s)).length := by
      rw [List.filter_map, List.length_map]; rfl
    have hperm_ind : ((es.map Prod.snd).map ind).Perm (H.map ind) := by
      -- `ind` factors through `undirected` via `Sym2.lift`
      let f : Sym2 GVert → ℕ := Sym2.lift ⟨fun u v => ind (u, v), hind_symm⟩
      have hf : ∀ l : List (GVert × GVert), l.map ind = (l.map undirected).map f := by
        intro l; rw [List.map_map]; rfl
      rw [hf (es.map Prod.snd), hf H]
      exact heul_perm.map f
    rw [h1, hsum_flt (es.map Prod.snd), hperm_ind.sum_eq, ← hsum_flt H]
    exact boxSideCrossCount_le ha hvalid hcb s hs
  have hall_lt : ∀ p ∈ boxPairs m0 b runs, p.1 < totalPortals m0 ∧ p.2 < totalPortals m0 := by
    intro p hp
    have hmem := (sortPairs_perm _).mem_iff.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hq
    have hin_m : R.inEdge ∈ es.filter fun t => boxCrosses b t.2 :=
      hcross_perm.mem_iff.mp (List.mem_flatMap.mpr ⟨R, hR, by simp⟩)
    have hout_m : R.outEdge ∈ es.filter fun t => boxCrosses b t.2 :=
      hcross_perm.mem_iff.mp (List.mem_flatMap.mpr ⟨R, hR, by simp⟩)
    obtain ⟨hin_es, hin_c⟩ := List.mem_filter.mp hin_m
    obtain ⟨hout_es, hout_c⟩ := List.mem_filter.mp hout_m
    have hlt1 := (boxPortalIdx_spec hm0 ha (hval_e _ hin_es)
      (hport_e _ hin_es).1 (hport_e _ hin_es).2 hin_c).2.1
    have hlt2 := (boxPortalIdx_spec hm0 ha (hval_e _ hout_es)
      (hport_e _ hout_es).1 (hport_e _ hout_es).2 hout_c).2.1
    rw [canonPair_eq, runPair_eq]
    split_ifs
    · exact ⟨hlt1, hlt2⟩
    · exact ⟨hlt2, hlt1⟩
  have hlen_pos : 1 ≤ (boxPairs m0 b runs).length := by
    have hlen_eq : (boxPairs m0 b runs).length = runs.length := by
      unfold boxPairs
      rw [(sortPairs_perm _).length_eq, List.length_map, List.length_map]
    rw [hlen_eq]
    cases runs with
    | nil => exact absurd rfl hruns_ne
    | cons _ _ => simp
  have hlen_le : (boxPairs m0 b runs).length ≤ 2 * (r0 + 4) := by
    have hsum_sides :
        sideCrossCount m0 (boxPairs m0 b runs) 0 + sideCrossCount m0 (boxPairs m0 b runs) 1 +
        sideCrossCount m0 (boxPairs m0 b runs) 2 + sideCrossCount m0 (boxPairs m0 b runs) 3 =
        2 * (boxPairs m0 b runs).length := by
      have hfl_len : ((boxPairs m0 b runs).flatMap fun p => [p.1, p.2]).length =
          2 * (boxPairs m0 b runs).length := by
        induction boxPairs m0 b runs with
        | nil => simp
        | cons _ _ ih => simp [ih]; omega
      have hps_pos : 0 < sidePortals m0 := by rw [sidePortals_eq]; omega
      set l := (boxPairs m0 b runs).flatMap fun p => [p.1, p.2]
      have hfl_lt : ∀ q ∈ l, q / sidePortals m0 < 4 := by
        intro q hq
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
        have hlt := hall_lt p hp
        have hqlt : q < totalPortals m0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
          rcases hqp with rfl | rfl
          · exact hlt.1
          · exact hlt.2
        exact Nat.div_lt_of_lt_mul (by rw [totalPortals_eq] at hqlt; omega)
      rw [sideCrossCount_eq]
      rw [← hfl_len]
      change (l.filter fun q => decide (q / sidePortals m0 = 0)).length +
          (l.filter fun q => decide (q / sidePortals m0 = 1)).length +
          (l.filter fun q => decide (q / sidePortals m0 = 2)).length +
          (l.filter fun q => decide (q / sidePortals m0 = 3)).length = l.length
      clear hfl_len
      revert hfl_lt
      induction l with
      | nil => intro _; simp
      | cons q qs ih =>
        intro hfl_lt
        have ih' := ih fun x hx => hfl_lt x (List.mem_cons_of_mem q hx)
        have hq4 : q / sidePortals m0 < 4 := hfl_lt q List.mem_cons_self
        have hfl (k : ℕ) :
            ((q :: qs).filter fun x => decide (x / sidePortals m0 = k)).length =
              (if decide (q / sidePortals m0 = k) then 1 else 0) +
                (qs.filter fun x => decide (x / sidePortals m0 = k)).length := by
          simp only [List.filter_cons]
          by_cases hc : decide (q / sidePortals m0 = k) = true <;> simp [hc, Nat.add_comm]
        have h1 : ∀ d < 4,
            (if decide (d = 0) then 1 else 0) + (if decide (d = 1) then 1 else 0) +
            (if decide (d = 2) then 1 else 0) + (if decide (d = 3) then 1 else 0) = 1 := by
          intro d hd
          match d with
          | 0 | 1 | 2 | 3 => decide
          | _ + 4 => omega
        have h1q := h1 (q / sidePortals m0) hq4
        rw [hfl 0, hfl 1, hfl 2, hfl 3, List.length_cons]
        omega
    have h0 := hside_le 0 (by omega)
    have h1 := hside_le 1 (by omega)
    have h2 := hside_le 2 (by omega)
    have h3 := hside_le 3 (by omega)
    omega
  rw [validPairs_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hlen_pos, hlen_le⟩, hall_lt⟩, fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact hside_le _ (by omega)

/-! ### `glueSkeleton` Block-to-Segment Bridge -/

theorem liftedWalls_length_le_sideCrossCount (m0 : ℕ) (isVert : Bool)
    (pairs : List (ℕ × ℕ)) :
    (liftedWalls m0 isVert true pairs).length ≤
      sideCrossCount m0 pairs (if isVert then 1 else 2) := by
  rw [liftedWalls_eq, sideCrossCount_eq]
  simp only [↓reduceIte, List.flatMap_map]
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.filter_append]
    have hone : ∀ q : ℕ,
        (match liftPortal1 m0 isVert q with | some (Sum.inl w) => [w] | _ => []).length ≤
        ([q].filter fun x => decide (x / sidePortals m0 = if isVert then 1 else 2)).length := by
      intro q
      rw [liftPortal1_eq]; dsimp only
      cases isVert <;> split_ifs <;> simp_all
    have h1 := hone p.1
    have h2 := hone p.2
    have hsplit : ([p.1, p.2].filter fun x =>
        decide (x / sidePortals m0 = if isVert then 1 else 2)).length =
        ([p.1].filter fun x => decide (x / sidePortals m0 = if isVert then 1 else 2)).length +
        ([p.2].filter fun x => decide (x / sidePortals m0 = if isVert then 1 else 2)).length := by
      rw [show [p.1, p.2] = [p.1] ++ [p.2] from rfl, List.filter_append, List.length_append]
    rw [hsplit]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) ih

/-- Classifies a child-crossing edge `t` as either a shared-wall edge (`isWallEdge b t = true`)
or an outer-boundary crossing of `b` (`boxCrosses b t.2 = true`). -/
private theorem child1_edge_wall_or_outer {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false) {t : ℕ × (GVert × GVert)}
    (hval : IsValidGridEdge (2 ^ h) t.2)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y t.2 →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x t.2 →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hc1 : boxCrosses b.child1 t.2 = true) :
    if isWallEdge b t then
      boxCrosses b.child2 t.2 = true ∧
      ∃ w, liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 t.2) = some (Sum.inl w) ∧
           liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 t.2) = some (Sum.inl w)
    else
      boxCrosses b t.2 = true ∧
      liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 t.2) =
        some (Sum.inr (boxPortalIdx m0 b t.2)) := by
  have h1_iff := DBox.contains_children_iff ha.1 hnot t.2.1.cell
  have h2_iff := DBox.contains_children_iff ha.1 hnot t.2.2.cell
  cases hw : isWallEdge b t with
  | true =>
    simp only [↓reduceIte]
    unfold isWallEdge at hw; simp only [Bool.and_eq_true] at hw
    have hc2 : boxCrosses b.child2 t.2 = true := by
      rw [boxCrosses_eq] at hc1 ⊢
      cases h1a : b.child1.contains t.2.1.cell <;> cases h1b : b.child1.contains t.2.2.cell <;>
        cases h2a : b.child2.contains t.2.1.cell <;> cases h2b : b.child2.contains t.2.2.cell <;>
        simp_all
    obtain ⟨w, _, hl1, hl2⟩ :=
      boxPortalIdx_lift_wall hm0 ha hnot hval hportV hportH hc1 hc2
    exact ⟨hc2, w, hl1, hl2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcb : boxCrosses b t.2 = true := by
      rw [isWallEdge_eq] at hw; rw [boxCrosses_eq] at hc1 ⊢
      cases h1a : b.child1.contains t.2.1.cell <;> cases h1b : b.child1.contains t.2.2.cell <;>
        cases hb1 : b.contains t.2.1.cell <;> cases hb2 : b.contains t.2.2.cell <;>
        simp_all
    exact ⟨hcb, boxPortalIdx_lift1_outer hm0 ha hnot hval hportV hportH hc1 hcb⟩

private theorem child2_edge_wall_or_outer {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false) {t : ℕ × (GVert × GVert)}
    (hval : IsValidGridEdge (2 ^ h) t.2)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y t.2 →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x t.2 →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hc2 : boxCrosses b.child2 t.2 = true) :
    if isWallEdge b t then
      boxCrosses b.child1 t.2 = true ∧
      ∃ w, liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 t.2) = some (Sum.inl w) ∧
           liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 t.2) = some (Sum.inl w)
    else
      boxCrosses b t.2 = true ∧
      liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 t.2) =
        some (Sum.inr (boxPortalIdx m0 b t.2)) := by
  have h1_iff := DBox.contains_children_iff ha.1 hnot t.2.1.cell
  have h2_iff := DBox.contains_children_iff ha.1 hnot t.2.2.cell
  cases hw : isWallEdge b t with
  | true =>
    simp only [↓reduceIte]
    unfold isWallEdge at hw; simp only [Bool.and_eq_true] at hw
    have hc1 : boxCrosses b.child1 t.2 = true := by
      rw [boxCrosses_eq] at hc2 ⊢
      cases h1a : b.child1.contains t.2.1.cell <;> cases h1b : b.child1.contains t.2.2.cell <;>
        cases h2a : b.child2.contains t.2.1.cell <;> cases h2b : b.child2.contains t.2.2.cell <;>
        simp_all
    obtain ⟨w, _, hl1, hl2⟩ :=
      boxPortalIdx_lift_wall hm0 ha hnot hval hportV hportH hc1 hc2
    exact ⟨hc1, w, hl1, hl2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcb : boxCrosses b t.2 = true := by
      rw [isWallEdge_eq] at hw; rw [boxCrosses_eq] at hc2 ⊢
      cases h2a : b.child2.contains t.2.1.cell <;> cases h2b : b.child2.contains t.2.2.cell <;>
        cases hb1 : b.contains t.2.1.cell <;> cases hb2 : b.contains t.2.2.cell <;>
        simp_all
    exact ⟨hcb, boxPortalIdx_lift2_outer hm0 ha hnot hval hportV hportH hc2 hcb⟩

/-- Helper relating `take`-prefix wall count in `glueSkeleton` to `idxOf` on the flattened wall-ID
list for a nodup list of oriented edge pairs. -/
private theorem prefix_wall_count_eq_idxOf (isW : ℕ × (GVert × GVert) → Bool)
    (lift : ℕ × (GVert × GVert) → Option (Sum ℕ ℕ))
    (hmatch : ∀ t, (match lift t with | some (Sum.inl _) => true | _ => false) = isW t)
    (oList : List ((ℕ × (GVert × GVert)) × (ℕ × (GVert × GVert))))
    (hnd : ((oList.flatMap fun ee => [ee.1, ee.2]).map Prod.fst).Nodup) :
    let wallEdges := (oList.flatMap fun ee => [ee.1, ee.2]).filter isW
    let wallIds := wallEdges.map Prod.fst
    let raw := oList.map fun ee => (lift ee.1, lift ee.2)
    wallIds.Nodup ∧
    (∀ i (hi : i < oList.length),
      let ee := oList[i]'hi
      let wPrev := ((raw.take i).flatMap fun x =>
        (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length
      let wInc := match lift ee.1 with | some (Sum.inl _) => 1 | _ => 0
      (isW ee.1 = true → wallIds.idxOf ee.1.1 = wPrev ∧
        wallEdges.getD wPrev (0, (GVert.leaf 0 0, GVert.leaf 0 0)) = ee.1) ∧
      (isW ee.2 = true → wallIds.idxOf ee.2.1 = wPrev + wInc ∧
        wallEdges.getD (wPrev + wInc) (0, (GVert.leaf 0 0, GVert.leaf 0 0)) = ee.2)) := by
  intro wallEdges wallIds raw
  have hnd_wall : wallIds.Nodup := by
    have hsub : wallIds.Sublist ((oList.flatMap fun ee => [ee.1, ee.2]).map Prod.fst) :=
      List.filter_sublist.map Prod.fst
    exact hnd.sublist hsub
  have hcnt : ∀ (l : List ((ℕ × (GVert × GVert)) × (ℕ × (GVert × GVert)))),
      ((l.map fun ee => (lift ee.1, lift ee.2)).flatMap fun x =>
        (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length =
      ((l.flatMap fun ee => [ee.1, ee.2]).filter isW).length := by
    intro l
    induction l with
    | nil => simp
    | cons ee rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.filter_append,
        List.filter_cons, List.filter_nil, ih]
      have h1 : (match lift ee.1 with | some (Sum.inl _) => [0] | _ => []).length =
          (if isW ee.1 then 1 else 0) := by
        have hm := hmatch ee.1
        cases hl : lift ee.1 with
        | none => rw [hl] at hm; simp [← hm]
        | some s => cases s <;> (rw [hl] at hm; simp [← hm])
      have h2 : (match lift ee.2 with | some (Sum.inl _) => [0] | _ => []).length =
          (if isW ee.2 then 1 else 0) := by
        have hm := hmatch ee.2
        cases hl : lift ee.2 with
        | none => rw [hl] at hm; simp [← hm]
        | some s => cases s <;> (rw [hl] at hm; simp [← hm])
      rw [h1, h2]
      split_ifs <;> simp
  refine ⟨hnd_wall, fun i hi => ?_⟩
  have htake : raw.take i = (oList.take i).map fun ee => (lift ee.1, lift ee.2) := by
    simp [raw, List.map_take]
  have hwPrev_eq : ((raw.take i).flatMap fun x =>
      (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length =
      (((oList.take i).flatMap fun ee => [ee.1, ee.2]).filter isW).length := by
    rw [htake]; exact hcnt (oList.take i)
  have hsplit : oList = oList.take i ++ [oList[i]'hi] ++ oList.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ (h := hi),
      List.take_append_drop]
  have hwe_split : wallEdges =
      (((oList.take i).flatMap fun ee => [ee.1, ee.2]).filter isW) ++
      ([oList[i]'hi].flatMap fun ee => [ee.1, ee.2]).filter isW ++
      (((oList.drop (i + 1)).flatMap fun ee => [ee.1, ee.2]).filter isW) := by
    dsimp only [wallEdges]
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.filter_append]
  set pre := ((oList.take i).flatMap fun ee => [ee.1, ee.2]).filter isW
  set suf := ((oList.drop (i + 1)).flatMap fun ee => [ee.1, ee.2]).filter isW
  set d0 : ℕ × (GVert × GVert) := (0, (GVert.leaf 0 0, GVert.leaf 0 0))
  constructor
  · intro hw1
    have hmid : ([oList[i]'hi].flatMap fun ee => [ee.1, ee.2]).filter isW =
        (oList[i]'hi).1 :: (if isW (oList[i]'hi).2 then [(oList[i]'hi).2] else []) := by
      cases hw2 : isW (oList[i]'hi).2 <;> simp [hw1, hw2]
    have hwe : wallEdges = pre ++ (oList[i]'hi).1 ::
        ((if isW (oList[i]'hi).2 then [(oList[i]'hi).2] else []) ++ suf) := by
      rw [hwe_split, hmid]; simp [List.append_assoc]
    have hlt : pre.length < wallEdges.length := by rw [hwe]; simp
    have hget_we : wallEdges[pre.length]'hlt = (oList[i]'hi).1 := by
      simp [hwe]
    have hget_id : wallIds[pre.length]'(by simpa [wallIds] using hlt) = (oList[i]'hi).1.1 := by
      simp [wallIds, hget_we]
    rw [hwPrev_eq]
    constructor
    · rw [← hget_id]
      exact List.Nodup.idxOf_getElem hnd_wall pre.length (by simpa [wallIds] using hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hget_we]
  · intro hw2
    have hwInc_eq : (match lift (oList[i]'hi).1 with | some (Sum.inl _) => 1 | _ => 0) =
        if isW (oList[i]'hi).1 then 1 else 0 := by
      have hm := hmatch (oList[i]'hi).1
      cases hl : lift (oList[i]'hi).1 with
      | none => rw [hl] at hm; simp [← hm]
      | some s => cases s <;> (rw [hl] at hm; simp [← hm])
    rw [hwPrev_eq, hwInc_eq]
    cases hw1 : isW (oList[i]'hi).1 with
    | false =>
      have hmid : ([oList[i]'hi].flatMap fun ee => [ee.1, ee.2]).filter isW =
          [(oList[i]'hi).2] := by
        simp [hw1, hw2]
      have hwe : wallEdges = pre ++ (oList[i]'hi).2 :: suf := by
        rw [hwe_split, hmid]; simp [List.append_assoc]
      have hlt : pre.length < wallEdges.length := by rw [hwe]; simp
      have hget_we : wallEdges[pre.length]'hlt = (oList[i]'hi).2 := by simp [hwe]
      have hget_id : wallIds[pre.length]'(by simpa [wallIds] using hlt) = (oList[i]'hi).2.1 := by
        simp [wallIds, hget_we]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · rw [← hget_id]
        exact List.Nodup.idxOf_getElem hnd_wall pre.length (by simpa [wallIds] using hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hget_we]
    | true =>
      have hmid : ([oList[i]'hi].flatMap fun ee => [ee.1, ee.2]).filter isW =
          [(oList[i]'hi).1, (oList[i]'hi).2] := by simp [hw1, hw2]
      have hwe : wallEdges = (pre ++ [(oList[i]'hi).1]) ++ (oList[i]'hi).2 :: suf := by
        rw [hwe_split, hmid]; simp [List.append_assoc]
      have hidx_eq : (pre ++ [(oList[i]'hi).1]).length = pre.length + 1 := by simp
      have hlt : pre.length + 1 < wallEdges.length := by rw [hwe]; simp
      have hget_we : wallEdges[pre.length + 1]'hlt = (oList[i]'hi).2 := by
        have hlt2 : pre.length + 1 <
            ((pre ++ [(oList[i]'hi).1]) ++ (oList[i]'hi).2 :: suf).length :=
          hwe ▸ hlt
        have hstep : ((pre ++ [(oList[i]'hi).1]) ++ (oList[i]'hi).2 :: suf)[pre.length + 1]'hlt2 =
            ((oList[i]'hi).2 :: suf)[pre.length + 1 -
              (pre ++ [(oList[i]'hi).1]).length]'(by
                rw [hidx_eq, Nat.sub_self]; exact Nat.zero_lt_succ _) :=
          List.getElem_append_right (by omega)
        have hrew : wallEdges[pre.length + 1]'hlt =
            ((pre ++ [(oList[i]'hi).1]) ++ (oList[i]'hi).2 :: suf)[pre.length + 1]'hlt2 := by
          simp only [hwe]
        rw [hrew, hstep]
        simp only [hidx_eq, Nat.sub_self, List.getElem_cons_zero]
      have hget_id :
          wallIds[pre.length + 1]'(by simpa [wallIds] using hlt) = (oList[i]'hi).2.1 := by
        simp [wallIds, hget_we]
      simp only [↓reduceIte]
      constructor
      · rw [← hget_id]
        exact List.Nodup.idxOf_getElem hnd_wall (pre.length + 1) (by simpa [wallIds] using hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hget_we]

/-- Master bridge from child runs (`runs1`, `runs2`) to `glueSkeleton m0 b.isVert pairs1 pairs2 π`:
produces the exact wall permutation `π`, the nodup wall-ID list `wallIds`, and segment assignments
`map1`, `map2` matching every run in `runs1` and `runs2` to its exact `GlueEnd × GlueEnd` segment
in `glueSkeleton`. -/
theorem glueSkeleton_block_bridge {h m0 rSide : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false)
    {es : List (ℕ × (GVert × GVert))} (hnd_ids : (es.map Prod.fst).Nodup)
    (hval_e : ∀ t ∈ es, IsValidGridEdge (2 ^ h) t.2)
    (hport_e : ∀ t ∈ es,
      (∀ u cy y, IsVBridgeAt u cy y t.2 →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ)) ∧
      (∀ cx v x, IsHBridgeAt cx v x t.2 →
        ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ))))
    {runs1 runs2 : List (BoxRun GVert)}
    (hc1_perm : (runs1.flatMap fun R => [R.inEdge, R.outEdge]).Perm
      (es.filter fun t => boxCrosses b.child1 t.2))
    (hc2_perm : (runs2.flatMap fun R => [R.inEdge, R.outEdge]).Perm
      (es.filter fun t => boxCrosses b.child2 t.2))
    (ha_le : (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length ≤ rSide) :
    let pairs1 := boxPairs m0 b.child1 runs1
    let pairs2 := boxPairs m0 b.child2 runs2
    ∃ (π : List ℕ) (wallIds : List ℕ)
      (map1 map2 : List (BoxRun GVert × (GlueEnd × GlueEnd))),
      (∀ p ∈ pairs1, (liftPortal1 m0 b.isVert p.1).isSome ∧ (liftPortal1 m0 b.isVert p.2).isSome) ∧
      (∀ p ∈ pairs2, (liftPortal2 m0 b.isVert p.1).isSome ∧ (liftPortal2 m0 b.isVert p.2).isSome) ∧
      (liftedWalls m0 b.isVert false pairs2).length =
        (liftedWalls m0 b.isVert true pairs1).length ∧
      (liftedWalls m0 b.isVert true pairs1).length ≤ rSide ∧
      π.Perm (List.range (liftedWalls m0 b.isVert true pairs1).length) ∧
      (∀ k < (liftedWalls m0 b.isVert true pairs1).length,
        (liftedWalls m0 b.isVert true pairs1).getD k 0 =
        (liftedWalls m0 b.isVert false pairs2).getD (π.getD k 0) 0) ∧
      wallIds.Nodup ∧
      wallIds.length = (liftedWalls m0 b.isVert true pairs1).length ∧
      wallIds.Perm ((es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t).map Prod.fst) ∧
      (map1.map Prod.fst).Perm runs1 ∧
      (map2.map Prod.fst).Perm runs2 ∧
      (map1.map Prod.snd ++ map2.map Prod.snd) = glueSkeleton m0 b.isVert pairs1 pairs2 π ∧
      (∀ Rg ∈ map1 ++ map2,
        ∃ gIn gOut : GlueEnd, undirEq Rg.2 (gIn, gOut) ∧
          (if isWallEdge b Rg.1.inEdge then gIn = (0, wallIds.idxOf Rg.1.inEdge.1)
           else 0 < gIn.1 ∧ gIn.2 = boxPortalIdx m0 b Rg.1.inEdge.2) ∧
          (if isWallEdge b Rg.1.outEdge then gOut = (0, wallIds.idxOf Rg.1.outEdge.1)
           else 0 < gOut.1 ∧ gOut.2 = boxPortalIdx m0 b Rg.1.outEdge.2)) := by
  intro pairs1 pairs2
  -- Align `runs1` and `runs2` to the sorted order of `pairs1` and `pairs2`
  have hp1_perm : (runs1.map fun R => canonPair (runPair m0 b.child1 R)).Perm pairs1 := by
    have := (sortPairs_perm (runs1.map (runPair m0 b.child1))).symm
    simpa [pairs1, boxPairs, List.map_map, Function.comp_def] using this
  have hp2_perm : (runs2.map fun R => canonPair (runPair m0 b.child2 R)).Perm pairs2 := by
    have := (sortPairs_perm (runs2.map (runPair m0 b.child2))).symm
    simpa [pairs2, boxPairs, List.map_map, Function.comp_def] using this
  obtain ⟨sRuns1, hs1_perm, hs1_map⟩ := exists_perm_map_eq hp1_perm
  obtain ⟨sRuns2, hs2_perm, hs2_map⟩ := exists_perm_map_eq hp2_perm
  set o1 := sRuns1.map (orientedRunEdges m0 b.child1)
  set o2 := sRuns2.map (orientedRunEdges m0 b.child2)
  have ho1_fl : (o1.flatMap fun ee => [ee.1, ee.2]).Perm
      (es.filter fun t => boxCrosses b.child1 t.2) := by
    have h1 : (o1.flatMap fun ee => [ee.1, ee.2]).Perm
        (sRuns1.flatMap fun R => [R.inEdge, R.outEdge]) := by
      dsimp only [o1]
      clear hs1_perm hs1_map
      induction sRuns1 with
      | nil => simp
      | cons R rs ih =>
        simp only [List.map_cons, List.flatMap_cons, orientedRunEdges]
        split_ifs
        · exact (ih.cons _).cons _
        · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
    exact h1.trans ((perm_flatMap_left hs1_perm _).trans hc1_perm)
  have ho2_fl : (o2.flatMap fun ee => [ee.1, ee.2]).Perm
      (es.filter fun t => boxCrosses b.child2 t.2) := by
    have h1 : (o2.flatMap fun ee => [ee.1, ee.2]).Perm
        (sRuns2.flatMap fun R => [R.inEdge, R.outEdge]) := by
      dsimp only [o2]
      clear hs2_perm hs2_map
      induction sRuns2 with
      | nil => simp
      | cons R rs ih =>
        simp only [List.map_cons, List.flatMap_cons, orientedRunEdges]
        split_ifs
        · exact (ih.cons _).cons _
        · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
    exact h1.trans ((perm_flatMap_left hs2_perm _).trans hc2_perm)
  have hnd_o1 : ((o1.flatMap fun ee => [ee.1, ee.2]).map Prod.fst).Nodup :=
    (ho1_fl.map Prod.fst).nodup_iff.mpr (hnd_ids.sublist (List.filter_sublist.map Prod.fst))
  have hnd_o2 : ((o2.flatMap fun ee => [ee.1, ee.2]).map Prod.fst).Nodup :=
    (ho2_fl.map Prod.fst).nodup_iff.mpr (hnd_ids.sublist (List.filter_sublist.map Prod.fst))
  -- Exact lifting match on `o1` and `o2`
  have ho1_mem : ∀ t ∈ o1.flatMap fun ee => [ee.1, ee.2], t ∈ es ∧ boxCrosses b.child1 t.2 = true :=
    fun t ht => List.mem_filter.mp (ho1_fl.mem_iff.mp ht)
  have ho2_mem : ∀ t ∈ o2.flatMap fun ee => [ee.1, ee.2], t ∈ es ∧ boxCrosses b.child2 t.2 = true :=
    fun t ht => List.mem_filter.mp (ho2_fl.mem_iff.mp ht)
  have hp1_eq : o1.map (fun ee =>
      (boxPortalIdx m0 b.child1 ee.1.2, boxPortalIdx m0 b.child1 ee.2.2)) =
      pairs1 := by
    rw [← hs1_map]; dsimp only [o1]; rw [List.map_map]
    refine List.map_congr_left fun R _ => ?_
    by_cases hle : boxPortalIdx m0 b.child1 R.inEdge.2 ≤ boxPortalIdx m0 b.child1 R.outEdge.2 <;>
      simp [orientedRunEdges, canonPair_eq, runPair, hle]
  have hp2_eq : o2.map (fun ee =>
      (boxPortalIdx m0 b.child2 ee.1.2, boxPortalIdx m0 b.child2 ee.2.2)) =
      pairs2 := by
    rw [← hs2_map]; dsimp only [o2]; rw [List.map_map]
    refine List.map_congr_left fun R _ => ?_
    by_cases hle : boxPortalIdx m0 b.child2 R.inEdge.2 ≤ boxPortalIdx m0 b.child2 R.outEdge.2 <;>
      simp [orientedRunEdges, canonPair_eq, runPair, hle]
  let lift1 : ℕ × (GVert × GVert) → Option (Sum ℕ ℕ) :=
    fun t => liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 t.2)
  let lift2 : ℕ × (GVert × GVert) → Option (Sum ℕ ℕ) :=
    fun t => liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 t.2)
  have hcl1 : ∀ t ∈ o1.flatMap fun ee => [ee.1, ee.2],
      if isWallEdge b t then
        boxCrosses b.child2 t.2 = true ∧
        ∃ w, lift1 t = some (Sum.inl w) ∧ lift2 t = some (Sum.inl w)
      else
        boxCrosses b t.2 = true ∧ lift1 t = some (Sum.inr (boxPortalIdx m0 b t.2)) := by
    intro t ht
    obtain ⟨htes, htc1⟩ := ho1_mem t ht
    exact child1_edge_wall_or_outer hm0 ha hnot (hval_e t htes)
      (hport_e t htes).1 (hport_e t htes).2 htc1
  have hcl2 : ∀ t ∈ o2.flatMap fun ee => [ee.1, ee.2],
      if isWallEdge b t then
        boxCrosses b.child1 t.2 = true ∧
        ∃ w, lift1 t = some (Sum.inl w) ∧ lift2 t = some (Sum.inl w)
      else
        boxCrosses b t.2 = true ∧ lift2 t = some (Sum.inr (boxPortalIdx m0 b t.2)) := by
    intro t ht
    obtain ⟨htes, htc2⟩ := ho2_mem t ht
    exact child2_edge_wall_or_outer hm0 ha hnot (hval_e t htes)
      (hport_e t htes).1 (hport_e t htes).2 htc2
  -- Define totalized `lift1'` / `lift2'` agreeing on `o1` / `o2` and matching `isWallEdge b`
  let lift1' : ℕ × (GVert × GVert) → Option (Sum ℕ ℕ) := fun t =>
    if isWallEdge b t then
      match lift1 t with | some (Sum.inl w) => some (Sum.inl w) | _ => some (Sum.inl 0)
    else
      match lift1 t with | some (Sum.inr p) => some (Sum.inr p) | _ => some (Sum.inr 0)
  let lift2' : ℕ × (GVert × GVert) → Option (Sum ℕ ℕ) := fun t =>
    if isWallEdge b t then
      match lift2 t with | some (Sum.inl w) => some (Sum.inl w) | _ => some (Sum.inl 0)
    else
      match lift2 t with | some (Sum.inr p) => some (Sum.inr p) | _ => some (Sum.inr 0)
  have hl1_eq : ∀ t ∈ o1.flatMap fun ee => [ee.1, ee.2], lift1' t = lift1 t := by
    intro t ht; have h := hcl1 t ht; dsimp only [lift1']
    split_ifs with hw
    · simp only [hw, ↓reduceIte] at h; obtain ⟨_, w, hw1, _⟩ := h; simp [hw1]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; simp [h.2]
  have hl2_eq : ∀ t ∈ o2.flatMap fun ee => [ee.1, ee.2], lift2' t = lift2 t := by
    intro t ht; have h := hcl2 t ht; dsimp only [lift2']
    split_ifs with hw
    · simp only [hw, ↓reduceIte] at h; obtain ⟨_, w, _, hw2⟩ := h; simp [hw2]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; simp [h.2]
  have hmatch1 : ∀ t,
      (match lift1' t with | some (Sum.inl _) => true | _ => false) = isWallEdge b t := by
    intro t; dsimp only [lift1']; cases hw : isWallEdge b t
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases lift1 t with
      | none => rfl | some s => cases s <;> rfl
    · simp only [↓reduceIte]; cases lift1 t with
      | none => rfl | some s => cases s <;> rfl
  have hmatch2 : ∀ t,
      (match lift2' t with | some (Sum.inl _) => true | _ => false) = isWallEdge b t := by
    intro t; dsimp only [lift2']; cases hw : isWallEdge b t
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases lift2 t with
      | none => rfl | some s => cases s <;> rfl
    · simp only [↓reduceIte]; cases lift2 t with
      | none => rfl | some s => cases s <;> rfl
  have hraw1_eq : pairs1.map (fun p => (liftPortal1 m0 b.isVert p.1, liftPortal1 m0 b.isVert p.2)) =
      o1.map fun ee => (lift1' ee.1, lift1' ee.2) := by
    rw [← hp1_eq, List.map_map]
    refine List.map_congr_left fun ee hee => ?_
    have h1 := hl1_eq ee.1 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    have h2 := hl1_eq ee.2 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    simp only [Function.comp_apply, h1, h2, lift1]
  have hraw2_eq : pairs2.map (fun p => (liftPortal2 m0 b.isVert p.1, liftPortal2 m0 b.isVert p.2)) =
      o2.map fun ee => (lift2' ee.1, lift2' ee.2) := by
    rw [← hp2_eq, List.map_map]
    refine List.map_congr_left fun ee hee => ?_
    have h1 := hl2_eq ee.1 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    have h2 := hl2_eq ee.2 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    simp only [Function.comp_apply, h1, h2, lift2]
  -- `hsome1` and `hsome2`
  have hsome1 : ∀ p ∈ pairs1, (liftPortal1 m0 b.isVert p.1).isSome ∧
      (liftPortal1 m0 b.isVert p.2).isSome := by
    intro p hp; rw [← hp1_eq, List.mem_map] at hp
    obtain ⟨ee, hee, rfl⟩ := hp
    have h1 := hcl1 ee.1 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    have h2 := hcl1 ee.2 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    constructor
    · split_ifs at h1 with hw
      · obtain ⟨_, w, hw1, _⟩ := h1; dsimp only [lift1] at hw1; simp [hw1]
      · have h12 := h1.2; dsimp only [lift1] at h12; simp [h12]
    · split_ifs at h2 with hw
      · obtain ⟨_, w, hw1, _⟩ := h2; dsimp only [lift1] at hw1; simp [hw1]
      · have h22 := h2.2; dsimp only [lift1] at h22; simp [h22]
  have hsome2 : ∀ p ∈ pairs2, (liftPortal2 m0 b.isVert p.1).isSome ∧
      (liftPortal2 m0 b.isVert p.2).isSome := by
    intro p hp; rw [← hp2_eq, List.mem_map] at hp
    obtain ⟨ee, hee, rfl⟩ := hp
    have h1 := hcl2 ee.1 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    have h2 := hcl2 ee.2 (List.mem_flatMap.mpr ⟨ee, hee, by simp⟩)
    constructor
    · split_ifs at h1 with hw
      · obtain ⟨_, w, _, hw2⟩ := h1; dsimp only [lift2] at hw2; simp [hw2]
      · have h12 := h1.2; dsimp only [lift2] at h12; simp [h12]
    · split_ifs at h2 with hw
      · obtain ⟨_, w, _, hw2⟩ := h2; dsimp only [lift2] at hw2; simp [hw2]
      · have h22 := h2.2; dsimp only [lift2] at h22; simp [h22]
  -- Wall edge lists `wallEdges1` and `wallEdges2` are permutations of each other!
  set wallEdges1 := (o1.flatMap fun ee => [ee.1, ee.2]).filter (isWallEdge b)
  set wallEdges2 := (o2.flatMap fun ee => [ee.1, ee.2]).filter (isWallEdge b)
  set wallIds1 := wallEdges1.map Prod.fst
  set wallIds2 := wallEdges2.map Prod.fst
  have hwe_perm : wallEdges1.Perm wallEdges2 := by
    have h1 : wallEdges1.Perm (es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t) := by
      have h := ho1_fl.filter (isWallEdge b)
      rw [List.filter_filter] at h
      simpa [Bool.and_comm] using h
    have h2 : wallEdges2.Perm (es.filter fun t => boxCrosses b.child2 t.2 && isWallEdge b t) := by
      have h := ho2_fl.filter (isWallEdge b)
      rw [List.filter_filter] at h
      simpa [Bool.and_comm] using h
    have heq_f : (es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t) =
        (es.filter fun t => boxCrosses b.child2 t.2 && isWallEdge b t) := by
      refine List.filter_congr fun t _ => ?_
      obtain ⟨h1_iff, h1_disj⟩ := DBox.contains_children_iff ha.1 hnot t.2.1.cell
      obtain ⟨h2_iff, h2_disj⟩ := DBox.contains_children_iff ha.1 hnot t.2.2.cell
      cases hw : isWallEdge b t with
      | false => simp
      | true =>
        simp only [Bool.and_true]
        unfold isWallEdge at hw; simp only [Bool.and_eq_true] at hw
        have h21 : b.child2.contains t.2.1.cell = !b.child1.contains t.2.1.cell := by
          cases hc : b.child1.contains t.2.1.cell
          · cases hc2 : b.child2.contains t.2.1.cell
            · have := h1_iff.mp hw.1; simp [hc, hc2] at this
            · rfl
          · cases hc2 : b.child2.contains t.2.1.cell
            · rfl
            · exfalso; exact h1_disj ⟨hc, hc2⟩
        have h22 : b.child2.contains t.2.2.cell = !b.child1.contains t.2.2.cell := by
          cases hc : b.child1.contains t.2.2.cell
          · cases hc2 : b.child2.contains t.2.2.cell
            · have := h2_iff.mp hw.2; simp [hc, hc2] at this
            · rfl
          · cases hc2 : b.child2.contains t.2.2.cell
            · rfl
            · exfalso; exact h2_disj ⟨hc, hc2⟩
        rw [boxCrosses_eq, boxCrosses_eq]
        rw [h21, h22]
        cases b.child1.contains t.2.1.cell <;> cases b.child1.contains t.2.2.cell <;> rfl
    exact h1.trans (heq_f ▸ h2.symm)
  obtain ⟨hnd_w1, hpref1⟩ := prefix_wall_count_eq_idxOf (isWallEdge b) lift1' hmatch1 o1 hnd_o1
  obtain ⟨hnd_w2, hpref2⟩ := prefix_wall_count_eq_idxOf (isWallEdge b) lift2' hmatch2 o2 hnd_o2
  obtain ⟨hπ_perm, hπ_get, hπ_inv⟩ := perm_idxOf_map hnd_w1 hnd_w2 (hwe_perm.map Prod.fst)
  set π := wallIds1.map fun x => wallIds2.idxOf x
  -- Relate `liftedWalls` directly to `wallEdges1` and `wallEdges2`
  have hlw1_eq : liftedWalls m0 b.isVert true pairs1 =
      wallEdges1.map fun t => match lift1 t with | some (Sum.inl w) => w | _ => 0 := by
    rw [liftedWalls_eq]
    simp only [↓reduceIte, hraw1_eq]
    have hgen : ∀ (l : List ((ℕ × (GVert × GVert)) × (ℕ × (GVert × GVert)))),
        (∀ t ∈ l.flatMap fun ee => [ee.1, ee.2], lift1' t = lift1 t) →
        ((l.map fun ee => (lift1' ee.1, lift1' ee.2)).flatMap fun e =>
          (match e.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.2 with | some (Sum.inl w) => [w] | _ => [])) =
        ((l.flatMap fun ee => [ee.1, ee.2]).filter (isWallEdge b)).map fun t =>
          match lift1 t with | some (Sum.inl w) => w | _ => 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons ee rest ih =>
        have h1 := hl ee.1 (by simp)
        have h2 := hl ee.2 (by simp)
        have hm1 := hmatch1 ee.1; have hm2 := hmatch1 ee.2
        rw [h1] at hm1; rw [h2] at hm2
        simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.filter_cons,
          List.filter_nil, List.map_append, ih (fun t ht => hl t (by simp [ht])), h1, h2]
        cases hl1 : lift1 ee.1 with
        | none =>
          rw [hl1] at hm1
          cases hl2 : lift1 ee.2 with
          | none => rw [hl2] at hm2; simp [← hm1, ← hm2]
          | some s2 => rw [hl2] at hm2; cases s2 <;> simp [← hm1, ← hm2, hl2]
        | some s1 =>
          rw [hl1] at hm1
          cases s1 <;> (cases hl2 : lift1 ee.2 with
            | none => rw [hl2] at hm2; simp [← hm1, ← hm2, hl1]
            | some s2 => rw [hl2] at hm2; cases s2 <;> simp [← hm1, ← hm2, hl1, hl2])
    exact hgen o1 hl1_eq
  have hlw2_eq : liftedWalls m0 b.isVert false pairs2 =
      wallEdges2.map fun t => match lift2 t with | some (Sum.inl w) => w | _ => 0 := by
    rw [liftedWalls_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, hraw2_eq]
    have hgen : ∀ (l : List ((ℕ × (GVert × GVert)) × (ℕ × (GVert × GVert)))),
        (∀ t ∈ l.flatMap fun ee => [ee.1, ee.2], lift2' t = lift2 t) →
        ((l.map fun ee => (lift2' ee.1, lift2' ee.2)).flatMap fun e =>
          (match e.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.2 with | some (Sum.inl w) => [w] | _ => [])) =
        ((l.flatMap fun ee => [ee.1, ee.2]).filter (isWallEdge b)).map fun t =>
          match lift2 t with | some (Sum.inl w) => w | _ => 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons ee rest ih =>
        have h1 := hl ee.1 (by simp)
        have h2 := hl ee.2 (by simp)
        have hm1 := hmatch2 ee.1; have hm2 := hmatch2 ee.2
        rw [h1] at hm1; rw [h2] at hm2
        simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.filter_cons,
          List.filter_nil, List.map_append, ih (fun t ht => hl t (by simp [ht])), h1, h2]
        cases hl1 : lift2 ee.1 with
        | none =>
          rw [hl1] at hm1
          cases hl2 : lift2 ee.2 with
          | none => rw [hl2] at hm2; simp [← hm1, ← hm2]
          | some s2 => rw [hl2] at hm2; cases s2 <;> simp [← hm1, ← hm2, hl2]
        | some s1 =>
          rw [hl1] at hm1
          cases s1 <;> (cases hl2 : lift2 ee.2 with
            | none => rw [hl2] at hm2; simp [← hm1, ← hm2, hl1]
            | some s2 => rw [hl2] at hm2; cases s2 <;> simp [← hm1, ← hm2, hl1, hl2])
    exact hgen o2 hl2_eq
  have hlen_w1 : wallIds1.length = (liftedWalls m0 b.isVert true pairs1).length := by
    rw [hlw1_eq]; simp [wallIds1]
  have hlen_w2 : (liftedWalls m0 b.isVert false pairs2).length =
      (liftedWalls m0 b.isVert true pairs1).length := by
    rw [hlw1_eq, hlw2_eq]; simp [hwe_perm.length_eq]
  have hπ_wall : ∀ k < (liftedWalls m0 b.isVert true pairs1).length,
      (liftedWalls m0 b.isVert true pairs1).getD k 0 =
      (liftedWalls m0 b.isVert false pairs2).getD (π.getD k 0) 0 := by
    intro k hk
    have hk1 : k < wallEdges1.length := by rw [hlw1_eq, List.length_map] at hk; exact hk
    have hkπ : π.getD k 0 < wallEdges2.length := by
      have hk1' : k < wallIds1.length := by simpa [wallIds1] using hk1
      have hmem : π.getD k 0 ∈ π := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [π] using hk1'),
          Option.getD_some]
        exact List.getElem_mem _
      have hlt := List.mem_range.mp (hπ_perm.mem_iff.mp hmem)
      rw [← hwe_perm.length_eq]; simpa [wallIds1] using hlt
    have hid_eq : (wallEdges2[π.getD k 0]'hkπ).1 = (wallEdges1[k]'hk1).1 := by
      have hg := hπ_get k (by simpa [wallIds1] using hk1)
      conv_lhs at hg =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [wallIds2] using hkπ),
          Option.getD_some]
      conv_rhs at hg =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [wallIds1] using hk1),
          Option.getD_some]
      simpa [wallIds1, wallIds2] using hg
    -- Since both edges are in `es` and `es.map Prod.fst` is `Nodup`, the edges are equal.
    have hmem1_es : wallEdges1[k]'hk1 ∈ es :=
      (ho1_mem _ (List.mem_filter.mp (List.getElem_mem hk1)).1).1
    have hmem2_es : wallEdges2[π.getD k 0]'hkπ ∈ es :=
      (ho2_mem _ (List.mem_filter.mp (List.getElem_mem hkπ)).1).1
    have hedge_eq : wallEdges2[π.getD k 0]'hkπ = wallEdges1[k]'hk1 := by
      have huniq : ∀ (L : List (ℕ × (GVert × GVert))), (L.map Prod.fst).Nodup →
          ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x = y := by
        intro L
        induction L with
        | nil => intro _ x hx; simp at hx
        | cons a as ih =>
          intro hndL x hx y hy hxy
          rw [List.map_cons, List.nodup_cons] at hndL
          rcases List.mem_cons.mp hx with rfl | hx' <;>
            rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exfalso; exact hndL.1 (hxy ▸ List.mem_map_of_mem hy')
          · exfalso; exact hndL.1 (hxy.symm ▸ List.mem_map_of_mem hx')
          · exact ih hndL.2 x hx' y hy' hxy
      exact huniq es hnd_ids _ hmem2_es _ hmem1_es hid_eq
    have hw_cl := hcl1 (wallEdges1[k]'hk1) (List.mem_filter.mp (List.getElem_mem hk1)).1
    have hw_is : isWallEdge b (wallEdges1[k]'hk1) = true :=
      (List.mem_filter.mp (List.getElem_mem hk1)).2
    simp only [hw_is, ↓reduceIte] at hw_cl
    obtain ⟨_, w, hw1, hw2⟩ := hw_cl
    rw [hlw1_eq, hlw2_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hk1),
      List.getElem?_eq_getElem (by simpa using hkπ), Option.getD_some, Option.getD_some,
      List.getElem_map, List.getElem_map, hedge_eq, hw1, hw2]
  -- Construct `map1` and `map2` by zipping `sRuns1`/`sRuns2` with `segs1`/`segs2` of `glueSkeleton`
  set raw1 := pairs1.map fun p => (liftPortal1 m0 b.isVert p.1, liftPortal1 m0 b.isVert p.2)
  set raw2 := pairs2.map fun p => (liftPortal2 m0 b.isVert p.1, liftPortal2 m0 b.isVert p.2)
  set segs1 := raw1.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw1.take i).flatMap fun x =>
      (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1 with
      | some (Sum.inl _) => (0, 0 + wPrev)
      | some (Sum.inr pP) => (1 + 0 + 2 * i, pP) | none => (0, 0)
    let wInc := match e.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.2 with
      | some (Sum.inl _) => (0, 0 + wPrev + wInc)
      | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP) | none => (0, 0)
    (e1, e2)
  set oOff2 := 2 * raw1.length
  set segs2 := raw2.zipIdx.map fun pe =>
    let i := pe.2; let e := pe.1
    let wPrev := ((raw2.take i).flatMap fun x =>
      (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1 with
      | some (Sum.inl _) => (0, π.idxOf wPrev)
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP) | none => (0, 0)
    let wInc := match e.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.2 with
      | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP) | none => (0, 0)
    (e1, e2)
  have hlen_s1 : sRuns1.length = segs1.length := by
    have : pairs1.length = sRuns1.length := by rw [← hs1_map, List.length_map]
    simp [segs1, raw1, this]
  have hlen_s2 : sRuns2.length = segs2.length := by
    have : pairs2.length = sRuns2.length := by rw [← hs2_map, List.length_map]
    simp [segs2, raw2, this]
  refine ⟨π, wallIds1, sRuns1.zip segs1, sRuns2.zip segs2, hsome1, hsome2, hlen_w2, ha_le,
    hlen_w1 ▸ hπ_perm, hπ_wall, hnd_w1, hlen_w1, ?_, ?_, ?_, ?_, ?_⟩
  · have hwe1_mem : wallEdges1.Perm
        (es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t) := by
      have h := ho1_fl.filter (isWallEdge b)
      rw [List.filter_filter] at h
      simpa [Bool.and_comm] using h
    exact hwe1_mem.map Prod.fst
  · rw [List.map_fst_zip (by omega)]; exact hs1_perm
  · rw [List.map_fst_zip (by omega)]; exact hs2_perm
  · rw [List.map_snd_zip (by omega), List.map_snd_zip (by omega)]; rfl
  · intro Rg hRg
    rcases List.mem_append.mp hRg with h1 | h2
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h1
      have hi1 : i < sRuns1.length := by simp at hi; omega
      have hio1 : i < o1.length := by simpa [o1] using hi1
      have hir1 : i < raw1.length := by simpa [raw1, ← hs1_map] using hi1
      have hRg_eq : Rg = (sRuns1[i]'hi1, segs1[i]'(hlen_s1 ▸ hi1)) := by
        rw [← hget, List.getElem_zip]
      rw [hRg_eq]
      dsimp only
      set R := sRuns1[i]'hi1
      set ee := o1[i]'hio1
      have hee_eq : ee = orientedRunEdges m0 b.child1 R := by simp [ee, o1, R]
      have hraw_i : raw1[i]'hir1 = (lift1' ee.1, lift1' ee.2) := by
        have h := congrArg (fun l => l[i]?) hraw1_eq
        change raw1[i]? = (o1.map fun ee => (lift1' ee.1, lift1' ee.2))[i]? at h
        rw [List.getElem?_eq_getElem hir1, List.getElem?_eq_getElem (by simpa using hio1)] at h
        simpa [List.getElem_map] using Option.some.inj h
      have hcl_e1 := hcl1 ee.1 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio1, by simp⟩)
      have hcl_e2 := hcl1 ee.2 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio1, by simp⟩)
      have hl_e1 := hl1_eq ee.1 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio1, by simp⟩)
      have hl_e2 := hl1_eq ee.2 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio1, by simp⟩)
      have hp_i := hpref1 i hio1
      have hseg_eq : segs1[i]'(hlen_s1 ▸ hi1) =
          (match lift1' ee.1 with
            | some (Sum.inl _) => (0, ((raw1.take i).flatMap fun x =>
                (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
                (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length)
            | some (Sum.inr pP) => (1 + 2 * i, pP) | none => (0, 0),
           match lift1' ee.2 with
            | some (Sum.inl _) => (0, ((raw1.take i).flatMap fun x =>
                (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
                (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length +
                match lift1' ee.1 with | some (Sum.inl _) => 1 | _ => 0)
            | some (Sum.inr pP) => (1 + 2 * i + 1, pP) | none => (0, 0)) := by
        simp only [segs1, List.getElem_map, List.getElem_zipIdx, zero_add, add_zero, hraw_i]
      have hspec_e1 :
          if isWallEdge b ee.1 then (segs1[i]'(hlen_s1 ▸ hi1)).1 = (0, wallIds1.idxOf ee.1.1)
          else 0 < (segs1[i]'(hlen_s1 ▸ hi1)).1.1 ∧
            (segs1[i]'(hlen_s1 ▸ hi1)).1.2 = boxPortalIdx m0 b ee.1.2 := by
        rw [hseg_eq]; dsimp only
        cases hw : isWallEdge b ee.1 with
        | true =>
          simp only [hw, ↓reduceIte] at hcl_e1 ⊢
          obtain ⟨_, w, hw1, _⟩ := hcl_e1
          rw [hl_e1, hw1]
          have hidx := (hp_i.1 hw).1
          rw [hraw1_eq]; exact congrArg (0, ·) hidx.symm
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcl_e1 ⊢
          simp only [hl_e1, hcl_e1.2, and_true]; omega
      have hspec_e2 :
          if isWallEdge b ee.2 then (segs1[i]'(hlen_s1 ▸ hi1)).2 = (0, wallIds1.idxOf ee.2.1)
          else 0 < (segs1[i]'(hlen_s1 ▸ hi1)).2.1 ∧
            (segs1[i]'(hlen_s1 ▸ hi1)).2.2 = boxPortalIdx m0 b ee.2.2 := by
        rw [hseg_eq]; dsimp only
        cases hw : isWallEdge b ee.2 with
        | true =>
          simp only [hw, ↓reduceIte] at hcl_e2 ⊢
          obtain ⟨_, w, hw1, _⟩ := hcl_e2
          rw [hl_e2, hw1]
          have hidx := (hp_i.2 hw).1
          rw [hraw1_eq]; exact congrArg (0, ·) hidx.symm
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcl_e2 ⊢
          simp only [hl_e2, hcl_e2.2, and_true]; omega
      unfold orientedRunEdges at hee_eq
      split_ifs at hee_eq
      · have h1 : ee.1 = R.inEdge := congrArg Prod.fst hee_eq
        have h2 : ee.2 = R.outEdge := congrArg Prod.snd hee_eq
        rw [h1] at hspec_e1; rw [h2] at hspec_e2
        exact ⟨(segs1[i]'(hlen_s1 ▸ hi1)).1, (segs1[i]'(hlen_s1 ▸ hi1)).2,
          Or.inl rfl, hspec_e1, hspec_e2⟩
      · have h1 : ee.1 = R.outEdge := congrArg Prod.fst hee_eq
        have h2 : ee.2 = R.inEdge := congrArg Prod.snd hee_eq
        rw [h1] at hspec_e1; rw [h2] at hspec_e2
        exact ⟨(segs1[i]'(hlen_s1 ▸ hi1)).2, (segs1[i]'(hlen_s1 ▸ hi1)).1,
          Or.inr rfl, hspec_e2, hspec_e1⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h2
      have hi2 : i < sRuns2.length := by simp at hi; omega
      have hio2 : i < o2.length := by simpa [o2] using hi2
      have hir2 : i < raw2.length := by simpa [raw2, ← hs2_map] using hi2
      have hRg_eq : Rg = (sRuns2[i]'hi2, segs2[i]'(hlen_s2 ▸ hi2)) := by
        rw [← hget, List.getElem_zip]
      rw [hRg_eq]
      dsimp only
      set R := sRuns2[i]'hi2
      set ee := o2[i]'hio2
      have hee_eq : ee = orientedRunEdges m0 b.child2 R := by simp [ee, o2, R]
      have hraw_i : raw2[i]'hir2 = (lift2' ee.1, lift2' ee.2) := by
        have h := congrArg (fun l => l[i]?) hraw2_eq
        change raw2[i]? = (o2.map fun ee => (lift2' ee.1, lift2' ee.2))[i]? at h
        rw [List.getElem?_eq_getElem hir2, List.getElem?_eq_getElem (by simpa using hio2)] at h
        simpa [List.getElem_map] using Option.some.inj h
      have hcl_e1 := hcl2 ee.1 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩)
      have hcl_e2 := hcl2 ee.2 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩)
      have hl_e1 := hl2_eq ee.1 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩)
      have hl_e2 := hl2_eq ee.2 (List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩)
      have hp_i := hpref2 i hio2
      have hseg_eq : segs2[i]'(hlen_s2 ▸ hi2) =
          (match lift2' ee.1 with
            | some (Sum.inl _) => (0, π.idxOf ((raw2.take i).flatMap fun x =>
                (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
                (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length)
            | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP) | none => (0, 0),
           match lift2' ee.2 with
            | some (Sum.inl _) => (0, π.idxOf (((raw2.take i).flatMap fun x =>
                (match x.1 with | some (Sum.inl _) => [0] | _ => []) ++
                (match x.2 with | some (Sum.inl _) => [0] | _ => [])).length +
                match lift2' ee.1 with | some (Sum.inl _) => 1 | _ => 0))
            | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP) | none => (0, 0)) := by
        simp only [segs2, List.getElem_map, List.getElem_zipIdx, zero_add, hraw_i]
      have hspec_e1 :
          if isWallEdge b ee.1 then (segs2[i]'(hlen_s2 ▸ hi2)).1 = (0, wallIds1.idxOf ee.1.1)
          else 0 < (segs2[i]'(hlen_s2 ▸ hi2)).1.1 ∧
            (segs2[i]'(hlen_s2 ▸ hi2)).1.2 = boxPortalIdx m0 b ee.1.2 := by
        rw [hseg_eq]; dsimp only
        cases hw : isWallEdge b ee.1 with
        | true =>
          simp only [hw, ↓reduceIte] at hcl_e1 ⊢
          obtain ⟨_, w, _, hw2⟩ := hcl_e1
          rw [hl_e1, hw2]
          have hidx := (hp_i.1 hw).1
          have hmem_w1 : ee.1.1 ∈ wallIds1 :=
            (hwe_perm.map Prod.fst).symm.mem_iff.mp
              (List.mem_map_of_mem (List.mem_filter.mpr
                ⟨List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩, hw⟩))
          rw [hraw2_eq, ← hidx, hπ_inv ee.1.1 hmem_w1]
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcl_e1 ⊢
          simp only [hl_e1, hcl_e1.2, and_true]; omega
      have hspec_e2 :
          if isWallEdge b ee.2 then (segs2[i]'(hlen_s2 ▸ hi2)).2 = (0, wallIds1.idxOf ee.2.1)
          else 0 < (segs2[i]'(hlen_s2 ▸ hi2)).2.1 ∧
            (segs2[i]'(hlen_s2 ▸ hi2)).2.2 = boxPortalIdx m0 b ee.2.2 := by
        rw [hseg_eq]; dsimp only
        cases hw : isWallEdge b ee.2 with
        | true =>
          simp only [hw, ↓reduceIte] at hcl_e2 ⊢
          obtain ⟨_, w, _, hw2⟩ := hcl_e2
          rw [hl_e2, hw2]
          have hidx := (hp_i.2 hw).1
          have hmem_w1 : ee.2.1 ∈ wallIds1 :=
            (hwe_perm.map Prod.fst).symm.mem_iff.mp
              (List.mem_map_of_mem (List.mem_filter.mpr
                ⟨List.mem_flatMap.mpr ⟨ee, List.getElem_mem hio2, by simp⟩, hw⟩))
          rw [hraw2_eq, ← hidx, hπ_inv ee.2.1 hmem_w1]
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcl_e2 ⊢
          simp only [hl_e2, hcl_e2.2, and_true]; omega
      unfold orientedRunEdges at hee_eq
      split_ifs at hee_eq
      · have h1 : ee.1 = R.inEdge := congrArg Prod.fst hee_eq
        have h2 : ee.2 = R.outEdge := congrArg Prod.snd hee_eq
        rw [h1] at hspec_e1; rw [h2] at hspec_e2
        exact ⟨(segs2[i]'(hlen_s2 ▸ hi2)).1, (segs2[i]'(hlen_s2 ▸ hi2)).2,
          Or.inl rfl, hspec_e1, hspec_e2⟩
      · have h1 : ee.1 = R.outEdge := congrArg Prod.fst hee_eq
        have h2 : ee.2 = R.inEdge := congrArg Prod.snd hee_eq
        rw [h1] at hspec_e1; rw [h2] at hspec_e2
        exact ⟨(segs2[i]'(hlen_s2 ▸ hi2)).2, (segs2[i]'(hlen_s2 ▸ hi2)).1,
          Or.inr rfl, hspec_e2, hspec_e1⟩

/-! ### Converting Alternating Block Lists into `IsChain` / `IsPathDecomp` / `IsCycleDecomp` -/

/-- Builds an `IsChain` directly from a nonempty list of alternating blocks paired with their
`glueSkeleton` segments. -/
theorem altBlocks_to_isChain {b : DBox} {wallIds : List ℕ} {m0 : ℕ} :
    ∀ (bl : List ((Bool × BoxRun GVert) × (GlueEnd × GlueEnd)))
      (hd : (Bool × BoxRun GVert) × (GlueEnd × GlueEnd))
      (tl : List ((Bool × BoxRun GVert) × (GlueEnd × GlueEnd))),
      bl = hd :: tl →
      IsAltBlocks (fun v : GVert => b.child1.contains v.cell) (bl.map Prod.fst) →
      (∀ x ∈ bl,
        ∃ gIn gOut : GlueEnd, undirEq x.2 (gIn, gOut) ∧
          (if isWallEdge b x.1.2.inEdge then gIn = (0, wallIds.idxOf x.1.2.inEdge.1)
           else 0 < gIn.1 ∧ gIn.2 = boxPortalIdx m0 b x.1.2.inEdge.2) ∧
          (if isWallEdge b x.1.2.outEdge then gOut = (0, wallIds.idxOf x.1.2.outEdge.1)
           else 0 < gOut.1 ∧ gOut.2 = boxPortalIdx m0 b x.1.2.outEdge.2)) →
      (∀ x ∈ tl, isWallEdge b x.1.2.inEdge = true) →
      ∃ u v : GlueEnd,
        (if isWallEdge b hd.1.2.inEdge then u = (0, wallIds.idxOf hd.1.2.inEdge.1)
         else 0 < u.1 ∧ u.2 = boxPortalIdx m0 b hd.1.2.inEdge.2) ∧
        (if isWallEdge b ((hd :: tl).getLast (List.cons_ne_nil _ _)).1.2.outEdge then
           v = (0, wallIds.idxOf ((hd :: tl).getLast (List.cons_ne_nil _ _)).1.2.outEdge.1)
         else 0 < v.1 ∧
           v.2 = boxPortalIdx m0 b ((hd :: tl).getLast (List.cons_ne_nil _ _)).1.2.outEdge.2) ∧
        IsChain u v (tl.map fun x => wallIds.idxOf x.1.2.inEdge.1) (bl.map Prod.snd) := by
  intro bl hd tl hbl
  subst hbl
  induction tl generalizing hd with
  | nil =>
    intro _ hspec _
    obtain ⟨gIn, gOut, hu, h1, h2⟩ := hspec hd List.mem_cons_self
    exact ⟨gIn, gOut, h1, h2, ⟨hd.2, rfl, hu⟩⟩
  | cons nxt rest ih =>
    intro halt hspec hwall_tl
    have halt_nxt : IsAltBlocks (fun v : GVert => b.child1.contains v.cell)
        ((nxt :: rest).map Prod.fst) := halt.2.2.2.2
    have hlink : hd.1.2.outEdge = nxt.1.2.inEdge := halt.2.1
    have hwnxt : isWallEdge b nxt.1.2.inEdge = true := hwall_tl nxt List.mem_cons_self
    have hwhd_out : isWallEdge b hd.1.2.outEdge = true := hlink ▸ hwnxt
    obtain ⟨gIn, gOut, hu, h1, h2⟩ := hspec hd List.mem_cons_self
    simp only [hwhd_out, ↓reduceIte] at h2
    obtain ⟨u', v', hu', hv', hch'⟩ :=
      ih nxt halt_nxt (fun x hx => hspec x (List.mem_cons_of_mem hd hx))
        (fun x hx => hwall_tl x (List.mem_cons_of_mem nxt hx))
    simp only [hwnxt, ↓reduceIte] at hu'
    rw [hlink] at h2
    refine ⟨gIn, v', h1, ?_, ?_⟩
    · simpa [List.getLast_cons (List.cons_ne_nil nxt rest)] using hv'
    · refine ⟨hd.2, (nxt :: rest).map Prod.snd, rfl, ?_, ?_⟩
      · rw [← h2]; exact hu
      · rw [← hu']; exact hch'

/-- Looks up each block `(isC1, R)` in `map1` or `map2` to pair it with its `glueSkeleton` segment,
preserving exact permutation correspondence with `map1 ++ map2`. -/
theorem pair_blocks_with_segments
    {blocks : List (Bool × BoxRun GVert)}
    {map1 map2 : List (BoxRun GVert × (GlueEnd × GlueEnd))}
    (h1 : (map1.map Prod.fst).Perm ((blocks.filter Prod.fst).map Prod.snd))
    (h2 : (map2.map Prod.fst).Perm ((blocks.filter fun b => !b.1).map Prod.snd)) :
    ∃ paired : List ((Bool × BoxRun GVert) × (GlueEnd × GlueEnd)),
      paired.map Prod.fst = blocks ∧
      (∀ x ∈ paired, (x.1.2, x.2) ∈ map1 ++ map2) ∧
      (paired.map Prod.snd).Perm (map1.map Prod.snd ++ map2.map Prod.snd) := by
  -- Use `exists_perm_map_eq` on `map1` and `map2` directly!
  obtain ⟨m1', hm1_perm, hm1_fst⟩ := exists_perm_map_eq h1
  obtain ⟨m2', hm2_perm, hm2_fst⟩ := exists_perm_map_eq h2
  -- Zip `blocks` by popping from `m1'` on `true` and `m2'` on `false`!
  suffices h : ∀ (bs : List (Bool × BoxRun GVert))
      (l1 l2 : List (BoxRun GVert × (GlueEnd × GlueEnd))),
      l1.map Prod.fst = (bs.filter Prod.fst).map Prod.snd →
      l2.map Prod.fst = (bs.filter fun b => !b.1).map Prod.snd →
      ∃ paired : List ((Bool × BoxRun GVert) × (GlueEnd × GlueEnd)),
        paired.map Prod.fst = bs ∧
        (∀ x ∈ paired, (x.1.2, x.2) ∈ l1 ++ l2) ∧
        (paired.map Prod.snd).Perm (l1.map Prod.snd ++ l2.map Prod.snd) by
    obtain ⟨paired, hfst, hmem, hps⟩ := h blocks m1' m2' hm1_fst hm2_fst
    refine ⟨paired, hfst, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp (hmem x hx) with ha | hb
      · exact List.mem_append_left _ (hm1_perm.mem_iff.mp ha)
      · exact List.mem_append_right _ (hm2_perm.mem_iff.mp hb)
    · exact hps.trans ((hm1_perm.map Prod.snd).append (hm2_perm.map Prod.snd))
  intro bs
  induction bs with
  | nil =>
    intro l1 l2 h1' h2'
    have hl1 : l1 = [] := (List.map_eq_nil_iff (f := Prod.fst)).mp (by simpa using h1')
    have hl2 : l2 = [] := (List.map_eq_nil_iff (f := Prod.fst)).mp (by simpa using h2')
    subst hl1; subst hl2; exact ⟨[], rfl, by simp, List.Perm.refl _⟩
  | cons b rest ih =>
    intro l1 l2 h1' h2'
    cases hb : b.1 with
    | true =>
      simp only [List.filter_cons, hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons] at h1' h2'
      cases l1 with
      | nil => simp at h1'
      | cons x1 xs1 =>
        simp only [List.map_cons, List.cons.injEq] at h1'
        obtain ⟨paired, hfst, hmem, hps⟩ := ih xs1 l2 h1'.2 h2'
        refine ⟨(b, x1.2) :: paired, by simp [hfst], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_append_left _ (by rw [← h1'.1]; exact List.mem_cons_self)
          · rcases List.mem_append.mp (hmem x hx') with ha | hb'
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ ha)
            · exact List.mem_append_right _ hb'
        · simpa using hps.cons x1.2
    | false =>
      simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons] at h1' h2'
      cases l2 with
      | nil => simp at h2'
      | cons x2 xs2 =>
        simp only [List.map_cons, List.cons.injEq] at h2'
        obtain ⟨paired, hfst, hmem, hps⟩ := ih l1 xs2 h1' h2'.2
        refine ⟨(b, x2.2) :: paired, by simp [hfst], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_append_right _ (by rw [← h2'.1]; exact List.mem_cons_self)
          · rcases List.mem_append.mp (hmem x hx') with ha | hb'
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb')
        · simp only [List.map_cons]
          exact (hps.cons x2.2).trans List.perm_middle.symm


end Papers.arxiv_2209_05520
