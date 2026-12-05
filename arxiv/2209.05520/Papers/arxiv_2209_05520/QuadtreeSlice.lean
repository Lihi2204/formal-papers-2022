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

public import Papers.arxiv_2209_05520.QuadtreeShiftAvg
public import Papers.arxiv_2209_05520.QuadtreeSliceLeaf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eulerian Walk Slicing into Inductive Dissection Tree Witnesses (`ColorTreeWitness`)

Slices each patched portal-aligned, crossing-bounded Eulerian grid multigraph (`QuadtreeShiftAvg`,
`QuadtreeSliceBridge`, `QuadtreeSliceLeaf`) top-down across the dyadic dissection tree into an
inductive `ColorTreeWitness` (`QuadtreeWitness`), exporting `slice_tour_to_witness` and
`exists_good_shift_treeWitnesses` for `QuadtreeDP.lean`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Top-Down Recursive Slicing of a Nonempty Eulerian Walk (`slice_box_witness`) -/

private theorem cycleBlocks_inEdges_eq_true_flatMap {inC1 : GVert → Bool} :
    ∀ (bl : List (Bool × BoxRun GVert)),
      IsAltBlocks inC1 bl →
      (∀ (hne : bl ≠ []), (bl.head hne).1 = true) →
      (∀ (hne : bl ≠ []), (bl.getLast hne).1 = false) →
      bl.map (fun x => x.2.inEdge) =
        (bl.filter Prod.fst).flatMap fun x => [x.2.inEdge, x.2.outEdge]
  | [], _, _, _ => rfl
  | [x], _, h1, h2 => by
    have ha := h1 (List.cons_ne_nil _ _)
    have hb := h2 (List.cons_ne_nil _ _)
    simp only [List.head_cons, List.getLast_singleton] at ha hb
    rw [ha] at hb; exact Bool.noConfusion hb
  | x :: y :: rest, halt, h1, h2 => by
    have hx : x.1 = true := h1 (List.cons_ne_nil _ _)
    have hy : y.1 = false := by
      have := halt.1; rw [hx] at this; cases h : y.1 <;> simp_all
    have hlink : x.2.outEdge = y.2.inEdge := halt.2.1
    cases rest with
    | nil => simp [hx, hy, hlink]
    | cons z zs =>
      have hz : z.1 = true := by
        have := halt.2.2.2.2.1; rw [hy] at this; cases h : z.1 <;> simp_all
      have ih := cycleBlocks_inEdges_eq_true_flatMap (z :: zs) halt.2.2.2.2.2.2.2.2
        (fun _ => hz) (fun _ => by simpa [List.getLast_cons_cons] using h2 (List.cons_ne_nil _ _))
      simp only [List.map_cons, List.filter_cons, hx, hy, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.cons_append, List.nil_append, hlink, ih]

private theorem openBlocks_tail_inEdges_eq_true_walls {b : DBox} :
    ∀ (bl : List (Bool × BoxRun GVert)),
      IsAltBlocks (fun v : GVert => b.child1.contains v.cell) bl →
      (∀ (hne : bl ≠ []), isWallEdge b (bl.head hne).2.inEdge = false) →
      (∀ (hne : bl ≠ []), isWallEdge b (bl.getLast hne).2.outEdge = false) →
      (∀ x ∈ bl.tail, isWallEdge b x.2.inEdge = true) →
      bl.tail.map (fun x => x.2.inEdge) =
        ((bl.filter Prod.fst).flatMap
          fun x => [x.2.inEdge, x.2.outEdge]).filter (isWallEdge b) := by
  have hgen : ∀ (bl : List (Bool × BoxRun GVert)) (inW : Bool),
      IsAltBlocks (fun v : GVert => b.child1.contains v.cell) bl →
      (∀ (hne : bl ≠ []), isWallEdge b (bl.head hne).2.inEdge = inW) →
      (∀ (hne : bl ≠ []), isWallEdge b (bl.getLast hne).2.outEdge = false) →
      (∀ x ∈ bl.tail, isWallEdge b x.2.inEdge = true) →
      ((if inW && (match bl with | [] => false | x :: _ => x.1) then
          match bl with | [] => [] | x :: _ => [x.2.inEdge]
        else []) ++ bl.tail.map (fun x => x.2.inEdge)) =
        ((bl.filter Prod.fst).flatMap
          fun x => [x.2.inEdge, x.2.outEdge]).filter (isWallEdge b) := by
    intro bl
    induction bl with
    | nil => intro inW _ _ _ _; simp
    | cons x xs ih =>
      intro inW halt hhead hlast htail
      have hxw : isWallEdge b x.2.inEdge = inW := hhead (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        have hxo : isWallEdge b x.2.outEdge = false := hlast (List.cons_ne_nil _ _)
        cases hx : x.1 <;> cases inW <;> simp [hx, hxw, hxo]
      | cons y ys =>
        have hlink : x.2.outEdge = y.2.inEdge := halt.2.1
        have hyw : isWallEdge b y.2.inEdge = true := htail y List.mem_cons_self
        have hxo : isWallEdge b x.2.outEdge = true := hlink ▸ hyw
        have ih' := ih true halt.2.2.2.2 (fun _ => hyw)
          (fun _ => by simpa [List.getLast_cons_cons] using hlast (List.cons_ne_nil _ _))
          (fun z hz => htail z (List.mem_cons_of_mem y hz))
        cases hx : x.1 with
        | true =>
          have hy : y.1 = false := by
            have := halt.1; rw [hx] at this; cases h : y.1 <;> simp_all
          simp only [hy, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.filter_cons, List.nil_append] at ih'
          cases inW <;>
            simp [hx, hy, hxw, hyw, hlink, ih']
        | false =>
          have hy : y.1 = true := by
            have := halt.1; rw [hx] at this; cases h : y.1 <;> simp_all
          simp only [hx, hy, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.map_cons, List.filter_cons, List.nil_append] at ih' ⊢
          exact ih'
  intro bl halt hhead hlast htail
  simpa using hgen bl false halt hhead hlast htail

private theorem splitRunBlocksGo_mem_inEdge {α : Type*} (inC1 : α → Bool) :
    ∀ (ts : List (ℕ × (α × α))) (cs : Bool) (cIn : ℕ × (α × α))
      (cAcc : List (ℕ × (α × α))) (fOut : ℕ × (α × α)),
      (∀ y ∈ splitRunBlocksGo inC1 cs cIn cAcc fOut ts,
        y.2.inEdge = cIn ∨ y.2.inEdge ∈ ts) ∧
      (∀ y ∈ (splitRunBlocksGo inC1 cs cIn cAcc fOut ts).tail, y.2.inEdge ∈ ts)
  | [], _, _, _, _ =>
    ⟨fun _ h => by
        simp only [splitRunBlocksGo, List.mem_singleton] at h; exact Or.inl (by rw [h]),
     fun _ h => by simp [splitRunBlocksGo] at h⟩
  | e :: es, cs, cIn, cAcc, fOut => by
    simp only [splitRunBlocksGo]
    split_ifs
    · obtain ⟨h1, h2⟩ := splitRunBlocksGo_mem_inEdge inC1 es cs cIn (cAcc ++ [e]) fOut
      exact ⟨fun y hy => (h1 y hy).imp_right (List.mem_cons_of_mem e),
        fun y hy => List.mem_cons_of_mem e (h2 y hy)⟩
    · obtain ⟨h1, _⟩ := splitRunBlocksGo_mem_inEdge inC1 es (!cs) e [] fOut
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl rfl
        · rcases h1 y hy' with h | h
          · exact Or.inr (h ▸ List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem e h)
      · simp only [List.tail_cons] at hy
        rcases h1 y hy with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem e h

private theorem slice_box_witness {h r0 m0 maxDem : ℕ} (hm0 : 1 ≤ m0)
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    {H : List (GVert × GVert)} (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hport : IsPortalAligned m0 h H) (hcb : IsCrossingBounded r0 h H)
    {es : List (ℕ × (GVert × GVert))}
    (hc_es : IsCyclicChain es) (hnd_ids : (es.map Prod.fst).Nodup)
    (heul_perm : ((es.map Prod.snd).map undirected).Perm (H.map undirected))
    {visAll : List (Option ℕ)}
    (hvis_hit : ∀ o ∈ visAll, ∃ t ∈ es, t.2.2 = GVert.leaf (ptMap o).1 (ptMap o).2)
    (hvis_dep : visAll.any Option.isNone = true)
    (hvis_dem : ((visAll.filterMap id).map demMap).sum ≤ maxDem) :
    ∀ (fuel : ℕ) (b : DBox), b.Aligned h → b.2.1 + b.2.2 ≤ fuel →
      let vis_b := visAll.filter fun o => b.contains (ptMap o)
      let cost_b : ℝ := 2 * (m0 : ℝ) *
        ((es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell).map
          fun t => gEdgeCost t.2).sum
      let d_b := ((vis_b.filterMap id).map demMap).sum
      ((∀ t ∈ es, b.contains t.2.1.cell = false) →
        vis_b = [] ∧ ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b
          (((0, false), []), 0) [] 0 0) ∧
      ((∀ t ∈ es, b.contains t.2.1.cell = true) →
        ∃ vis' c_b eCount, vis'.Perm vis_b ∧ c_b ≤ cost_b ∧
          ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b
            (((1, true), []), d_b) vis' c_b eCount) ∧
      (∀ (esR : List (ℕ × (GVert × GVert))),
        esR.Perm es → IsCyclicChain esR →
        (∃ t₀ ts, esR = t₀ :: ts ∧ b.contains t₀.2.1.cell = false) →
        (∃ t ∈ es, b.contains t.2.1.cell = true) →
        let pairs_b := boxPairs m0 b (extractRuns (fun v => b.contains v.cell) esR)
        ∃ vis' c_b eCount, vis'.Perm vis_b ∧ c_b ≤ cost_b ∧
          ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b
            (((2, vis_b.any Option.isNone), pairs_b), d_b) vis' c_b eCount) := by
  classical
  have hval_e : ∀ t ∈ es, IsValidGridEdge (2 ^ h) t.2 := by
    intro t ht
    have hmem : undirected t.2 ∈ H.map undirected :=
      heul_perm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem ht))
    obtain ⟨e, heH, heq⟩ := List.mem_map.mp hmem
    simp only [undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show t.2 = e from Prod.ext h1.symm h2.symm]; exact hvalid e heH
    · rw [show t.2 = (e.2, e.1) from Prod.ext h2.symm h1.symm]
      exact isValidGridEdge_symm (hvalid e heH)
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
        · rw [show e = t.2 from Prod.ext h1 h2]; exact hvb
        · rw [show e = (t.2.2, t.2.1) from Prod.ext h1 h2]
          rcases hvb with ⟨hu1, h | h⟩
          · exact ⟨hu1, Or.inr (by rw [h]; rfl)⟩
          · exact ⟨hu1, Or.inl (by rw [h]; rfl)⟩
      exact hport.1 e heH u cy y he_vb
    · intro cx v x hhb
      have he_hb : IsHBridgeAt cx v x e := by
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show e = t.2 from Prod.ext h1 h2]; exact hhb
        · rw [show e = (t.2.2, t.2.1) from Prod.ext h1 h2]
          rcases hhb with ⟨hv1, h | h⟩
          · exact ⟨hv1, Or.inr (by rw [h]; rfl)⟩
          · exact ⟨hv1, Or.inl (by rw [h]; rfl)⟩
      exact hport.2 e heH cx v x he_hb
  have hcyc_dst_src : ∀ {l : List (ℕ × (GVert × GVert))}, IsCyclicChain l →
      ∀ t ∈ l, ∃ t' ∈ l, t'.2.1 = t.2.2 := by
    intro l hc t ht
    obtain ⟨t₀, ts, rfl, hch, hlast⟩ := hc
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem ht
    cases l₂ with
    | nil =>
      have hne : l₁ ++ [t] ≠ [] := by simp
      have htl : (t₀ :: ts).getLast (List.cons_ne_nil t₀ ts) = t := by
        have h1 : (t₀ :: ts).getLast (List.cons_ne_nil t₀ ts) = (l₁ ++ [t]).getLast hne := by
          congr 1
        rw [h1, List.getLast_append_singleton]
      exact ⟨t₀, List.mem_cons_self, by rw [← hlast, htl]⟩
    | cons nxt rest =>
      have hlink := isEdgeChain_append_link (l₁ := l₁ ++ [t]) (l₂ := nxt :: rest)
        (by rw [List.append_assoc, List.singleton_append, ← heq]; exact hch)
        (by simp) (List.cons_ne_nil _ _)
      simp only [List.getLast_append_singleton, List.head_cons] at hlink
      exact ⟨nxt, by rw [heq]; simp, hlink.symm⟩
  have hcyc_src_dst : ∀ {l : List (ℕ × (GVert × GVert))}, IsCyclicChain l →
      ∀ t ∈ l, ∃ t' ∈ l, t'.2.2 = t.2.1 := by
    intro l hc t ht
    obtain ⟨t₀, ts, rfl, hch, hlast⟩ := hc
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem ht
    cases l₁ with
    | nil =>
      have ht0 : t₀ = t := (List.cons.inj (by simpa using heq)).1
      exact ⟨(t₀ :: ts).getLast (List.cons_ne_nil t₀ ts), List.getLast_mem _,
        by rw [hlast, ht0]⟩
    | cons a as =>
      have hlink := isEdgeChain_append_link (l₁ := a :: as) (l₂ := t :: l₂)
        (by rw [← heq]; exact hch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      simp only [List.head_cons] at hlink
      exact ⟨(a :: as).getLast (List.cons_ne_nil _ _),
        by rw [heq]; exact List.mem_append_left _ (List.getLast_mem _), hlink⟩
  intro fuel
  induction fuel with
  | zero =>
    intro b ha hle
    have : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases ha.1 with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    omega
  | succ fuel ih =>
    intro b ha hle vis_b cost_b d_b
    have hd_b_le : d_b ≤ maxDem := sum_dem_filter_le.trans hvis_dem
    have hcost_nn : 0 ≤ cost_b := by
      dsimp only [cost_b]
      apply mul_nonneg (by positivity)
      exact List.sum_nonneg fun r hr => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
    have hPart1 : (∀ t ∈ es, b.contains t.2.1.cell = false) →
        vis_b = [] ∧ ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b
          (((0, false), []), 0) [] 0 0 := by
      intro hallF
      have hvis_nil : vis_b = [] := by
        rw [List.filter_eq_nil_iff]; intro o ho hc
        obtain ⟨t, ht, htdst⟩ := hvis_hit o ho
        obtain ⟨t', ht', htsrc⟩ := hcyc_dst_src hc_es t ht
        have := hallF t' ht'
        rw [htsrc, htdst, GVert.cell_leaf] at this
        rw [hc] at this; exact Bool.noConfusion this
      exact ⟨hvis_nil,
        colorTreeWitness_zero m0 (r0 + 4) maxDem ptMap demMap (fuel + 1) b ha.1 hle⟩
    cases hlf : b.isLeaf with
    | true =>
      have hleaf_dims : b.2.1 = 1 ∧ b.2.2 = 1 := by
        rw [DBox.isLeaf_eq] at hlf; simp only [decide_eq_true_eq] at hlf
        have hpos : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
          rcases ha.1 with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
            exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
        omega
      have hcell_eq : ∀ p : ℕ × ℕ, b.contains p = true → p = b.1 := fun p hp => by
        rw [DBox.contains_eq] at hp; simp only [decide_eq_true_eq] at hp
        exact Prod.ext (by omega) (by omega)
      have hloc_b : ∀ o ∈ vis_b, ptMap o = b.1 := fun o ho =>
        hcell_eq _ (List.mem_filter.mp ho).2
      refine ⟨hPart1, ?_, ?_⟩
      · intro hallT
        have hvis_eq : vis_b = visAll := by
          refine List.filter_eq_self.mpr fun o ho => ?_
          obtain ⟨t, ht, htdst⟩ := hvis_hit o ho
          obtain ⟨t', ht', htsrc⟩ := hcyc_dst_src hc_es t ht
          have := hallT t' ht'
          rwa [htsrc, htdst, GVert.cell_leaf] at this
        exact ⟨vis_b, 0, 0, List.Perm.refl _, hcost_nn,
          ColorTreeWitness.leafClosed hlf hloc_b (hvis_eq ▸ hvis_dep) rfl hd_b_le⟩
      · intro esR hesR_perm hc_esR ⟨t₀, ts, hesR_eq, ht₀F⟩ ⟨tT, htT_mem, htT_in⟩ pairs_b
        set inB : GVert → Bool := fun v => b.contains v.cell
        set runs := extractRuns inB esR
        obtain ⟨t₀', ts', heq', hchR, hlastR⟩ := hc_esR
        rw [hesR_eq] at heq'
        injection heq' with h1' h2'; subst h1'; subst h2'
        have hstartR : ∀ (hne : esR ≠ []), inB (esR.head hne).2.1 = false := fun _ => by
          simpa [hesR_eq, inB] using ht₀F
        have hlastR' : ∀ (hne : esR ≠ []), inB (esR.getLast hne).2.2 = false := fun _ => by
          have : ((t₀ :: ts).getLast (List.cons_ne_nil t₀ ts)).2.2 = t₀.2.1 := hlastR
          simpa [hesR_eq, inB, this] using ht₀F
        obtain ⟨hcr_eq, hinn_eq, hrun_val, hrun_vis⟩ :=
          extractRuns_spec inB (hesR_eq.symm ▸ hchR) hstartR hlastR'
        have hruns_ne : runs ≠ [] := by
          obtain ⟨t', ht', htdst⟩ := hcyc_src_dst hc_es tT htT_mem
          have ht'_R : t' ∈ esR := hesR_perm.symm.mem_iff.mp ht'
          obtain ⟨R, hR, _⟩ := hrun_vis t' ht'_R (by dsimp [inB]; rw [htdst]; exact htT_in)
          intro hnil; dsimp only [runs] at hnil; rw [hnil] at hR; simp at hR
        have hcr_perm : (runs.flatMap fun R => [R.inEdge, R.outEdge]).Perm
            (es.filter fun t => boxCrosses b t.2) := by
          rw [hcr_eq]; exact hesR_perm.filter _
        have hvp : validPairs m0 (r0 + 4) pairs_b = true :=
          boxPairs_valid hm0 ha hvalid hport hcb heul_perm hruns_ne hcr_perm
        have hpairs_mem : pairs_b ∈ allValidPairs m0 (r0 + 4) :=
          mem_allValidPairs_of_valid_sorted hvp (sortPairs_canon_le _) (sortPairs_pairwise _)
        have hruns_geom : ∀ R ∈ runs, IsEdgeChain R.allEdges ∧
            R.inEdge ∈ es ∧ boxCrosses b R.inEdge.2 = true ∧
            R.outEdge ∈ es ∧ boxCrosses b R.outEdge.2 = true := by
          intro R hR
          have hvR := hrun_val R hR
          have hInM := List.mem_filter.mp (hcr_perm.mem_iff.mp
            (List.mem_flatMap.mpr ⟨R, hR, List.mem_cons_self⟩))
          have hOutM := List.mem_filter.mp (hcr_perm.mem_iff.mp
            (List.mem_flatMap.mpr ⟨R, hR, List.mem_cons_of_mem _ List.mem_cons_self⟩))
          exact ⟨hvR.1, hInM.1, hInM.2, hOutM.1, hOutM.2⟩
        have hinn_perm : (runs.flatMap BoxRun.innerEdges).Perm
            (es.filter fun t => b.contains t.2.1.cell && b.contains t.2.2.cell) := by
          rw [hinn_eq]; exact hesR_perm.filter _
        have hvis_hit_b : (!vis_b.isEmpty) = true →
            ∃ R ∈ runs, GVert.leaf b.1.1 b.1.2 = R.inEdge.2.2 ∨
              ∃ t ∈ R.innerEdges, GVert.leaf b.1.1 b.1.2 = t.2.2 := by
          intro hne
          have hvb_ne : vis_b ≠ [] := by simpa [List.isEmpty_iff] using hne
          obtain ⟨o, os, hvb_eq⟩ := List.exists_cons_of_ne_nil hvb_ne
          have ho_m : o ∈ vis_b := by rw [hvb_eq]; exact List.mem_cons_self
          have ho_all : o ∈ visAll := (List.mem_filter.mp ho_m).1
          have ho_loc : ptMap o = b.1 := hloc_b o ho_m
          obtain ⟨t, ht_es, htdst⟩ := hvis_hit o ho_all
          rw [ho_loc] at htdst
          have ht_R : t ∈ esR := hesR_perm.symm.mem_iff.mp ht_es
          have htin : inB t.2.2 = true := by
            rw [htdst]; simp only [inB, GVert.cell_leaf]
            rw [DBox.contains_eq]; simp only [decide_eq_true_eq]; omega
          obtain ⟨R, hR, hhit⟩ := hrun_vis t ht_R htin
          rw [htdst] at hhit
          exact ⟨R, hR, hhit⟩
        have hcost_le :=
          leaf_pairsRealCost_le hm0 ha hval_e hport_e hruns_geom hinn_perm hvis_hit_b
        exact ⟨vis_b, cost_b, pairs_b.length + 1, List.Perm.refl _, le_refl _,
          ColorTreeWitness.leafOpen hlf hpairs_mem hloc_b rfl hd_b_le hcost_le⟩
    | false =>
      -- Internal node `b.isLeaf = false`
      obtain ⟨ha1, ha2⟩ := DBox.aligned_children ha hlf
      obtain ⟨_, _, hV, hH⟩ := DBox.valid_children ha.1 hlf
      have hdrop :
          b.child1.2.1 + b.child1.2.2 ≤ fuel ∧ b.child2.2.1 + b.child2.2.2 ≤ fuel := by
        rw [DBox.child1_eq, DBox.child2_eq]
        cases hvf : b.isVert
        · obtain ⟨h2, hpos⟩ := hH hvf; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · obtain ⟨h2, hpos⟩ := hV hvf; simp only [↓reduceIte]; omega
      have ih1 := ih b.child1 ha1 hdrop.1
      have ih2 := ih b.child2 ha2 hdrop.2
      set vis1 := visAll.filter fun o => b.child1.contains (ptMap o)
      set vis2 := visAll.filter fun o => b.child2.contains (ptMap o)
      set d1 := ((vis1.filterMap id).map demMap).sum
      set d2 := ((vis2.filterMap id).map demMap).sum
      set cost1 : ℝ := 2 * (m0 : ℝ) *
        ((es.filter fun t => b.child1.contains t.2.1.cell && b.child1.contains t.2.2.cell).map
          fun t => gEdgeCost t.2).sum
      set cost2 : ℝ := 2 * (m0 : ℝ) *
        ((es.filter fun t => b.child2.contains t.2.1.cell && b.child2.contains t.2.2.cell).map
          fun t => gEdgeCost t.2).sum
      have hvis_perm : (vis1 ++ vis2).Perm vis_b := filter_children_perm ha.1 hlf ptMap visAll
      have hdem_add : d1 + d2 = d_b := by
        have hp_fm : (vis1.filterMap id ++ vis2.filterMap id).Perm (vis_b.filterMap id) := by
          rw [← List.filterMap_append]; exact hvis_perm.filterMap id
        have := (hp_fm.map demMap).sum_eq
        simpa [d1, d2, d_b, List.map_append, List.sum_append] using this
      have hdep_or :
          (vis1.any Option.isNone || vis2.any Option.isNone) = vis_b.any Option.isNone := by
        rw [← List.any_append]
        cases h : vis_b.any Option.isNone
        · rw [List.any_eq_false] at h ⊢
          intro o ho; exact h o (hvis_perm.mem_iff.mp ho)
        · rw [List.any_eq_true] at h ⊢
          obtain ⟨o, ho, hon⟩ := h; exact ⟨o, hvis_perm.symm.mem_iff.mp ho, hon⟩
      have hcost_add : cost1 + cost2 = cost_b := by
        dsimp only [cost1, cost2, cost_b]
        rw [← mul_add, costIn_split_children ha hlf hval_e]
      have hpart : ∀ v : GVert,
          (b.contains v.cell = true → b.child1.contains v.cell = !(b.child2.contains v.cell)) ∧
          (b.contains v.cell = false →
            b.child1.contains v.cell = false ∧ b.child2.contains v.cell = false) := fun v =>
        box_children_bool ha.1 hlf v.cell
      refine ⟨hPart1, ?_, ?_⟩
      · -- Part 2 (all vertices inside `b`)
        intro hallT
        have hvis_eq_all : vis_b = visAll := by
          refine List.filter_eq_self.mpr fun o ho => ?_
          obtain ⟨t, ht, htdst⟩ := hvis_hit o ho
          obtain ⟨t', ht', htsrc⟩ := hcyc_dst_src hc_es t ht
          have := hallT t' ht'
          rwa [htsrc, htdst, GVert.cell_leaf] at this
        have hdep_b : vis_b.any Option.isNone = true := hvis_eq_all ▸ hvis_dep
        by_cases hAll1 : ∀ t ∈ es, b.child1.contains t.2.1.cell = true
        · have hAll2F : ∀ t ∈ es, b.child2.contains t.2.1.cell = false := fun t ht => by
            have := (hpart t.2.1).1 (hallT t ht); rw [hAll1 t ht] at this
            cases h : b.child2.contains t.2.1.cell
            · rfl
            · rw [h] at this; exact Bool.noConfusion this
          obtain ⟨vis1', c1, e1, hv1_p, hc1_le, w1⟩ := ih1.2.1 hAll1
          obtain ⟨hv2_nil, w2⟩ := ih2.1 hAll2F
          have hd1_eq : d1 = d_b := by
            have : d2 = 0 := by simp [d2, hv2_nil]
            omega
          have hc2_nn : 0 ≤ cost2 := by
            dsimp only [cost2]; apply mul_nonneg (by positivity)
            exact List.sum_nonneg fun r hr => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
          refine ⟨vis1' ++ [], c1 + 0, e1 + 0, ?_, by linarith, ?_⟩
          · exact (hv1_p.append (by rw [hv2_nil])).trans hvis_perm
          · rw [← hd1_eq]
            exact ColorTreeWitness.node hlf w1 w2
              (by simpa only [dummyWalks_eq, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
                List.length_nil, List.replicate_zero] using
                (glueColorStep_complete_closed_left m0 (r0 + 4) maxDem b.isVert
                  (d1 := d1) (hd1_eq ▸ hd_b_le)))
        · by_cases hAll2 : ∀ t ∈ es, b.child2.contains t.2.1.cell = true
          · have hAll1F : ∀ t ∈ es, b.child1.contains t.2.1.cell = false := fun t ht => by
              have := (hpart t.2.1).1 (hallT t ht); rw [hAll2 t ht] at this; exact this
            obtain ⟨hv1_nil, w1⟩ := ih1.1 hAll1F
            obtain ⟨vis2', c2, e2, hv2_p, hc2_le, w2⟩ := ih2.2.1 hAll2
            have hd2_eq : d2 = d_b := by
              have : d1 = 0 := by simp [d1, hv1_nil]
              omega
            have hc1_nn : 0 ≤ cost1 := by
              dsimp only [cost1]; apply mul_nonneg (by positivity)
              exact List.sum_nonneg fun r hr => by
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
            refine ⟨[] ++ vis2', 0 + c2, 0 + e2, ?_, by linarith, ?_⟩
            · exact ((by rw [hv1_nil] : ([] : List (Option ℕ)).Perm vis1).append
                hv2_p).trans hvis_perm
            · rw [← hd2_eq]
              exact ColorTreeWitness.node hlf w1 w2
                (by simpa only [dummyWalks_eq, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
                  List.length_nil, List.replicate_zero] using
                  (glueColorStep_complete_closed_right m0 (r0 + 4) maxDem b.isVert
                    (d2 := d2) (hd2_eq ▸ hd_b_le)))
          · -- Subcase 1c: BOTH children hit (`glueColorStep_complete_cycle`)!
            push Not at hAll1 hAll2
            obtain ⟨tA, htA, htA1⟩ := hAll1
            obtain ⟨tB, htB, htB2⟩ := hAll2
            have htA1F : b.child1.contains tA.2.1.cell = false := Bool.eq_false_iff.mpr htA1
            have htB1T : b.child1.contains tB.2.1.cell = true := by
              have := (hpart tB.2.1).1 (hallT tB htB)
              rw [Bool.eq_false_iff.mpr htB2] at this; exact this
            have htA2T : b.child2.contains tA.2.1.cell = true := by
              have := (hpart tA.2.1).1 (hallT tA htA)
              rw [htA1F] at this
              cases h : b.child2.contains tA.2.1.cell
              · rw [h] at this; exact Bool.noConfusion this
              · rfl
            obtain ⟨tTr, htTr, htr1, htr2⟩ :=
              isCyclicChain_exists_transition hc_es (q := fun v : GVert => b.child1.contains v.cell)
                ⟨tA, htA, htA1F⟩ ⟨tB, htB, htB1T⟩
            obtain ⟨es1, hes1_perm, hc_es1, t₀, ts, hes1_eq, ht₀_p⟩ :=
              exists_rotate_start_pred hc_es
                (p := fun t => !b.child1.contains t.2.1.cell && b.child1.contains t.2.2.cell)
                ⟨tTr, htTr, by simp [htr1, htr2]⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht₀_p
            subst hes1_eq
            have hcomp_es1 : ∀ t ∈ t₀ :: ts,
                b.child1.contains t.2.1.cell = !(b.child2.contains t.2.1.cell) ∧
                b.child1.contains t.2.2.cell = !(b.child2.contains t.2.2.cell) := by
              intro t ht
              have htes : t ∈ es := hes1_perm.mem_iff.mp ht
              obtain ⟨t', ht', htsrc⟩ := hcyc_dst_src hc_es t htes
              exact ⟨(hpart t.2.1).1 (hallT t htes),
                (hpart t.2.2).1 (htsrc ▸ hallT t' ht')⟩
            obtain ⟨⟨hdB, tlB, hbl_eq, htl_ne, hhd1, hhdIn, hlastF, hlastOut, haltB⟩,
              hbl_c1, hbl_c2⟩ :=
              splitRunBlocks_cycle_spec (fun v : GVert => b.child1.contains v.cell)
                (fun v : GVert => b.child2.contains v.cell) hc_es1 hcomp_es1 ht₀_p.1 ht₀_p.2
            have hts_ne : ts ≠ [] := by
              intro hnil; subst hnil
              obtain ⟨_, _, heq, _, hlast⟩ := hc_es1
              injection heq with ha' hb'; subst ha'; subst hb'
              simp only [List.getLast_singleton] at hlast
              rw [hlast, ht₀_p.1] at ht₀_p; exact Bool.noConfusion ht₀_p.2
            obtain ⟨t₁, ts', hts_eq⟩ := List.exists_cons_of_ne_nil hts_ne
            have hes2_perm : (ts ++ [t₀]).Perm es :=
              (List.perm_append_comm (l₁ := ts) (l₂ := [t₀])).trans hes1_perm
            have hc_es2 : IsCyclicChain (ts ++ [t₀]) :=
              isCyclicChain_rotate (l₁ := [t₀]) (l₂ := ts) hc_es1
            have ht₁_c2F : b.child2.contains t₁.2.1.cell = false := by
              obtain ⟨_, _, heq, hch1, _⟩ := hc_es1
              injection heq with ha' hb'; subst ha'; subst hb'
              rw [hts_eq] at hch1
              have h1 := (hcomp_es1 t₀ List.mem_cons_self).2
              rw [ht₀_p.2, hch1.1] at h1
              cases h : b.child2.contains t₁.2.1.cell
              · rfl
              · rw [h] at h1; exact Bool.noConfusion h1
            obtain ⟨vis1', c1, e1, hv1_p, hc1_le, w1⟩ :=
              ih1.2.2 (t₀ :: ts) hes1_perm hc_es1 ⟨t₀, ts, rfl, ht₀_p.1⟩
                ⟨tB, htB, htB1T⟩
            obtain ⟨vis2', c2, e2, hv2_p, hc2_le, w2⟩ :=
              ih2.2.2 (ts ++ [t₀]) hes2_perm hc_es2
                ⟨t₁, ts' ++ [t₀], by rw [hts_eq]; rfl, ht₁_c2F⟩ ⟨tA, htA, htA2T⟩
            set runs1 := extractRuns (fun v => b.child1.contains v.cell) (t₀ :: ts)
            set runs2 := extractRuns (fun v => b.child2.contains v.cell) (ts ++ [t₀])
            have hcr1_perm : (runs1.flatMap fun R => [R.inEdge, R.outEdge]).Perm
                (es.filter fun t => boxCrosses b.child1 t.2) := by
              obtain ⟨_, _, heq, hch1, hlast1⟩ := hc_es1
              injection heq with ha' hb'; subst ha'; subst hb'
              have hsp := (extractRuns_spec (fun v : GVert => b.child1.contains v.cell) hch1
                (fun _ => ht₀_p.1) (fun _ => by rw [hlast1]; exact ht₀_p.1)).1
              rw [show runs1 =
                extractRuns (fun v => b.child1.contains v.cell) (t₀ :: ts) from rfl, hsp]
              exact hes1_perm.filter _
            have hcr2_perm : (runs2.flatMap fun R => [R.inEdge, R.outEdge]).Perm
                (es.filter fun t => boxCrosses b.child2 t.2) := by
              obtain ⟨t2, ts2, heq2, hch2, _⟩ := hc_es2
              have hst2 : ∀ (hne : ts ++ [t₀] ≠ []),
                  b.child2.contains ((ts ++ [t₀]).head hne).2.1.cell = false := fun _ => by
                simp [hts_eq, ht₁_c2F]
              have hlt2 : ∀ (hne : ts ++ [t₀] ≠ []),
                  b.child2.contains ((ts ++ [t₀]).getLast hne).2.2.cell = false := fun _ => by
                have h := (hcomp_es1 t₀ List.mem_cons_self).2
                rw [ht₀_p.2] at h
                have : b.child2.contains t₀.2.2.cell = false := by
                  cases hc : b.child2.contains t₀.2.2.cell
                  · rfl
                  · rw [hc] at h; exact Bool.noConfusion h
                simpa [List.getLast_append_singleton] using this
              have hsp2 := (extractRuns_spec (fun v : GVert => b.child2.contains v.cell)
                (heq2.symm ▸ hch2) hst2 hlt2).1
              rw [show runs2 = extractRuns (fun v => b.child2.contains v.cell) (ts ++ [t₀]) from
                rfl, hsp2]
              exact hes2_perm.filter _
            have hruns1_ne : runs1 ≠ [] := by
              intro hnil; rw [← hbl_c1, hbl_eq] at hnil; simp [hhd1] at hnil
            have hvp1 : validPairs m0 (r0 + 4) (boxPairs m0 b.child1 runs1) = true :=
              boxPairs_valid hm0 ha1 hvalid hport hcb heul_perm hruns1_ne hcr1_perm
            have ha_le :
                (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length ≤ r0 + 4 := by
              have h1 :=
                liftedWalls_length_le_sideCrossCount m0 b.isVert (boxPairs m0 b.child1 runs1)
              rw [validPairs_eq] at hvp1
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvp1
              have h2 := hvp1.2 (if b.isVert then 1 else 2) (by cases b.isVert <;> simp)
              omega
            obtain ⟨π, wallIds, map1, map2, hsome1, hsome2, hwall_len, ha_le', hπ_perm,
              hπ_wall, hnd_w, hlen_w, hmem_w, hm1_p, hm2_p, hskel_eq, hmap_spec⟩ :=
              glueSkeleton_block_bridge hm0 ha hlf hnd_ids hval_e hport_e hcr1_perm hcr2_perm ha_le
            obtain ⟨paired, hpaired_fst, hpaired_mem, hpaired_snd⟩ :=
              pair_blocks_with_segments (hm1_p.trans (by rw [← hbl_c1]))
                (hm2_p.trans (by rw [← hbl_c2]))
            obtain ⟨pHd, pTl, hp_eq⟩ := List.exists_cons_of_ne_nil
              (show paired ≠ [] by
                intro h0; rw [h0] at hpaired_fst; simp [hbl_eq] at hpaired_fst)
            have hpf : pHd.1 = hdB ∧ pTl.map Prod.fst = tlB := by
              have h := hpaired_fst
              rw [hp_eq, hbl_eq, List.map_cons, List.cons.injEq] at h; exact h
            have hall_wall : ∀ x ∈ paired, isWallEdge b x.1.2.inEdge = true ∧
                isWallEdge b x.1.2.outEdge = true := by
              intro x hx
              have hxm : (x.1.2, x.2) ∈ map1 ++ map2 := hpaired_mem x hx
              have hmem_es : x.1.2.inEdge ∈ es ∧ x.1.2.outEdge ∈ es := by
                rcases List.mem_append.mp hxm with h1 | h2
                · have hR : x.1.2 ∈ runs1 := hm1_p.mem_iff.mp (List.mem_map_of_mem h1)
                  exact ⟨(List.mem_filter.mp (hcr1_perm.mem_iff.mp
                      (List.mem_flatMap.mpr ⟨x.1.2, hR, List.mem_cons_self⟩))).1,
                    (List.mem_filter.mp (hcr1_perm.mem_iff.mp
                      (List.mem_flatMap.mpr
                        ⟨x.1.2, hR, List.mem_cons_of_mem _ List.mem_cons_self⟩))).1⟩
                · have hR : x.1.2 ∈ runs2 := hm2_p.mem_iff.mp (List.mem_map_of_mem h2)
                  exact ⟨(List.mem_filter.mp (hcr2_perm.mem_iff.mp
                      (List.mem_flatMap.mpr ⟨x.1.2, hR, List.mem_cons_self⟩))).1,
                    (List.mem_filter.mp (hcr2_perm.mem_iff.mp
                      (List.mem_flatMap.mpr
                        ⟨x.1.2, hR, List.mem_cons_of_mem _ List.mem_cons_self⟩))).1⟩
              have h1 := hallT _ hmem_es.1
              obtain ⟨t1', ht1', h1'⟩ := hcyc_dst_src hc_es _ hmem_es.1
              have h2 := hallT _ hmem_es.2
              obtain ⟨t2', ht2', h2'⟩ := hcyc_dst_src hc_es _ hmem_es.2
              exact ⟨by rw [isWallEdge_eq]; simp [h1, h1' ▸ hallT t1' ht1'],
                by rw [isWallEdge_eq]; simp [h2, h2' ▸ hallT t2' ht2']⟩
            obtain ⟨u, v, hu, hv, hch_cyc⟩ :=
              altBlocks_to_isChain paired pHd pTl hp_eq (hpaired_fst ▸ hbl_eq ▸ haltB)
                (fun x hx => hmap_spec (x.1.2, x.2) (hpaired_mem x hx))
                (fun x hx => (hall_wall x (by rw [hp_eq]; exact List.mem_cons_of_mem _ hx)).1)
            have hu_eq : u = (0, wallIds.idxOf t₀.1) := by
              have hw := (hall_wall pHd (by rw [hp_eq]; exact List.mem_cons_self)).1
              simp only [hw, ↓reduceIte] at hu
              rw [hu, hpf.1, hhdIn]
            have hv_eq : v = (0, wallIds.idxOf t₀.1) := by
              have hlast_m : (pHd :: pTl).getLast (List.cons_ne_nil _ _) ∈ paired := by
                rw [hp_eq]; exact List.getLast_mem _
              have hw := (hall_wall _ hlast_m).2
              simp only [hw, ↓reduceIte] at hv
              have hlast_fst : ((pHd :: pTl).getLast (List.cons_ne_nil _ _)).1 =
                  (hdB :: tlB).getLast (List.cons_ne_nil _ _) := by
                have hm : (pHd :: pTl).map Prod.fst = hdB :: tlB := by
                  rw [← hp_eq, hpaired_fst, hbl_eq]
                rw [← List.getLast_map (f := Prod.fst) (l := pHd :: pTl) (by simp)]
                congr 1
              rw [hv, hlast_fst, hlastOut]
            -- Show the wall-slot IDs permute `List.range wallIds.length`
            have hids_perm : ((pHd :: pTl).map fun x => x.1.2.inEdge.1).Perm wallIds := by
              have h1 : (pHd :: pTl).map (fun x => x.1.2.inEdge) =
                  ((hdB :: tlB).filter Prod.fst).flatMap fun x => [x.2.inEdge, x.2.outEdge] := by
                have hm := cycleBlocks_inEdges_eq_true_flatMap (hdB :: tlB) haltB
                  (fun _ => hhd1) (fun _ => hlastF)
                have h2 : (pHd :: pTl).map (fun x => x.1.2.inEdge) =
                    (hdB :: tlB).map (fun x => x.2.inEdge) := by
                  rw [← hbl_eq, ← hpaired_fst, hp_eq, List.map_map]; rfl
                rw [h2, hm]
              have h2 : ((hdB :: tlB).filter Prod.fst).flatMap
                    (fun x => [x.2.inEdge, x.2.outEdge]) =
                  runs1.flatMap (fun R => [R.inEdge, R.outEdge]) := by
                rw [← hbl_eq, ← hbl_c1, List.flatMap_map]
              rw [show (pHd :: pTl).map (fun x => x.1.2.inEdge.1) =
                ((pHd :: pTl).map fun x => x.1.2.inEdge).map Prod.fst by rw [List.map_map]; rfl,
                h1, h2]
              have h3 : (runs1.flatMap fun R => [R.inEdge, R.outEdge]).Perm
                  (es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t) := by
                refine hcr1_perm.trans (List.Perm.of_eq ?_)
                refine List.filter_congr fun t ht => ?_
                have ht1 := hallT t ht
                obtain ⟨t', ht', htsrc⟩ := hcyc_dst_src hc_es t ht
                have ht2 := htsrc ▸ hallT t' ht'
                rw [isWallEdge_eq]; simp [ht1, ht2]
              exact (h3.map Prod.fst).trans hmem_w.symm
            have hslots_perm :
                (wallIds.idxOf t₀.1 :: pTl.map fun x => wallIds.idxOf x.1.2.inEdge.1).Perm
                  ((List.range ((liftedWalls m0 b.isVert true
                    (boxPairs m0 b.child1 runs1)).length - 0)).map (· + 0)) := by
              have h0 : ((List.range ((liftedWalls m0 b.isVert true
                    (boxPairs m0 b.child1 runs1)).length - 0)).map (· + 0)) =
                  List.range wallIds.length := by rw [Nat.sub_zero, ← hlen_w]; simp
              rw [h0]
              have h1 : (wallIds.idxOf t₀.1 :: pTl.map fun x => wallIds.idxOf x.1.2.inEdge.1) =
                  ((pHd :: pTl).map fun x => x.1.2.inEdge.1).map wallIds.idxOf := by
                simp [hpf.1, hhdIn, List.map_map]
              rw [h1]
              have hidx_range : (wallIds.map wallIds.idxOf) = List.range wallIds.length := by
                apply List.ext_getElem
                · simp
                · intro i h1' h2'
                  simp only [List.getElem_map, List.getElem_range]
                  exact List.Nodup.idxOf_getElem hnd_w i (by simpa using h1')
              rw [← hidx_range]
              exact hids_perm.map wallIds.idxOf
            have ha_pos :
                0 < (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length := by
              rw [← hlen_w, ← hids_perm.length_eq]; simp
            have hcd : IsCycleDecomp 0
                (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length
                (glueSkeleton m0 b.isVert (boxPairs m0 b.child1 runs1)
                  (boxPairs m0 b.child2 runs2) π) := by
              refine ⟨wallIds.idxOf t₀.1, pTl.map fun x => wallIds.idxOf x.1.2.inEdge.1,
                paired.map Prod.snd, hslots_perm, ?_, ?_⟩
              · rw [hu_eq, hv_eq] at hch_cyc; exact hch_cyc
              · rw [← hskel_eq]; exact hpaired_snd
            have hglue := glueColorStep_complete_cycle (maxDem := maxDem) (rSide := r0 + 4)
              (d1 := d1) (d2 := d2)
              (Or.inr rfl) (Or.inr rfl) (by omega) (hdep_or.trans hdep_b)
              (hdem_add.symm ▸ hd_b_le)
              hsome1 hsome2 ha_pos hwall_len ha_le' hπ_perm hπ_wall hcd
            refine ⟨vis1' ++ vis2', c1 + c2, e1 + e2, (hv1_p.append hv2_p).trans hvis_perm,
              by linarith, ?_⟩
            rw [← hdem_add]
            exact ColorTreeWitness.node hlf w1 w2 hglue
      · -- Part 3 (mixed box `b`: `glueColorStep_complete_paths`)
        intro esR hesR_perm hc_esR ⟨t₀, ts, hesR_eq, ht₀F⟩ ⟨tT, htT_mem, htT_in⟩ pairs_b
        set inB : GVert → Bool := fun v => b.contains v.cell
        set inC1 : GVert → Bool := fun v => b.child1.contains v.cell
        set inC2 : GVert → Bool := fun v => b.child2.contains v.cell
        set runsB := extractRuns inB esR
        set runs1 := extractRuns inC1 esR
        set runs2 := extractRuns inC2 esR
        obtain ⟨t₀', ts', heq', hchR, hlastR⟩ := hc_esR
        rw [hesR_eq] at heq'
        injection heq' with h1' h2'; subst h1'; subst h2'
        have hchR' : IsEdgeChain esR := hesR_eq.symm ▸ hchR
        have hstartB : ∀ (hne : esR ≠ []), inB (esR.head hne).2.1 = false := fun _ => by
          simpa [hesR_eq, inB] using ht₀F
        have hlastB : ∀ (hne : esR ≠ []), inB (esR.getLast hne).2.2 = false := fun _ => by
          simpa [hesR_eq, inB, hlastR] using ht₀F
        have hstart1 : ∀ (hne : esR ≠ []), inC1 (esR.head hne).2.1 = false := fun hne =>
          ((hpart _).2 (hstartB hne)).1
        have hlast1 : ∀ (hne : esR ≠ []), inC1 (esR.getLast hne).2.2 = false := fun hne =>
          ((hpart _).2 (hlastB hne)).1
        have hstart2 : ∀ (hne : esR ≠ []), inC2 (esR.head hne).2.1 = false := fun hne =>
          ((hpart _).2 (hstartB hne)).2
        have hlast2 : ∀ (hne : esR ≠ []), inC2 (esR.getLast hne).2.2 = false := fun hne =>
          ((hpart _).2 (hlastB hne)).2
        obtain ⟨hcrB_eq, _, hrunB_val, hrunB_vis⟩ := extractRuns_spec inB hchR' hstartB hlastB
        obtain ⟨hcr1_eq, _, _, hrun1_vis⟩ := extractRuns_spec inC1 hchR' hstart1 hlast1
        obtain ⟨hcr2_eq, _, _, hrun2_vis⟩ := extractRuns_spec inC2 hchR' hstart2 hlast2
        have hcrB_perm : (runsB.flatMap fun R => [R.inEdge, R.outEdge]).Perm
            (es.filter fun t => boxCrosses b t.2) := by
          rw [show runsB = extractRuns inB esR from rfl, hcrB_eq]; exact hesR_perm.filter _
        have hcr1_perm : (runs1.flatMap fun R => [R.inEdge, R.outEdge]).Perm
            (es.filter fun t => boxCrosses b.child1 t.2) := by
          rw [show runs1 = extractRuns inC1 esR from rfl, hcr1_eq]; exact hesR_perm.filter _
        have hcr2_perm : (runs2.flatMap fun R => [R.inEdge, R.outEdge]).Perm
            (es.filter fun t => boxCrosses b.child2 t.2) := by
          rw [show runs2 = extractRuns inC2 esR from rfl, hcr2_eq]; exact hesR_perm.filter _
        have hrunsB_ne : runsB ≠ [] := by
          obtain ⟨t', ht', htdst⟩ := hcyc_src_dst hc_es tT htT_mem
          obtain ⟨R, hR, _⟩ := hrunB_vis t' (hesR_perm.symm.mem_iff.mp ht')
            (by dsimp [inB]; rw [htdst]; exact htT_in)
          intro h0; dsimp only [runsB] at h0; rw [h0] at hR; simp at hR
        have hvpB : validPairs m0 (r0 + 4) pairs_b = true :=
          boxPairs_valid hm0 ha hvalid hport hcb heul_perm hrunsB_ne hcrB_perm
        -- Obtain child witnesses uniformly for empty (`mode = 0`) or nonempty (`mode = 2`) children
        have hw1_ex : ∃ (m1 : ℕ) (vis1' : List (Option ℕ)) (c1 : ℝ) (e1 : ℕ),
            (m1 = 0 ∨ m1 = 2) ∧
            (m1 = 0 → ∀ t ∈ es, b.child1.contains t.2.1.cell = false) ∧
            vis1'.Perm vis1 ∧ c1 ≤ cost1 ∧
            ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b.child1
              (((m1, vis1.any Option.isNone), boxPairs m0 b.child1 runs1), d1) vis1' c1 e1 := by
          by_cases h1 : ∀ t ∈ es, b.child1.contains t.2.1.cell = false
          · obtain ⟨hv1_nil, w1⟩ := ih1.1 h1
            have hr1_nil : runs1 = [] := by
              have hf : (es.filter fun t => boxCrosses b.child1 t.2) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht
                obtain ⟨t', ht', hsrc⟩ := hcyc_dst_src hc_es t ht
                rw [boxCrosses_eq]; simp [h1 t ht, hsrc ▸ h1 t' ht']
              rw [hf] at hcr1_perm
              have hfl0 := List.Perm.eq_nil hcr1_perm
              cases hq : runs1 with
              | nil => rfl
              | cons R _ => rw [hq] at hfl0; simp at hfl0
            have hp1_nil : boxPairs m0 b.child1 runs1 = [] := by
              rw [hr1_nil]; simp [boxPairs_eq, sortPairs_eq, sortPairSegs_eq]
            have hc1_nn : 0 ≤ cost1 := by
              dsimp only [cost1]; apply mul_nonneg (by positivity)
              exact List.sum_nonneg fun r hr => by
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
            refine ⟨0, [], 0, 0, Or.inl rfl, fun _ => h1, by rw [hv1_nil], hc1_nn, ?_⟩
            simpa [hv1_nil, d1, hp1_nil] using w1
          · push Not at h1
            obtain ⟨t1, ht1, ht1T⟩ := h1
            have ht1T' : b.child1.contains t1.2.1.cell = true := by
              cases h : b.child1.contains t1.2.1.cell
              · exact absurd h ht1T
              · rfl
            obtain ⟨vis1', c1, e1, hv1_p, hc1_le, w1⟩ :=
              ih1.2.2 esR hesR_perm ⟨t₀, ts, hesR_eq, hchR, hlastR⟩
                ⟨t₀, ts, hesR_eq, ((hpart _).2 ht₀F).1⟩ ⟨t1, ht1, ht1T'⟩
            exact ⟨2, vis1', c1, e1, Or.inr rfl, fun h0 => by omega, hv1_p, hc1_le, w1⟩
        have hw2_ex : ∃ (m2 : ℕ) (vis2' : List (Option ℕ)) (c2 : ℝ) (e2 : ℕ),
            (m2 = 0 ∨ m2 = 2) ∧
            (m2 = 0 → ∀ t ∈ es, b.child2.contains t.2.1.cell = false) ∧
            vis2'.Perm vis2 ∧ c2 ≤ cost2 ∧
            ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap b.child2
              (((m2, vis2.any Option.isNone), boxPairs m0 b.child2 runs2), d2) vis2' c2 e2 := by
          by_cases h2 : ∀ t ∈ es, b.child2.contains t.2.1.cell = false
          · obtain ⟨hv2_nil, w2⟩ := ih2.1 h2
            have hr2_nil : runs2 = [] := by
              have hf : (es.filter fun t => boxCrosses b.child2 t.2) = [] := by
                rw [List.filter_eq_nil_iff]; intro t ht
                obtain ⟨t', ht', hsrc⟩ := hcyc_dst_src hc_es t ht
                rw [boxCrosses_eq]; simp [h2 t ht, hsrc ▸ h2 t' ht']
              rw [hf] at hcr2_perm
              have hfl0 := List.Perm.eq_nil hcr2_perm
              cases hq : runs2 with
              | nil => rfl
              | cons R _ => rw [hq] at hfl0; simp at hfl0
            have hp2_nil : boxPairs m0 b.child2 runs2 = [] := by
              rw [hr2_nil]; simp [boxPairs_eq, sortPairs_eq, sortPairSegs_eq]
            have hc2_nn : 0 ≤ cost2 := by
              dsimp only [cost2]; apply mul_nonneg (by positivity)
              exact List.sum_nonneg fun r hr => by
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
            refine ⟨0, [], 0, 0, Or.inl rfl, fun _ => h2, by rw [hv2_nil], hc2_nn, ?_⟩
            simpa [hv2_nil, d2, hp2_nil] using w2
          · push Not at h2
            obtain ⟨t2, ht2, ht2T⟩ := h2
            have ht2T' : b.child2.contains t2.2.1.cell = true := by
              cases h : b.child2.contains t2.2.1.cell
              · exact absurd h ht2T
              · rfl
            obtain ⟨vis2', c2, e2, hv2_p, hc2_le, w2⟩ :=
              ih2.2.2 esR hesR_perm ⟨t₀, ts, hesR_eq, hchR, hlastR⟩
                ⟨t₀, ts, hesR_eq, ((hpart _).2 ht₀F).2⟩ ⟨t2, ht2, ht2T'⟩
            exact ⟨2, vis2', c2, e2, Or.inr rfl, fun h0 => by omega, hv2_p, hc2_le, w2⟩
        obtain ⟨m1, vis1', c1, e1, hm1, hm1_0, hv1_p, hc1_le, w1⟩ := hw1_ex
        obtain ⟨m2, vis2', c2, e2, hm2, hm2_0, hv2_p, hc2_le, w2⟩ := hw2_ex
        have hne00 : ¬ (m1 = 0 ∧ m2 = 0) := by
          rintro ⟨h01, h02⟩
          have h1 := hm1_0 h01 tT htT_mem
          have h2 := hm2_0 h02 tT htT_mem
          have := (hpart tT.2.1).1 htT_in
          rw [h1, h2] at this; exact Bool.noConfusion this
        have ha_le :
            (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length ≤ r0 + 4 := by
          cases hne1 : runs1 with
          | nil =>
            have : boxPairs m0 b.child1 [] = [] := by
              simp [boxPairs_eq, sortPairs_eq, sortPairSegs_eq]
            rw [this]; simp [liftedWalls_eq]
          | cons _ _ =>
            have hvp1 : validPairs m0 (r0 + 4) (boxPairs m0 b.child1 runs1) = true :=
              boxPairs_valid hm0 ha1 hvalid hport hcb heul_perm (by simp [hne1]) hcr1_perm
            have h1 := liftedWalls_length_le_sideCrossCount m0 b.isVert (boxPairs m0 b.child1 runs1)
            rw [validPairs_eq] at hvp1
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvp1
            have h2 := hvp1.2 (if b.isVert then 1 else 2) (by cases b.isVert <;> simp)
            rw [← hne1]; omega
        obtain ⟨π, wallIds, map1, map2, hsome1, hsome2, hwall_len, ha_le', hπ_perm, hπ_wall,
          hnd_w, hlen_w, hmem_w, hm1_p, hm2_p, hskel_eq, hmap_spec⟩ :=
          glueSkeleton_block_bridge hm0 ha hlf hnd_ids hval_e hport_e hcr1_perm hcr2_perm ha_le
        -- Split every parent run `R ∈ runsB` into alternating child blocks!
        set allBlocks := runsB.flatMap (splitRunBlocks inC1)
        have hbl_c1 : (allBlocks.filter Prod.fst).map Prod.snd = runs1 := by
          have h1 : (runsB.flatMap fun R => extractRuns inC1 R.allEdges) = runs1 :=
            extractRuns_flatMap_allEdges inB inC1 (fun v hv => ((hpart v).2 hv).1)
              hchR' hstartB hlastB
          rw [← h1]; dsimp only [allBlocks]
          rw [List.filter_flatMap, List.map_flatMap]
          refine List.flatMap_congr fun R hR => ?_
          have hvR := hrunB_val R hR
          exact (splitRunBlocks_open_spec inB inC1 inC2 hpart hvR.1 hvR.2.1 hvR.2.2.1
            hvR.2.2.2.2.1 hvR.2.2.2.2.2).2.1
        have hbl_c2 : (allBlocks.filter fun x => !x.1).map Prod.snd = runs2 := by
          have h2 : (runsB.flatMap fun R => extractRuns inC2 R.allEdges) = runs2 :=
            extractRuns_flatMap_allEdges inB inC2 (fun v hv => ((hpart v).2 hv).2)
              hchR' hstartB hlastB
          rw [← h2]; dsimp only [allBlocks]
          rw [List.filter_flatMap, List.map_flatMap]
          refine List.flatMap_congr fun R hR => ?_
          have hvR := hrunB_val R hR
          exact (splitRunBlocks_open_spec inB inC1 inC2 hpart hvR.1 hvR.2.1 hvR.2.2.1
            hvR.2.2.2.2.1 hvR.2.2.2.2.2).2.2
        obtain ⟨paired, hpaired_fst, hpaired_mem, hpaired_snd⟩ :=
          pair_blocks_with_segments (hm1_p.trans (by rw [← hbl_c1]))
            (hm2_p.trans (by rw [← hbl_c2]))
        -- Partition `paired` back per `R ∈ runsB` to obtain one chain per run
        have hchunk : ∀ (rs : List (BoxRun GVert))
            (ps : List ((Bool × BoxRun GVert) × (GlueEnd × GlueEnd))),
            ps.map Prod.fst = rs.flatMap (splitRunBlocks inC1) →
            (∀ R ∈ rs, R ∈ runsB) →
            (∀ x ∈ ps, (x.1.2, x.2) ∈ map1 ++ map2) →
            ∃ paths : List ((GlueEnd × GlueEnd) × List ℕ × List (GlueEnd × GlueEnd)),
              (∀ P ∈ paths, 0 < P.1.1.1 ∧ 0 < P.1.2.1 ∧ IsChain P.1.1 P.1.2 P.2.1 P.2.2) ∧
              (paths.map fun P => (P.1.1.2, P.1.2.2)) =
                rs.map (fun R => canonPair (runPair m0 b R)) ∧
              (paths.flatMap fun P => P.2.1).Perm
                ((rs.flatMap fun R => (splitRunBlocks inC1 R).tail).map
                  fun x => wallIds.idxOf x.2.inEdge.1) ∧
              (paths.flatMap fun P => P.2.2).Perm (ps.map Prod.snd) := by
          intro rs
          induction rs with
          | nil =>
            intro ps hps _ _
            have hnil : ps = [] := by simpa using hps
            subst hnil; exact ⟨[], by simp, rfl, by simp, by simp⟩
          | cons R rs ih =>
            intro ps hps hrs hpm
            set blR := splitRunBlocks inC1 R
            have hsplit_ps : ps = ps.take blR.length ++ ps.drop blR.length :=
              (List.take_append_drop _ _).symm
            have hfst_take : (ps.take blR.length).map Prod.fst = blR := by
              dsimp only [blR]; rw [List.map_take, hps, List.flatMap_cons, List.take_left]
            have hfst_drop :
                (ps.drop blR.length).map Prod.fst = rs.flatMap (splitRunBlocks inC1) := by
              dsimp only [blR]; rw [List.map_drop, hps, List.flatMap_cons, List.drop_left]
            have hvR := hrunB_val R (hrs R List.mem_cons_self)
            obtain ⟨⟨hdR, tlR, hblR_eq, hhdIn, hlastOut, haltR⟩, _, _⟩ :=
              splitRunBlocks_open_spec inB inC1 inC2 hpart hvR.1 hvR.2.1 hvR.2.2.1
                hvR.2.2.2.2.1 hvR.2.2.2.2.2
            have htake_ne : ps.take blR.length ≠ [] := by
              intro h0; rw [h0] at hfst_take; simp [blR, hblR_eq] at hfst_take
            obtain ⟨pHd, pTl, hp_eq⟩ := List.exists_cons_of_ne_nil htake_ne
            have hpf : pHd.1 = hdR ∧ pTl.map Prod.fst = tlR := by
              have h := hfst_take
              rw [hp_eq, List.map_cons, show blR = hdR :: tlR from hblR_eq,
                List.cons.injEq] at h
              exact h
            have htail_wall : ∀ x ∈ pTl, isWallEdge b x.1.2.inEdge = true := by
              intro x hx
              have hx_mem : x.1 ∈ (splitRunBlocks inC1 R).tail := by
                rw [hblR_eq, List.tail_cons, ← hpf.2]; exact List.mem_map_of_mem hx
              have hinR : x.1.2.inEdge ∈ R.innerEdges :=
                (splitRunBlocksGo_mem_inEdge inC1 R.innerEdges (inC1 R.inEdge.2.2) R.inEdge []
                  R.outEdge).2 x.1 hx_mem
              have hinB := hvR.2.2.2.2.2 _ hinR
              rw [isWallEdge_eq]; simp only [inB] at hinB; simp [hinB]
            obtain ⟨u, v, hu, hv, hch_R⟩ :=
              altBlocks_to_isChain (ps.take blR.length) pHd pTl hp_eq
                (by rw [hfst_take, show blR = hdR :: tlR from hblR_eq]; exact haltR)
                (fun x hx => hmap_spec (x.1.2, x.2) (hpm x (List.mem_of_mem_take hx)))
                htail_wall
            have hu_out : isWallEdge b pHd.1.2.inEdge = false := by
              rw [hpf.1, hhdIn]; rw [isWallEdge_eq]; simp [inB] at hvR; simp [hvR.2.1]
            have hv_out :
                isWallEdge b ((pHd :: pTl).getLast (List.cons_ne_nil _ _)).1.2.outEdge = false := by
              have hlast_fst : ((pHd :: pTl).getLast (List.cons_ne_nil _ _)).1 =
                  (hdR :: tlR).getLast (List.cons_ne_nil _ _) := by
                have hm : (pHd :: pTl).map Prod.fst = hdR :: tlR := by
                  rw [← hp_eq, hfst_take]; exact hblR_eq
                rw [← List.getLast_map (f := Prod.fst) (l := pHd :: pTl) (by simp)]
                congr 1
              rw [hlast_fst, hlastOut]; rw [isWallEdge_eq]; simp [inB] at hvR; simp [hvR.2.2.2.2.1]
            simp only [hu_out, Bool.false_eq_true, ↓reduceIte] at hu
            simp only [hv_out, Bool.false_eq_true, ↓reduceIte] at hv
            have hu2 : u.2 = boxPortalIdx m0 b R.inEdge.2 := by rw [hu.2, hpf.1, hhdIn]
            have hv2 : v.2 = boxPortalIdx m0 b R.outEdge.2 := by
              have hlast_fst : ((pHd :: pTl).getLast (List.cons_ne_nil _ _)).1 =
                  (hdR :: tlR).getLast (List.cons_ne_nil _ _) := by
                have hm : (pHd :: pTl).map Prod.fst = hdR :: tlR := by
                  rw [← hp_eq, hfst_take]; exact hblR_eq
                rw [← List.getLast_map (f := Prod.fst) (l := pHd :: pTl) (by simp)]
                congr 1
              rw [hv.2, hlast_fst, hlastOut]
            obtain ⟨restP, hrest_val, hrest_map, hrest_ks, hrest_es⟩ :=
              ih (ps.drop blR.length) hfst_drop
                (fun R' hR' => hrs R' (List.mem_cons_of_mem R hR'))
                (fun x hx => hpm x (List.mem_of_mem_drop hx))
            let ksR := pTl.map fun x => wallIds.idxOf x.1.2.inEdge.1
            let esR_seg := (ps.take blR.length).map Prod.snd
            let P_R : (GlueEnd × GlueEnd) × List ℕ × List (GlueEnd × GlueEnd) :=
              if u.2 ≤ v.2 then ((u, v), ksR, esR_seg)
              else ((v, u), ksR.reverse, esR_seg.reverse)
            refine ⟨P_R :: restP, ?_, ?_, ?_, ?_⟩
            · intro P hP
              rcases List.mem_cons.mp hP with rfl | hP'
              · dsimp only [P_R]; split_ifs
                · exact ⟨hu.1, hv.1, hch_R⟩
                · exact ⟨hv.1, hu.1, isChain_reverse hch_R⟩
              · exact hrest_val P hP'
            · simp only [List.map_cons, hrest_map, List.cons.injEq, and_true]
              dsimp only [P_R]; rw [canonPair_eq, runPair_eq]
              rw [hu2, hv2]
              split_ifs <;> simp [hu2, hv2]
            · simp only [List.flatMap_cons, List.map_append]
              have hks_eq : ksR =
                  (splitRunBlocks inC1 R).tail.map (fun x => wallIds.idxOf x.2.inEdge.1) := by
                dsimp only [ksR]; rw [show splitRunBlocks inC1 R = hdR :: tlR from hblR_eq,
                  List.tail_cons, ← hpf.2, List.map_map]; rfl
              have hks_p : P_R.2.1.Perm ksR := by
                dsimp only [P_R]; split_ifs
                · exact List.Perm.refl _
                · exact List.reverse_perm _
              exact (hks_p.trans (by rw [hks_eq])).append hrest_ks
            · simp only [List.flatMap_cons]
              have hes_p : P_R.2.2.Perm ((ps.take blR.length).map Prod.snd) := by
                dsimp only [P_R]; split_ifs
                · exact List.Perm.refl _
                · exact List.reverse_perm _
              rw [hsplit_ps, List.map_append]
              exact hes_p.append hrest_es
        obtain ⟨rawPaths, hraw_val, hraw_map, hraw_ks, hraw_es⟩ :=
          hchunk runsB paired hpaired_fst (fun _ h => h) hpaired_mem
        -- Reorder `rawPaths` to match `pairs_b` (`sortPairs`)!
        have hpB_perm : (rawPaths.map fun P => (P.1.1.2, P.1.2.2)).Perm pairs_b := by
          rw [hraw_map]
          have h1 : (runsB.map fun R => canonPair (runPair m0 b R)) =
              (runsB.map (runPair m0 b)).map canonPair := by rw [List.map_map]; rfl
          rw [h1]
          exact (sortPairs_perm (runsB.map (runPair m0 b))).symm
        obtain ⟨paths, hpaths_perm, hpaths_map⟩ := exists_perm_map_eq hpB_perm
        -- Show flattened internal wall slots permute `List.range wallIds.length`!
        have htail_perm_w : ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map
            fun x => x.2.inEdge.1).Perm wallIds := by
          have hperR : ∀ R ∈ runsB,
              ((splitRunBlocks inC1 R).tail.map fun x => x.2.inEdge) =
              (((splitRunBlocks inC1 R).filter Prod.fst).flatMap
                fun x => [x.2.inEdge, x.2.outEdge]).filter (isWallEdge b) := by
            intro R hR
            have hvR := hrunB_val R hR
            obtain ⟨⟨hdR, tlR, hblR_eq, hhdIn, hlastOut, haltR⟩, _, _⟩ :=
              splitRunBlocks_open_spec inB inC1 inC2 hpart hvR.1 hvR.2.1 hvR.2.2.1
                hvR.2.2.2.2.1 hvR.2.2.2.2.2
            refine openBlocks_tail_inEdges_eq_true_walls (splitRunBlocks inC1 R)
              (hblR_eq ▸ haltR) ?_ ?_ ?_
            · intro _; simp only [hblR_eq, List.head_cons, hhdIn]; rw [isWallEdge_eq]
              simp [inB] at hvR; simp [hvR.2.1]
            · intro _; simp only [hblR_eq, hlastOut]; rw [isWallEdge_eq]
              simp [inB] at hvR; simp [hvR.2.2.2.2.1]
            · intro x hx
              have hinR : x.2.inEdge ∈ R.innerEdges :=
                (splitRunBlocksGo_mem_inEdge inC1 R.innerEdges (inC1 R.inEdge.2.2) R.inEdge []
                  R.outEdge).2 x hx
              have hinB := hvR.2.2.2.2.2 _ hinR
              rw [isWallEdge_eq]; simp only [inB] at hinB; simp [hinB]
          have hfl_eq :
              ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map fun x => x.2.inEdge) =
              (runs1.flatMap fun R => [R.inEdge, R.outEdge]).filter (isWallEdge b) := by
            rw [List.map_flatMap, List.filter_flatMap, ← hbl_c1]; dsimp only [allBlocks]
            rw [List.filter_flatMap, List.map_flatMap, List.flatMap_assoc]
            refine List.flatMap_congr fun R hR => ?_
            rw [List.flatMap_map, ← List.filter_flatMap]
            exact hperR R hR
          have h1 :
              ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map
                fun x => x.2.inEdge.1) =
              ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map
                fun x => x.2.inEdge).map Prod.fst := by
            rw [List.map_map]; rfl
          rw [h1, hfl_eq]
          have h2 : ((runs1.flatMap fun R => [R.inEdge, R.outEdge]).filter (isWallEdge b)).Perm
              (es.filter fun t => boxCrosses b.child1 t.2 && isWallEdge b t) := by
            have := hcr1_perm.filter (isWallEdge b)
            rw [List.filter_filter] at this
            exact this.trans (List.Perm.of_eq (List.filter_congr fun t _ => Bool.and_comm _ _))
          exact (h2.map Prod.fst).trans hmem_w.symm
        have hpd : IsPathDecomp 0
            (liftedWalls m0 b.isVert true (boxPairs m0 b.child1 runs1)).length
            (glueSkeleton m0 b.isVert (boxPairs m0 b.child1 runs1)
              (boxPairs m0 b.child2 runs2) π) pairs_b := by
          refine ⟨paths, fun P hP => hraw_val P (hpaths_perm.mem_iff.mp hP), hpaths_map, ?_, ?_⟩
          · have h0 : ((List.range ((liftedWalls m0 b.isVert true
                  (boxPairs m0 b.child1 runs1)).length - 0)).map (· + 0)) =
                List.range wallIds.length := by rw [Nat.sub_zero, ← hlen_w]; simp
            rw [h0]
            have hidx_range : (wallIds.map wallIds.idxOf) = List.range wallIds.length := by
              apply List.ext_getElem
              · simp
              · intro i h1' h2'
                simp only [List.getElem_map, List.getElem_range]
                exact List.Nodup.idxOf_getElem hnd_w i (by simpa using h1')
            rw [← hidx_range]
            have h1 := (perm_flatMap_left hpaths_perm fun P => P.2.1).trans hraw_ks
            have h2 : ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map
                fun x => wallIds.idxOf x.2.inEdge.1) =
                ((runsB.flatMap fun R => (splitRunBlocks inC1 R).tail).map
                  fun x => x.2.inEdge.1).map wallIds.idxOf := by rw [List.map_map]; rfl
            rw [h2] at h1
            exact h1.trans (htail_perm_w.map wallIds.idxOf)
          · exact (perm_flatMap_left hpaths_perm fun P => P.2.2).trans
              (hraw_es.trans (hpaired_snd.trans (by rw [hskel_eq])))
        have hglue := glueColorStep_complete_paths (maxDem := maxDem) (rSide := r0 + 4)
          (hd1 := vis1.any Option.isNone) (hd2 := vis2.any Option.isNone)
          (d1 := d1) (d2 := d2) hm1 hm2 hne00 (hdem_add.symm ▸ hd_b_le) hsome1 hsome2
          hwall_len ha_le' hπ_perm hπ_wall hpd (sortPairs_canon_le _) (sortPairs_pairwise _) hvpB
        refine ⟨vis1' ++ vis2', c1 + c2, e1 + e2, (hv1_p.append hv2_p).trans hvis_perm,
          by linarith, ?_⟩
        rw [← hdem_add, ← hdep_or]
        exact ColorTreeWitness.node hlf w1 w2 hglue

/-! ### Single-Tour Witness Construction and Multi-Tour Simultaneous Theorem -/

/-- Builds a root `ColorTreeWitness` for a single patched Eulerian grid multigraph `H` (handling
both the degenerate empty case `H = []` and the general nonempty Eulerian circuit case). -/
theorem slice_tour_to_witness {h r0 m0 maxDem : ℕ} (hm0 : 1 ≤ m0) [DecidableEq GVert]
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun u v => (u, v) ∈ H) e.1 root)
    (hport : IsPortalAligned m0 h H) (hcb : IsCrossingBounded r0 h H)
    {visAll : List (Option ℕ)}
    (hvis_conn : ∀ o ∈ visAll,
      Relation.EqvGen (fun u v => (u, v) ∈ H) (GVert.leaf (ptMap o).1 (ptMap o).2) root)
    (hvis_dep : visAll.any Option.isNone = true)
    (hvis_in : ∀ o ∈ visAll, (ptMap o).1 < 2 * 2 ^ h ∧ (ptMap o).2 < 2 * 2 ^ h)
    (hvis_dem : ((visAll.filterMap id).map demMap).sum ≤ maxDem) :
    ∃ (vis' : List (Option ℕ)) (c : ℝ) (eCount : ℕ),
      vis'.Perm visAll ∧
      c ≤ 2 * (m0 : ℝ) * (H.map gEdgeCost).sum ∧
      ColorTreeWitness m0 (r0 + 4) maxDem ptMap demMap (rootDBox (2 ^ h))
        (((1, true), []), ((visAll.filterMap id).map demMap).sum) vis' c eCount := by
  cases hH_eq : H with
  | nil =>
    have hloc : ∀ o ∈ visAll, ptMap o = root.cell := by
      intro o ho
      have hc := hvis_conn o ho
      rw [hH_eq] at hc
      have htriv : ∀ u v : GVert,
          Relation.EqvGen (fun a b : GVert => (a, b) ∈ ([] : List (GVert × GVert))) u v →
            u = v := by
        intro u v h
        induction h with
        | rel _ _ hr => simp at hr
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have heq : GVert.leaf (ptMap o).1 (ptMap o).2 = root := htriv _ _ hc
      rw [← heq]; rfl
    obtain ⟨o₀, ho₀, _⟩ := List.any_eq_true.mp hvis_dep
    have hroot_in : (rootDBox (2 ^ h)).contains root.cell = true := by
      rw [← hloc o₀ ho₀]; rw [DBox.contains_eq, rootDBox_eq]
      have := hvis_in o₀ ho₀; simp only [decide_eq_true_eq]; omega
    have hw := colorTreeWitness_singleCell (m0 := m0) (rSide := r0 + 4) hloc hvis_dep rfl hvis_dem
      ((rootDBox (2 ^ h)).2.1 + (rootDBox (2 ^ h)).2.2) (rootDBox (2 ^ h))
      (DBox.valid_root h) (le_refl _) hroot_in
    exact ⟨visAll, 0, 0, List.Perm.refl _, by simp, hw⟩
  | cons e₀ es₀ =>
    have hH_ne : H ≠ [] := by rw [hH_eq]; exact List.cons_ne_nil _ _
    have heul := isEulerCircuit_eulerCircuit heven hconn
    set w := eulerCircuit H root
    have hcp_ne : w.consecutivePairs ≠ [] := by
      intro h0
      have hlen := heul.perm.length_eq
      simp only [h0, List.map_nil, List.length_nil, List.length_map] at hlen
      exact hH_ne (List.eq_nil_of_length_eq_zero hlen.symm)
    have hw_len2 : 2 ≤ w.length := by
      cases hw1 : w with
      | nil => rw [hw1] at hcp_ne; simp [List.consecutivePairs] at hcp_ne
      | cons a as =>
        cases as with
        | nil => rw [hw1] at hcp_ne; simp [List.consecutivePairs] at hcp_ne
        | cons _ _ => simp
    set cyc := w.dropLast
    have hcyc_ne : cyc ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [cyc] at this; omega
    have hw_eq_cyc : w = cyc ++ [root] := by
      have hne : w ≠ [] := by intro h0; rw [h0] at hw_len2; simp at hw_len2
      have hlast : w.getLast hne = root := by
        have h := heul.getLast
        rw [List.getLast?_eq_some_getLast hne] at h; exact Option.some.inj h
      simpa [cyc, hlast] using (List.dropLast_append_getLast hne).symm
    have hcyc_edges_eq : cycEdges cyc = w.consecutivePairs := by
      cases hq : cyc with
      | nil => exact absurd hq hcyc_ne
      | cons v₀ vs =>
        have hv0 : v₀ = root := by
          have h := heul.head
          rw [hw_eq_cyc, hq, List.cons_append, List.head?_cons] at h
          exact Option.some.inj h
        rw [hw_eq_cyc, hq, hv0]; rfl
    set es := cycIdxEdges cyc
    have hc_es : IsCyclicChain es := cycIdxEdges_isCyclicChain hcyc_ne
    have hnd_ids : (es.map Prod.fst).Nodup := cycIdxEdges_nodup_ids cyc
    have heul_perm : ((es.map Prod.snd).map undirected).Perm (H.map undirected) := by
      rw [cycIdxEdges_map_snd, hcyc_edges_eq]; exact heul.perm
    have hvis_hit : ∀ o ∈ visAll, ∃ t ∈ es, t.2.2 = GVert.leaf (ptMap o).1 (ptMap o).2 := by
      intro o ho
      have hmem_w : GVert.leaf (ptMap o).1 (ptMap o).2 ∈ w :=
        mem_of_isEulerCircuit heul (hvis_conn o ho)
      have hmem_cyc : GVert.leaf (ptMap o).1 (ptMap o).2 ∈ cyc := by
        rw [hw_eq_cyc, List.mem_append, List.mem_singleton] at hmem_w
        rcases hmem_w with h | h
        · exact h
        · rw [h]
          cases hq : cyc with
          | nil => exact absurd hq hcyc_ne
          | cons v₀ vs =>
            have hv0 : v₀ = root := by
              have hh := heul.head
              rw [hw_eq_cyc, hq, List.cons_append, List.head?_cons] at hh
              exact Option.some.inj hh
            rw [← hv0]; exact List.mem_cons_self
      exact (cycIdxEdges_mem_verts_iff hcyc_ne _).mp hmem_cyc
    have hallT : ∀ t ∈ es, (rootDBox (2 ^ h)).contains t.2.1.cell = true := by
      intro t ht
      have hmem : undirected t.2 ∈ H.map undirected :=
        heul_perm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem ht))
      obtain ⟨e, heH, heq⟩ := List.mem_map.mp hmem
      simp only [undirected, Sym2.eq_iff] at heq
      have hve := hvalid e heH
      have h1in : t.2.1.inGrid (2 ^ h) := by
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [← h1]; exact hve.1
        · rw [← h2]; exact hve.2.1
      rw [DBox.contains_eq, rootDBox_eq]; simp only [decide_eq_true_eq]
      cases hq : t.2.1 with
      | leaf cx cy =>
        rw [hq] at h1in; simp only [GVert.cell_leaf]
        exact ⟨Nat.zero_le _, by simpa using h1in.1, Nat.zero_le _, by simpa using h1in.2⟩
      | port cx cy s c =>
        rw [hq] at h1in; simp only [GVert.cell_port]
        exact ⟨Nat.zero_le _, by simpa using h1in.1, Nat.zero_le _, by simpa using h1in.2.1⟩
    obtain ⟨vis', c, eCount, hv_p, hc_le, hw⟩ :=
      (slice_box_witness hm0 hvalid hport hcb hc_es hnd_ids heul_perm hvis_hit hvis_dep hvis_dem
        ((rootDBox (2 ^ h)).2.1 + (rootDBox (2 ^ h)).2.2) (rootDBox (2 ^ h))
        (DBox.aligned_root h) (le_refl _)).2.1 hallT
    have hvis_root : visAll.filter (fun o => (rootDBox (2 ^ h)).contains (ptMap o)) = visAll := by
      refine List.filter_eq_self.mpr fun o ho => ?_
      rw [DBox.contains_eq, rootDBox_eq]; simp only [decide_eq_true_eq]
      have := hvis_in o ho; omega
    have hcost_root :
        ((es.filter fun t => (rootDBox (2 ^ h)).contains t.2.1.cell &&
            (rootDBox (2 ^ h)).contains t.2.2.cell).map fun t => gEdgeCost t.2).sum =
          (H.map gEdgeCost).sum := by
      have hflt : (es.filter fun t => (rootDBox (2 ^ h)).contains t.2.1.cell &&
            (rootDBox (2 ^ h)).contains t.2.2.cell) = es := by
        refine List.filter_eq_self.mpr fun t ht => ?_
        have h1 := hallT t ht
        have hmem : undirected t.2 ∈ H.map undirected :=
          heul_perm.mem_iff.mp (List.mem_map_of_mem (List.mem_map_of_mem ht))
        obtain ⟨e, heH, heq⟩ := List.mem_map.mp hmem
        simp only [undirected, Sym2.eq_iff] at heq
        have hve := hvalid e heH
        have h2in : t.2.2.inGrid (2 ^ h) := by
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact hve.2.1
          · rw [← h1]; exact hve.1
        have h2 : (rootDBox (2 ^ h)).contains t.2.2.cell = true := by
          rw [DBox.contains_eq, rootDBox_eq]; simp only [decide_eq_true_eq]
          cases hq : t.2.2 with
          | leaf cx cy =>
            rw [hq] at h2in; simp only [GVert.cell_leaf]
            exact ⟨Nat.zero_le _, by simpa using h2in.1, Nat.zero_le _, by simpa using h2in.2⟩
          | port cx cy s c =>
            rw [hq] at h2in; simp only [GVert.cell_port]
            exact ⟨Nat.zero_le _, by simpa using h2in.1, Nat.zero_le _, by simpa using h2in.2.1⟩
        simp [h1, h2]
      rw [hflt]
      have h1 : (es.map fun t => gEdgeCost t.2) = (w.consecutivePairs.map gEdgeCost) := by
        rw [← hcyc_edges_eq, ← cycIdxEdges_map_snd cyc, List.map_map]; rfl
      rw [h1]
      exact sum_map_consecutivePairs_eq (δ := fun u v => dist u.pos v.pos)
        (fun a b => dist_comm a.pos b.pos) heul
    rw [hvis_root] at hv_p hw
    rw [hcost_root, hH_eq] at hc_le
    exact ⟨vis', c, eCount, hv_p, hc_le, hw⟩

private theorem gvert_leaf_dist_eq (p q : ℕ × ℕ) :
    dist (GVert.leaf p.1 p.2).pos (GVert.leaf q.1 q.2).pos =
      dist (natPtToPlane p) (natPtToPlane q) := by
  rw [dist_eq_sqrt_plane, dist_eq_sqrt_plane]
  simp only [GVert.pos_leaf, natPtToPlane_eq, mkPlane_zero, mkPlane_one]
  congr 1; ring

private theorem cyclePairs_tourCost_eq (O : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ((cyclePairs (O :: l)).map fun pq =>
      dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum =
    tourCostPoints (natPtToPlane O) (l.map natPtToPlane) := by
  have h1 : ((cyclePairs (O :: l)).map fun pq =>
      dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos) =
      ((cyclePairs (O :: l)).map fun pq => dist (natPtToPlane pq.1) (natPtToPlane pq.2)) :=
    List.map_congr_left fun pq _ => gvert_leaf_dist_eq pq.1 pq.2
  rw [h1]
  cases l with
  | nil => simp [cyclePairs_cons, List.consecutivePairs, tourCostPoints_nil]
  | cons p ps =>
    rw [List.map_cons, tourCostPoints_cons]
    have hwalk : ∀ (a : ℕ × ℕ) (m : List (ℕ × ℕ)),
        (((a :: m).consecutivePairs ++ [((a :: m).getLast (List.cons_ne_nil a m), O)]).map
          fun pq => dist (natPtToPlane pq.1) (natPtToPlane pq.2)).sum =
        walkCostPoints (natPtToPlane a) (m.map natPtToPlane) (natPtToPlane O) := by
      intro a m
      induction m generalizing a with
      | nil => simp [List.consecutivePairs, walkCostPoints_nil]
      | cons b bs ih =>
        have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
        rw [hcp, List.cons_append, List.map_cons, List.sum_cons, List.getLast_cons_cons,
          ih b, List.map_cons, walkCostPoints_cons]
    simpa [cyclePairs_cons] using hwalk O (p :: ps)

/-- Main multi-tour Arora–Asano dissection tree witness theorem:
Given any collection of feasible CVRP tours `tours` on grid cells `{0, ..., 2^h - 1}²`, `r0 ≥ 3`,
and `k_m : ℕ` (`m0 = 2^k_m`), there exists a single shift `(a, b) ∈ {0, ..., 2^h - 1}²` and one
inductive `ColorTreeWitness` per tour with total scaled cost at most
`2 * 2^k_m * (1 + √2 * (8 / (r0 - 1) + (h + 1) / 2^k_m)) * ∑ tourCost(T_i)`. -/
theorem exists_good_shift_treeWitnesses {h r0 k_m maxDem : ℕ} (hr0 : 3 ≤ r0)
    (depotPt : ℕ × ℕ) (hdep_lt : depotPt.1 < 2 ^ h ∧ depotPt.2 < 2 ^ h)
    (termPt : ℕ → ℕ × ℕ) (demMap : ℕ → ℕ)
    (tours : List (List ℕ))
    (hterm_lt : ∀ t ∈ tours, ∀ j ∈ t, (termPt j).1 < 2 ^ h ∧ (termPt j).2 < 2 ^ h)
    (hdem_le : ∀ t ∈ tours, (t.map demMap).sum ≤ maxDem) :
    ∃ (a b : ℕ) (witnesses : List (List (Option ℕ) × ℝ × ℕ)),
      a < 2 ^ h ∧ b < 2 ^ h ∧
      witnesses.length = tours.length ∧
      (let ptMap : Option ℕ → ℕ × ℕ :=
          fun o => o.elim (depotPt.1 + a, depotPt.2 + b)
            (fun j => ((termPt j).1 + a, (termPt j).2 + b));
        (∀ (i : ℕ) (hi : i < tours.length) (hi' : i < witnesses.length),
          let t := tours[i]'hi
          let w := witnesses[i]'hi'
          w.1.Perm (none :: t.map some) ∧
          ColorTreeWitness (2 ^ k_m) (r0 + 4) maxDem ptMap demMap (rootDBox (2 ^ h))
            (((1, true), []), (t.map demMap).sum) w.1 w.2.1 w.2.2) ∧
        (witnesses.map fun w => w.2.1).sum ≤
          2 * ((2 ^ k_m : ℕ) : ℝ) *
            (1 + Real.sqrt 2 *
              (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ))) *
            (tours.map fun t =>
              tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum) := by
  classical
  set ptTours : List ((ℕ × ℕ) × List (ℕ × ℕ)) :=
    tours.map fun t => (depotPt, t.map termPt)
  have hpt_b : ∀ pt ∈ ptTours, ∀ p ∈ pt.1 :: pt.2, p.1 < 2 ^ h ∧ p.2 < 2 ^ h := by
    intro pt hpt p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpt
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hdep_lt
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
      exact hterm_lt t ht j hj
  obtain ⟨a, b, patched, ha_lt, hb_lt, hlen_p, hspec_p, hcost_p⟩ :=
    exists_good_shift_patched_tours (k_m := k_m) hr0 ptTours hpt_b
  let ptMap : Option ℕ → ℕ × ℕ :=
    fun o => o.elim (depotPt.1 + a, depotPt.2 + b)
      (fun j => ((termPt j).1 + a, (termPt j).2 + b))
  have hbuild : ∀ (k : ℕ) (hk : k ≤ tours.length),
      ∃ ws : List (List (Option ℕ) × ℝ × ℕ),
        ws.length = k ∧
        (∀ (i : ℕ) (hi : i < k) (hi' : i < ws.length),
          let t := tours[i]'(by omega)
          let w := ws[i]'hi'
          w.1.Perm (none :: t.map some) ∧
          ColorTreeWitness (2 ^ k_m) (r0 + 4) maxDem ptMap demMap (rootDBox (2 ^ h))
            (((1, true), []), (t.map demMap).sum) w.1 w.2.1 w.2.2) ∧
        (ws.map fun w => w.2.1).sum ≤
          2 * ((2 ^ k_m : ℕ) : ℝ) *
            ((patched.take k).map fun H => (H.map gEdgeCost).sum).sum := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, fun _ hi _ => by omega, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨ws, hlen_ws, hspec_ws, hcost_ws⟩ := ih (by omega)
      have hk_pt : k < ptTours.length := by simpa [ptTours] using hk
      have hk_p : k < patched.length := by rw [hlen_p]; exact hk_pt
      have hsp := hspec_p k hk_pt hk_p
      set t := tours[k]'(by omega)
      set H := patched[k]'hk_p
      have hpt_k : ptTours[k]'hk_pt = (depotPt, t.map termPt) := by simp [ptTours, t]
      rw [hpt_k] at hsp
      set visAll : List (Option ℕ) := none :: t.map some
      have hfm : visAll.filterMap id = t := by simp [visAll]
      have hvis_conn : ∀ o ∈ visAll,
          Relation.EqvGen (fun u v => (u, v) ∈ H) (GVert.leaf (ptMap o).1 (ptMap o).2)
            (GVert.leaf (depotPt.1 + a) (depotPt.2 + b)) := by
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact hsp.2.2.1 depotPt List.mem_cons_self
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho'
          exact hsp.2.2.1 (termPt j) (List.mem_cons_of_mem _ (List.mem_map_of_mem hj))
      have hvis_in : ∀ o ∈ visAll, (ptMap o).1 < 2 * 2 ^ h ∧ (ptMap o).2 < 2 * 2 ^ h := by
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · dsimp [ptMap]; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho'
          have := hterm_lt t (List.getElem_mem _) j hj
          dsimp [ptMap]; omega
      obtain ⟨vis', c, eCount, hv_p, hc_le, hw⟩ :=
        slice_tour_to_witness (m0 := 2 ^ k_m) (maxDem := maxDem) Nat.one_le_two_pow
          hsp.1 hsp.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2
          hvis_conn (by simp [visAll]) hvis_in (by rw [hfm]; exact hdem_le t (List.getElem_mem _))
      rw [hfm] at hw
      refine ⟨ws ++ [(vis', c, eCount)], by simp [hlen_ws], ?_, ?_⟩
      · intro i hi hi'
        by_cases hik : i < k
        · have hget : (ws ++ [(vis', c, eCount)])[i]'hi' =
              ws[i]'(by omega) := List.getElem_append_left (by omega)
          simpa [hget] using hspec_ws i hik (by omega)
        · have hik_eq : i = k := by omega
          subst hik_eq
          have hget : (ws ++ [(vis', c, eCount)])[i]'hi' = (vis', c, eCount) := by
            simp [hlen_ws]
          simpa [hget] using ⟨hv_p, hw⟩
      · have htake : patched.take (k + 1) = patched.take k ++ [H] :=
          List.take_succ_eq_append_getElem hk_p
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, mul_add]
        linarith
  obtain ⟨ws, hlen_ws, hspec_ws, hcost_ws⟩ := hbuild tours.length (le_refl _)
  have htake_all : patched.take tours.length = patched :=
    List.take_of_length_le (by rw [hlen_p]; simp [ptTours])
  rw [htake_all] at hcost_ws
  have htour_sum_eq :
      (ptTours.map fun pt =>
        ((cyclePairs (pt.1 :: pt.2)).map fun pq =>
          dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum).sum =
      (tours.map fun t =>
        tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum := by
    dsimp only [ptTours]; rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => cyclePairs_tourCost_eq depotPt (t.map termPt)
  refine ⟨a, b, ws, ha_lt, hb_lt, hlen_ws, fun i hi hi' => hspec_ws i hi hi', ?_⟩
  rw [htour_sum_eq] at hcost_p
  calc (ws.map fun w => w.2.1).sum
      ≤ 2 * ((2 ^ k_m : ℕ) : ℝ) * (patched.map fun H => (H.map gEdgeCost).sum).sum := hcost_ws
    _ ≤ 2 * ((2 ^ k_m : ℕ) : ℝ) *
          ((1 + Real.sqrt 2 *
            (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ))) *
          (tours.map fun t =>
            tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum) :=
        mul_le_mul_of_nonneg_left hcost_p (by positivity)
    _ = _ := by ring

end Papers.arxiv_2209_05520
