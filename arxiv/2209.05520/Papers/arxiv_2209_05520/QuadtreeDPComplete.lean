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

public import Papers.arxiv_2209_05520.QuadtreeDPSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completeness of the Arora–Asano Bottom-Up Dynamic Program

Proves bottom-up completeness of `runShiftDP` and `extractRootSol` with respect to simultaneous
`K`-color dissection tree witnesses (`ColorTreeWitness`):

- `KBoxWitness`: `K`-color simultaneous `ColorTreeWitness` bundle at a dissection box `b`.
- `trivialDepotWitness`: zero-cost depot-only closed padding witness for `OPT.length < K`.
- `extractRootSol_complete`: for any `m ≤ K` valid root `ColorTreeWitness`es partitioning `items`,
  `extractRootSol` returns `some (natCost, S)` with `natCost ≤ prec * ∑ costs + ∑ edges`.
-/

public section

namespace Papers.arxiv_2209_05520

/-- Simultaneous `K`-color `ColorTreeWitness` bundle at a dissection box `b`. -/
structure KBoxWitness (K m0 rSide maxDem : ℕ) (ptMap : Option ℕ → ℕ × ℕ) (demMap : ℕ → ℕ)
    (items : List ((ℕ × ℕ) × (ℕ × ℕ))) (b : DBox) where
  /-- Single-color DP states for all `K` colors. -/
  sts : List ColorState
  /-- Visited `(Option ℕ)` lists inside `b` for all `K` colors. -/
  viss : List (List (Option ℕ))
  /-- Real scaled-coordinate cost bounds for all `K` colors. -/
  costs : List ℝ
  /-- Leaf edge-count bounds for all `K` colors. -/
  edges : List ℕ
  /-- Length of `sts`. -/
  hsts_len : sts.length = K
  /-- Length of `viss`. -/
  hviss_len : viss.length = K
  /-- Length of `costs`. -/
  hcosts_len : costs.length = K
  /-- Length of `edges`. -/
  hedges_len : edges.length = K
  /-- Per-color `ColorTreeWitness` certificate. -/
  hwit : ∀ c < K, ColorTreeWitness m0 rSide maxDem ptMap demMap b
    (sts.getD c (((0, false), []), 0)) (viss.getD c []) (costs.getD c 0) (edges.getD c 0)
  /-- Exact partition of all terminals of `items` falling inside `b`. -/
  hcov : (viss.flatten.filterMap id).Perm
    ((items.filter fun it => b.contains it.1).map fun it => it.2.1)
  /-- Depot presence in every color whenever `b` contains `ptMap none`. -/
  hdep : b.contains (ptMap none) = true → ∀ c < K, none ∈ viss.getD c []

private theorem ColorTreeWitness.mem_vis_contains {m0 rSide maxDem : ℕ}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {b : DBox} (hv : b.Valid)
    {st : ColorState} {vis : List (Option ℕ)} {c : ℝ} {e : ℕ}
    (w : ColorTreeWitness m0 rSide maxDem ptMap demMap b st vis c e) :
    ∀ o ∈ vis, b.contains (ptMap o) = true := by
  induction w with
  | leafZero => intro _ h; simp at h
  | @leafClosed b hleaf vis _ hloc _ _ _ =>
    intro o ho
    have hpos : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    have hle : b.2.1 ≤ 1 ∧ b.2.2 ≤ 1 := by
      rw [DBox.isLeaf_eq] at hleaf; simpa using hleaf
    rw [leaf_contains_eq_decide (by omega) (by omega), hloc o ho]; simp
  | @leafOpen b hleaf _ vis _ _ _ hloc _ _ _ =>
    intro o ho
    have hpos : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
      rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
        exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩
    have hle : b.2.1 ≤ 1 ∧ b.2.2 ≤ 1 := by
      rw [DBox.isLeaf_eq] at hleaf; simpa using hleaf
    rw [leaf_contains_eq_decide (by omega) (by omega), hloc o ho]; simp
  | @node b hnot _ _ _ _ _ _ _ _ _ w1 w2 _ ih1 ih2 =>
    obtain ⟨hv1, hv2, _, _⟩ := DBox.valid_children hv hnot
    intro o ho
    obtain ⟨hiff, _⟩ := DBox.contains_children_iff hv hnot (ptMap o)
    rcases List.mem_append.mp ho with h1 | h2
    · exact hiff.mpr (Or.inl (ih1 hv1 o h1))
    · exact hiff.mpr (Or.inr (ih2 hv2 o h2))

private theorem ColorTreeWitness.leaf_dem {m0 rSide maxDem : ℕ}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {b : DBox} (hleaf : b.isLeaf = true)
    {st : ColorState} {vis : List (Option ℕ)} {c : ℝ} {e : ℕ}
    (w : ColorTreeWitness m0 rSide maxDem ptMap demMap b st vis c e) :
    st.2 = ((vis.filterMap id).map demMap).sum ∧ st.2 ≤ maxDem := by
  cases w with
  | leafZero => exact ⟨by simp, Nat.zero_le _⟩
  | leafClosed _ _ _ hdem hdle => exact ⟨hdem, hdle⟩
  | leafOpen _ _ _ hdem hdle _ => exact ⟨hdem, hdle⟩
  | node hnot _ _ _ => rw [hleaf] at hnot; cases hnot

private theorem leafColorOptions_complete {prec m0 rSide maxDem : ℕ}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {depotCell : ℕ × ℕ} {b : DBox}
    (hleaf : b.isLeaf = true) (hdep_pt : ptMap none = depotCell)
    {st : ColorState} {vis : List (Option ℕ)} {cost : ℝ} {edge : ℕ}
    (w : ColorTreeWitness m0 rSide maxDem ptMap demMap b st vis cost edge)
    (hdep : b.1 = depotCell → none ∈ vis)
    (visAssign : List (Option ℕ)) :
    let hasTerm := !(vis.filterMap id).isEmpty
    let d := ((vis.filterMap id).map demMap).sum
    ∃ o ∈ leafColorOptions prec m0 b (allValidPairs m0 rSide)
        (decide (b.1 = depotCell)) hasTerm d visAssign,
      o.1 = st ∧ (o.2.1 : ℝ) ≤ (prec : ℝ) * cost + (edge : ℝ) := by
  intro hasTerm d
  have hvp_pos : ∀ ps ∈ allValidPairs m0 rSide, 0 < ps.length := fun ps hps => by
    rw [allValidPairs_eq] at hps
    have hv := (List.mem_filter.mp hps).2
    rw [validPairs_eq] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
  cases w with
  | node hnot _ _ _ => rw [hleaf] at hnot; cases hnot
  | leafZero =>
    have hnotdep : b.1 ≠ depotCell := fun heq => by have := hdep heq; simp at this
    rw [leafColorOptions_eq]
    simp only [decide_eq_false hnotdep, Bool.false_eq_true, ↓reduceIte, hasTerm,
      List.filterMap_nil, List.isEmpty_nil, Bool.not_true, Bool.not_false]
    exact ⟨((((0, false), []), 0), (0, [])), List.mem_cons_self, rfl, by simp⟩
  | @leafClosed _ _ _ d0 hloc hdep_any hdem _ =>
    have hbeq : b.1 = depotCell := by
      obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hdep_any
      have hx0 : x = none := Option.isNone_iff_eq_none.mp hxn
      subst hx0
      exact (hloc none hx).symm.trans hdep_pt
    have hd_eq : d = d0 := hdem.symm
    rw [leafColorOptions_eq]
    simp only [hbeq, decide_true, ↓reduceIte]
    exact ⟨((((1, true), []), d), (0, [none :: visAssign])), List.mem_cons_self,
      by simp [hd_eq], by simp⟩
  | @leafOpen _ _ pairs _ d0 _ hpairs hloc hdem _ hcost =>
    have hd_eq : d = d0 := hdem.symm
    have hps_pos := hvp_pos pairs hpairs
    by_cases hbeq : b.1 = depotCell
    · have hnone : none ∈ vis := hdep hbeq
      have hany : vis.any Option.isNone = true :=
        List.any_eq_true.mpr ⟨none, hnone, rfl⟩
      have hne : (!vis.isEmpty) = true := by
        cases vis with | nil => simp at hnone | cons _ _ => rfl
      rw [leafColorOptions_eq]
      simp only [hbeq, decide_true, ↓reduceIte]
      refine ⟨((((2, true), pairs), d),
          (leafPairsNatCost prec m0 b pairs true,
            leafDetourWalks prec m0 b pairs true (none :: visAssign))),
        List.mem_cons_of_mem _ (List.mem_map_of_mem hpairs),
        by simp [hany, hd_eq], ?_⟩
      have hc := leafPairsNatCost_complete prec m0 b hps_pos true
      rw [hne] at hcost
      have hmul : (prec : ℝ) * leafPairsRealCost m0 b pairs true ≤ (prec : ℝ) * cost :=
        mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg prec)
      linarith
    · have hno_none : ∀ o ∈ vis, o ≠ none := fun o ho heq => by
        subst heq; exact hbeq ((hloc none ho).symm.trans hdep_pt)
      have hany : vis.any Option.isNone = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp h
        exact hno_none x hx (Option.isNone_iff_eq_none.mp hxn)
      have hfm_emp : (vis.filterMap id).isEmpty = vis.isEmpty := by
        cases vis with
        | nil => rfl
        | cons o os =>
          cases o with
          | none => exact absurd rfl (hno_none none List.mem_cons_self)
          | some j => simp
      have hht_eq : hasTerm = !vis.isEmpty := by simp only [hasTerm, hfm_emp]
      rw [leafColorOptions_eq]
      simp only [decide_eq_false hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hht : hasTerm = true
      · have hnot : (!hasTerm) = false := by simp [hht]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        have hne : (!vis.isEmpty) = true := hht_eq ▸ hht
        refine ⟨((((2, false), pairs), d),
            (leafPairsNatCost prec m0 b pairs true,
              leafDetourWalks prec m0 b pairs true visAssign)),
          List.mem_map_of_mem hpairs, by simp [hany, hd_eq], ?_⟩
        have hc := leafPairsNatCost_complete prec m0 b hps_pos true
        rw [hne] at hcost
        have hmul : (prec : ℝ) * leafPairsRealCost m0 b pairs true ≤ (prec : ℝ) * cost :=
          mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg prec)
        linarith
      · have hhtF : hasTerm = false := Bool.eq_false_iff.mpr hht
        have hnot : (!hasTerm) = true := by simp [hhtF]
        simp only [hnot, ↓reduceIte]
        have hvis_nil : vis = [] := by
          cases vis with
          | nil => rfl
          | cons _ _ => simp [hht_eq] at hhtF
        subst hvis_nil
        have hd0 : d0 = 0 := by simpa using hdem
        refine ⟨((((2, false), pairs), 0),
            (leafPairsNatCost prec m0 b pairs false,
              leafDetourWalks prec m0 b pairs false [])),
          List.mem_cons_of_mem _ (List.mem_map_of_mem hpairs),
          by simp [hany, hd0], ?_⟩
        have hc := leafPairsNatCost_complete prec m0 b hps_pos false
        simp only [List.isEmpty_nil, Bool.not_true] at hcost
        have hmul : (prec : ℝ) * leafPairsRealCost m0 b pairs false ≤ (prec : ℝ) * cost :=
          mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg prec)
        linarith

private theorem expandLeafK_complete {prec m0 rSide maxDem : ℕ}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {depotCell : ℕ × ℕ} {b : DBox}
    (hleaf : b.isLeaf = true) (hdep_pt : ptMap none = depotCell) :
    ∀ (k : ℕ) (sts : List ColorState) (viss : List (List (Option ℕ)))
      (costs : List ℝ) (edges : List ℕ)
      (bs : List Bool) (ds : List ℕ) (vsAssign : List (List (Option ℕ))),
      sts.length = k → viss.length = k → costs.length = k → edges.length = k →
      bs.length = k → ds.length = k → vsAssign.length = k →
      (∀ c < k, ColorTreeWitness m0 rSide maxDem ptMap demMap b
        (sts.getD c (((0, false), []), 0)) (viss.getD c []) (costs.getD c 0) (edges.getD c 0)) →
      (∀ c < k, b.1 = depotCell → none ∈ viss.getD c []) →
      (∀ c < k, bs.getD c false = !((viss.getD c []).filterMap id).isEmpty) →
      (∀ c < k, ds.getD c 0 = (((viss.getD c []).filterMap id).map demMap).sum) →
      ∃ e ∈ expandLeafK prec m0 b (allValidPairs m0 rSide) (decide (b.1 = depotCell))
          k bs ds vsAssign,
        e.1 = sts ∧ (e.2.1 : ℝ) ≤ (prec : ℝ) * costs.sum + (edges.sum : ℝ) := by
  intro k; induction k with
  | zero =>
    intro sts viss costs edges bs ds vsAssign hsts _ hcosts hedges _ _ _ _ _ _ _
    cases sts with | cons _ _ => simp at hsts | nil =>
    cases costs with | cons _ _ => simp at hcosts | nil =>
    cases edges with | cons _ _ => simp at hedges | nil =>
    exact ⟨([], (0, [])), by simp, rfl, by simp⟩
  | succ k ih =>
    intro sts viss costs edges bs ds vsAssign hsts hviss hcosts hedges hbs hds hvs
      hwit hdep hbs_eq hds_eq
    cases sts with | nil => simp at hsts | cons s0 ss =>
    cases viss with | nil => simp at hviss | cons v0 vs =>
    cases costs with | nil => simp at hcosts | cons r0 rs =>
    cases edges with | nil => simp at hedges | cons e0 es =>
    cases bs with | nil => simp at hbs | cons b0 bs' =>
    cases ds with | nil => simp at hds | cons d0 ds' =>
    cases vsAssign with | nil => simp at hvs | cons va0 vas' =>
    have hw0 := hwit 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at hw0
    have hdep0 := hdep 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at hdep0
    have hb0 := hbs_eq 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at hb0
    have hd0 := hds_eq 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at hd0
    obtain ⟨o, ho, ho_st, ho_cost⟩ := leafColorOptions_complete (prec := prec) hleaf hdep_pt
      hw0 hdep0 va0
    rw [← hb0, ← hd0] at ho
    obtain ⟨r, hr, hr_st, hr_cost⟩ := ih ss vs rs es bs' ds' vas'
      (by simpa using hsts) (by simpa using hviss) (by simpa using hcosts)
      (by simpa using hedges) (by simpa using hbs) (by simpa using hds) (by simpa using hvs)
      (fun c hc => by simpa only [List.getD_cons_succ] using hwit (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hdep (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hbs_eq (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hds_eq (c + 1) (Nat.succ_lt_succ hc))
    refine ⟨(o.1 :: r.1, (o.2.1 + r.2.1, o.2.2 :: r.2.2)), ?_, ?_, ?_⟩
    · simp only [expandLeafK_succ, List.headD_cons, List.tail_cons, List.mem_flatMap,
        List.mem_map]
      exact ⟨o, ho, r, hr, rfl⟩
    · simp [ho_st, hr_st]
    · simp only [List.sum_cons, Nat.cast_add, mul_add]; linarith

private theorem leafBoxEntries_complete {K rSide prec m0 maxDem : ℕ}
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {b : DBox}
    (hw : b.2.1 = 1) (hh : b.2.2 = 1)
    (hdep_pt : ptMap none = depotCell)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1)
    (W : KBoxWitness K m0 rSide maxDem ptMap demMap items b) :
    ∃ e ∈ leafBoxEntries K rSide prec m0 maxDem depotCell items b,
      e.1 = W.sts ∧ (e.2.1 : ℝ) ≤ (prec : ℝ) * W.costs.sum + (W.edges.sum : ℝ) := by
  have hleaf : b.isLeaf = true := by simp [DBox.isLeaf_eq, hw, hh]
  set termsIn := (items.filter fun it => decide (it.1 = b.1)).map Prod.snd
  have hterms_dem : ∀ it ∈ termsIn, it.2 = demMap it.1 := by
    intro it hit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
    exact hitems_dem x (List.mem_filter.mp hx).1
  let visTerms : List (List (Option ℕ)) := W.viss.map fun v => (v.filterMap id).map some
  have hvt_len : visTerms.length = K := by simp [visTerms, W.hviss_len]
  have hvt_fl : visTerms.flatten = (W.viss.flatten.filterMap id).map some := by
    have hgen : ∀ (L : List (List (Option ℕ))),
        (L.map fun v => (v.filterMap id).map some).flatten =
          (L.flatten.filterMap id).map some := by
      intro L; induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.flatten_cons, List.filterMap_append, List.map_append, ih]
    exact hgen W.viss
  have hfilt_eq : items.filter (fun it => decide (it.1 = b.1)) =
      items.filter (fun it => b.contains it.1) :=
    List.filter_congr fun it _ => (leaf_contains_eq_decide hw hh it.1).symm
  have hterms_some : termsIn.map (fun it => some it.1) =
      ((items.filter fun it => b.contains it.1).map fun it => it.2.1).map some := by
    simp [termsIn, hfilt_eq, List.map_map]
  have hvt_perm : visTerms.flatten.Perm (termsIn.map fun it => some it.1) := by
    rw [hvt_fl, hterms_some]; exact W.hcov.map some
  have hfm_some : ∀ (l : List ℕ), (l.map some).filterMap id = l := fun l => by
    induction l with | nil => simp | cons _ _ _ => simp
  have hvt_dem : ∀ c < K, (((visTerms.getD c []).filterMap id).map demMap).sum ≤ maxDem := by
    intro c hc
    have hget : visTerms.getD c [] = ((W.viss.getD c []).filterMap id).map some := by
      have hc1 : c < visTerms.length := by omega
      have hc2 : c < W.viss.length := by rw [W.hviss_len]; exact hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
      simp [visTerms]
    rw [hget, hfm_some]
    obtain ⟨hd_eq, hd_le⟩ := ColorTreeWitness.leaf_dem hleaf (W.hwit c hc)
    omega
  obtain ⟨a, ha_mem, ha_bs, ha_ds⟩ :=
    leafAssignTerms_complete (K := K) (maxDem := maxDem) (demMap := demMap)
      termsIn visTerms hterms_dem hvt_len hvt_perm hvt_dem
  have ha_inv := (leafAssignTerms_inv K maxDem termsIn).2 a ha_mem
  have hbs_eq : ∀ c < K, a.1.1.getD c false = !((W.viss.getD c []).filterMap id).isEmpty := by
    intro c hc
    rw [ha_bs]
    have hc1 : c < (visTerms.map fun v => !v.isEmpty).length := by simp [hvt_len, hc]
    have hc2 : c < W.viss.length := by rw [W.hviss_len]; exact hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
    simp [visTerms]
  have hds_eq : ∀ c < K, a.1.2.getD c 0 = (((W.viss.getD c []).filterMap id).map demMap).sum := by
    intro c hc
    rw [ha_ds]
    have hc1 : c < (visTerms.map fun v => ((v.filterMap id).map demMap).sum).length := by
      simp [hvt_len, hc]
    have hc2 : c < W.viss.length := by rw [W.hviss_len]; exact hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
    simp [visTerms]
  have hdep_b : ∀ c < K, b.1 = depotCell → none ∈ W.viss.getD c [] := by
    intro c hc hbeq
    apply W.hdep _ c hc
    rw [leaf_contains_eq_decide hw hh, hdep_pt, hbeq]; simp
  obtain ⟨e, he_exp, he_st, he_cost⟩ := expandLeafK_complete (prec := prec) hleaf hdep_pt
    K W.sts W.viss W.costs W.edges a.1.1 a.1.2 a.2.2
    W.hsts_len W.hviss_len W.hcosts_len W.hedges_len ha_inv.1 ha_inv.2.1 ha_inv.2.2.1
    W.hwit hdep_b hbs_eq hds_eq
  have he_raw : e ∈ (leafAssignTerms K maxDem termsIn).flatMap fun a' =>
      expandLeafK prec m0 b (allValidPairs m0 rSide) (decide (b.1 = depotCell))
        K a'.1.1 a'.1.2 a'.2.2 :=
    List.mem_flatMap.mpr ⟨a, ha_mem, he_exp⟩
  obtain ⟨e', he'_mem, he'_st, he'_le⟩ := exists_dedupKeepMin_le he_raw
  refine ⟨e', he'_mem, he'_st.trans he_st, ?_⟩
  have hleR : (e'.2.1 : ℝ) ≤ (e.2.1 : ℝ) := by exact_mod_cast he'_le
  exact hleR.trans he_cost

private theorem glueK_complete {m0 rSide maxDem : ℕ} {isVert : Bool} :
    ∀ (k : ℕ) (s1 : List ColorState) (w1 : List (List (List (Option ℕ))))
      (s2 : List ColorState) (w2 : List (List (List (Option ℕ)))) (stsP : List ColorState),
      s1.length = k → w1.length = k → s2.length = k → w2.length = k → stsP.length = k →
      (∀ c < k,
        (s1.getD c (((0, false), []), 0)).1.1.1 ≠ 1 →
          (w1.getD c []).length = (s1.getD c (((0, false), []), 0)).1.2.length) →
      (∀ c < k,
        (s2.getD c (((0, false), []), 0)).1.1.1 ≠ 1 →
          (w2.getD c []).length = (s2.getD c (((0, false), []), 0)).1.2.length) →
      (∀ c < k,
        stsP.getD c (((0, false), []), 0) ∈
          (glueColorStep m0 rSide maxDem isVert
            (s1.getD c (((0, false), []), 0), dummyWalks (s1.getD c (((0, false), []), 0)))
            (s2.getD c (((0, false), []), 0),
              dummyWalks (s2.getD c (((0, false), []), 0)))).map Prod.fst) →
      ∃ res ∈ glueK m0 rSide maxDem isVert k s1 w1 s2 w2, res.1 = stsP := by
  intro k; induction k with
  | zero =>
    intro s1 w1 s2 w2 stsP _ _ _ _ hsp _ _ _
    cases stsP with | cons _ _ => simp at hsp | nil =>
    exact ⟨([], []), by simp, rfl⟩
  | succ k ih =>
    intro s1 w1 s2 w2 stsP hs1 hw1 hs2 hw2 hsp hlen1 hlen2 hgl
    cases s1 with | nil => simp at hs1 | cons a1 as1 =>
    cases w1 with | nil => simp at hw1 | cons b1 bs1 =>
    cases s2 with | nil => simp at hs2 | cons a2 as2 =>
    cases w2 with | nil => simp at hw2 | cons b2 bs2 =>
    cases stsP with | nil => simp at hsp | cons sP sPs =>
    have h0_gl := hgl 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0_gl
    have h0_l1 := hlen1 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0_l1
    have h0_l2 := hlen2 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0_l2
    have hmap_eq := glueColorStep_map_fst_eq m0 rSide maxDem isVert
      (st1 := a1) (st2 := a2) (w1 := b1) (w1' := dummyWalks a1)
      (w2 := b2) (w2' := dummyWalks a2)
      h0_l1 (dummyWalks_length a1) h0_l2 (dummyWalks_length a2)
    rw [← hmap_eq] at h0_gl
    obtain ⟨hd, hhd_mem, hhd_fst⟩ := List.mem_map.mp h0_gl
    obtain ⟨tl, htl_mem, htl_fst⟩ := ih as1 bs1 as2 bs2 sPs
      (by simpa using hs1) (by simpa using hw1) (by simpa using hs2) (by simpa using hw2)
      (by simpa using hsp)
      (fun c hc => by simpa only [List.getD_cons_succ] using hlen1 (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hlen2 (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hgl (c + 1) (Nat.succ_lt_succ hc))
    refine ⟨(hd.1 :: tl.1, hd.2 :: tl.2), ?_, by simp [hhd_fst, htl_fst]⟩
    simp only [glueK_succ, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map]
    exact ⟨hd, hhd_mem, tl, htl_mem, rfl⟩

private theorem ColorEntrySound.walks_length_of_ne_one {m0 rSide maxDem : ℕ}
    {nodePos : Option ℕ → Plane} {demMap : ℕ → ℕ} {b : DBox}
    {st : ColorState} {ws : List (List (Option ℕ))} {rCost : ℝ}
    (hs : ColorEntrySound m0 rSide maxDem nodePos demMap b st ws rCost)
    (hne : st.1.1.1 ≠ 1) : ws.length = st.1.2.length := by
  rcases hs.2.2.2.2 with ⟨_, _, hp, hw, _⟩ | ⟨hm, _⟩ | ⟨_, _, hlen, _⟩
  · simp [hp, hw]
  · exact absurd hm hne
  · exact hlen

private theorem KBoxWitness.split {K m0 rSide maxDem : ℕ}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (W : KBoxWitness K m0 rSide maxDem ptMap demMap items b) :
    ∃ (W1 : KBoxWitness K m0 rSide maxDem ptMap demMap items b.child1)
      (W2 : KBoxWitness K m0 rSide maxDem ptMap demMap items b.child2),
      W.costs.sum = W1.costs.sum + W2.costs.sum ∧
      W.edges.sum = W1.edges.sum + W2.edges.sum ∧
      ∀ c < K, W.sts.getD c (((0, false), []), 0) ∈
        (glueColorStep m0 rSide maxDem b.isVert
          (W1.sts.getD c (((0, false), []), 0), dummyWalks (W1.sts.getD c (((0, false), []), 0)))
          (W2.sts.getD c (((0, false), []), 0),
            dummyWalks (W2.sts.getD c (((0, false), []), 0)))).map Prod.fst := by
  classical
  obtain ⟨hv1, hv2, _, _⟩ := DBox.valid_children hv hnot
  have hex : ∀ c : Fin K,
      ∃ (p : (ColorState × List (Option ℕ) × ℝ × ℕ) × (ColorState × List (Option ℕ) × ℝ × ℕ)),
        W.viss.getD c.1 [] = p.1.2.1 ++ p.2.2.1 ∧
        W.costs.getD c.1 0 = p.1.2.2.1 + p.2.2.2.1 ∧
        W.edges.getD c.1 0 = p.1.2.2.2 + p.2.2.2.2 ∧
        ColorTreeWitness m0 rSide maxDem ptMap demMap b.child1
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∧
        ColorTreeWitness m0 rSide maxDem ptMap demMap b.child2
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        W.sts.getD c.1 (((0, false), []), 0) ∈
          (glueColorStep m0 rSide maxDem b.isVert
            (p.1.1, dummyWalks p.1.1) (p.2.1, dummyWalks p.2.1)).map Prod.fst := by
    intro c
    have hw := W.hwit c.1 c.2
    generalize W.sts.getD c.1 (((0, false), []), 0) = st at hw ⊢
    generalize W.viss.getD c.1 [] = vis at hw ⊢
    generalize W.costs.getD c.1 0 = cost at hw ⊢
    generalize W.edges.getD c.1 0 = edge at hw ⊢
    cases hw with
    | leafZero hl => rw [hnot] at hl; cases hl
    | leafClosed hl _ _ _ _ => rw [hnot] at hl; cases hl
    | leafOpen hl _ _ _ _ _ => rw [hnot] at hl; cases hl
    | node _ w1 w2 hgl =>
      exact ⟨(((_, _, _, _), (_, _, _, _))), rfl, rfl, rfl, w1, w2, hgl⟩
  let ch := fun c : Fin K => Classical.choose (hex c)
  have hch := fun c : Fin K => Classical.choose_spec (hex c)
  let sts1 := List.ofFn fun c : Fin K => (ch c).1.1
  let viss1 := List.ofFn fun c : Fin K => (ch c).1.2.1
  let costs1 := List.ofFn fun c : Fin K => (ch c).1.2.2.1
  let edges1 := List.ofFn fun c : Fin K => (ch c).1.2.2.2
  let sts2 := List.ofFn fun c : Fin K => (ch c).2.1
  let viss2 := List.ofFn fun c : Fin K => (ch c).2.2.1
  let costs2 := List.ofFn fun c : Fin K => (ch c).2.2.2.1
  let edges2 := List.ofFn fun c : Fin K => (ch c).2.2.2.2
  have hget_ofFn : ∀ {α : Type} (f : Fin K → α) (d : α) (c : ℕ) (hc : c < K),
      (List.ofFn f).getD c d = f ⟨c, hc⟩ := by
    intro _ f d c hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hc])]; simp
  have hviss_perm : W.viss.flatten.Perm (viss1.flatten ++ viss2.flatten) := by
    have hgen : ∀ (k : ℕ) (L L1 L2 : List (List (Option ℕ))),
        L.length = k → L1.length = k → L2.length = k →
        (∀ c < k, L.getD c [] = L1.getD c [] ++ L2.getD c []) →
        L.flatten.Perm (L1.flatten ++ L2.flatten) := by
      intro k; induction k with
      | zero =>
        intro L L1 L2 hL hL1 hL2 _
        cases L with | cons _ _ => simp at hL | nil =>
        cases L1 with | cons _ _ => simp at hL1 | nil =>
        cases L2 with | cons _ _ => simp at hL2 | nil => simp
      | succ k ih =>
        intro L L1 L2 hL hL1 hL2 heq
        cases L with | nil => simp at hL | cons x xs =>
        cases L1 with | nil => simp at hL1 | cons a as =>
        cases L2 with | nil => simp at hL2 | cons d ds =>
        have h0 := heq 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0
        have hrest := ih xs as ds (by simpa using hL) (by simpa using hL1) (by simpa using hL2)
          fun c hc => by simpa only [List.getD_cons_succ] using heq (c + 1) (Nat.succ_lt_succ hc)
        simp only [List.flatten_cons, h0]
        have h1 := hrest.append_left (a ++ d)
        have hre : ((a ++ d) ++ (as.flatten ++ ds.flatten)).Perm
            ((a ++ as.flatten) ++ (d ++ ds.flatten)) := by
          simp only [List.append_assoc]
          apply List.Perm.append_left
          rw [← List.append_assoc d, ← List.append_assoc as.flatten]
          exact List.perm_append_comm.append_right _
        exact h1.trans hre
    exact hgen K W.viss viss1 viss2 W.hviss_len (by simp [viss1]) (by simp [viss2]) fun c hc => by
      dsimp only [viss1, viss2]; rw [hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).1
  have hv1_in : ∀ o ∈ viss1.flatten, b.child1.contains (ptMap o) = true := by
    intro o ho
    obtain ⟨v, hv_m, hov⟩ := List.mem_flatten.mp ho
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hv_m
    exact (hch c).2.2.2.1.mem_vis_contains hv1 o hov
  have hv2_in : ∀ o ∈ viss2.flatten, b.child2.contains (ptMap o) = true := by
    intro o ho
    obtain ⟨v, hv_m, hov⟩ := List.mem_flatten.mp ho
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hv_m
    exact (hch c).2.2.2.2.1.mem_vis_contains hv2 o hov
  have hfm_perm : (viss1.flatten.filterMap id ++ viss2.flatten.filterMap id).Perm
      ((items.filter fun it => b.contains it.1).map fun it => it.2.1) := by
    rw [← List.filterMap_append]
    exact (hviss_perm.symm.filterMap id).trans W.hcov
  have hcov1 : (viss1.flatten.filterMap id).Perm
      ((items.filter fun it => b.child1.contains it.1).map fun it => it.2.1) := by
    have hflt := hfm_perm.filter (fun j => b.child1.contains (ptMap (some j)))
    have hlhs : (viss1.flatten.filterMap id ++ viss2.flatten.filterMap id).filter
        (fun j => b.child1.contains (ptMap (some j))) = viss1.flatten.filterMap id := by
      rw [List.filter_append]
      have h1 : (viss1.flatten.filterMap id).filter
          (fun j => b.child1.contains (ptMap (some j))) = viss1.flatten.filterMap id := by
        rw [List.filter_eq_self]
        intro j hj
        obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj
        cases x with
        | none => cases hxj
        | some j' =>
          simp only [id, Option.some.injEq] at hxj; subst j'
          exact hv1_in (some j) hx
      have h2 : (viss2.flatten.filterMap id).filter
          (fun j => b.child1.contains (ptMap (some j))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj
        cases x with
        | none => cases hxj
        | some j' =>
          simp only [id, Option.some.injEq] at hxj; subst j'
          have hc2 := hv2_in (some j) hx
          have hdisj := (DBox.contains_children_iff hv hnot (ptMap (some j))).2
          intro hc1; exact hdisj ⟨hc1, hc2⟩
      rw [h1, h2, List.append_nil]
    have hrhs : ((items.filter fun it => b.contains it.1).map fun it => it.2.1).filter
        (fun j => b.child1.contains (ptMap (some j))) =
        (items.filter fun it => b.child1.contains it.1).map fun it => it.2.1 := by
      rw [List.filter_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun it hit => ?_
      simp only [Function.comp_apply, hitems_pt it hit]
      have hiff := (DBox.contains_children_iff hv hnot it.1).1
      cases hc1 : b.child1.contains it.1
      · simp
      · have hcb : b.contains it.1 = true := hiff.mpr (Or.inl hc1)
        simp [hcb]
    rwa [hlhs, hrhs] at hflt
  have hcov2 : (viss2.flatten.filterMap id).Perm
      ((items.filter fun it => b.child2.contains it.1).map fun it => it.2.1) := by
    have hflt := hfm_perm.filter (fun j => b.child2.contains (ptMap (some j)))
    have hlhs : (viss1.flatten.filterMap id ++ viss2.flatten.filterMap id).filter
        (fun j => b.child2.contains (ptMap (some j))) = viss2.flatten.filterMap id := by
      rw [List.filter_append]
      have h1 : (viss1.flatten.filterMap id).filter
          (fun j => b.child2.contains (ptMap (some j))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj
        cases x with
        | none => cases hxj
        | some j' =>
          simp only [id, Option.some.injEq] at hxj; subst j'
          have hc1 := hv1_in (some j) hx
          have hdisj := (DBox.contains_children_iff hv hnot (ptMap (some j))).2
          intro hc2; exact hdisj ⟨hc1, hc2⟩
      have h2 : (viss2.flatten.filterMap id).filter
          (fun j => b.child2.contains (ptMap (some j))) = viss2.flatten.filterMap id := by
        rw [List.filter_eq_self]
        intro j hj
        obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj
        cases x with
        | none => cases hxj
        | some j' =>
          simp only [id, Option.some.injEq] at hxj; subst j'
          exact hv2_in (some j) hx
      rw [h1, h2, List.nil_append]
    have hrhs : ((items.filter fun it => b.contains it.1).map fun it => it.2.1).filter
        (fun j => b.child2.contains (ptMap (some j))) =
        (items.filter fun it => b.child2.contains it.1).map fun it => it.2.1 := by
      rw [List.filter_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun it hit => ?_
      simp only [Function.comp_apply, hitems_pt it hit]
      have hiff := (DBox.contains_children_iff hv hnot it.1).1
      cases hc2 : b.child2.contains it.1
      · simp
      · have hcb : b.contains it.1 = true := hiff.mpr (Or.inr hc2)
        simp [hcb]
    rwa [hlhs, hrhs] at hflt
  have hsum_R : ∀ (k : ℕ) (L L1 L2 : List ℝ), L.length = k → L1.length = k → L2.length = k →
      (∀ c < k, L.getD c 0 = L1.getD c 0 + L2.getD c 0) → L.sum = L1.sum + L2.sum := by
    intro k; induction k with
    | zero =>
      intro L L1 L2 hL hL1 hL2 _
      cases L with | cons _ _ => simp at hL | nil =>
      cases L1 with | cons _ _ => simp at hL1 | nil =>
      cases L2 with | cons _ _ => simp at hL2 | nil => simp
    | succ k ih =>
      intro L L1 L2 hL hL1 hL2 heq
      cases L with | nil => simp at hL | cons x xs =>
      cases L1 with | nil => simp at hL1 | cons a as =>
      cases L2 with | nil => simp at hL2 | cons d ds =>
      have h0 := heq 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0
      have hr := ih xs as ds (by simpa using hL) (by simpa using hL1) (by simpa using hL2)
        fun c hc => by simpa only [List.getD_cons_succ] using heq (c + 1) (Nat.succ_lt_succ hc)
      simp only [List.sum_cons]; linarith
  have hsum_N : ∀ (k : ℕ) (L L1 L2 : List ℕ), L.length = k → L1.length = k → L2.length = k →
      (∀ c < k, L.getD c 0 = L1.getD c 0 + L2.getD c 0) → L.sum = L1.sum + L2.sum := by
    intro k; induction k with
    | zero =>
      intro L L1 L2 hL hL1 hL2 _
      cases L with | cons _ _ => simp at hL | nil =>
      cases L1 with | cons _ _ => simp at hL1 | nil =>
      cases L2 with | cons _ _ => simp at hL2 | nil => simp
    | succ k ih =>
      intro L L1 L2 hL hL1 hL2 heq
      cases L with | nil => simp at hL | cons x xs =>
      cases L1 with | nil => simp at hL1 | cons a as =>
      cases L2 with | nil => simp at hL2 | cons d ds =>
      have h0 := heq 0 (Nat.zero_lt_succ k); simp only [List.getD_cons_zero] at h0
      have hr := ih xs as ds (by simpa using hL) (by simpa using hL1) (by simpa using hL2)
        fun c hc => by simpa only [List.getD_cons_succ] using heq (c + 1) (Nat.succ_lt_succ hc)
      simp only [List.sum_cons]; omega
  refine ⟨⟨sts1, viss1, costs1, edges1, by simp [sts1], by simp [viss1], by simp [costs1],
      by simp [edges1], fun c hc => by
        dsimp only [sts1, viss1, costs1, edges1]
        rw [hget_ofFn, hget_ofFn, hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).2.2.2.1,
      hcov1, fun hdep1 c hc => ?_⟩,
    ⟨sts2, viss2, costs2, edges2, by simp [sts2], by simp [viss2], by simp [costs2],
      by simp [edges2], fun c hc => by
        dsimp only [sts2, viss2, costs2, edges2]
        rw [hget_ofFn, hget_ofFn, hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).2.2.2.2.1,
      hcov2, fun hdep2 c hc => ?_⟩,
    hsum_R K W.costs costs1 costs2 W.hcosts_len (by simp [costs1]) (by simp [costs2])
      (fun c hc => by
        dsimp only [costs1, costs2]; rw [hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).2.1),
    hsum_N K W.edges edges1 edges2 W.hedges_len (by simp [edges1]) (by simp [edges2])
      (fun c hc => by
        dsimp only [edges1, edges2]; rw [hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).2.2.1),
    fun c hc => by
      dsimp only [sts1, sts2]; rw [hget_ofFn, hget_ofFn]; exact (hch ⟨c, hc⟩).2.2.2.2.2⟩
  · obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hv hnot (ptMap none)
    have hcb : b.contains (ptMap none) = true := hiff.mpr (Or.inl hdep1)
    have hnone := W.hdep hcb c hc
    rw [(hch ⟨c, hc⟩).1] at hnone
    rcases List.mem_append.mp hnone with h1 | h2
    · dsimp only [viss1]; rw [hget_ofFn]; exact h1
    · have hc2 := (hch ⟨c, hc⟩).2.2.2.2.1.mem_vis_contains hv2 none h2
      exact absurd ⟨hdep1, hc2⟩ hdisj
  · obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hv hnot (ptMap none)
    have hcb : b.contains (ptMap none) = true := hiff.mpr (Or.inr hdep2)
    have hnone := W.hdep hcb c hc
    rw [(hch ⟨c, hc⟩).1] at hnone
    rcases List.mem_append.mp hnone with h1 | h2
    · have hc1 := (hch ⟨c, hc⟩).2.2.2.1.mem_vis_contains hv1 none h1
      exact absurd ⟨hc1, hdep2⟩ hdisj
    · dsimp only [viss2]; rw [hget_ofFn]; exact h2

private theorem runShiftDP_level_complete {K rSide prec m0 maxDem h : ℕ} (hprec : 0 < prec)
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    (hdep_pt : ptMap none = depotCell)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1)
    (j : ℕ) (hj : j ≤ 2 * (h + 1)) :
    let initTbl := (dissectionLeaves (2 ^ h)).map
      (leafBoxEntries K rSide prec m0 maxDem depotCell items)
    ∀ (i : ℕ)
      (hi1 : i < ((dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)).2.length)
      (hi2 : i < (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length)
      (W : KBoxWitness K m0 rSide maxDem ptMap demMap items
        ((dissectionLevel (2 ^ h) (2 * (h + 1) - j))[i]'hi2)),
      ∃ e ∈ ((dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)).2[i]'hi1,
        e.1 = W.sts ∧ (e.2.1 : ℝ) ≤ (prec : ℝ) * W.costs.sum + (W.edges.sum : ℝ) := by
  intro initTbl
  induction j with
  | zero =>
    intro i hi1 hi2 W
    have hinit : initTbl = (dissectionLevel (2 ^ h) (2 * (h + 1))).map
        (leafBoxEntries K rSide prec m0 maxDem depotCell items) := by
      simp [initTbl, dissectionLeaves_two_pow]
    obtain ⟨hw, hh⟩ := dissectionLevel_leaves h _ (List.getElem_mem hi2)
    obtain ⟨e, he, hst, hcost⟩ := leafBoxEntries_complete (prec := prec) hw hh hdep_pt hitems_dem W
    refine ⟨e, ?_, hst, hcost⟩
    simp only [Function.iterate_zero_apply, hinit, List.getElem_map]
    exact he
  | succ j ih =>
    intro i hi1 hi2 W
    obtain ⟨hlen, hsound⟩ := runShiftDP_level_sound (K := K) (rSide := rSide) (prec := prec)
      (m0 := m0) (maxDem := maxDem) (h := h) hprec hdep_pt hitems_pt hitems_dem j (by omega)
    let dPar := 2 * (h + 1) - (j + 1)
    have hd_eq : 2 * (h + 1) - j = dPar + 1 := by omega
    let st := (dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)
    have hst_len : st.2.length = 2 * (dissectionLevel (2 ^ h) dPar).length := by
      rw [hlen, hd_eq, dissectionLevel_length, dissectionLevel_length, pow_succ, Nat.mul_comm]
    have hlen' : (pairAdjacent st.2).length = (dissectionLevel (2 ^ h) dPar).length :=
      pairAdjacent_length_mul_two _ _ hst_len
    have hi_p : i < (pairAdjacent st.2).length := by dsimp only [dPar] at hlen'; omega
    have h2i : 2 * i < st.2.length := by omega
    have h2i1 : 2 * i + 1 < st.2.length := by omega
    let b := (dissectionLevel (2 ^ h) dPar)[i]'hi2
    have hb_mem : b ∈ dissectionLevel (2 ^ h) dPar := List.getElem_mem hi2
    have hb_valid : b.Valid := dissectionLevel_valid h dPar (by omega) b hb_mem
    have hb_not : b.isLeaf = false := dissectionLevel_internal h dPar (by omega) b hb_mem
    have hb_vert : b.isVert = st.1 := by
      rw [dissectionLevel_isVert h dPar (by omega) hb_mem, dpLevelStep_fst]
      have : (dPar % 2 = 0) ↔ (j % 2 = 1) := by omega
      exact Bool.eq_iff_iff.mpr (by simpa using this)
    have hsp_len : (splitLevel (dissectionLevel (2 ^ h) dPar)).length =
        (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length := by
      rw [hd_eq, dissectionLevel_succ]
    have h2i_sp : 2 * i < (splitLevel (dissectionLevel (2 ^ h) dPar)).length := by
      rw [hsp_len, ← hlen]; exact h2i
    have h2i1_sp : 2 * i + 1 < (splitLevel (dissectionLevel (2 ^ h) dPar)).length := by
      rw [hsp_len, ← hlen]; exact h2i1
    obtain ⟨hc1_eq, hc2_eq⟩ := splitLevel_getElem_pair (dissectionLevel (2 ^ h) dPar) i hi2
      h2i_sp h2i1_sp
    have h2i_d : 2 * i < (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length := by
      rw [← hlen]; exact h2i
    have h2i1_d : 2 * i + 1 < (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length := by
      rw [← hlen]; exact h2i1
    have hchild1 : (dissectionLevel (2 ^ h) (2 * (h + 1) - j))[2 * i]'h2i_d = b.child1 := by
      have : ∀ (L1 L2 : List DBox) (heq : L1 = L2) (k : ℕ) (hk1 : k < L1.length)
          (hk2 : k < L2.length), L1[k]'hk1 = L2[k]'hk2 := by
        intro _ _ heq _ _ _; subst heq; rfl
      rw [this _ _ (by rw [hd_eq, dissectionLevel_succ]) (2 * i) h2i_d h2i_sp, hc1_eq]
    have hchild2 : (dissectionLevel (2 ^ h) (2 * (h + 1) - j))[2 * i + 1]'h2i1_d = b.child2 := by
      have : ∀ (L1 L2 : List DBox) (heq : L1 = L2) (k : ℕ) (hk1 : k < L1.length)
          (hk2 : k < L2.length), L1[k]'hk1 = L2[k]'hk2 := by
        intro _ _ heq _ _ _; subst heq; rfl
      rw [this _ _ (by rw [hd_eq, dissectionLevel_succ]) (2 * i + 1) h2i1_d h2i1_sp, hc2_eq]
    obtain ⟨W1, W2, hcosts_eq, hedges_eq, hgl⟩ := W.split hb_valid hb_not hitems_pt
    obtain ⟨e1, he1, he1_st, he1_cost⟩ := ih (by omega) (2 * i) h2i h2i_d (hchild1.symm ▸ W1)
    obtain ⟨e2, he2, he2_st, he2_cost⟩ := ih (by omega) (2 * i + 1) h2i1 h2i1_d (hchild2.symm ▸ W2)
    have hs1 := hsound (2 * i) h2i h2i_d e1 he1
    have hs2 := hsound (2 * i + 1) h2i1 h2i1_d e2 he2
    obtain ⟨_, hw1_len, _, _, _, hces1, _⟩ := hs1
    obtain ⟨_, hw2_len, _, _, _, hces2, _⟩ := hs2
    have hW1_st : e1.1 = W1.sts := by simpa [he1_st] using (by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).sts = X.sts := by intro _ _ heq _; subst heq; rfl
      exact this hchild1.symm W1)
    have hW2_st : e2.1 = W2.sts := by simpa [he2_st] using (by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).sts = X.sts := by intro _ _ heq _; subst heq; rfl
      exact this hchild2.symm W2)
    have hW1_c : (hchild1.symm ▸ W1).costs = W1.costs := by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).costs = X.costs := by intro _ _ heq _; subst heq; rfl
      exact this hchild1.symm W1
    have hW2_c : (hchild2.symm ▸ W2).costs = W2.costs := by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).costs = X.costs := by intro _ _ heq _; subst heq; rfl
      exact this hchild2.symm W2
    have hW1_e : (hchild1.symm ▸ W1).edges = W1.edges := by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).edges = X.edges := by intro _ _ heq _; subst heq; rfl
      exact this hchild1.symm W1
    have hW2_e : (hchild2.symm ▸ W2).edges = W2.edges := by
      have : ∀ {b1 b2 : DBox} (heq : b1 = b2)
          (X : KBoxWitness K m0 rSide maxDem ptMap demMap items b1),
          (heq ▸ X).edges = X.edges := by intro _ _ heq _; subst heq; rfl
      exact this hchild2.symm W2
    rw [hW1_c, hW1_e] at he1_cost
    rw [hW2_c, hW2_e] at he2_cost
    obtain ⟨res, hres_mem, hres_fst⟩ := glueK_complete (m0 := m0) (rSide := rSide)
      (maxDem := maxDem) (isVert := b.isVert) K e1.1 e1.2.2 e2.1 e2.2.2 W.sts
      (by rw [hW1_st, W1.hsts_len]) hw1_len (by rw [hW2_st, W2.hsts_len]) hw2_len W.hsts_len
      (fun c hc => (hces1 c hc).walks_length_of_ne_one)
      (fun c hc => (hces2 c hc).walks_length_of_ne_one)
      (fun c hc => by rw [hW1_st, hW2_st]; exact hgl c hc)
    have hraw_mem : (res.1, (e1.2.1 + e2.2.1, res.2)) ∈
        st.2[2 * i].flatMap fun x1 =>
          st.2[2 * i + 1].flatMap fun x2 =>
            (glueK m0 rSide maxDem b.isVert K x1.1 x1.2.2 x2.1 x2.2.2).map fun r =>
              (r.1, (x1.2.1 + x2.2.1, r.2)) :=
      List.mem_flatMap.mpr ⟨e1, he1, List.mem_flatMap.mpr ⟨e2, he2,
        List.mem_map.mpr ⟨res, hres_mem, rfl⟩⟩⟩
    obtain ⟨eP, heP_mem, heP_st, heP_le⟩ := exists_dedupKeepMin_le hraw_mem
    have hpa := pairAdjacent_getElem st.2 i hi_p h2i h2i1
    have hst_eq : ((dpLevelStep K rSide m0 maxDem)^[j + 1] (false, initTbl)).2 =
        (pairAdjacent st.2).map fun p => mergeBoxEntries K rSide m0 maxDem st.1 p.1 p.2 := by
      rw [Function.iterate_succ_apply']; rfl
    refine ⟨eP, ?_, heP_st.trans hres_fst, ?_⟩
    · have hget : ∀ (L1 L2 : List (List DPEntry)) (heq : L1 = L2) (k : ℕ)
          (hk1 : k < L1.length) (hk2 : k < L2.length), L1[k]'hk1 = L2[k]'hk2 := by
        intro _ _ heq _ _ _; subst heq; rfl
      rw [hget _ _ hst_eq i hi1 (by rwa [← hst_eq])]
      simp only [List.getElem_map, hpa, ← hb_vert]
      exact heP_mem
    · have hleR : (eP.2.1 : ℝ) ≤ (e1.2.1 : ℝ) + (e2.2.1 : ℝ) := by exact_mod_cast heP_le
      rw [hcosts_eq, hedges_eq, mul_add, Nat.cast_add]
      linarith

/-- Zero-cost depot-only closed `ColorTreeWitness` for padding when `OPT.length < K`. -/
theorem trivialDepotWitness {m0 rSide maxDem : ℕ} {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} :
    ∀ (d h : ℕ), d ≤ 2 * (h + 1) → ∀ (b : DBox),
      b ∈ dissectionLevel (2 ^ h) d →
      ColorTreeWitness m0 rSide maxDem ptMap demMap b
        (if b.contains (ptMap none) then (((1, true), []), 0) else (((0, false), []), 0))
        (if b.contains (ptMap none) then [none] else []) 0 0 := by
  intro d h
  suffices hgen : ∀ (k : ℕ), k ≤ 2 * (h + 1) →
      ∀ b ∈ dissectionLevel (2 ^ h) (2 * (h + 1) - k),
        ColorTreeWitness m0 rSide maxDem ptMap demMap b
          (if b.contains (ptMap none) then (((1, true), []), 0) else (((0, false), []), 0))
          (if b.contains (ptMap none) then [none] else []) 0 0 by
    intro hd b hb
    have hsub : 2 * (h + 1) - (2 * (h + 1) - d) = d := by omega
    exact hgen (2 * (h + 1) - d) (by omega) b (by simpa [hsub] using hb)
  intro k hk
  induction k with
  | zero =>
    intro b hb
    obtain ⟨hw, hh⟩ := dissectionLevel_leaves h b hb
    have hleaf : b.isLeaf = true := by simp [DBox.isLeaf_eq, hw, hh]
    cases hc : b.contains (ptMap none)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ColorTreeWitness.leafZero hleaf
    · simp only [↓reduceIte]
      have hloc : ptMap none = b.1 := of_decide_eq_true (by
        rwa [leaf_contains_eq_decide hw hh] at hc)
      exact ColorTreeWitness.leafClosed hleaf (fun o ho => by
        simp only [List.mem_singleton] at ho; subst ho; exact hloc) rfl rfl (Nat.zero_le _)
  | succ k ih =>
    intro b hb
    set dPar := 2 * (h + 1) - (k + 1)
    have hd_eq : 2 * (h + 1) - k = dPar + 1 := by omega
    have hv := dissectionLevel_valid h dPar (by omega) b hb
    have hnot := dissectionLevel_internal h dPar (by omega) b hb
    have hc1_mem : b.child1 ∈ dissectionLevel (2 ^ h) (2 * (h + 1) - k) := by
      rw [hd_eq, dissectionLevel_succ]; exact List.mem_flatMap.mpr ⟨b, hb, by simp⟩
    have hc2_mem : b.child2 ∈ dissectionLevel (2 ^ h) (2 * (h + 1) - k) := by
      rw [hd_eq, dissectionLevel_succ]; exact List.mem_flatMap.mpr ⟨b, hb, by simp⟩
    have w1 := ih (by omega) b.child1 hc1_mem
    have w2 := ih (by omega) b.child2 hc2_mem
    obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hv hnot (ptMap none)
    cases h1 : b.child1.contains (ptMap none) <;> cases h2 : b.child2.contains (ptMap none)
    · have h0 : b.contains (ptMap none) = false := by
        rw [Bool.eq_false_iff]; intro h; rcases hiff.mp h with ha | hb <;> simp_all
      rw [h1] at w1; rw [h2] at w2
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at w1 w2 ⊢
      have hn := ColorTreeWitness.node hnot w1 w2 (by
        simpa [dummyWalks_eq] using glueColorStep_complete_zero m0 rSide maxDem b.isVert)
      simpa using hn
    · have h0 : b.contains (ptMap none) = true := hiff.mpr (Or.inr h2)
      rw [h1] at w1; rw [h2] at w2
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at w1 w2 ⊢
      have hn := ColorTreeWitness.node hnot w1 w2 (by
        simpa [dummyWalks_eq] using glueColorStep_complete_closed_right m0 rSide maxDem b.isVert
          (Nat.zero_le maxDem))
      simpa using hn
    · have h0 : b.contains (ptMap none) = true := hiff.mpr (Or.inl h1)
      rw [h1] at w1; rw [h2] at w2
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at w1 w2 ⊢
      have hn := ColorTreeWitness.node hnot w1 w2 (by
        simpa [dummyWalks_eq] using glueColorStep_complete_closed_left m0 rSide maxDem b.isVert
          (Nat.zero_le maxDem))
      simpa using hn
    · exact absurd ⟨h1, h2⟩ hdisj

/-- Completeness of `extractRootSol` on `runShiftDP`: given `m ≤ K` closed root
`ColorTreeWitness`es covering `items`, `extractRootSol` returns `some (natCost, S)` with
`natCost ≤ prec * ∑ costs + ∑ edges`. -/
theorem extractRootSol_complete {K rSide prec m0 maxDem h : ℕ} (hprec : 0 < prec)
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    (hdep_pt : ptMap none = depotCell)
    (hdep_in : depotCell.1 < 2 * 2 ^ h ∧ depotCell.2 < 2 * 2 ^ h)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (hitems_in : ∀ it ∈ items, it.1.1 < 2 * 2 ^ h ∧ it.1.2 < 2 * 2 ^ h)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1)
    {ws : List (List (Option ℕ) × ℝ × ℕ)} (hlen_le : ws.length ≤ K)
    (hwit : ∀ (i : ℕ) (hi : i < ws.length),
      none ∈ (ws[i]'hi).1 ∧
      ColorTreeWitness m0 rSide maxDem ptMap demMap (rootDBox (2 ^ h))
        (((1, true), []), (((ws[i]'hi).1.filterMap id).map demMap).sum)
        (ws[i]'hi).1 (ws[i]'hi).2.1 (ws[i]'hi).2.2)
    (hcov : ((ws.map Prod.fst).flatten.filterMap id).Perm (items.map fun it => it.2.1)) :
    ∃ natCost S,
      extractRootSol K (runShiftDP K rSide prec (2 ^ h) m0 maxDem depotCell items) =
        some (natCost, S) ∧
      (natCost : ℝ) ≤ (prec : ℝ) * (ws.map fun w => w.2.1).sum +
        ((ws.map fun w => w.2.2).sum : ℝ) := by
  have hroot_dep : (rootDBox (2 ^ h)).contains (ptMap none) = true := by
    simp [DBox.contains_eq, rootDBox_eq, hdep_pt, hdep_in.1, hdep_in.2]
  have htriv : ColorTreeWitness m0 rSide maxDem ptMap demMap (rootDBox (2 ^ h))
      (((1, true), []), 0) [none] 0 0 := by
    have ht := trivialDepotWitness (m0 := m0) (rSide := rSide) (maxDem := maxDem)
      (ptMap := ptMap) (demMap := demMap) 0 h (Nat.zero_le _) (rootDBox (2 ^ h))
      (by simp [dissectionLevel_zero])
    simpa [hroot_dep] using ht
  let pad := K - ws.length
  let sts : List ColorState :=
    (ws.map fun w => (((1, true), []), ((w.1.filterMap id).map demMap).sum)) ++
      List.replicate pad (((1, true), []), 0)
  let viss : List (List (Option ℕ)) := ws.map Prod.fst ++ List.replicate pad [none]
  let costs : List ℝ := (ws.map fun w => w.2.1) ++ List.replicate pad 0
  let edges : List ℕ := (ws.map fun w => w.2.2) ++ List.replicate pad 0
  have hroot_filt : items.filter (fun it => (rootDBox (2 ^ h)).contains it.1) = items := by
    rw [List.filter_eq_self]
    intro it hit
    obtain ⟨hx, hy⟩ := hitems_in it hit
    simp [DBox.contains_eq, rootDBox_eq, hx, hy]
  have hpad_fm : ((List.replicate pad [(none : Option ℕ)]).flatten.filterMap id) = [] := by
    clear htriv; induction pad with | zero => simp | succ p _ => simp [List.replicate_succ]
  have hW_cov : (viss.flatten.filterMap id).Perm
      ((items.filter fun it => (rootDBox (2 ^ h)).contains it.1).map fun it => it.2.1) := by
    rw [hroot_filt]
    simp only [viss, List.flatten_append, List.filterMap_append, hpad_fm, List.append_nil]
    exact hcov
  let W : KBoxWitness K m0 rSide maxDem ptMap demMap items (rootDBox (2 ^ h)) :=
    { sts := sts, viss := viss, costs := costs, edges := edges,
      hsts_len := by simp [sts, pad]; omega,
      hviss_len := by simp [viss, pad]; omega,
      hcosts_len := by simp [costs, pad]; omega,
      hedges_len := by simp [edges, pad]; omega,
      hwit := fun c hc => by
        by_cases hcw : c < ws.length
        · have hs : sts.getD c (((0, false), []), 0) =
              (((1, true), []), (((ws[c]'hcw).1.filterMap id).map demMap).sum) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [sts, pad]; omega)]
            simp only [Option.getD_some, sts]
            rw [List.getElem_append_left (by simp [hcw])]; simp
          have hv : viss.getD c [] = (ws[c]'hcw).1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [viss, pad]; omega)]
            simp only [Option.getD_some, viss]
            rw [List.getElem_append_left (by simp [hcw])]; simp
          have hco : costs.getD c 0 = (ws[c]'hcw).2.1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [costs, pad]; omega)]
            simp only [Option.getD_some, costs]
            rw [List.getElem_append_left (by simp [hcw])]; simp
          have hed : edges.getD c 0 = (ws[c]'hcw).2.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [edges, pad]; omega)]
            simp only [Option.getD_some, edges]
            rw [List.getElem_append_left (by simp [hcw])]; simp
          rw [hs, hv, hco, hed]; exact (hwit c hcw).2
        · have hs : sts.getD c (((0, false), []), 0) = (((1, true), []), 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [sts, pad]; omega)]
            simp only [Option.getD_some, sts]
            rw [List.getElem_append_right (by simp; omega)]; simp
          have hv : viss.getD c [] = [none] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [viss, pad]; omega)]
            simp only [Option.getD_some, viss]
            rw [List.getElem_append_right (by simp; omega)]; simp
          have hco : costs.getD c 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [costs, pad]; omega)]
            simp only [Option.getD_some, costs]
            rw [List.getElem_append_right (by simp; omega)]; simp
          have hed : edges.getD c 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [edges, pad]; omega)]
            simp only [Option.getD_some, edges]
            rw [List.getElem_append_right (by simp; omega)]; simp
          rw [hs, hv, hco, hed]; exact htriv,
      hcov := hW_cov,
      hdep := fun _ c hc => by
        by_cases hcw : c < ws.length
        · have hv : viss.getD c [] = (ws[c]'hcw).1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [viss, pad]; omega)]
            simp only [Option.getD_some, viss]
            rw [List.getElem_append_left (by simp [hcw])]; simp
          rw [hv]; exact (hwit c hcw).1
        · have hv : viss.getD c [] = [none] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [viss, pad]; omega)]
            simp only [Option.getD_some, viss]
            rw [List.getElem_append_right (by simp; omega)]; simp
          rw [hv]; exact List.mem_cons_self }
  have hcomp := runShiftDP_level_complete (K := K) (rSide := rSide) (prec := prec) (m0 := m0)
    (maxDem := maxDem) (h := h) hprec hdep_pt hitems_pt hitems_dem (2 * (h + 1)) le_rfl
  obtain ⟨hlen, _⟩ := runShiftDP_level_sound (K := K) (rSide := rSide) (prec := prec) (m0 := m0)
    (maxDem := maxDem) (h := h) hprec hdep_pt hitems_pt hitems_dem (2 * (h + 1)) le_rfl
  have hlen1 : (dissectionLevel (2 ^ h) (2 * (h + 1) - 2 * (h + 1))).length = 1 := by
    simp [dissectionLevel_zero]
  have hbox_eq : (dissectionLevel (2 ^ h) (2 * (h + 1) - 2 * (h + 1)))[0]'(by omega) =
      rootDBox (2 ^ h) := by
    simp [dissectionLevel_zero]
  let finalSt := (dpLevelStep K rSide m0 maxDem)^[2 * (h + 1)]
    (false, (dissectionLeaves (2 ^ h)).map
      (leafBoxEntries K rSide prec m0 maxDem depotCell items))
  have h0_st : 0 < finalSt.2.length := by rw [hlen, hlen1]; omega
  let W' : KBoxWitness K m0 rSide maxDem ptMap demMap items
      ((dissectionLevel (2 ^ h) (2 * (h + 1) - 2 * (h + 1)))[0]'(by omega)) :=
    hbox_eq.symm ▸ W
  obtain ⟨e, he_mem, he_st, he_cost⟩ := hcomp 0 h0_st (by omega) W'
  have hW'_sts : W'.sts = W.sts := by
    have : ∀ (b1 b2 : DBox) (heq : b1 = b2)
        (w : KBoxWitness K m0 rSide maxDem ptMap demMap items b1), (heq ▸ w).sts = w.sts := by
      intro _ _ heq _; subst heq; rfl
    exact this _ _ hbox_eq.symm W
  have hW'_costs : W'.costs = W.costs := by
    have : ∀ (b1 b2 : DBox) (heq : b1 = b2)
        (w : KBoxWitness K m0 rSide maxDem ptMap demMap items b1), (heq ▸ w).costs = w.costs := by
      intro _ _ heq _; subst heq; rfl
    exact this _ _ hbox_eq.symm W
  have hW'_edges : W'.edges = W.edges := by
    have : ∀ (b1 b2 : DBox) (heq : b1 = b2)
        (w : KBoxWitness K m0 rSide maxDem ptMap demMap items b1), (heq ▸ w).edges = w.edges := by
      intro _ _ heq _; subst heq; rfl
    exact this _ _ hbox_eq.symm W
  rw [hW'_sts] at he_st
  rw [hW'_costs, hW'_edges] at he_cost
  have hrun_eq : runShiftDP K rSide prec (2 ^ h) m0 maxDem depotCell items =
      finalSt.2[0]'h0_st := by
    have hhd : ∀ {α : Type} (l : List α) (d : α) (hl : 0 < l.length), l.headD d = l[0]'hl := by
      intro _ l d hl; cases l with | nil => simp at hl | cons _ _ => rfl
    rw [runShiftDP_eq]
    rw [size_two_pow]
    exact hhd finalSt.2 [] h0_st
  have he_run : e ∈ runShiftDP K rSide prec (2 ^ h) m0 maxDem depotCell items := by
    rwa [hrun_eq]
  have he_ok : (decide (e.1.length = K) &&
      e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2) = true := by
    rw [he_st]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨W.hsts_len, fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hs1 | hs2
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs1; simp
    · rw [(List.mem_replicate.mp hs2).2]; simp
  set tbl := runShiftDP K rSide prec (2 ^ h) m0 maxDem depotCell items
  set good := tbl.filter fun x =>
    decide (x.1.length = K) && x.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2
  have he_good : e ∈ good := List.mem_filter.mpr ⟨he_run, he_ok⟩
  cases hg : good with
  | nil => rw [hg] at he_good; simp at he_good
  | cons hd tl =>
    rw [extractRootSol_eq]
    change ∃ natCost S,
      (match good with
        | [] => none
        | hd :: tl =>
          let best := argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd tl
          let tours := (best.2.2.map fun ws => rotateClosedToTour (ws.headD [])).filter
            fun t => !t.isEmpty
          some (best.2.1, tours)) = some (natCost, S) ∧ _
    rw [hg]
    set best := argminBy (fun x : DPEntry => x.2.1) (fun a b => decide (a < b)) hd tl
    refine ⟨best.2.1, _, rfl, ?_⟩
    have hbest_le : best.2.1 ≤ e.2.1 := by
      have harg := argminBy_le_init_and_mem (fun x : DPEntry => x.2.1) hd tl
      rw [hg] at he_good
      rcases List.mem_cons.mp he_good with rfl | he_tl
      · exact harg.1
      · exact harg.2 e he_tl
    have hbest_leR : (best.2.1 : ℝ) ≤ (e.2.1 : ℝ) := by exact_mod_cast hbest_le
    have hcsum_eq : W.costs.sum = (ws.map fun w => w.2.1).sum := by
      simp [W, costs, List.sum_append]
    have hesum_eq : W.edges.sum = (ws.map fun w => w.2.2).sum := by
      simp [W, edges, List.sum_append]
    rw [hcsum_eq, hesum_eq] at he_cost
    have hcast : (((ws.map fun w => w.2.2).sum : ℕ) : ℝ) = (ws.map fun w => (w.2.2 : ℝ)).sum := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [hcast] at he_cost
    exact hbest_leR.trans he_cost

end Papers.arxiv_2209_05520
