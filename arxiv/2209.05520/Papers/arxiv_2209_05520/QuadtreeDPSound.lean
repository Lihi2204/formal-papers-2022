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

public import Papers.arxiv_2209_05520.QuadtreeDPAlg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the Arora–Asano Bottom-Up Dynamic Program

Proves dissection-level alignment and end-to-end soundness of `runShiftDP` and `extractRootSol`
(`QuadtreeDPAlg.lean`) across all `2 * (h + 1)` levels of `rootDBox (2 ^ h)`:

- `dissectionLeaves_two_pow`, `dissectionLevel_isVert`, `dpLevelStep_fst`: alignment between
  `dpLevelStep` iterations and `dissectionLevel (2 ^ h) d`.
- `EntrySound`: per-box soundness invariant linking a `K`-color DP table entry to `K`
  simultaneous `ColorEntrySound` certificates and an exact terminal partition of the box.
- `runShiftDP_level_sound`, `runShiftDP_sound`, `extractRootSol_sound`: any solution returned by
  `extractRootSol` on `runShiftDP` has at most `K` nonempty tours, partitions all items exactly,
  obeys integer demand capacity `maxDem`, and satisfies `prec * (2 * m0 * gridCost) ≤ natCost`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Dissection Level Alignment and Indexing Helpers -/

theorem size_two_pow (h : ℕ) : (2 ^ h).size = h + 1 := by
  have h1 : (2 ^ h).size ≤ h + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
  have h2 : ¬ (2 ^ h).size ≤ h := by
    intro hle
    have := Nat.size_le.mp hle
    omega
  omega

private theorem splitLevel_iter_eq_dissectionLevel (L d : ℕ) :
    splitLevel^[d] [rootDBox L] = dissectionLevel L d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, dissectionLevel_succ]

theorem dissectionLeaves_two_pow (h : ℕ) :
    dissectionLeaves (2 ^ h) = dissectionLevel (2 ^ h) (2 * (h + 1)) := by
  rw [dissectionLeaves_eq]
  rw [size_two_pow, splitLevel_iter_eq_dissectionLevel]

theorem dissectionLevel_isVert (h d : ℕ) (hd : d < 2 * (h + 1))
    {b : DBox} (hb : b ∈ dissectionLevel (2 ^ h) d) :
    b.isVert = decide (d % 2 = 0) := by
  obtain ⟨hw, hh⟩ := dissectionLevel_dims h d hd.le b hb
  rw [DBox.isVert_eq]
  by_cases hev : d % 2 = 0
  · have hsub : h + 1 - (d + 1) / 2 = h + 1 - d / 2 := by omega
    simp [hev, hw, hh, hsub]
  · have hlt : h + 1 - (d + 1) / 2 < h + 1 - d / 2 := by omega
    have hpow : 2 ^ (h + 1 - (d + 1) / 2) < 2 ^ (h + 1 - d / 2) :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    simp only [hev, decide_false, decide_eq_false_iff_not, hw, hh]
    omega

theorem pairAdjacent_length_mul_two {α : Type*} :
    ∀ (m : ℕ) (l : List α), l.length = 2 * m → (pairAdjacent l).length = m
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | m + 1, [], h => by simp at h
  | m + 1, [_], h => by simp at h; omega
  | m + 1, a :: b :: rest, h => by
    simp only [pairAdjacent, List.length_cons] at h ⊢
    rw [pairAdjacent_length_mul_two m rest (by omega)]

theorem pairAdjacent_getElem {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < (pairAdjacent l).length)
      (h1 : 2 * i < l.length) (h2 : 2 * i + 1 < l.length),
      (pairAdjacent l)[i]'hi = (l[2 * i]'h1, l[2 * i + 1]'h2)
  | [], i, hi, _, _ => by simp [pairAdjacent] at hi
  | [_], i, hi, _, _ => by simp at hi
  | a :: b :: rest, 0, _, _, _ => rfl
  | a :: b :: rest, i + 1, hi, h1, h2 => by
    have h1' : 2 * i < rest.length := by simp at h1; omega
    have h2' : 2 * i + 1 < rest.length := by simp at h2; omega
    have hi' : i < (pairAdjacent rest).length := by simp at hi; omega
    have ih := pairAdjacent_getElem rest i hi' h1' h2'
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
      show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega] using ih

theorem splitLevel_getElem_pair :
    ∀ (L : List DBox) (i : ℕ) (hi : i < L.length)
      (h1 : 2 * i < (splitLevel L).length) (h2 : 2 * i + 1 < (splitLevel L).length),
      (splitLevel L)[2 * i]'h1 = (L[i]'hi).child1 ∧
      (splitLevel L)[2 * i + 1]'h2 = (L[i]'hi).child2
  | [], i, hi, _, _ => by simp at hi
  | b :: bs, 0, _, _, _ => by simp [splitLevel]
  | b :: bs, i + 1, hi, h1, h2 => by
    have heq : splitLevel (b :: bs) = b.child1 :: b.child2 :: splitLevel bs := by
      simp [splitLevel_eq]
    have hlen_sp : (splitLevel (b :: bs)).length = (splitLevel bs).length + 2 := by
      rw [heq]; simp
    have hi' : i < bs.length := by simp at hi; omega
    have h1' : 2 * i < (splitLevel bs).length := by omega
    have h2' : 2 * i + 1 < (splitLevel bs).length := by omega
    obtain ⟨ih1, ih2⟩ := splitLevel_getElem_pair bs i hi' h1' h2'
    constructor
    · simp only [heq, show 2 * (i + 1) = (2 * i) + 2 by omega, List.getElem_cons_succ]
      exact ih1
    · simp only [heq, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, List.getElem_cons_succ]
      exact ih2

theorem dpLevelStep_fst (K rSide m0 maxDem : ℕ) (init : List (List DPEntry)) (j : ℕ) :
    ((dpLevelStep K rSide m0 maxDem)^[j] (false, init)).1 = decide (j % 2 = 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [dpLevelStep_eq, ih]
    by_cases h : j % 2 = 1
    · have h2 : (j + 1) % 2 ≠ 1 := by omega
      simp [h, h2]
    · have h2 : (j + 1) % 2 = 1 := by omega
      simp [h, h2]

theorem leaf_contains_eq_decide {b : DBox} (hw : b.2.1 = 1) (hh : b.2.2 = 1)
    (p : ℕ × ℕ) : b.contains p = decide (p = b.1) := by
  rw [DBox.contains_eq]
  rw [hw, hh]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Prod.ext_iff]
  omega

private theorem list_filter_children_perm {α : Type*} {b : DBox} (hv : b.Valid)
    (hnot : b.isLeaf = false) (f : α → ℕ × ℕ) (L : List α) :
    (L.filter (fun x => b.child1.contains (f x)) ++
      L.filter (fun x => b.child2.contains (f x))).Perm
      (L.filter (fun x => b.contains (f x))) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hv hnot (f a)
    simp only [List.filter_cons]
    cases h1 : b.child1.contains (f a) <;> cases h2 : b.child2.contains (f a)
    · have h0 : b.contains (f a) = false := by
        rw [Bool.eq_false_iff]; intro h; rcases hiff.mp h with ha | hb <;> simp_all
      simp [h0, ih]
    · have h0 : b.contains (f a) = true := hiff.mpr (Or.inr h2)
      simp only [h0, ↓reduceIte, Bool.false_eq_true]
      exact List.perm_middle.trans (ih.cons a)
    · have h0 : b.contains (f a) = true := hiff.mpr (Or.inl h1)
      simp only [h0, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp [h1, h2] at hdisj

private theorem tourCostPoints_const_eq_zero (O : Plane) :
    ∀ (pts : List Plane), (∀ p ∈ pts, p = O) → tourCostPoints O pts = 0
  | [], _ => by simp
  | p :: ps, hall => by
    have hp : p = O := hall p List.mem_cons_self
    have hwalk : ∀ (a : Plane) (l : List Plane), a = O → (∀ q ∈ l, q = O) →
        walkCostPoints a l O = 0 := by
      intro a l; induction l generalizing a with
      | nil => intro ha _; subst ha; simp
      | cons x xs ih =>
        intro ha hxs
        have hx : x = O := hxs x List.mem_cons_self
        rw [walkCostPoints_cons, ha, hx, dist_self, zero_add]
        exact ih O rfl (fun q hq => hxs q (List.mem_cons_of_mem x hq))
    rw [tourCostPoints_cons, walkCostPoints_cons, hp, dist_self, zero_add]
    exact hwalk O ps rfl (fun q hq => hall q (List.mem_cons_of_mem p hq))

private theorem perm_any_isNone' {l₁ l₂ : List (Option ℕ)} (h : l₁.Perm l₂) :
    l₁.any Option.isNone = l₂.any Option.isNone := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hxn⟩ => ⟨x, h.mem_iff.mp hx, hxn⟩,
    fun ⟨x, hx, hxn⟩ => ⟨x, h.symm.mem_iff.mp hx, hxn⟩⟩

/-! ### Soundness of `runShiftDP` and `extractRootSol` -/

/-- Soundness invariant for a `K`-color DP table entry `e` at dissection box `b`. -/
@[expose] def EntrySound (K m0 rSide maxDem prec : ℕ) (nodePos : Option ℕ → Plane)
    (demMap : ℕ → ℕ) (items : List ((ℕ × ℕ) × (ℕ × ℕ))) (b : DBox) (e : DPEntry) : Prop :=
  e.1.length = K ∧ e.2.2.length = K ∧
  ∃ costs : List ℝ, costs.length = K ∧
    (prec : ℝ) * costs.sum ≤ (e.2.1 : ℝ) ∧
    (∀ c < K, ColorEntrySound m0 rSide maxDem nodePos demMap b
      (e.1.getD c (((0, false), []), 0)) (e.2.2.getD c []) (costs.getD c 0)) ∧
    ((e.2.2.flatMap List.flatten).filterMap id).Perm
      ((items.filter fun it => b.contains it.1).map fun it => it.2.1)

private theorem leafColorOptions_sound {prec m0 rSide maxDem : ℕ} (hprec : 0 < prec)
    {nodePos : Option ℕ → Plane} {demMap : ℕ → ℕ} {b : DBox}
    {isDep hasTerm : Bool} {d : ℕ} {vis : List (Option ℕ)}
    (hdep_pos : isDep = true → nodePos none = natPtToPlane (gridCenterScaled m0 b.1))
    (hvis_pos : ∀ o ∈ vis, nodePos o = natPtToPlane (gridCenterScaled m0 b.1))
    (hvis_some : ∀ o ∈ vis, o.isNone = false)
    (hht : hasTerm = !vis.isEmpty)
    (hd_le : d ≤ maxDem)
    (hd_eq : d = ((vis.filterMap id).map demMap).sum)
    {o : ColorState × (ℕ × List (List (Option ℕ)))}
    (ho : o ∈ leafColorOptions prec m0 b (allValidPairs m0 rSide) isDep hasTerm d vis) :
    ∃ rCost : ℝ,
      (prec : ℝ) * rCost ≤ (o.2.1 : ℝ) ∧
      ColorEntrySound m0 rSide maxDem nodePos demMap b o.1 o.2.2 rCost ∧
      (o.2.2.flatten.filterMap id).Perm (vis.filterMap id) := by
  have hp_pos : (0 : ℝ) < (prec : ℝ) := by exact_mod_cast hprec
  have hvp_of_mem : ∀ ps ∈ allValidPairs m0 rSide,
      validPairs m0 rSide ps = true ∧ 0 < ps.length := fun ps hps => by
    rw [allValidPairs_eq] at hps
    have hv := (List.mem_filter.mp hps).2
    refine ⟨hv, ?_⟩
    rw [validPairs_eq] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
  rw [leafColorOptions_eq] at ho
  split_ifs at ho with hdep hnotht
  · rcases List.mem_cons.mp ho with rfl | ho'
    · refine ⟨0, by simp, ⟨hd_le, le_rfl, by simpa using hd_eq, by simp,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, none :: vis, rfl, ?_⟩)⟩, by simp⟩
      have hall : ∀ p ∈ (rotateClosedToTour (none :: vis)).map (nodePos ∘ some),
          p = nodePos none := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hj_fm : j ∈ (none :: vis).filterMap id := (rotateClosedToTour_perm _).mem_iff.mp hj
        simp only [List.filterMap_cons, id] at hj_fm
        obtain ⟨x, hx, hxj⟩ := List.mem_filterMap.mp hj_fm
        cases x with
        | none => cases hxj
        | some j' =>
          simp only [Option.some.injEq] at hxj; subst j'
          exact (hvis_pos (some j) hx).trans (hdep_pos hdep).symm
      rw [tourCostPoints_const_eq_zero _ _ hall]
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho'
      obtain ⟨hvp, hps_pos⟩ := hvp_of_mem ps hps
      set ws := leafDetourWalks prec m0 b ps true (none :: vis)
      set rCost : ℝ := ((ps.zip ws).map fun e =>
        walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
          (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum
      have hloc' : ∀ x ∈ none :: vis, nodePos x = natPtToPlane (gridCenterScaled m0 b.1) := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hdep_pos hdep
        · exact hvis_pos x hx'
      have hsnd_div := leafPairsNatCost_sound (prec := prec) (m0 := m0) hprec
        (b := b) (pairs := ps) (vis := true) (visList := none :: vis) (nodePos := nodePos) hloc'
      have hsnd : (prec : ℝ) * rCost ≤ (leafPairsNatCost prec m0 b ps true : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ hp_pos).mp hsnd_div
      have hperm := leafDetourWalks_flatten_perm (prec := prec) (m0 := m0) (b := b) (pairs := ps)
        (vis := true) (visList := none :: vis) (by simp) (fun _ => hps_pos)
      have hfm : (ws.flatten.filterMap id).Perm (vis.filterMap id) := by
        simpa using hperm.filterMap id
      have hany : ws.flatten.any Option.isNone = true := by
        rw [perm_any_isNone' hperm]; simp
      have hrc_nn : 0 ≤ rCost := List.sum_nonneg fun r hr => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact walkCostPoints_nonneg _ _ _
      refine ⟨rCost, hsnd, ⟨hd_le, hrc_nn, by rw [(hfm.map demMap).sum_eq]; exact hd_eq,
        hany.symm, Or.inr (Or.inr ⟨rfl, hvp,
          leafDetourWalks_length prec m0 b ps true (none :: vis), le_rfl⟩)⟩, hfm⟩
  · have hvis_nil : vis = [] := by
      cases vis with
      | nil => rfl
      | cons _ _ => simp [hht] at hnotht
    subst hvis_nil
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact ⟨0, by simp, ⟨Nat.zero_le _, le_rfl, by simp, by simp,
        Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, by simp⟩
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho'
      obtain ⟨hvp, _⟩ := hvp_of_mem ps hps
      set ws := leafDetourWalks prec m0 b ps false []
      set rCost : ℝ := ((ps.zip ws).map fun e =>
        walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
          (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum
      have hsnd_div := leafPairsNatCost_sound (prec := prec) (m0 := m0) hprec
        (b := b) (pairs := ps) (vis := false) (visList := []) (nodePos := nodePos)
        (fun _ h => nomatch h)
      have hsnd : (prec : ℝ) * rCost ≤ (leafPairsNatCost prec m0 b ps false : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ hp_pos).mp hsnd_div
      have hfl0 : ws.flatten = [] := by simp [ws, leafDetourWalks_eq]
      have hrc_nn : 0 ≤ rCost := List.sum_nonneg fun r hr => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact walkCostPoints_nonneg _ _ _
      refine ⟨rCost, hsnd, ⟨Nat.zero_le _, hrc_nn, by rw [hfl0]; simp, by rw [hfl0]; simp,
        Or.inr (Or.inr ⟨rfl, hvp, leafDetourWalks_length prec m0 b ps false [], le_rfl⟩)⟩,
        by rw [hfl0]⟩
  · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hvp, hps_pos⟩ := hvp_of_mem ps hps
    set ws := leafDetourWalks prec m0 b ps true vis
    set rCost : ℝ := ((ps.zip ws).map fun e =>
      walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
        (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum
    have hsnd_div := leafPairsNatCost_sound (prec := prec) (m0 := m0) hprec
      (b := b) (pairs := ps) (vis := true) (visList := vis) (nodePos := nodePos) hvis_pos
    have hsnd : (prec : ℝ) * rCost ≤ (leafPairsNatCost prec m0 b ps true : ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hp_pos).mp hsnd_div
    have hperm := leafDetourWalks_flatten_perm (prec := prec) (m0 := m0) (b := b) (pairs := ps)
      (vis := true) (visList := vis) (by simp) (fun _ => hps_pos)
    have hfm : (ws.flatten.filterMap id).Perm (vis.filterMap id) := hperm.filterMap id
    have hany : ws.flatten.any Option.isNone = false := by
      rw [perm_any_isNone' hperm]
      rw [Bool.eq_false_iff]; intro h; obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp h
      rw [hvis_some x hx] at hxn; cases hxn
    have hrc_nn : 0 ≤ rCost := List.sum_nonneg fun r hr => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact walkCostPoints_nonneg _ _ _
    refine ⟨rCost, hsnd, ⟨hd_le, hrc_nn, by rw [(hfm.map demMap).sum_eq]; exact hd_eq,
      hany.symm, Or.inr (Or.inr ⟨rfl, hvp, leafDetourWalks_length prec m0 b ps true vis, le_rfl⟩)⟩,
      hfm⟩

private theorem expandLeafK_sound {prec m0 rSide maxDem : ℕ} (hprec : 0 < prec)
    {nodePos : Option ℕ → Plane} {demMap : ℕ → ℕ} {b : DBox} {isDep : Bool}
    (hdep_pos : isDep = true → nodePos none = natPtToPlane (gridCenterScaled m0 b.1)) :
    ∀ (k : ℕ) (bs : List Bool) (ds : List ℕ) (vs : List (List (Option ℕ))),
      bs.length = k → ds.length = k → vs.length = k →
      (∀ c < k, bs.getD c false = !(vs.getD c []).isEmpty ∧ ds.getD c 0 ≤ maxDem ∧
        ds.getD c 0 = (((vs.getD c []).filterMap id).map demMap).sum ∧
        (∀ o ∈ vs.getD c [], nodePos o = natPtToPlane (gridCenterScaled m0 b.1) ∧
          o.isNone = false)) →
      ∀ e ∈ expandLeafK prec m0 b (allValidPairs m0 rSide) isDep k bs ds vs,
        e.1.length = k ∧ e.2.2.length = k ∧
        ∃ costs : List ℝ, costs.length = k ∧
          (prec : ℝ) * costs.sum ≤ (e.2.1 : ℝ) ∧
          (∀ c < k, ColorEntrySound m0 rSide maxDem nodePos demMap b
            (e.1.getD c (((0, false), []), 0)) (e.2.2.getD c []) (costs.getD c 0)) ∧
          ((e.2.2.flatMap List.flatten).filterMap id).Perm (vs.flatten.filterMap id) := by
  intro k; induction k with
  | zero =>
    intro bs ds vs hbs hds hvs _ e he
    cases vs with | cons _ _ => simp at hvs | nil =>
    simp only [expandLeafK_zero, List.mem_singleton] at he; subst he
    exact ⟨rfl, rfl, [], rfl, by simp, fun _ hc => by omega, by simp⟩
  | succ k ih =>
    intro bs ds vs hbs hds hvs hall e he
    cases bs with | nil => simp at hbs | cons b0 bs' =>
    cases ds with | nil => simp at hds | cons d0 ds' =>
    cases vs with | nil => simp at hvs | cons v0 vs' =>
    simp only [expandLeafK_succ, List.headD_cons, List.tail_cons, List.mem_flatMap,
      List.mem_map] at he
    obtain ⟨o, ho, r, hr, rfl⟩ := he
    have h0 := hall 0 (Nat.zero_lt_succ k)
    simp only [List.getD_cons_zero] at h0
    obtain ⟨rc0, hrc0_le, hces0, hperm0⟩ := leafColorOptions_sound hprec hdep_pos
      (fun x hx => (h0.2.2.2 x hx).1) (fun x hx => (h0.2.2.2 x hx).2) h0.1 h0.2.1 h0.2.2.1 ho
    obtain ⟨hr1, hr2, costs', hclen, hcsum, hces_r, hperm_r⟩ := ih bs' ds' vs'
      (by simpa using hbs) (by simpa using hds) (by simpa using hvs)
      (fun c hc => by simpa only [List.getD_cons_succ] using hall (c + 1) (Nat.succ_lt_succ hc))
      r hr
    refine ⟨by simp [hr1], by simp [hr2], rc0 :: costs', by simp [hclen], ?_, ?_, ?_⟩
    · simp only [List.sum_cons, mul_add, Nat.cast_add]; linarith
    · intro c hc; cases c with
      | zero => simpa only [List.getD_cons_zero] using hces0
      | succ c => simpa only [List.getD_cons_succ] using hces_r c (Nat.lt_of_succ_lt_succ hc)
    · simp only [List.flatMap_cons, List.flatten_cons, List.filterMap_append]
      exact hperm0.append hperm_r

private theorem leafBoxEntries_sound {K rSide prec m0 maxDem : ℕ} (hprec : 0 < prec)
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ} {b : DBox}
    (hw : b.2.1 = 1) (hh : b.2.2 = 1)
    (hdep_pt : ptMap none = depotCell)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1) :
    let nodePos : Option ℕ → Plane := fun o => natPtToPlane (gridCenterScaled m0 (ptMap o))
    ∀ e ∈ leafBoxEntries K rSide prec m0 maxDem depotCell items b,
      EntrySound K m0 rSide maxDem prec nodePos demMap items b e := by
  intro nodePos e he
  rw [leafBoxEntries_eq] at he
  have hmem := mem_dedupKeepMin_imp he
  rw [List.mem_flatMap] at hmem
  obtain ⟨a, ha, hexp⟩ := hmem
  set termsIn := (items.filter fun it => decide (it.1 = b.1)).map Prod.snd
  have hinv := leafAssignTerms_inv K maxDem termsIn
  obtain ⟨hl1, hl2, hl3, _, hcol, hmem_o, hfl, hdem_a⟩ := hinv.2 a ha
  have hterms_dem : ∀ it ∈ termsIn, it.2 = demMap it.1 := by
    intro it hit
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
    exact hitems_dem x (List.mem_filter.mp hx).1
  have hdep_pos : decide (b.1 = depotCell) = true →
      nodePos none = natPtToPlane (gridCenterScaled m0 b.1) := by
    intro hd
    have hbeq : b.1 = depotCell := of_decide_eq_true hd
    simp [nodePos, hdep_pt, hbeq]
  obtain ⟨h1, h2, costs, hcl, hcsum, hces, hperm⟩ := expandLeafK_sound hprec hdep_pos
    K a.1.1 a.1.2 a.2.2 hl1 hl2 hl3
    (fun c hc => by
      refine ⟨(hcol c hc).1, (hcol c hc).2, hdem_a demMap hterms_dem c hc, fun o ho => ?_⟩
      have hget : a.2.2.getD c [] = a.2.2[c]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget] at ho
      obtain ⟨j, hj, rfl⟩ := hmem_o _ (List.getElem_mem _) o ho
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
      obtain ⟨hx_mem, hx_eq⟩ := List.mem_filter.mp hx
      have hpt : ptMap (some x.2.1) = b.1 :=
        (hitems_pt x hx_mem).trans (of_decide_eq_true hx_eq)
      exact ⟨by simp [nodePos, hpt], rfl⟩)
    e hexp
  have hfl_fm : (a.2.2.flatten.filterMap id).Perm
      ((items.filter fun it => b.contains it.1).map fun it => it.2.1) := by
    have hp1 := hfl.filterMap id
    have hfm_some : ((termsIn.map fun it => some it.1).filterMap id) = termsIn.map Prod.fst := by
      clear hp1 hfl; induction termsIn with | nil => simp | cons _ _ _ => simp
    rw [hfm_some] at hp1
    have hfilt_eq : items.filter (fun it => decide (it.1 = b.1)) =
        items.filter (fun it => b.contains it.1) :=
      List.filter_congr fun it _ => (leaf_contains_eq_decide hw hh it.1).symm
    have hmap_eq : termsIn.map Prod.fst =
        (items.filter fun it => b.contains it.1).map fun it => it.2.1 := by
      simp [termsIn, hfilt_eq, List.map_map]
    rwa [hmap_eq] at hp1
  exact ⟨h1, h2, costs, hcl, hcsum, hces, hperm.trans hfl_fm⟩

private theorem glueK_sound {m0 rSide maxDem : ℕ} {nodePos : Option ℕ → Plane}
    {demMap : ℕ → ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false) :
    ∀ (k : ℕ) (s1 : List ColorState) (w1 : List (List (List (Option ℕ)))) (c1 : List ℝ)
      (s2 : List ColorState) (w2 : List (List (List (Option ℕ)))) (c2 : List ℝ),
      s1.length = k → w1.length = k → c1.length = k →
      s2.length = k → w2.length = k → c2.length = k →
      (∀ c < k, ColorEntrySound m0 rSide maxDem nodePos demMap b.child1
        (s1.getD c (((0, false), []), 0)) (w1.getD c []) (c1.getD c 0)) →
      (∀ c < k, ColorEntrySound m0 rSide maxDem nodePos demMap b.child2
        (s2.getD c (((0, false), []), 0)) (w2.getD c []) (c2.getD c 0)) →
      ∀ res ∈ glueK m0 rSide maxDem b.isVert k s1 w1 s2 w2,
        res.1.length = k ∧ res.2.length = k ∧
        ∃ cP : List ℝ, cP.length = k ∧ cP.sum = c1.sum + c2.sum ∧
          (∀ c < k, ColorEntrySound m0 rSide maxDem nodePos demMap b
            (res.1.getD c (((0, false), []), 0)) (res.2.getD c []) (cP.getD c 0)) ∧
          (res.2.flatMap List.flatten).Perm
            ((w1.flatMap List.flatten) ++ (w2.flatMap List.flatten)) := by
  intro k; induction k with
  | zero =>
    intro s1 w1 c1 s2 w2 c2 _ hw1 hc1 _ hw2 hc2 _ _ res hres
    cases w1 with | cons _ _ => simp at hw1 | nil =>
    cases w2 with | cons _ _ => simp at hw2 | nil =>
    cases c1 with | cons _ _ => simp at hc1 | nil =>
    cases c2 with | cons _ _ => simp at hc2 | nil =>
    simp only [glueK_zero, List.mem_singleton] at hres; subst hres
    exact ⟨rfl, rfl, [], rfl, by simp, fun _ hc => by omega, by simp⟩
  | succ k ih =>
    intro s1 w1 c1 s2 w2 c2 hs1 hw1 hc1 hs2 hw2 hc2 h1 h2 res hres
    cases s1 with | nil => simp at hs1 | cons a1 as1 =>
    cases w1 with | nil => simp at hw1 | cons b1 bs1 =>
    cases c1 with | nil => simp at hc1 | cons r1 rs1 =>
    cases s2 with | nil => simp at hs2 | cons a2 as2 =>
    cases w2 with | nil => simp at hw2 | cons b2 bs2 =>
    cases c2 with | nil => simp at hc2 | cons r2 rs2 =>
    simp only [glueK_succ, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hres
    obtain ⟨hd, hhd, tl, htl, rfl⟩ := hres
    obtain ⟨hhd_s, hhd_p⟩ := glueColorStep_sound hv hnot
      (by simpa only [List.getD_cons_zero] using h1 0 (Nat.zero_lt_succ k))
      (by simpa only [List.getD_cons_zero] using h2 0 (Nat.zero_lt_succ k)) hhd
    obtain ⟨htl1, htl2, cP', hcPlen, hcPsum, htl_s, htl_p⟩ := ih as1 bs1 rs1 as2 bs2 rs2
      (by simpa using hs1) (by simpa using hw1) (by simpa using hc1)
      (by simpa using hs2) (by simpa using hw2) (by simpa using hc2)
      (fun c hc => by simpa only [List.getD_cons_succ] using h1 (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using h2 (c + 1) (Nat.succ_lt_succ hc))
      tl htl
    refine ⟨by simp [htl1], by simp [htl2], (r1 + r2) :: cP', by simp [hcPlen], ?_, ?_, ?_⟩
    · simp only [List.sum_cons, hcPsum]; ring
    · intro c hc; cases c with
      | zero => simpa only [List.getD_cons_zero] using hhd_s
      | succ c => simpa only [List.getD_cons_succ] using htl_s c (Nat.lt_of_succ_lt_succ hc)
    · simp only [List.flatMap_cons]
      have h1' := hhd_p.append htl_p
      have hre : ((b1.flatten ++ b2.flatten) ++
            (bs1.flatMap List.flatten ++ bs2.flatMap List.flatten)).Perm
          ((b1.flatten ++ bs1.flatMap List.flatten) ++
            (b2.flatten ++ bs2.flatMap List.flatten)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc b2.flatten, ← List.append_assoc (bs1.flatMap List.flatten)]
        exact List.perm_append_comm.append_right _
      exact h1'.trans hre

private theorem mergeBoxEntries_sound {K rSide m0 maxDem prec : ℕ}
    {nodePos : Option ℕ → Plane} {demMap : ℕ → ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false) {t1 t2 : List DPEntry}
    (ht1 : ∀ e ∈ t1, EntrySound K m0 rSide maxDem prec nodePos demMap items b.child1 e)
    (ht2 : ∀ e ∈ t2, EntrySound K m0 rSide maxDem prec nodePos demMap items b.child2 e) :
    ∀ e ∈ mergeBoxEntries K rSide m0 maxDem b.isVert t1 t2,
      EntrySound K m0 rSide maxDem prec nodePos demMap items b e := by
  intro e he
  rw [mergeBoxEntries_eq] at he
  have hmem := mem_dedupKeepMin_imp he
  rw [List.mem_flatMap] at hmem; obtain ⟨e1, he1, hmem2⟩ := hmem
  rw [List.mem_flatMap] at hmem2; obtain ⟨e2, he2, hmem3⟩ := hmem2
  rw [List.mem_map] at hmem3; obtain ⟨res, hres, rfl⟩ := hmem3
  obtain ⟨hs1, hw1, c1, hc1len, hc1sum, hces1, hcov1⟩ := ht1 e1 he1
  obtain ⟨hs2, hw2, c2, hc2len, hc2sum, hces2, hcov2⟩ := ht2 e2 he2
  obtain ⟨hr1, hr2, cP, hcPlen, hcPsum, hcesP, hpermP⟩ := glueK_sound hv hnot
    K e1.1 e1.2.2 c1 e2.1 e2.2.2 c2 hs1 hw1 hc1len hs2 hw2 hc2len hces1 hces2 res hres
  refine ⟨hr1, hr2, cP, hcPlen, ?_, hcesP, ?_⟩
  · dsimp only; rw [hcPsum, mul_add, Nat.cast_add]; linarith
  · have hp1 := hpermP.filterMap id
    rw [List.filterMap_append] at hp1
    have hp2 := hp1.trans (hcov1.append hcov2)
    rw [← List.map_append] at hp2
    exact hp2.trans ((list_filter_children_perm hv hnot Prod.fst items).map fun it => it.2.1)

/-- Level-by-level soundness of `dpLevelStep` starting from leaf tables of `dissectionLeaves`. -/
theorem runShiftDP_level_sound {K rSide prec m0 maxDem h : ℕ} (hprec : 0 < prec)
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    (hdep_pt : ptMap none = depotCell)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1)
    (j : ℕ) (hj : j ≤ 2 * (h + 1)) :
    let initTbl := (dissectionLeaves (2 ^ h)).map
      (leafBoxEntries K rSide prec m0 maxDem depotCell items)
    ((dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)).2.length =
      (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length ∧
    ∀ (i : ℕ)
      (hi1 : i < ((dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)).2.length)
      (hi2 : i < (dissectionLevel (2 ^ h) (2 * (h + 1) - j)).length),
      ∀ e ∈ ((dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)).2[i]'hi1,
        EntrySound K m0 rSide maxDem prec
          (fun o => natPtToPlane (gridCenterScaled m0 (ptMap o))) demMap items
          ((dissectionLevel (2 ^ h) (2 * (h + 1) - j))[i]'hi2) e := by
  intro initTbl
  induction j with
  | zero =>
    have hinit : initTbl = (dissectionLevel (2 ^ h) (2 * (h + 1))).map
        (leafBoxEntries K rSide prec m0 maxDem depotCell items) := by
      simp [initTbl, dissectionLeaves_two_pow]
    simp only [Nat.sub_zero, Function.iterate_zero_apply, hinit, List.length_map, true_and]
    intro i hi1 hi2 e he
    simp only [List.getElem_map] at he
    obtain ⟨hw, hh⟩ := dissectionLevel_leaves h _ (List.getElem_mem hi2)
    exact leafBoxEntries_sound hprec hw hh hdep_pt hitems_pt hitems_dem e he
  | succ j ih =>
    obtain ⟨hlen, hsound⟩ := ih (by omega)
    let dPar := 2 * (h + 1) - (j + 1)
    have hd_eq : 2 * (h + 1) - j = dPar + 1 := by omega
    let st := (dpLevelStep K rSide m0 maxDem)^[j] (false, initTbl)
    have hst_len : st.2.length = 2 * (dissectionLevel (2 ^ h) dPar).length := by
      rw [hlen, hd_eq, dissectionLevel_length, dissectionLevel_length, pow_succ, Nat.mul_comm]
    have hlen' : (pairAdjacent st.2).length = (dissectionLevel (2 ^ h) dPar).length :=
      pairAdjacent_length_mul_two _ _ hst_len
    have hlen_succ : ((dpLevelStep K rSide m0 maxDem)^[j + 1] (false, initTbl)).2.length =
        (dissectionLevel (2 ^ h) dPar).length := by
      rw [Function.iterate_succ_apply']; simp [dpLevelStep_eq, st, hlen']
    refine ⟨hlen_succ, fun i hi1 hi2 e he => ?_⟩
    have hi_p : i < (pairAdjacent st.2).length := by omega
    have h2i : 2 * i < st.2.length := by omega
    have h2i1 : 2 * i + 1 < st.2.length := by omega
    have hpa := pairAdjacent_getElem st.2 i hi_p h2i h2i1
    have he' : e ∈ mergeBoxEntries K rSide m0 maxDem st.1 (st.2[2 * i]'h2i)
        (st.2[2 * i + 1]'h2i1) := by
      have hst_eq : ((dpLevelStep K rSide m0 maxDem)^[j + 1] (false, initTbl)).2 =
          (pairAdjacent st.2).map fun p => mergeBoxEntries K rSide m0 maxDem st.1 p.1 p.2 := by
        rw [Function.iterate_succ_apply']; rfl
      have h1 : e ∈ ((pairAdjacent st.2).map fun p =>
          mergeBoxEntries K rSide m0 maxDem st.1 p.1 p.2)[i]'(by rwa [← hst_eq]) := by
        have hget : ∀ (L1 L2 : List (List DPEntry)) (heq : L1 = L2) (k : ℕ)
            (hk1 : k < L1.length) (hk2 : k < L2.length), L1[k]'hk1 = L2[k]'hk2 := by
          intro _ _ heq _ _ _; subst heq; rfl
        rwa [← hget _ _ hst_eq i hi1 (by rwa [← hst_eq])]
      simp only [List.getElem_map, hpa] at h1
      exact h1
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
    rw [← hb_vert] at he'
    exact mergeBoxEntries_sound hb_valid hb_not
      (fun e1 he1 => by have h1 := hsound (2 * i) h2i h2i_d e1 he1; rwa [hchild1] at h1)
      (fun e2 he2 => by have h2 := hsound (2 * i + 1) h2i1 h2i1_d e2 he2; rwa [hchild2] at h2)
      e he'

/-- Soundness of `runShiftDP`: every entry in the root DP table satisfies `EntrySound` at
`rootDBox (2 ^ h)`. -/
theorem runShiftDP_sound {K rSide prec m0 maxDem h : ℕ} (hprec : 0 < prec)
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {ptMap : Option ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    (hdep_pt : ptMap none = depotCell)
    (hitems_pt : ∀ it ∈ items, ptMap (some it.2.1) = it.1)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1) :
    let nodePos : Option ℕ → Plane := fun o => natPtToPlane (gridCenterScaled m0 (ptMap o))
    ∀ e ∈ runShiftDP K rSide prec (2 ^ h) m0 maxDem depotCell items,
      EntrySound K m0 rSide maxDem prec nodePos demMap items (rootDBox (2 ^ h)) e := by
  intro nodePos e he
  rw [runShiftDP_eq] at he
  rw [size_two_pow] at he
  obtain ⟨hlen, hsound⟩ := runShiftDP_level_sound (K := K) (rSide := rSide) (prec := prec)
    (m0 := m0) (maxDem := maxDem) (h := h) hprec hdep_pt hitems_pt hitems_dem (2 * (h + 1)) le_rfl
  simp only [Nat.sub_self, dissectionLevel_zero, List.length_singleton] at hlen hsound
  set finalSt := (dpLevelStep K rSide m0 maxDem)^[2 * (h + 1)]
    (false, (dissectionLeaves (2 ^ h)).map
      (leafBoxEntries K rSide prec m0 maxDem depotCell items))
  cases hst : finalSt.2 with
  | nil => rw [hst] at hlen; simp at hlen
  | cons tbl rest =>
    have he' : e ∈ tbl := by simpa [finalSt, hst] using he
    have h0 : 0 < finalSt.2.length := by rw [hst]; simp
    exact hsound 0 h0 (by simp) e (by simpa [hst] using he')

private theorem walkCostPoints_shift_eq (a b : ℕ) :
    ∀ (u v : ℕ × ℕ) (l : List (ℕ × ℕ)),
      walkCostPoints (natPtToPlane (u.1 + a, u.2 + b))
        (l.map fun p => natPtToPlane (p.1 + a, p.2 + b))
        (natPtToPlane (v.1 + a, v.2 + b)) =
        walkCostPoints (natPtToPlane u) (l.map natPtToPlane) (natPtToPlane v)
  | u, v, [] => by
    simp only [List.map_nil, walkCostPoints_nil, dist_eq_sqrt_plane, natPtToPlane, mkPlane_zero,
      mkPlane_one, Nat.cast_add]
    congr 1; ring
  | u, v, p :: ps => by
    simp only [List.map_cons, walkCostPoints_cons, walkCostPoints_shift_eq a b p v ps]
    congr 1
    simp only [dist_eq_sqrt_plane, natPtToPlane, mkPlane_zero, mkPlane_one, Nat.cast_add]
    congr 1; ring

private theorem tourCostPoints_gridCenterScaled_shift (m0 a b : ℕ) (O : ℕ × ℕ)
    (l : List (ℕ × ℕ)) :
    tourCostPoints (natPtToPlane (gridCenterScaled m0 (O.1 + a, O.2 + b)))
      (l.map fun p => natPtToPlane (gridCenterScaled m0 (p.1 + a, p.2 + b))) =
      (2 * (m0 : ℝ)) * tourCostPoints (natPtToPlane O) (l.map natPtToPlane) := by
  have hwalk : ∀ (u v : ℕ × ℕ) (ms : List (ℕ × ℕ)),
      walkCostPoints (natPtToPlane (gridCenterScaled m0 (u.1 + a, u.2 + b)))
        (ms.map fun p => natPtToPlane (gridCenterScaled m0 (p.1 + a, p.2 + b)))
        (natPtToPlane (gridCenterScaled m0 (v.1 + a, v.2 + b))) =
        (2 * (m0 : ℝ)) *
          walkCostPoints (natPtToPlane u) (ms.map natPtToPlane) (natPtToPlane v) := by
    intro u v ms; induction ms generalizing u with
    | nil =>
      simp only [List.map_nil, walkCostPoints_nil, dist_gridCenterScaled]
      congr 1
      simpa using walkCostPoints_shift_eq a b u v []
    | cons p ps ih =>
      simp only [List.map_cons, walkCostPoints_cons, dist_gridCenterScaled, ih p]
      have hd : dist (natPtToPlane (u.1 + a, u.2 + b)) (natPtToPlane (p.1 + a, p.2 + b)) =
          dist (natPtToPlane u) (natPtToPlane p) := by
        simpa using walkCostPoints_shift_eq a b u p []
      rw [hd]; ring
  cases l with
  | nil => simp
  | cons p ps =>
    simp only [List.map_cons, tourCostPoints_cons]
    exact hwalk O O (p :: ps)

/-- Soundness of `extractRootSol` on `runShiftDP`: yields a valid `≤ K`-tour solution whose
integer demands are each `≤ maxDem`, whose terminals permute to `items`, and whose scaled
grid-unit cost is bounded by `natCost`. -/
theorem extractRootSol_sound {K rSide prec m0 maxDem h a b : ℕ} (hprec : 0 < prec)
    {depotPt : ℕ × ℕ} {termPt : ℕ → ℕ × ℕ} {demMap : ℕ → ℕ}
    {items : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hitems_pt : ∀ it ∈ items, it.1 = ((termPt it.2.1).1 + a, (termPt it.2.1).2 + b))
    (hitems_in : ∀ it ∈ items, it.1.1 < 2 * 2 ^ h ∧ it.1.2 < 2 * 2 ^ h)
    (hitems_dem : ∀ it ∈ items, it.2.2 = demMap it.2.1)
    {natCost : ℕ} {S : CVRPSolution}
    (hext : extractRootSol K
      (runShiftDP K rSide prec (2 ^ h) m0 maxDem (depotPt.1 + a, depotPt.2 + b) items) =
      some (natCost, S)) :
    S.length ≤ K ∧
    (∀ t ∈ S, t ≠ []) ∧
    S.flatten.Perm (items.map fun it => it.2.1) ∧
    (∀ t ∈ S, (t.map demMap).sum ≤ maxDem) ∧
    (prec : ℝ) * ((2 * (m0 : ℝ)) *
      (S.map fun t => tourCostPoints (natPtToPlane depotPt)
        ((t.map termPt).map natPtToPlane)).sum) ≤ (natCost : ℝ) := by
  let ptMap : Option ℕ → ℕ × ℕ :=
    fun o => o.elim (depotPt.1 + a, depotPt.2 + b) (fun j => ((termPt j).1 + a, (termPt j).2 + b))
  let nodePos : Option ℕ → Plane := fun o => natPtToPlane (gridCenterScaled m0 (ptMap o))
  rw [extractRootSol_eq] at hext
  set tbl := runShiftDP K rSide prec (2 ^ h) m0 maxDem (depotPt.1 + a, depotPt.2 + b) items
  set good := tbl.filter fun e =>
    decide (e.1.length = K) && e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2
  cases hg : good with
  | nil => rw [hg] at hext; cases hext
  | cons hd tl =>
    rw [hg] at hext
    simp only [Option.some.injEq, Prod.mk.injEq] at hext
    obtain ⟨rfl, rfl⟩ := hext
    set best := argminBy (fun e : DPEntry => e.2.1) (fun x y => decide (x < y)) hd tl
    have hbest_good : best ∈ good := by
      rw [hg]
      rcases argminBy_mem (fun e : DPEntry => e.2.1) (fun x y => decide (x < y)) hd tl with h | h
      · change best = hd at h; rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd h
    obtain ⟨hbest_tbl, hbest_ok⟩ := List.mem_filter.mp hbest_good
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbest_ok
    obtain ⟨hKlen, hall_closed⟩ := hbest_ok
    have hsnd := runShiftDP_sound (ptMap := ptMap) (demMap := demMap) hprec rfl
      (fun it hit => (hitems_pt it hit).symm) hitems_dem best hbest_tbl
    obtain ⟨hl1, hl2, costs, hclen, hcsum, hces, hcov⟩ := hsnd
    have hroot_filt : items.filter (fun it => (rootDBox (2 ^ h)).contains it.1) = items := by
      rw [List.filter_eq_self]
      intro it hit
      obtain ⟨hx, hy⟩ := hitems_in it hit
      simp [DBox.contains_eq, rootDBox_eq, hx, hy]
    rw [hroot_filt] at hcov
    set rawTours := best.2.2.map fun ws => rotateClosedToTour (ws.headD [])
    have hcolor : ∀ (c : ℕ) (hc : c < K),
        let w := (best.2.2.getD c []).headD []
        best.2.2.getD c [] = [w] ∧
        ((rotateClosedToTour w).map demMap).sum ≤ maxDem ∧
        (2 * (m0 : ℝ)) * tourCostPoints (natPtToPlane depotPt)
          (((rotateClosedToTour w).map termPt).map natPtToPlane) ≤ costs.getD c 0 := by
      intro c hc
      have hst_mem : best.1.getD c (((0, false), []), 0) ∈ best.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      have hcl := hall_closed _ hst_mem
      obtain ⟨hd_le, _, hd_eq, _, hcase⟩ := hces c hc
      rcases hcase with ⟨hm, _⟩ | ⟨_, _, _, w0, hw0, htc⟩ | ⟨hm, _⟩
      · omega
      · have hw_eq : (best.2.2.getD c []).headD [] = w0 := by rw [hw0]; rfl
        rw [hw_eq]
        refine ⟨hw0, ?_, ?_⟩
        · have hfl : (best.2.2.getD c []).flatten = w0 := by rw [hw0]; simp
          rw [hfl] at hd_eq
          have hp := rotateClosedToTour_perm w0
          rw [(hp.map demMap).sum_eq]; omega
        · have hmap_eq : (rotateClosedToTour w0).map (nodePos ∘ some) =
              ((rotateClosedToTour w0).map termPt).map fun p =>
                natPtToPlane (gridCenterScaled m0 (p.1 + a, p.2 + b)) := by
            rw [List.map_map]; rfl
          have hsc := tourCostPoints_gridCenterScaled_shift m0 a b depotPt
            ((rotateClosedToTour w0).map termPt)
          rw [← hmap_eq] at hsc
          change tourCostPoints (natPtToPlane (gridCenterScaled m0 (depotPt.1 + a, depotPt.2 + b)))
            ((rotateClosedToTour w0).map (nodePos ∘ some)) ≤ costs.getD c 0 at htc
          linarith
      · omega
    have hflat_perm : rawTours.flatten.Perm ((best.2.2.flatMap List.flatten).filterMap id) := by
      have hgen : ∀ (k : ℕ) (L : List (List (List (Option ℕ)))), L.length = k →
          (∀ c < k, ∃ w, L.getD c [] = [w]) →
          (L.map fun ws => rotateClosedToTour (ws.headD [])).flatten.Perm
            ((L.flatMap List.flatten).filterMap id) := by
        intro k; induction k with
        | zero => intro L hL _; cases L with | nil => simp | cons _ _ => simp at hL
        | succ k ih =>
          intro L hL hsing
          cases L with | nil => simp at hL | cons x xs =>
          obtain ⟨w0, hw0⟩ := hsing 0 (Nat.zero_lt_succ k)
          simp only [List.getD_cons_zero] at hw0
          subst hw0
          simp only [List.map_cons, List.headD_cons, List.flatten_cons, List.flatMap_cons,
            List.flatten_nil, List.append_nil, List.filterMap_append]
          exact (rotateClosedToTour_perm w0).append
            (ih xs (by simpa using hL) fun c hc => by
              simpa only [List.getD_cons_succ] using hsing (c + 1) (Nat.succ_lt_succ hc))
      exact hgen K best.2.2 hl2 fun c hc => ⟨_, (hcolor c hc).1⟩
    have hfilt_flat : ∀ (L : List (List ℕ)),
        (L.filter fun t => !t.isEmpty).flatten = L.flatten := by
      intro L; induction L with
      | nil => rfl
      | cons t ts ih => cases t with | nil => simpa using ih | cons _ _ => simp [ih]
    have hfilt_cost : ∀ (L : List (List ℕ)),
        ((L.filter fun t => !t.isEmpty).map fun t =>
          tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum =
        (L.map fun t =>
          tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum := by
      intro L; induction L with
      | nil => rfl
      | cons t ts ih =>
        cases t with
        | nil =>
          simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons, List.map_nil, tourCostPoints_nil, zero_add,
            ih]
        | cons _ _ =>
          simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
            List.map_cons, List.sum_cons, ih]
    have hsum_le : (2 * (m0 : ℝ)) * (rawTours.map fun t =>
          tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane)).sum ≤
        costs.sum := by
      rw [list_sum_mul_left_real, List.map_map]
      have hgen : ∀ (k : ℕ) (L : List (List (List (Option ℕ)))) (cs : List ℝ),
          L.length = k → cs.length = k →
          (∀ c < k, (2 * (m0 : ℝ)) * tourCostPoints (natPtToPlane depotPt)
            (((rotateClosedToTour ((L.getD c []).headD [])).map termPt).map natPtToPlane) ≤
            cs.getD c 0) →
          ((L.map fun ws => rotateClosedToTour (ws.headD [])).map
            ((fun x => (2 * (m0 : ℝ)) * x) ∘ fun t =>
              tourCostPoints (natPtToPlane depotPt) ((t.map termPt).map natPtToPlane))).sum ≤
          cs.sum := by
        intro k; induction k with
        | zero =>
          intro L cs hL hcs _
          cases L with | cons _ _ => simp at hL | nil =>
          cases cs with | cons _ _ => simp at hcs | nil => simp
        | succ k ih =>
          intro L cs hL hcs hle
          cases L with | nil => simp at hL | cons x xs =>
          cases cs with | nil => simp at hcs | cons r rs =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          have h0 := hle 0 (Nat.zero_lt_succ k)
          simp only [List.getD_cons_zero] at h0
          have hrest := ih xs rs (by simpa using hL) (by simpa using hcs) fun c hc => by
            simpa only [List.getD_cons_succ] using hle (c + 1) (Nat.succ_lt_succ hc)
          linarith
      exact hgen K best.2.2 costs hl2 hclen fun c hc => (hcolor c hc).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.length_filter_le _ _).trans (by simp [rawTours, hl2])
    · intro t ht
      have hne := (List.mem_filter.mp ht).2
      cases t with | nil => simp at hne | cons _ _ => simp
    · rw [hfilt_flat]; exact hflat_perm.trans hcov
    · intro t ht
      have ht_raw := (List.mem_filter.mp ht).1
      obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp ht_raw
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hws
      have hget : best.2.2.getD c [] = best.2.2[c]'hc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
      simpa only [hget] using (hcolor c (by omega)).2.1
    · rw [hfilt_cost]
      exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg prec)).trans hcsum

end Papers.arxiv_2209_05520
