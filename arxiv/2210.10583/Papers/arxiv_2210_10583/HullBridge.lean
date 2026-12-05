module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_10583.HullGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overmars–van Leeuwen `O(log n)` 6-Case Bridge Search (`arXiv:2210.10583`)

This module implements the `O(h(tL) + h(tR))` lower-right common-tangent (bridge) algorithm
`findBridge` of Overmars and van Leeuwen (1981) on `HullBST` chains, proving exact correctness
and visit-count bounds (`findBridge_spec`).
-/

public section

namespace Papers.arxiv_2210_10583

section Bridge

variable {ι : Type*}

/-! ### Overmars–van Leeuwen `O(log n)` 6-Case Bridge Search -/

/-- Exact rational evaluation of the line through `(a, b)` at `xMid`. -/
@[expose] def lineEvalQ (a b : HullPoint ι) (xMid : ℚ) : ℚ :=
  a.y + (b.y - a.y) * (xMid - a.x) / (b.x - a.x)

/-- Real line evaluation `a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)`. -/
private noncomputable def lineEvalR (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)

private theorem lineEvalQ_cast (a b : HullPoint ι) (xMid : ℚ) :
    (lineEvalQ a b xMid : ℝ) = lineEvalR a.toProd b.toProd (xMid : ℝ) := by
  simp [lineEvalQ, lineEvalR]

/-- Core recursive Overmars–van Leeuwen 6-case bridge search on two valid `HullBST`s `tL` and `tR`,
terminating by `tL.size + tR.size` and visiting at most `tL.height + tR.height` nodes. -/
@[expose] def findBridgeAux (xMid : ℚ) (predL succL predR succR : Option (HullPoint ι))
    (tL tR : HullBST ι) : Option (HullPoint ι × HullPoint ι) :=
  match tL, tR with
  | .node p hL miL maL lL rL, .node q hR miR maR lR rR =>
      let pPred := lL.maxElem?.or predL
      let pSucc := rL.minElem?.or succL
      let qPred := lR.maxElem?.or predR
      let qSucc := rR.minElem?.or succR
      if q.y ≤ p.y then
        findBridgeAux xMid predL (some p) predR succR lL (.node q hR miR maR lR rR)
      else
        let leftConcave := match pPred with
          | some a => decide (cross2DQ p q a ≤ 0)
          | none => false
        if leftConcave then
          findBridgeAux xMid predL (some p) predR succR lL (.node q hR miR maR lR rR)
        else
          let rightConcave := match qSucc with
            | some b => decide (cross2DQ p q b ≤ 0)
            | none => false
          if rightConcave then
            findBridgeAux xMid predL succL (some q) succR (.node p hL miL maL lL rL) rR
          else
            let lRight := match pSucc with
              | some a => decide (cross2DQ p q a < 0)
              | none => false
            let rLeft := match qPred with
              | some b => decide (cross2DQ p q b < 0)
              | none => false
            match lRight, rLeft with
            | false, false => some (p, q)
            | true, false =>
                findBridgeAux xMid (some p) succL predR succR rL (.node q hR miR maR lR rR)
            | false, true =>
                findBridgeAux xMid predL succL predR (some q) (.node p hL miL maL lL rL) lR
            | true, true =>
                match pSucc, qPred with
                | some pS, some qP =>
                    if lineEvalQ p pS xMid ≤ lineEvalQ qP q xMid then
                      findBridgeAux xMid (some p) succL predR succR rL (.node q hR miR maR lR rR)
                    else
                      findBridgeAux xMid predL succL predR (some q) (.node p hL miL maL lL rL) lR
                | _, _ => some (p, q)
  | _, _ => none
termination_by tL.size + tR.size
decreasing_by all_goals (simp only [HullBST.size_node]; omega)

/-- Node visits of `findBridgeAux`. -/
@[expose] def findBridgeAuxVisits (xMid : ℚ) (predL succL predR succR : Option (HullPoint ι))
    (tL tR : HullBST ι) : ℕ :=
  match tL, tR with
  | .node p hL miL maL lL rL, .node q hR miR maR lR rR =>
      let pPred := lL.maxElem?.or predL
      let pSucc := rL.minElem?.or succL
      let qPred := lR.maxElem?.or predR
      let qSucc := rR.minElem?.or succR
      if q.y ≤ p.y then
        1 + findBridgeAuxVisits xMid predL (some p) predR succR lL (.node q hR miR maR lR rR)
      else
        let leftConcave := match pPred with
          | some a => decide (cross2DQ p q a ≤ 0)
          | none => false
        if leftConcave then
          1 + findBridgeAuxVisits xMid predL (some p) predR succR lL (.node q hR miR maR lR rR)
        else
          let rightConcave := match qSucc with
            | some b => decide (cross2DQ p q b ≤ 0)
            | none => false
          if rightConcave then
            1 + findBridgeAuxVisits xMid predL succL (some q) succR (.node p hL miL maL lL rL) rR
          else
            let lRight := match pSucc with
              | some a => decide (cross2DQ p q a < 0)
              | none => false
            let rLeft := match qPred with
              | some b => decide (cross2DQ p q b < 0)
              | none => false
            match lRight, rLeft with
            | false, false => 1
            | true, false =>
                1 + findBridgeAuxVisits xMid (some p) succL predR succR rL
                  (.node q hR miR maR lR rR)
            | false, true =>
                1 + findBridgeAuxVisits xMid predL succL predR (some q)
                  (.node p hL miL maL lL rL) lR
            | true, true =>
                match pSucc, qPred with
                | some pS, some qP =>
                    if lineEvalQ p pS xMid ≤ lineEvalQ qP q xMid then
                      1 + findBridgeAuxVisits xMid (some p) succL predR succR rL
                        (.node q hR miR maR lR rR)
                    else
                      1 + findBridgeAuxVisits xMid predL succL predR (some q)
                        (.node p hL miL maL lL rL) lR
                | _, _ => 1
  | _, _ => 0
termination_by tL.size + tR.size
decreasing_by all_goals (simp only [HullBST.size_node]; omega)

/-- Top-level `O(h(tL) + h(tR))` bridge finder on two strictly `x`-separated lower-right hull
trees `tL` and `tR` with `tL.min.y < tR.min.y`. -/
@[expose] def findBridge (tL tR : HullBST ι) : Option (HullPoint ι × HullPoint ι) :=
  match tL.maxElem?, tR.minElem? with
  | some pMax, some qMin => findBridgeAux ((pMax.x + qMin.x) / 2) none none none none tL tR
  | _, _ => none

/-- Node visits of `findBridge`. -/
@[expose] def findBridgeVisits (tL tR : HullBST ι) : ℕ :=
  match tL.maxElem?, tR.minElem? with
  | some pMax, some qMin => findBridgeAuxVisits ((pMax.x + qMin.x) / 2) none none none none tL tR
  | _, _ => 1

/-- Visit bound for `findBridgeAux`: at most `tL.height + tR.height`. -/
theorem findBridgeAuxVisits_le (xMid : ℚ) (predL succL predR succR : Option (HullPoint ι))
    {tL tR : HullBST ι} (hcL : tL.HeightConsistent) (hcR : tR.HeightConsistent) :
    findBridgeAuxVisits xMid predL succL predR succR tL tR ≤ tL.height + tR.height := by
  induction hn : tL.size + tR.size using Nat.strong_induction_on
      generalizing tL tR predL succL predR succR with
  | ind n ih =>
    cases tL with
    | nil => simp [findBridgeAuxVisits]
    | node p hL miL maL lL rL =>
      cases tR with
      | nil => simp [findBridgeAuxVisits]
      | node q hR miR maR lR rR =>
        obtain ⟨hhL, hclL, hcrL⟩ := hcL
        obtain ⟨hhR, hclR, hcrR⟩ := hcR
        have hcL' : (HullBST.node p hL miL maL lL rL).HeightConsistent := ⟨hhL, hclL, hcrL⟩
        have hcR' : (HullBST.node q hR miR maR lR rR).HeightConsistent := ⟨hhR, hclR, hcrR⟩
        rw [findBridgeAuxVisits.eq_def]
        dsimp only
        have hstepL : ∀ (pr su : Option (HullPoint ι)),
            findBridgeAuxVisits xMid pr su predR succR lL (.node q hR miR maR lR rR) ≤
              lL.height + hR := fun pr su ↦ by
          simpa using ih (lL.size + (HullBST.node q hR miR maR lR rR).size)
            (by simp only [HullBST.size_node] at hn ⊢; omega) pr su predR succR hclL hcR' rfl
        have hstepRL : ∀ (pr su : Option (HullPoint ι)),
            findBridgeAuxVisits xMid pr su predR succR rL (.node q hR miR maR lR rR) ≤
              rL.height + hR := fun pr su ↦ by
          simpa using ih (rL.size + (HullBST.node q hR miR maR lR rR).size)
            (by simp only [HullBST.size_node] at hn ⊢; omega) pr su predR succR hcrL hcR' rfl
        have hstepLR : ∀ (pr su : Option (HullPoint ι)),
            findBridgeAuxVisits xMid predL succL pr su (.node p hL miL maL lL rL) lR ≤
              hL + lR.height := fun pr su ↦ by
          simpa using ih ((HullBST.node p hL miL maL lL rL).size + lR.size)
            (by simp only [HullBST.size_node] at hn ⊢; omega) predL succL pr su hcL' hclR rfl
        have hstepRR : ∀ (pr su : Option (HullPoint ι)),
            findBridgeAuxVisits xMid predL succL pr su (.node p hL miL maL lL rL) rR ≤
              hL + rR.height := fun pr su ↦ by
          simpa using ih ((HullBST.node p hL miL maL lL rL).size + rR.size)
            (by simp only [HullBST.size_node] at hn ⊢; omega) predL succL pr su hcL' hcrR rfl
        simp only [HullBST.height_node]
        split_ifs
        · exact (Nat.add_le_add_left (hstepL predL (some p)) 1).trans (by omega)
        · exact (Nat.add_le_add_left (hstepL predL (some p)) 1).trans (by omega)
        · exact (Nat.add_le_add_left (hstepRR (some q) succR) 1).trans (by omega)
        · split
          · omega
          · exact (Nat.add_le_add_left (hstepRL (some p) succL) 1).trans (by omega)
          · exact (Nat.add_le_add_left (hstepLR predR (some q)) 1).trans (by omega)
          · split
            · split_ifs
              · exact (Nat.add_le_add_left (hstepRL (some p) succL) 1).trans (by omega)
              · exact (Nat.add_le_add_left (hstepLR predR (some q)) 1).trans (by omega)
            · omega

/-- Visit bound for `findBridge`: at most `tL.height + tR.height + 1`. -/
theorem findBridgeVisits_le {tL tR : HullBST ι}
    (hcL : tL.HeightConsistent) (hcR : tR.HeightConsistent) :
    findBridgeVisits tL tR ≤ tL.height + tR.height + 1 := by
  unfold findBridgeVisits
  cases tL.maxElem? <;> cases tR.minElem? <;> dsimp only <;> try omega
  exact (findBridgeAuxVisits_le _ _ _ _ _ hcL hcR).trans (Nat.le_succ _)


/-- **Correctness of `findBridgeAux`**: if `pStar ∈ tL` and `qStar ∈ tR` form the bridge of
`(L, R)`, then `findBridgeAux` returns `some (pStar, qStar)`. -/
private theorem findBridgeAux_spec {L R : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    (hR : IsLowerRightChain (R.map HullPoint.toProd))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a.x < b.x)
    {xMid : ℚ} (hmidL : ∀ a ∈ L, a.x < xMid) (hmidR : ∀ b ∈ R, xMid < b.x)
    {pStar qStar : HullPoint ι} (hB : IsBridge L R pStar qStar)
    {tL tR : HullBST ι} (htL : tL.Valid) (htR : tR.Valid)
    (prefL suffL prefR suffR : List (HullPoint ι))
    (hLeq : L = prefL ++ tL.toList ++ suffL)
    (hReq : R = prefR ++ tR.toList ++ suffR)
    (predL succL predR succR : Option (HullPoint ι))
    (hpredL : predL = prefL.getLast?) (hsuccL : succL = suffL.head?)
    (hpredR : predR = prefR.getLast?) (hsuccR : succR = suffR.head?)
    (hpIn : pStar ∈ tL.toList) (hqIn : qStar ∈ tR.toList) :
    findBridgeAux xMid predL succL predR succR tL tR = some (pStar, qStar) := by
  have hordL : L.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hL.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  have hordR : R.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hR.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  induction hn : tL.size + tR.size using Nat.strong_induction_on
      generalizing tL tR prefL suffL prefR suffR predL succL predR succR with
  | ind n ih =>
    cases tL with
    | nil => cases hpIn
    | node p hLv miL maL lL rL =>
      cases tR with
      | nil => cases hqIn
      | node q hRv miR maR lR rR =>
        have htL' : (HullBST.node p hLv miL maL lL rL).Valid := htL
        have htR' : (HullBST.node q hRv miR maR lR rR).Valid := htR
        obtain ⟨⟨_, hclL, hcrL⟩, ⟨_, _, hblL, hbrL⟩, ⟨_, _, hbclL, hbcrL⟩,
          ⟨holL, horL, hlL_p, hp_rL⟩⟩ := htL
        obtain ⟨⟨_, hclR, hcrR⟩, ⟨_, _, hblR, hbrR⟩, ⟨_, _, hbclR, hbcrR⟩,
          ⟨holR, horR, hlR_q, hq_rR⟩⟩ := htR
        have hlLV : lL.Valid := ⟨hclL, hblL, hbclL, holL⟩
        have hrLV : rL.Valid := ⟨hcrL, hbrL, hbcrL, horL⟩
        have hlRV : lR.Valid := ⟨hclR, hblR, hbclR, holR⟩
        have hrRV : rR.Valid := ⟨hcrR, hbrR, hbcrR, horR⟩
        have hpL : p ∈ L := by rw [hLeq]; simp
        have hqR : q ∈ R := by rw [hReq]; simp
        have hL_split : L = (prefL ++ lL.toList) ++ [p] ++ (rL.toList ++ suffL) := by
          simp [hLeq, List.append_assoc]
        have hR_split : R = (prefR ++ lR.toList) ++ [q] ++ (rR.toList ++ suffR) := by
          simp [hReq, List.append_assoc]
        have hpPred_eq : lL.maxElem?.or predL = (prefL ++ lL.toList).getLast? := by
          rw [hbclL.maxElem?_eq_getLast?]
          cases hl : lL.toList with
          | nil => simp [hpredL]
          | cons a as =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a as),
              List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]; rfl
        have hpSucc_eq : rL.minElem?.or succL = (rL.toList ++ suffL).head? := by
          rw [hbcrL.minElem?_eq_head?]
          cases hr : rL.toList with
          | nil => simp [hsuccL]
          | cons a as => simp
        have hqPred_eq : lR.maxElem?.or predR = (prefR ++ lR.toList).getLast? := by
          rw [hbclR.maxElem?_eq_getLast?]
          cases hl : lR.toList with
          | nil => simp [hpredR]
          | cons a as =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a as),
              List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]; rfl
        have hqSucc_eq : rR.minElem?.or succR = (rR.toList ++ suffR).head? := by
          rw [hbcrR.minElem?_eq_head?]
          cases hr : rR.toList with
          | nil => simp [hsuccR]
          | cons a as => simp
        -- Helpers to deduce child-subtree membership of `pStar` and `qStar`:
        have hgo_lL : pStar.x < p.x → pStar ∈ lL.toList := fun hlt ↦ by
          simp only [HullBST.toList_node, List.mem_append, List.mem_singleton] at hpIn
          rcases hpIn with (h | rfl) | h
          · exact h
          · exact absurd rfl (ne_of_lt hlt)
          · linarith [hp_rL pStar h]
        have hgo_rL : p.x < pStar.x → pStar ∈ rL.toList := fun hgt ↦ by
          simp only [HullBST.toList_node, List.mem_append, List.mem_singleton] at hpIn
          rcases hpIn with (h | rfl) | h
          · linarith [hlL_p pStar h]
          · exact absurd rfl (ne_of_lt hgt)
          · exact h
        have hgo_lR : qStar.x < q.x → qStar ∈ lR.toList := fun hlt ↦ by
          simp only [HullBST.toList_node, List.mem_append, List.mem_singleton] at hqIn
          rcases hqIn with (h | rfl) | h
          · exact h
          · exact absurd rfl (ne_of_lt hlt)
          · linarith [hq_rR qStar h]
        have hgo_rR : q.x < qStar.x → qStar ∈ rR.toList := fun hgt ↦ by
          simp only [HullBST.toList_node, List.mem_append, List.mem_singleton] at hqIn
          rcases hqIn with (h | rfl) | h
          · linarith [hlR_q qStar h]
          · exact absurd rfl (ne_of_lt hgt)
          · exact h
        have hrec_lL : pStar.x < p.x →
            findBridgeAux xMid predL (some p) predR succR lL (.node q hRv miR maR lR rR) =
              some (pStar, qStar) := fun hlt ↦
          ih (lL.size + (HullBST.node q hRv miR maR lR rR).size)
            (by simp only [HullBST.size_node] at hn ⊢; omega)
            hlLV htR' prefL (p :: (rL.toList ++ suffL)) prefR suffR
            (by simp [hLeq, List.append_assoc]) hReq
            predL (some p) predR succR hpredL rfl hpredR hsuccR (hgo_lL hlt) hqIn rfl
        have hrec_rL : p.x < pStar.x →
            findBridgeAux xMid (some p) succL predR succR rL (.node q hRv miR maR lR rR) =
              some (pStar, qStar) := fun hgt ↦
          ih (rL.size + (HullBST.node q hRv miR maR lR rR).size)
            (by simp only [HullBST.size_node] at hn ⊢; omega)
            hrLV htR' (prefL ++ lL.toList ++ [p]) suffL prefR suffR
            (by simp [hLeq, List.append_assoc]) hReq
            (some p) succL predR succR (by simp) hsuccL hpredR hsuccR (hgo_rL hgt) hqIn rfl
        have hrec_lR : qStar.x < q.x →
            findBridgeAux xMid predL succL predR (some q) (.node p hLv miL maL lL rL) lR =
              some (pStar, qStar) := fun hlt ↦
          ih ((HullBST.node p hLv miL maL lL rL).size + lR.size)
            (by simp only [HullBST.size_node] at hn ⊢; omega)
            htL' hlRV prefL suffL prefR (q :: (rR.toList ++ suffR))
            hLeq (by simp [hReq, List.append_assoc])
            predL succL predR (some q) hpredL hsuccL hpredR rfl hpIn (hgo_lR hlt) rfl
        have hrec_rR : q.x < qStar.x →
            findBridgeAux xMid predL succL (some q) succR (.node p hLv miL maL lL rL) rR =
              some (pStar, qStar) := fun hgt ↦
          ih ((HullBST.node p hLv miL maL lL rL).size + rR.size)
            (by simp only [HullBST.size_node] at hn ⊢; omega)
            htL' hrRV prefL suffL (prefR ++ lR.toList ++ [q]) suffR
            hLeq (by simp [hReq, List.append_assoc])
            predL succL (some q) succR hpredL hsuccL (by simp) hsuccR hpIn (hgo_rR hgt) rfl
        -- Also record common inequalities:
        have hcB_p : 0 ≤ cross2D pStar.toProd qStar.toProd p.toProd :=
          hB.cross2D_nonneg_left hordL hpL
        have hcB_q : 0 ≤ cross2D pStar.toProd qStar.toProd q.toProd :=
          hB.cross2D_nonneg_right hordR hqR
        have hpq_x : (p.x : ℝ) < (q.x : ℝ) := Rat.cast_lt.mpr (hsep p hpL q hqR)
        have hpSqS_x : (pStar.x : ℝ) < (qStar.x : ℝ) :=
          Rat.cast_lt.mpr (hsep pStar hB.1 qStar hB.2.1)
        have hqSpS_x : 0 < qStar.toProd.1 - pStar.toProd.1 := by
          change 0 < (qStar.x : ℝ) - pStar.x; linarith
        have hpSqS_y : (pStar.y : ℝ) < (qStar.y : ℝ) := Rat.cast_lt.mpr hB.2.2.1
        rw [findBridgeAux.eq_def]
        dsimp only
        -- Case 0: `q.y ≤ p.y` ⟹ `pStar.x < p.x`!
        by_cases hqy : q.y ≤ p.y
        · simp only [hqy, ↓reduceIte]
          apply hrec_lL
          by_contra hge
          push Not at hge
          have hp_le_pS_y : p.y ≤ pStar.y := by
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [chain_eq_of_x_eq hL hpL hB.1 heq]
            · exact le_of_lt (chain_y_lt_of_x_lt hL hpL hB.1 hlt)
          have hq_le_pS : (q.y : ℝ) ≤ (pStar.y : ℝ) := Rat.cast_le.mpr (le_trans hqy hp_le_pS_y)
          have hpS_q : (pStar.x : ℝ) < (q.x : ℝ) := Rat.cast_lt.mpr (hsep pStar hB.1 q hqR)
          simp only [cross2D_eq_det] at hcB_q
          change 0 ≤ ((qStar.x : ℝ) - pStar.x) * ((q.y : ℝ) - pStar.y) -
            ((qStar.y : ℝ) - pStar.y) * ((q.x : ℝ) - pStar.x) at hcB_q
          nlinarith
        · simp only [hqy, ↓reduceIte]
          push Not at hqy
          -- Case 1: `leftConcave` (`pPred = some a`, `cross2D p q a ≤ 0`) ⟹ `pStar.x < p.x`!
          by_cases hLC : (match lL.maxElem?.or predL with
              | some a => decide (cross2DQ p q a ≤ 0)
              | none => false) = true
          · simp only [hLC, ↓reduceIte]
            cases ha : lL.maxElem?.or predL with
            | none => rw [ha] at hLC; cases hLC
            | some a =>
              rw [ha, decide_eq_true_eq] at hLC
              have ha_cross : cross2D p.toProd q.toProd a.toProd ≤ 0 := by
                rw [← cross2DQ_cast]; exact_mod_cast hLC
              have ha_mem_pref : a ∈ prefL ++ lL.toList := by
                rw [hpPred_eq] at ha; exact List.mem_of_getLast? ha
              have haL : a ∈ L := by
                rw [hL_split]
                exact List.mem_append_left _ (List.mem_append_left _ ha_mem_pref)
              have ha_lt_p : a.x < p.x := by
                obtain ⟨ia, hia, ha_get⟩ := List.getElem_of_mem ha_mem_pref
                have hpk : (prefL ++ lL.toList).length < L.length := by rw [hL_split]; simp
                have hget_a : L[ia]'(by omega) = a := by
                  have hLa : L = (prefL ++ lL.toList) ++ (p :: (rL.toList ++ suffL)) := by
                    simp [hL_split, List.append_assoc]
                  have he : L[ia]'(by omega) =
                      ((prefL ++ lL.toList) ++ (p :: (rL.toList ++ suffL)))[ia]'(by
                        rw [← hLa]; omega) := by congr 1
                  rw [he, List.getElem_append_left hia, ha_get]
                have hget_p : L[(prefL ++ lL.toList).length]'hpk = p := by simp [hL_split]
                have hlt := List.pairwise_iff_getElem.mp hordL ia (prefL ++ lL.toList).length
                  (by omega) hpk hia
                rwa [hget_a, hget_p] at hlt
              apply hrec_lL
              by_contra hge
              push Not at hge
              rcases eq_or_lt_of_le hge with hpeq | hplt
              · have hp_eq : p = pStar := chain_eq_of_x_eq hL hpL hB.1 hpeq
                subst hp_eq
                have h1 : 0 < cross2D p.toProd qStar.toProd a.toProd := hB.2.2.2.1 a haL ha_lt_p
                have hid := four_point_at_p p.toProd q.toProd qStar.toProd a.toProd
                have hpa : 0 < p.toProd.1 - a.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr ha_lt_p)
                have hqp : 0 < q.toProd.1 - p.toProd.1 := by
                  change 0 < (q.x : ℝ) - p.x; linarith
                have hqSp : 0 < qStar.toProd.1 - p.toProd.1 := by
                  change 0 < (qStar.x : ℝ) - p.x; linarith
                nlinarith
              · have hc_chain : 0 < cross2D a.toProd p.toProd pStar.toProd :=
                  chain_cross_of_lt hL haL hpL hB.1 ha_lt_p hplt
                have hpa : 0 < p.toProd.1 - a.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr ha_lt_p)
                have hpSp : 0 < pStar.toProd.1 - p.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hplt)
                have hqp : 0 < q.toProd.1 - p.toProd.1 := by change 0 < (q.x : ℝ) - p.x; linarith
                have hqpS : 0 < q.toProd.1 - pStar.toProd.1 :=
                  sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hB.1 q hqR))
                have hid1 : (p.toProd.1 - a.toProd.1) * cross2D p.toProd q.toProd pStar.toProd =
                    (q.toProd.1 - p.toProd.1) * cross2D a.toProd p.toProd pStar.toProd -
                    (pStar.toProd.1 - p.toProd.1) * cross2D p.toProd q.toProd a.toProd := by
                  simp only [cross2D_eq_det]; ring
                have hpS_above : 0 < cross2D p.toProd q.toProd pStar.toProd := by nlinarith
                have hid2 := affine_sandwich_left p.toProd q.toProd pStar.toProd qStar.toProd
                nlinarith
          · have hLC_f : (match lL.maxElem?.or predL with
                | some a => decide (cross2DQ p q a ≤ 0)
                | none => false) = false := Bool.eq_false_iff.mpr hLC
            simp only [hLC_f, Bool.false_eq_true, ↓reduceIte]
            -- Case 2: `rightConcave` (`qSucc = some b`, `cross2D p q b ≤ 0`) ⟹ `q.x < qStar.x`!
            by_cases hRC : (match rR.minElem?.or succR with
                | some b => decide (cross2DQ p q b ≤ 0)
                | none => false) = true
            · simp only [hRC, ↓reduceIte]
              cases hb : rR.minElem?.or succR with
              | none => rw [hb] at hRC; cases hRC
              | some b =>
                rw [hb, decide_eq_true_eq] at hRC
                have hb_cross : cross2D p.toProd q.toProd b.toProd ≤ 0 := by
                  rw [← cross2DQ_cast]; exact_mod_cast hRC
                have hb_mem_suff : b ∈ rR.toList ++ suffR := by
                  rw [hqSucc_eq] at hb; exact List.mem_of_head? hb
                have hbR : b ∈ R := by rw [hR_split]; simp [hb_mem_suff]
                have hq_lt_b : q.x < b.x := by
                  obtain ⟨ib, hib, hb_get⟩ := List.getElem_of_mem hb_mem_suff
                  let kR := (prefR ++ lR.toList).length
                  have hqk : kR < R.length := by rw [hR_split]; simp [kR]
                  have hbk : kR + 1 + ib < R.length := by
                    dsimp only [kR]
                    rw [hR_split]
                    simp only [List.length_append, List.length_singleton] at hib ⊢
                    omega
                  have hget_q : R[kR]'hqk = q := by simp [hR_split, kR]
                  have hget_b : R[kR + 1 + ib]'hbk = b := by
                    have hlenR : (prefR ++ lR.toList ++ [q]).length = kR + 1 := by simp [kR]; omega
                    have hge : (prefR ++ lR.toList ++ [q]).length ≤ kR + 1 + ib := by omega
                    have he : R[kR + 1 + ib]'hbk =
                        ((prefR ++ lR.toList ++ [q]) ++ (rR.toList ++ suffR))[kR + 1 + ib]'(by
                          rw [← hR_split]; exact hbk) := by congr 1
                    rw [he, List.getElem_append_right hge]
                    have hsub : kR + 1 + ib - (prefR ++ lR.toList ++ [q]).length = ib := by omega
                    simpa only [hsub] using hb_get
                  have hlt := List.pairwise_iff_getElem.mp hordR kR (kR + 1 + ib) hqk hbk (by omega)
                  rwa [hget_q, hget_b] at hlt
                apply hrec_rR
                by_contra hle
                push Not at hle
                rcases eq_or_lt_of_le hle with hqeq | hqlt
                · have hq_eq : qStar = q := chain_eq_of_x_eq hR hB.2.1 hqR hqeq
                  subst hq_eq
                  have h1 : 0 < cross2D pStar.toProd qStar.toProd b.toProd :=
                    hB.2.2.2.2.2.2 b hbR hq_lt_b
                  have hid := four_point_at_q p.toProd pStar.toProd qStar.toProd b.toProd
                  have hbq : 0 < b.toProd.1 - qStar.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr hq_lt_b)
                  have hqp : 0 < qStar.toProd.1 - p.toProd.1 := by
                    change 0 < (qStar.x : ℝ) - p.x; linarith
                  have hqpS : 0 < qStar.toProd.1 - pStar.toProd.1 := by
                    change 0 < (qStar.x : ℝ) - pStar.x; linarith
                  nlinarith
                · have hc_chain : 0 < cross2D qStar.toProd q.toProd b.toProd :=
                    chain_cross_of_lt hR hB.2.1 hqR hbR hqlt hq_lt_b
                  have hbq : 0 < b.toProd.1 - q.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hq_lt_b)
                  have hqqS : 0 < q.toProd.1 - qStar.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hqlt)
                  have hqp : 0 < q.toProd.1 - p.toProd.1 := by change 0 < (q.x : ℝ) - p.x; linarith
                  have hqSp : 0 < qStar.toProd.1 - p.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr (hsep p hpL qStar hB.2.1))
                  have hid1 : (b.toProd.1 - q.toProd.1) * cross2D p.toProd q.toProd qStar.toProd =
                      (q.toProd.1 - p.toProd.1) * cross2D qStar.toProd q.toProd b.toProd -
                      (q.toProd.1 - qStar.toProd.1) * cross2D p.toProd q.toProd b.toProd := by
                    simp only [cross2D_eq_det]; ring
                  have hqS_above : 0 < cross2D p.toProd q.toProd qStar.toProd := by nlinarith
                  have hid2 := affine_sandwich_right p.toProd q.toProd pStar.toProd qStar.toProd
                  nlinarith
            · have hRC_f : (match rR.minElem?.or succR with
                  | some b => decide (cross2DQ p q b ≤ 0)
                  | none => false) = false := Bool.eq_false_iff.mpr hRC
              simp only [hRC_f, Bool.false_eq_true, ↓reduceIte]
              -- Record local left-support at `p` and local right-support at `q`:
              have hp_left_ok : ∀ a, lL.maxElem?.or predL = some a →
                  0 < cross2D p.toProd q.toProd a.toProd := by
                intro a ha
                rw [ha, decide_eq_false_iff_not, not_le] at hLC_f
                rw [← cross2DQ_cast]; exact_mod_cast hLC_f
              have hq_right_ok : ∀ b, rR.minElem?.or succR = some b →
                  0 < cross2D p.toProd q.toProd b.toProd := by
                intro b hb
                rw [hb, decide_eq_false_iff_not, not_le] at hRC_f
                rw [← cross2DQ_cast]; exact_mod_cast hRC_f
              -- Helper for `L_sup`: when `lRight = false`, `L` satisfies global bridge conds.
              let kL := (prefL ++ lL.toList).length
              have hkL : kL < L.length := by rw [hL_split]; simp [kL]
              have hget_kL : L[kL]'hkL = p := by simp [hL_split, kL]
              let kR := (prefR ++ lR.toList).length
              have hkR : kR < R.length := by rw [hR_split]; simp [kR]
              have hget_kR : R[kR]'hkR = q := by simp [hR_split, kR]
              have hL_pred_get : ∀ (hk0 : 0 < kL),
                  lL.maxElem?.or predL = some (L[kL - 1]'(by omega)) := fun hk0 ↦ by
                have hne : prefL ++ lL.toList ≠ [] := by
                  intro hemp
                  have : kL = 0 := by dsimp only [kL]; rw [hemp]; rfl
                  omega
                rw [hpPred_eq, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                have hlt : kL - 1 < (prefL ++ lL.toList).length := by
                  dsimp only [kL] at hk0 ⊢; omega
                have hLa : L = (prefL ++ lL.toList) ++ (p :: (rL.toList ++ suffL)) := by
                  simp [hL_split, List.append_assoc]
                have he : L[kL - 1]'(by omega) =
                    ((prefL ++ lL.toList) ++ (p :: (rL.toList ++ suffL)))[kL - 1]'(by
                      rw [← hLa]; omega) := by congr 1
                rw [he, List.getElem_append_left hlt]
              have hL_succ_get : ∀ (hk1 : kL + 1 < L.length),
                  rL.minElem?.or succL = some (L[kL + 1]'hk1) := fun hk1 ↦ by
                have hne : rL.toList ++ suffL ≠ [] := by
                  intro hemp; rw [hL_split, hemp] at hk1; simp [kL] at hk1; omega
                rw [hpSucc_eq, List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                have hlenL : (prefL ++ lL.toList ++ [p]).length = kL + 1 := by simp [kL]; omega
                have hge : (prefL ++ lL.toList ++ [p]).length ≤ kL + 1 := by omega
                have he : L[kL + 1]'hk1 =
                    ((prefL ++ lL.toList ++ [p]) ++ (rL.toList ++ suffL))[kL + 1]'(by
                      rw [← hL_split]; exact hk1) := by congr 1
                rw [he, List.getElem_append_right hge]
                congr 2; omega
              have hR_pred_get : ∀ (hk0 : 0 < kR),
                  lR.maxElem?.or predR = some (R[kR - 1]'(by omega)) := fun hk0 ↦ by
                have hne : prefR ++ lR.toList ≠ [] := by
                  intro hemp
                  have : kR = 0 := by dsimp only [kR]; rw [hemp]; rfl
                  omega
                rw [hqPred_eq, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                have hlt : kR - 1 < (prefR ++ lR.toList).length := by
                  dsimp only [kR] at hk0 ⊢; omega
                have hRa : R = (prefR ++ lR.toList) ++ (q :: (rR.toList ++ suffR)) := by
                  simp [hR_split, List.append_assoc]
                have he : R[kR - 1]'(by omega) =
                    ((prefR ++ lR.toList) ++ (q :: (rR.toList ++ suffR)))[kR - 1]'(by
                      rw [← hRa]; omega) := by congr 1
                rw [he, List.getElem_append_left hlt]
              have hR_succ_get : ∀ (hk1 : kR + 1 < R.length),
                  rR.minElem?.or succR = some (R[kR + 1]'hk1) := fun hk1 ↦ by
                have hne : rR.toList ++ suffR ≠ [] := by
                  intro hemp; rw [hR_split, hemp] at hk1; simp [kR] at hk1; omega
                rw [hqSucc_eq, List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                have hlenR : (prefR ++ lR.toList ++ [q]).length = kR + 1 := by simp [kR]; omega
                have hge : (prefR ++ lR.toList ++ [q]).length ≤ kR + 1 := by omega
                have he : R[kR + 1]'hk1 =
                    ((prefR ++ lR.toList ++ [q]) ++ (rR.toList ++ suffR))[kR + 1]'(by
                      rw [← hR_split]; exact hk1) := by congr 1
                rw [he, List.getElem_append_right hge]
                congr 2; omega
              -- Now split on `(lRight, rLeft)`:
              cases hLR : (match rL.minElem?.or succL with
                  | some a => decide (cross2DQ p q a < 0) | none => false) <;>
                cases hRL : (match lR.maxElem?.or predR with
                  | some b => decide (cross2DQ p q b < 0) | none => false)
              · -- Case 3: `(false, false)` = `(L_sup, R_sup)` → `(p, q)` IS the bridge!
                have hglL := global_left_of_local hL hkL (fun a ha ↦ hsep a ha q hqR)
                  (fun hk0 ↦ hget_kL ▸ hp_left_ok _ (hL_pred_get hk0))
                  (fun hk1 ↦ by
                    have hs := hL_succ_get hk1
                    rw [hs, decide_eq_false_iff_not, not_lt] at hLR
                    rw [hget_kL, ← cross2DQ_cast]; exact_mod_cast hLR)
                have hglR := global_right_of_local hR hkR (fun b hb ↦ hsep p hpL b hb)
                  (fun hk0 ↦ by
                    have hs := hR_pred_get hk0
                    rw [hs, decide_eq_false_iff_not, not_lt] at hRL
                    rw [hget_kR, ← cross2DQ_cast]; exact_mod_cast hRL)
                  (fun hk1 ↦ hget_kR ▸ hq_right_ok _ (hR_succ_get hk1))
                rw [hget_kL] at hglL
                rw [hget_kR] at hglR
                have hB_pq : IsBridge L R p q :=
                  ⟨hpL, hqR, hqy, hglL.1, hglL.2, hglR.1, hglR.2⟩
                obtain ⟨rfl, rfl⟩ := hB_pq.unique hL hR hsep hB
                rfl
              · -- Case 5: `(false, true)` = `(L_sup, R_left)` → `qStar.x < q.x`!
                cases hb : lR.maxElem?.or predR with
                | none => rw [hb] at hRL; cases hRL
                | some b =>
                  rw [hb, decide_eq_true_eq] at hRL
                  have hb_cross : cross2D p.toProd q.toProd b.toProd < 0 := by
                    rw [← cross2DQ_cast]; exact_mod_cast hRL
                  have hb_mem_pref : b ∈ prefR ++ lR.toList := by
                    rw [hqPred_eq] at hb; exact List.mem_of_getLast? hb
                  have hbR : b ∈ R := by
                    rw [hR_split]
                    exact List.mem_append_left _ (List.mem_append_left _ hb_mem_pref)
                  have hb_lt_q : b.x < q.x := by
                    obtain ⟨ib, hib, hb_get⟩ := List.getElem_of_mem hb_mem_pref
                    have hRa : R = (prefR ++ lR.toList) ++ (q :: (rR.toList ++ suffR)) := by
                      simp [hR_split, List.append_assoc]
                    have hget_b : R[ib]'(by omega) = b := by
                      have he : R[ib]'(by omega) =
                          ((prefR ++ lR.toList) ++ (q :: (rR.toList ++ suffR)))[ib]'(by
                            rw [← hRa]; omega) := by congr 1
                      rw [he, List.getElem_append_left hib, hb_get]
                    have hlt := List.pairwise_iff_getElem.mp hordR ib kR (by omega) hkR hib
                    rwa [hget_b, hget_kR] at hlt
                  have hglL := global_left_of_local hL hkL (fun a ha ↦ hsep a ha q hqR)
                    (fun hk0 ↦ hget_kL ▸ hp_left_ok _ (hL_pred_get hk0))
                    (fun hk1 ↦ by
                      have hs := hL_succ_get hk1
                      rw [hs, decide_eq_false_iff_not, not_lt] at hLR
                      rw [hget_kL, ← cross2DQ_cast]; exact_mod_cast hLR)
                  rw [hget_kL] at hglL
                  have hpS_ge : 0 ≤ cross2D p.toProd q.toProd pStar.toProd := by
                    rcases lt_trichotomy pStar.x p.x with hlt | heq | hgt
                    · exact le_of_lt (hglL.1 pStar hB.1 hlt)
                    · rw [chain_eq_of_x_eq hL hB.1 hpL heq]; simp only [cross2D_eq_det]
                      ring_nf; exact le_rfl
                    · exact hglL.2 pStar hB.1 hgt
                  apply hrec_lR
                  by_contra hge
                  push Not at hge
                  have hqpS : 0 < q.toProd.1 - pStar.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hB.1 q hqR))
                  have hqp : 0 < q.toProd.1 - p.toProd.1 := by change 0 < (q.x : ℝ) - p.x; linarith
                  have hqb : 0 < q.toProd.1 - b.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hb_lt_q)
                  have hbpS : 0 < b.toProd.1 - pStar.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hB.1 b hbR))
                  -- First show `cross2D pStar q b < 0`:
                  have hid_pqb : (q.toProd.1 - p.toProd.1) *
                      cross2D pStar.toProd q.toProd b.toProd =
                      (q.toProd.1 - pStar.toProd.1) * cross2D p.toProd q.toProd b.toProd -
                      (q.toProd.1 - b.toProd.1) * cross2D p.toProd q.toProd pStar.toProd := by
                    simp only [cross2D_eq_det]; ring
                  have hc_pSqb : cross2D pStar.toProd q.toProd b.toProd < 0 := by nlinarith
                  rcases eq_or_lt_of_le hge with hqeq | hqgt
                  · have hq_eq : q = qStar := chain_eq_of_x_eq hR hqR hB.2.1 hqeq
                    rw [hq_eq] at hc_pSqb
                    have := hB.cross2D_nonneg_right hordR hbR
                    linarith
                  · have hc_ch : 0 < cross2D b.toProd q.toProd qStar.toProd :=
                      chain_cross_of_lt hR hbR hqR hB.2.1 hb_lt_q hqgt
                    have hqSq : 0 < qStar.toProd.1 - q.toProd.1 :=
                      sub_pos.mpr (Rat.cast_lt.mpr hqgt)
                    have hid2 : (q.toProd.1 - b.toProd.1) *
                        cross2D pStar.toProd qStar.toProd q.toProd =
                        (qStar.toProd.1 - q.toProd.1) *
                          cross2D pStar.toProd q.toProd b.toProd -
                        (q.toProd.1 - pStar.toProd.1) *
                          cross2D b.toProd q.toProd qStar.toProd := by
                      simp only [cross2D_eq_det]; ring
                    nlinarith only [hid2, hqb, hcB_q, hqSq, hc_pSqb, hqpS, hc_ch]
              · -- Case 4: `(true, false)` = `(L_right, R_sup)` → `p.x < pStar.x`!
                cases ha : rL.minElem?.or succL with
                | none => rw [ha] at hLR; cases hLR
                | some a =>
                  rw [ha, decide_eq_true_eq] at hLR
                  have ha_cross : cross2D p.toProd q.toProd a.toProd < 0 := by
                    rw [← cross2DQ_cast]; exact_mod_cast hLR
                  have ha_mem_suff : a ∈ rL.toList ++ suffL := by
                    rw [hpSucc_eq] at ha; exact List.mem_of_head? ha
                  have haL : a ∈ L := by rw [hL_split]; simp [ha_mem_suff]
                  have hp_lt_a : p.x < a.x := by
                    obtain ⟨ia, hia, ha_get⟩ := List.getElem_of_mem ha_mem_suff
                    have hak : kL + 1 + ia < L.length := by
                      dsimp only [kL]
                      rw [hL_split]
                      simp only [List.length_append, List.length_singleton] at hia ⊢
                      omega
                    have hget_a : L[kL + 1 + ia]'hak = a := by
                      have hlenL : (prefL ++ lL.toList ++ [p]).length = kL + 1 := by
                        simp [kL]; omega
                      have hge : (prefL ++ lL.toList ++ [p]).length ≤ kL + 1 + ia := by omega
                      have he : L[kL + 1 + ia]'hak =
                          ((prefL ++ lL.toList ++ [p]) ++ (rL.toList ++ suffL))[kL + 1 + ia]'(by
                            rw [← hL_split]; exact hak) := by congr 1
                      rw [he, List.getElem_append_right hge]
                      have hsub : kL + 1 + ia - (prefL ++ lL.toList ++ [p]).length = ia := by omega
                      simpa only [hsub] using ha_get
                    have hlt :=
                      List.pairwise_iff_getElem.mp hordL kL (kL + 1 + ia) hkL hak (by omega)
                    rwa [hget_kL, hget_a] at hlt
                  have hglR := global_right_of_local hR hkR (fun b hb ↦ hsep p hpL b hb)
                    (fun hk0 ↦ by
                      have hs := hR_pred_get hk0
                      rw [hs, decide_eq_false_iff_not, not_lt] at hRL
                      rw [hget_kR, ← cross2DQ_cast]; exact_mod_cast hRL)
                    (fun hk1 ↦ hget_kR ▸ hq_right_ok _ (hR_succ_get hk1))
                  rw [hget_kR] at hglR
                  have hqS_ge : 0 ≤ cross2D p.toProd q.toProd qStar.toProd := by
                    rcases lt_trichotomy qStar.x q.x with hlt | heq | hgt
                    · exact hglR.1 qStar hB.2.1 hlt
                    · rw [chain_eq_of_x_eq hR hB.2.1 hqR heq]; simp only [cross2D_eq_det]
                      ring_nf; exact le_rfl
                    · exact le_of_lt (hglR.2 qStar hB.2.1 hgt)
                  apply hrec_rL
                  by_contra hle
                  push Not at hle
                  have hqSp : 0 < qStar.toProd.1 - p.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr (hsep p hpL qStar hB.2.1))
                  have hqp : 0 < q.toProd.1 - p.toProd.1 := by change 0 < (q.x : ℝ) - p.x; linarith
                  have hap : 0 < a.toProd.1 - p.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hp_lt_a)
                  have hqSa : 0 < qStar.toProd.1 - a.toProd.1 :=
                    sub_pos.mpr (Rat.cast_lt.mpr (hsep a haL qStar hB.2.1))
                  have hid_pqa : (q.toProd.1 - p.toProd.1) *
                      cross2D p.toProd qStar.toProd a.toProd =
                      (qStar.toProd.1 - p.toProd.1) * cross2D p.toProd q.toProd a.toProd -
                      (a.toProd.1 - p.toProd.1) * cross2D p.toProd q.toProd qStar.toProd := by
                    simp only [cross2D_eq_det]; ring
                  have hc_pqSa : cross2D p.toProd qStar.toProd a.toProd < 0 := by nlinarith
                  rcases eq_or_lt_of_le hle with hpeq | hplt
                  · have hp_eq : pStar = p := chain_eq_of_x_eq hL hB.1 hpL hpeq
                    rw [← hp_eq] at hc_pqSa
                    have := hB.cross2D_nonneg_left hordL haL
                    linarith
                  · have hc_ch : 0 < cross2D pStar.toProd p.toProd a.toProd :=
                      chain_cross_of_lt hL hB.1 hpL haL hplt hp_lt_a
                    have hppS : 0 < p.toProd.1 - pStar.toProd.1 :=
                      sub_pos.mpr (Rat.cast_lt.mpr hplt)
                    have hid3 : (a.toProd.1 - p.toProd.1) *
                        cross2D pStar.toProd qStar.toProd p.toProd =
                        (p.toProd.1 - pStar.toProd.1) *
                          cross2D p.toProd qStar.toProd a.toProd -
                        (qStar.toProd.1 - p.toProd.1) *
                          cross2D pStar.toProd p.toProd a.toProd := by
                      simp only [cross2D_eq_det]; ring
                    nlinarith only [hid3, hap, hcB_p, hppS, hc_pqSa, hqSp, hc_ch]
              · -- Case 6: `(true, true)` (`L_right, R_left`): compare `T_L(xMid)` vs `T_R(xMid)`.
                cases ha : rL.minElem?.or succL with
                | none => rw [ha] at hLR; cases hLR
                | some pS =>
                  cases hb : lR.maxElem?.or predR with
                  | none => rw [hb] at hRL; cases hRL
                  | some qP =>
                    rw [ha, decide_eq_true_eq] at hLR
                    rw [hb, decide_eq_true_eq] at hRL
                    have hpS_mem : pS ∈ rL.toList ++ suffL := by
                      rw [hpSucc_eq] at ha; exact List.mem_of_head? ha
                    have hqP_mem : qP ∈ prefR ++ lR.toList := by
                      rw [hqPred_eq] at hb; exact List.mem_of_getLast? hb
                    have hpSL : pS ∈ L := by rw [hL_split]; simp [hpS_mem]
                    have hqPR : qP ∈ R := by
                      rw [hR_split]
                      exact List.mem_append_left _ (List.mem_append_left _ hqP_mem)
                    -- `pS = L[kL + 1]` and `qP = R[kR - 1]` are immediate neighbors!
                    have hkL1 : kL + 1 < L.length := by
                      cases hne : rL.toList ++ suffL with
                      | nil => rw [hne] at hpS_mem; cases hpS_mem
                      | cons _ _ => rw [hL_split, hne]; simp [kL]; omega
                    have hpS_eq : L[kL + 1]'hkL1 = pS := by
                      have hs := hL_succ_get hkL1
                      rw [ha] at hs; exact (Option.some.inj hs).symm
                    have hkR0 : 0 < kR := by
                      cases hne : prefR ++ lR.toList with
                      | nil => rw [hne] at hqP_mem; cases hqP_mem
                      | cons _ _ => dsimp only [kR]; rw [hne]; simp
                    have hqP_eq : R[kR - 1]'(by omega) = qP := by
                      have hs := hR_pred_get hkR0
                      rw [hb] at hs; exact (Option.some.inj hs).symm
                    -- Tangent support: `∀ a ∈ L, T_L(a.x) ≤ a.y` and `∀ b ∈ R, T_R(b.x) ≤ b.y`.
                    have hTL_sup : ∀ a ∈ L, 0 ≤ cross2D p.toProd pS.toProd a.toProd := by
                      intro a ha'
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
                      have hc := hL.cross2D_consec_nonneg (i := kL) (j := j)
                        (by simpa using hkL1) (by simpa using hj)
                      simp only [List.getElem_map] at hc
                      rwa [hget_kL, hpS_eq] at hc
                    have hTR_sup : ∀ b ∈ R, 0 ≤ cross2D qP.toProd q.toProd b.toProd := by
                      intro b hb'
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
                      have hc := hR.cross2D_consec_nonneg (i := kR - 1) (j := j)
                        (by simp; omega) (by simpa using hj)
                      simp only [List.getElem_map] at hc
                      have hget1 : R[kR - 1 + 1]'(by omega) = q := by
                        have hkm : kR - 1 + 1 = kR := by omega
                        simpa [hkm] using hget_kR
                      rwa [hqP_eq, hget1] at hc
                    have hp_pS_x : (0 : ℝ) < pS.toProd.1 - p.toProd.1 := by
                      have h := (List.pairwise_iff_getElem.mp hL.1 kL (kL + 1)
                        (by simpa using hkL) (by simpa using hkL1) (by omega)).1
                      simp only [List.getElem_map, hget_kL, hpS_eq] at h; linarith
                    have hqP_q_x : (0 : ℝ) < q.toProd.1 - qP.toProd.1 := by
                      have h := (List.pairwise_iff_getElem.mp hR.1 (kR - 1) kR
                        (by simp; omega) (by simpa using hkR) (by omega)).1
                      simp only [List.getElem_map, hqP_eq, hget_kR] at h; linarith
                    have hLR_R : cross2D p.toProd q.toProd pS.toProd < 0 := by
                      rw [← cross2DQ_cast]; exact_mod_cast hLR
                    have hRL_R : cross2D p.toProd q.toProd qP.toProd < 0 := by
                      rw [← cross2DQ_cast]; exact_mod_cast hRL
                    -- Slopes `sL < sPQ < sR`:
                    have hsL_lt_sR : (pS.toProd.2 - p.toProd.2) / (pS.toProd.1 - p.toProd.1) <
                        (q.toProd.2 - qP.toProd.2) / (q.toProd.1 - qP.toProd.1) := by
                      have hs1 : (pS.toProd.2 - p.toProd.2) / (pS.toProd.1 - p.toProd.1) <
                          (q.toProd.2 - p.toProd.2) / (q.toProd.1 - p.toProd.1) := by
                        rw [div_lt_div_iff₀ hp_pS_x (by change 0 < (q.x : ℝ) - p.x; linarith)]
                        simp only [cross2D_eq_det] at hLR_R; linarith
                      have hs2 : (q.toProd.2 - p.toProd.2) / (q.toProd.1 - p.toProd.1) <
                          (q.toProd.2 - qP.toProd.2) / (q.toProd.1 - qP.toProd.1) := by
                        rw [div_lt_div_iff₀ (by change 0 < (q.x : ℝ) - p.x; linarith) hqP_q_x]
                        simp only [cross2D_eq_det] at hRL_R; linarith
                      exact lt_trans hs1 hs2
                    -- `B = lineEvalR p* q*`, `T_L = lineEvalR p pS`, `T_R = lineEvalR qP q`:
                    have hB_le_p : lineEvalR pStar.toProd qStar.toProd p.toProd.1 ≤ p.toProd.2 := by
                      unfold lineEvalR
                      have h := (div_le_iff₀ (by change 0 < (qStar.x : ℝ) - pStar.x; linarith)).mpr
                        (show (qStar.toProd.2 - pStar.toProd.2) * (p.toProd.1 - pStar.toProd.1) ≤
                          (p.toProd.2 - pStar.toProd.2) * (qStar.toProd.1 - pStar.toProd.1) by
                            simp only [cross2D_eq_det] at hcB_p; linarith)
                      linarith
                    have hB_le_q : lineEvalR pStar.toProd qStar.toProd q.toProd.1 ≤ q.toProd.2 := by
                      unfold lineEvalR
                      have h := (div_le_iff₀ (by change 0 < (qStar.x : ℝ) - pStar.x; linarith)).mpr
                        (show (qStar.toProd.2 - pStar.toProd.2) * (q.toProd.1 - pStar.toProd.1) ≤
                          (q.toProd.2 - pStar.toProd.2) * (qStar.toProd.1 - pStar.toProd.1) by
                            simp only [cross2D_eq_det] at hcB_q; linarith)
                      linarith
                    have hTL_le_pS :
                        lineEvalR p.toProd pS.toProd pStar.toProd.1 ≤ pStar.toProd.2 := by
                      have hc := hTL_sup pStar hB.1
                      unfold lineEvalR
                      have h := (div_le_iff₀ hp_pS_x).mpr
                        (show (pS.toProd.2 - p.toProd.2) * (pStar.toProd.1 - p.toProd.1) ≤
                          (pStar.toProd.2 - p.toProd.2) * (pS.toProd.1 - p.toProd.1) by
                            simp only [cross2D_eq_det] at hc; linarith)
                      linarith
                    have hTR_le_qS :
                        lineEvalR qP.toProd q.toProd qStar.toProd.1 ≤ qStar.toProd.2 := by
                      have hc := hTR_sup qStar hB.2.1
                      unfold lineEvalR
                      have h := (div_le_iff₀ hqP_q_x).mpr
                        (show (q.toProd.2 - qP.toProd.2) * (qStar.toProd.1 - qP.toProd.1) ≤
                          (qStar.toProd.2 - qP.toProd.2) * (q.toProd.1 - qP.toProd.1) by
                            simp only [cross2D_eq_det] at hc; linarith)
                      linarith
                    have hB_at_pS : lineEvalR pStar.toProd qStar.toProd pStar.toProd.1 =
                        pStar.toProd.2 := by unfold lineEvalR; simp
                    have hB_at_qS : lineEvalR pStar.toProd qStar.toProd qStar.toProd.1 =
                        qStar.toProd.2 := by
                      unfold lineEvalR
                      have hne : qStar.toProd.1 - pStar.toProd.1 ≠ 0 := by
                        change (qStar.x : ℝ) - pStar.x ≠ 0; linarith
                      field_simp [hne]; ring
                    have hTL_at_p : lineEvalR p.toProd pS.toProd p.toProd.1 = p.toProd.2 := by
                      unfold lineEvalR; simp
                    have hTR_at_q : lineEvalR qP.toProd q.toProd q.toProd.1 = q.toProd.2 := by
                      unfold lineEvalR
                      have hne : q.toProd.1 - qP.toProd.1 ≠ 0 := ne_of_gt hqP_q_x
                      field_simp [hne]; ring
                    -- Affine difference formula `lineEvalR a b x₂ - lineEvalR a b x₁`.
                    have hlin_diff : ∀ (a b : ℝ × ℝ) (x₁ x₂ : ℝ),
                        lineEvalR a b x₂ - lineEvalR a b x₁ =
                          ((b.2 - a.2) / (b.1 - a.1)) * (x₂ - x₁) := fun a b x₁ x₂ ↦ by
                      unfold lineEvalR; ring
                    dsimp only
                    split_ifs with hcmp
                    · -- `T_L(xMid) ≤ T_R(xMid)` → `p.x < pStar.x`!
                      have hcmpR : lineEvalR p.toProd pS.toProd (xMid : ℝ) ≤
                          lineEvalR qP.toProd q.toProd (xMid : ℝ) := by
                        rw [← lineEvalQ_cast, ← lineEvalQ_cast]; exact Rat.cast_le.mpr hcmp
                      apply hrec_rL
                      by_contra hle
                      push Not at hle
                      -- Since `p* ≤ p < pS` in `L`, `S* ≤ sL`:
                      have hS_le_sL : (qStar.toProd.2 - pStar.toProd.2) /
                          (qStar.toProd.1 - pStar.toProd.1) ≤
                          (pS.toProd.2 - p.toProd.2) / (pS.toProd.1 - p.toProd.1) := by
                        have hc_pS : 0 ≤ cross2D pStar.toProd qStar.toProd pS.toProd :=
                          hB.cross2D_nonneg_left hordL hpSL
                        rw [div_le_div_iff₀ hqSpS_x hp_pS_x]
                        rcases eq_or_lt_of_le hle with hpeq | hplt
                        · rw [chain_eq_of_x_eq hL hB.1 hpL hpeq] at hc_pS ⊢
                          simp only [cross2D_eq_det] at hc_pS; linarith
                        · have hp_lt_pS : p.x < pS.x := Rat.cast_lt.mp
                            (show p.toProd.1 < pS.toProd.1 by linarith only [hp_pS_x])
                          have hc_ch := chain_cross_of_lt hL hB.1 hpL hpSL hplt hp_lt_pS
                          have h1 : (pS.toProd.2 - p.toProd.2) * (p.toProd.1 - pStar.toProd.1) >
                              (p.toProd.2 - pStar.toProd.2) * (pS.toProd.1 - p.toProd.1) := by
                            simp only [cross2D_eq_det] at hc_ch; linarith only [hc_ch]
                          have h2 :
                              (qStar.toProd.2 - pStar.toProd.2) * (p.toProd.1 - pStar.toProd.1) ≤
                              (p.toProd.2 - pStar.toProd.2) *
                                (qStar.toProd.1 - pStar.toProd.1) := by
                            simp only [cross2D_eq_det] at hcB_p; linarith only [hcB_p]
                          have hppS : 0 < p.toProd.1 - pStar.toProd.1 :=
                            sub_pos.mpr (Rat.cast_lt.mpr hplt)
                          nlinarith only [h1, h2, hppS, hp_pS_x, hqSpS_x]
                      -- `B(xMid) ≤ T_L(xMid)` (since `B(p.x) ≤ T_L(p.x)`, `p.x < xMid`, `S* ≤ sL`):
                      have hB_le_TL : lineEvalR pStar.toProd qStar.toProd (xMid : ℝ) ≤
                          lineEvalR p.toProd pS.toProd (xMid : ℝ) := by
                        have h1 := hlin_diff pStar.toProd qStar.toProd p.toProd.1 (xMid : ℝ)
                        have h2 := hlin_diff p.toProd pS.toProd p.toProd.1 (xMid : ℝ)
                        have hpxm : 0 < (xMid : ℝ) - p.toProd.1 :=
                          sub_pos.mpr (Rat.cast_lt.mpr (hmidL p hpL))
                        nlinarith only [h1, h2, hB_le_p, hTL_at_p, hS_le_sL, hpxm]
                      -- `T_R(xMid) < B(xMid)` (`T_R(q*.x) ≤ B(q*.x)`, `xMid < q*.x`, `S* < sR`).
                      have hTR_lt_B : lineEvalR qP.toProd q.toProd (xMid : ℝ) <
                          lineEvalR pStar.toProd qStar.toProd (xMid : ℝ) := by
                        have h1 := hlin_diff pStar.toProd qStar.toProd (xMid : ℝ) qStar.toProd.1
                        have h2 := hlin_diff qP.toProd q.toProd (xMid : ℝ) qStar.toProd.1
                        have hqSxm : 0 < qStar.toProd.1 - (xMid : ℝ) :=
                          sub_pos.mpr (Rat.cast_lt.mpr (hmidR qStar hB.2.1))
                        have hS_lt_sR : (qStar.toProd.2 - pStar.toProd.2) /
                            (qStar.toProd.1 - pStar.toProd.1) <
                            (q.toProd.2 - qP.toProd.2) / (q.toProd.1 - qP.toProd.1) :=
                          lt_of_le_of_lt hS_le_sL hsL_lt_sR
                        nlinarith only [h1, h2, hTR_le_qS, hB_at_qS, hS_lt_sR, hqSxm]
                      linarith only [hcmpR, hB_le_TL, hTR_lt_B]
                    · -- `T_R(xMid) < T_L(xMid)` → `qStar.x < q.x`!
                      push Not at hcmp
                      have hcmpR : lineEvalR qP.toProd q.toProd (xMid : ℝ) <
                          lineEvalR p.toProd pS.toProd (xMid : ℝ) := by
                        rw [← lineEvalQ_cast, ← lineEvalQ_cast]; exact Rat.cast_lt.mpr hcmp
                      apply hrec_lR
                      by_contra hge
                      push Not at hge
                      -- Since `qP < q ≤ q*` in `R`, `sR ≤ S*`:
                      have hsR_le_S : (q.toProd.2 - qP.toProd.2) / (q.toProd.1 - qP.toProd.1) ≤
                          (qStar.toProd.2 - pStar.toProd.2) /
                            (qStar.toProd.1 - pStar.toProd.1) := by
                        have hc_qP : 0 ≤ cross2D pStar.toProd qStar.toProd qP.toProd :=
                          hB.cross2D_nonneg_right hordR hqPR
                        rw [div_le_div_iff₀ hqP_q_x hqSpS_x]
                        rcases eq_or_lt_of_le hge with hqeq | hqgt
                        · rw [← chain_eq_of_x_eq hR hqR hB.2.1 hqeq] at hc_qP ⊢
                          simp only [cross2D_eq_det] at hc_qP; linarith
                        · have hqP_lt_q : qP.x < q.x := Rat.cast_lt.mp
                            (show qP.toProd.1 < q.toProd.1 by linarith only [hqP_q_x])
                          have hc_ch := chain_cross_of_lt hR hqPR hqR hB.2.1 hqP_lt_q hqgt
                          have h1 : (q.toProd.2 - qP.toProd.2) * (qStar.toProd.1 - q.toProd.1) <
                              (qStar.toProd.2 - q.toProd.2) * (q.toProd.1 - qP.toProd.1) := by
                            simp only [cross2D_eq_det] at hc_ch; linarith only [hc_ch]
                          have h2 :
                              (qStar.toProd.2 - q.toProd.2) * (qStar.toProd.1 - pStar.toProd.1) ≤
                              (qStar.toProd.2 - pStar.toProd.2) *
                                (qStar.toProd.1 - q.toProd.1) := by
                            simp only [cross2D_eq_det] at hcB_q; linarith only [hcB_q]
                          have hqSq : 0 < qStar.toProd.1 - q.toProd.1 :=
                            sub_pos.mpr (Rat.cast_lt.mpr hqgt)
                          nlinarith only [h1, h2, hqSq, hqP_q_x, hqSpS_x]
                      -- `B(xMid) ≤ T_R(xMid)` (since `B(q.x) ≤ T_R(q.x)`, `xMid < q.x`, `sR ≤ S*`):
                      have hB_le_TR : lineEvalR pStar.toProd qStar.toProd (xMid : ℝ) ≤
                          lineEvalR qP.toProd q.toProd (xMid : ℝ) := by
                        have h1 := hlin_diff pStar.toProd qStar.toProd (xMid : ℝ) q.toProd.1
                        have h2 := hlin_diff qP.toProd q.toProd (xMid : ℝ) q.toProd.1
                        have hqxm : 0 < q.toProd.1 - (xMid : ℝ) :=
                          sub_pos.mpr (Rat.cast_lt.mpr (hmidR q hqR))
                        nlinarith only [h1, h2, hB_le_q, hTR_at_q, hsR_le_S, hqxm]
                      -- `T_L(xMid) < B(xMid)` (`T_L(p*.x) ≤ B(p*.x)`, `p*.x < xMid`, `sL < S*`).
                      have hTL_lt_B : lineEvalR p.toProd pS.toProd (xMid : ℝ) <
                          lineEvalR pStar.toProd qStar.toProd (xMid : ℝ) := by
                        have h1 := hlin_diff pStar.toProd qStar.toProd pStar.toProd.1 (xMid : ℝ)
                        have h2 := hlin_diff p.toProd pS.toProd pStar.toProd.1 (xMid : ℝ)
                        have hpSxm : 0 < (xMid : ℝ) - pStar.toProd.1 :=
                          sub_pos.mpr (Rat.cast_lt.mpr (hmidL pStar hB.1))
                        have hsL_lt_S : (pS.toProd.2 - p.toProd.2) / (pS.toProd.1 - p.toProd.1) <
                            (qStar.toProd.2 - pStar.toProd.2) /
                              (qStar.toProd.1 - pStar.toProd.1) :=
                          lt_of_lt_of_le hsL_lt_sR hsR_le_S
                        nlinarith only [h1, h2, hTL_le_pS, hB_at_pS, hsL_lt_S, hpSxm]
                      linarith only [hcmpR, hB_le_TR, hTL_lt_B]

/-- **Top-level bridge correctness**: on two nonempty strictly `x`-separated lower-right hull trees
`tL` and `tR` with `tL.min.y < tR.min.y`, `findBridge tL tR` returns `some (p*, q*)` satisfying
`IsBridge tL.toList tR.toList p* q*` in at most `tL.height + tR.height + 1` visits. -/
theorem findBridge_spec {tL tR : HullBST ι} (htL : tL.IsHullTree) (htR : tR.IsHullTree)
    (hLne : tL ≠ .nil) (hRne : tR ≠ .nil)
    (hsep : ∀ a ∈ tL.toList, ∀ b ∈ tR.toList, a.x < b.x)
    (hymin : ∀ a b, tL.minElem? = some a → tR.minElem? = some b → a.y < b.y) :
    ∃ pStar qStar,
      findBridge tL tR = some (pStar, qStar) ∧
      IsBridge tL.toList tR.toList pStar qStar ∧
      findBridgeVisits tL tR ≤ tL.height + tR.height + 1 := by
  have hLneL : tL.toList ≠ [] := HullBST.toList_eq_nil_iff.not.mpr hLne
  have hRneL : tR.toList ≠ [] := HullBST.toList_eq_nil_iff.not.mpr hRne
  have hLmin : tL.minElem? = some (tL.toList.head hLneL) := by
    rw [htL.1.2.2.1.minElem?_eq_head?, List.head?_eq_some_head hLneL]
  have hRmin : tR.minElem? = some (tR.toList.head hRneL) := by
    rw [htR.1.2.2.1.minElem?_eq_head?, List.head?_eq_some_head hRneL]
  have hLmax : tL.maxElem? = some (tL.toList.getLast hLneL) := by
    rw [htL.1.2.2.1.maxElem?_eq_getLast?, List.getLast?_eq_some_getLast hLneL]
  obtain ⟨pStar, qStar, hB⟩ :=
    exists_isBridge htL.2 htR.2 hLneL hRneL hsep (hymin _ _ hLmin hRmin)
  let pMax := tL.toList.getLast hLneL
  let qMin := tR.toList.head hRneL
  have hmidL : ∀ a ∈ tL.toList, a.x < (pMax.x + qMin.x) / 2 := by
    intro a ha
    have hale : a.x ≤ pMax.x := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [pMax, List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp htL.1.2.2.2.pairwise_lt
          i (tL.toList.length - 1) hi (by omega) hlt)
    have hlt := hsep pMax (List.getLast_mem hLneL) qMin (List.head_mem hRneL)
    linarith
  have hmidR : ∀ b ∈ tR.toList, (pMax.x + qMin.x) / 2 < b.x := by
    intro b hb
    have hge : qMin.x ≤ b.x := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      simp only [qMin, List.head_eq_getElem_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp htR.1.2.2.2.pairwise_lt 0 j
          (List.length_pos_of_ne_nil hRneL) hj hpos)
    have hlt := hsep pMax (List.getLast_mem hLneL) qMin (List.head_mem hRneL)
    linarith
  have hret : findBridge tL tR = some (pStar, qStar) := by
    unfold findBridge
    rw [hLmax, hRmin]
    exact findBridgeAux_spec htL.2 htR.2 hsep hmidL hmidR hB htL.1 htR.1 [] [] [] []
      (by simp) (by simp) none none none none rfl rfl rfl rfl hB.1 hB.2.1
  exact ⟨pStar, qStar, hret, hB, findBridgeVisits_le htL.1.1 htR.1.1⟩


end Bridge

end Papers.arxiv_2210_10583
