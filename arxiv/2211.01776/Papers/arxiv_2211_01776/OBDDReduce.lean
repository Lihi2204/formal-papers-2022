module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2211_01776.OBDD
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Bottom-Up Polynomial-Time OBDD Reduction (`OBDD.reduce`)

Implements Bryant's bottom-up reduction on raw OBDD representations and proves that for every
ordered BDD `B : OBDD n m`, `B.reduce : OBDD n m` is a reduced OBDD (`B.reduce.IsReduced`)
computing the identical Boolean function (`B.reduce.eval = B.eval`) with `B.reduce.size ≤ B.size`.

## Main definitions

* `Papers.arxiv_2211_01776.findNodeIdx`: linear search for an existing reduced triple.
* `Papers.arxiv_2211_01776.rawReduceNodeStep`, `Papers.arxiv_2211_01776.rawReduceLevel`,
  `Papers.arxiv_2211_01776.rawReduceOBDD`: executable bottom-up reduction on raw lists.
* `Papers.arxiv_2211_01776.OBDD.reduce`: reduced OBDD associated with any `B : OBDD n m`.

## Main results

* `Papers.arxiv_2211_01776.OBDD.eval_reduce`: semantic preservation `B.reduce.eval = B.eval`.
* `Papers.arxiv_2211_01776.OBDD.reduce_isReduced`: reducedness of `B.reduce`.
* `Papers.arxiv_2211_01776.OBDD.size_reduce_le`: size bound `B.reduce.size ≤ B.size`.
* `Papers.arxiv_2211_01776.OBDD.rawNodes_reduce`,
  `Papers.arxiv_2211_01776.OBDD.rawOutputs_reduce`: exact agreement with `rawReduceOBDD`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib

/-- Raw lookup of the first index `j` in `nodes` equal to `target`. -/
@[expose] def findNodeIdx (nodes : List (ℕ × ℕ × ℕ)) (target : ℕ × ℕ × ℕ) : Option ℕ :=
  (List.range nodes.length).find? fun j => decide (nodes.getD j (0, 0, 0) = target)

/-- Single node step of Bryant's bottom-up OBDD reduction on raw lists. -/
@[expose] def rawReduceNodeStep (v : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (ℕ × ℕ × ℕ) × List ℕ) (i : ℕ) : List (ℕ × ℕ × ℕ) × List ℕ :=
  let nd := nodes.getD i (0, 0, 0)
  if nd.1 == v then
    let h' := st.2.getD nd.2.1 0
    let l' := st.2.getD nd.2.2 0
    if h' == l' then
      (st.1, st.2.set (i + 2) h')
    else
      (findNodeIdx st.1 (v, h', l')).elim
        (st.1 ++ [(v, h', l')], st.2.set (i + 2) (st.1.length + 2))
        (fun j => (st.1, st.2.set (i + 2) (j + 2)))
  else st

theorem rawReduceNodeStep_eq (v : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (ℕ × ℕ × ℕ) × List ℕ) (i : ℕ) :
    rawReduceNodeStep v nodes st i =
      let nd := nodes.getD i (0, 0, 0)
      if nd.1 == v then
        let h' := st.2.getD nd.2.1 0
        let l' := st.2.getD nd.2.2 0
        if h' == l' then
          (st.1, st.2.set (i + 2) h')
        else
          (findNodeIdx st.1 (v, h', l')).elim
            (st.1 ++ [(v, h', l')], st.2.set (i + 2) (st.1.length + 2))
            (fun j => (st.1, st.2.set (i + 2) (j + 2)))
      else st := rfl

/-- Level step of Bryant's bottom-up OBDD reduction for variable `v`. -/
@[expose] def rawReduceLevel (nodes : List (ℕ × ℕ × ℕ)) (st : List (ℕ × ℕ × ℕ) × List ℕ) (v : ℕ) :
    List (ℕ × ℕ × ℕ) × List ℕ :=
  (List.range nodes.length).foldl (rawReduceNodeStep v nodes) st

theorem rawReduceLevel_eq (nodes : List (ℕ × ℕ × ℕ)) (st : List (ℕ × ℕ × ℕ) × List ℕ) (v : ℕ) :
    rawReduceLevel nodes st v =
      (List.range nodes.length).foldl (rawReduceNodeStep v nodes) st := rfl

/-- Raw bottom-up OBDD reduction returning `(reducedNodes, reducedOutputs)`. -/
@[expose] def rawReduceOBDD (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (outputs : List ℕ) :
    List (ℕ × ℕ × ℕ) × List ℕ :=
  let initRemap : List ℕ := [0, 1] ++ List.replicate nodes.length 0
  let st := ((List.range n).reverse).foldl (rawReduceLevel nodes) ([], initRemap)
  (st.1, outputs.map fun r => st.2.getD r 0)

private theorem evalNode_append_preserved {n : ℕ} {nodes : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ}
    (hV : IsValidRawOBDD n nodes) (hV' : IsValidRawOBDD n (nodes ++ [t]))
    (x : BitString n) {r : ℕ} (hr : r < nodes.length + 2) :
    (mkOBDD n 0 (nodes ++ [t]) [] hV' rfl).evalNode x (decodeRef (nodes ++ [t]).length r) =
      (mkOBDD n 0 nodes [] hV rfl).evalNode x (decodeRef nodes.length r) := by
  set B := mkOBDD n 0 nodes [] hV rfl
  set B' := mkOBDD n 0 (nodes ++ [t]) [] hV' rfl
  induction hd : n - B.level (decodeRef nodes.length r) using Nat.strong_induction_on
      generalizing r with
  | ind d ih =>
    by_cases h0 : r = 0
    · subst h0
      rw [decodeRef_zero, decodeRef_zero]
      exact (OBDD.evalNode_leaf (B := B') x false).trans
        (OBDD.evalNode_leaf (B := B) x false).symm
    · by_cases h1 : r = 1
      · subst h1
        rw [decodeRef_one, decodeRef_one]
        exact (OBDD.evalNode_leaf (B := B') x true).trans
          (OBDD.evalNode_leaf (B := B) x true).symm
      · have h2 : r - 2 < nodes.length := by omega
        have h2' : r - 2 < (nodes ++ [t]).length := by simp; omega
        have hdec : decodeRef nodes.length r = .node ⟨r - 2, h2⟩ :=
          decodeRef_node h0 h1 h2
        have hdec' : decodeRef (nodes ++ [t]).length r = .node ⟨r - 2, h2'⟩ :=
          decodeRef_node h0 h1 h2'
        have he1 := OBDD.evalNode_node (B := B') x ⟨r - 2, h2'⟩
        have he2 := OBDD.evalNode_node (B := B) x ⟨r - 2, h2⟩
        rw [hdec, hdec']
        refine he1.trans (Eq.trans ?_ he2.symm)
        have hget : (nodes ++ [t])[r - 2]'h2' = nodes[r - 2]'h2 := List.getElem_append_left h2
        have hvar : B'.var ⟨r - 2, h2'⟩ = B.var ⟨r - 2, h2⟩ :=
          Fin.ext (congrArg Prod.fst hget)
        rw [hvar]
        have hhi_eq : B'.hi ⟨r - 2, h2'⟩ = decodeRef (nodes ++ [t]).length (nodes[r - 2].2.1) :=
          congrArg (fun p : ℕ × ℕ × ℕ => decodeRef (nodes ++ [t]).length p.2.1) hget
        have hlo_eq : B'.lo ⟨r - 2, h2'⟩ = decodeRef (nodes ++ [t]).length (nodes[r - 2].2.2) :=
          congrArg (fun p : ℕ × ℕ × ℕ => decodeRef (nodes ++ [t]).length p.2.2) hget
        have hhi_eq0 : B.hi ⟨r - 2, h2⟩ = decodeRef nodes.length (nodes[r - 2].2.1) := rfl
        have hlo_eq0 : B.lo ⟨r - 2, h2⟩ = decodeRef nodes.length (nodes[r - 2].2.2) := rfl
        split_ifs
        · rw [hhi_eq, hhi_eq0]
          have hgt := B.level_hi_gt ⟨r - 2, h2⟩
          rw [hhi_eq0] at hgt
          have hlt : n - B.level (decodeRef nodes.length nodes[r - 2].2.1) < d := by
            rw [← hd, hdec]
            exact Nat.sub_lt_sub_left (B.var ⟨r - 2, h2⟩).isLt hgt
          exact ih _ hlt (hV (r - 2) h2).2.1 rfl
        · rw [hlo_eq, hlo_eq0]
          have hgt := B.level_lo_gt ⟨r - 2, h2⟩
          rw [hlo_eq0] at hgt
          have hlt : n - B.level (decodeRef nodes.length nodes[r - 2].2.2) < d := by
            rw [← hd, hdec]
            exact Nat.sub_lt_sub_left (B.var ⟨r - 2, h2⟩).isLt hgt
          exact ih _ hlt (hV (r - 2) h2).2.2.1 rfl

private theorem findNodeIdx_spec (nodes : List (ℕ × ℕ × ℕ)) (target : ℕ × ℕ × ℕ) :
    (∀ j, findNodeIdx nodes target = some j → j < nodes.length ∧ nodes[j]? = some target) ∧
    (findNodeIdx nodes target = none → target ∉ nodes) := by
  constructor
  · intro j hj
    unfold findNodeIdx at hj
    have hmem := List.mem_of_find?_eq_some hj
    have hpred := List.find?_some hj
    have hjlt : j < nodes.length := List.mem_range.mp hmem
    refine ⟨hjlt, ?_⟩
    simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hjlt] at hpred
    simp [hjlt, hpred]
  · intro hnone hmem
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hmem
    unfold findNodeIdx at hnone
    have hfalse := List.find?_eq_none.mp hnone j (List.mem_range.mpr hjlt)
    rw [List.getD_eq_getElem _ _ hjlt, hj] at hfalse
    simp at hfalse

/-- Set of internal nodes of `B` processed before `(v, i)` in bottom-up order. -/
private def processedNodes {n m : ℕ} (B : OBDD n m) (v i : ℕ) : Finset (Fin B.size) :=
  Finset.univ.filter fun j => v < (B.var j).val ∨ ((B.var j).val = v ∧ j.val < i)

/-- Invariant of `rawReduceOBDD` at level `v` and index `i`. -/
private def ReduceInv {n m : ℕ} (B : OBDD n m) (v i : ℕ)
    (st : List (ℕ × ℕ × ℕ) × List ℕ) : Prop :=
  IsReducedRawOBDD n st.1 ∧
  st.1.length ≤ (processedNodes B v i).card ∧
  st.2.length = B.size + 2 ∧
  st.2.getD 0 0 = 0 ∧
  st.2.getD 1 0 = 1 ∧
  (∀ r, st.2.getD r 0 < st.1.length + 2) ∧
  (∀ (hV : IsValidRawOBDD n st.1) (j : Fin B.size), j ∈ processedNodes B v i →
    let r' := st.2.getD (j.val + 2) 0
    (B.var j).val ≤ rawLevel n st.1 r' ∧
    ∀ x, (mkOBDD n 0 st.1 [] hV rfl).evalNode x (decodeRef st.1.length r') =
      B.evalNode x (.node j))

private theorem reduceInit_inv {n m : ℕ} (B : OBDD n m) :
    ReduceInv B n 0 ([], [0, 1] ++ List.replicate B.size 0) := by
  refine ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    List.nodup_nil⟩, Nat.zero_le _, by simp, rfl, rfl, fun r => ?_, fun _ j hj => ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hr1 : r = 1
      · subst hr1; simp
      · by_cases hrlt : r < ([0, 1] ++ List.replicate B.size 0).length
        · rw [List.getD_eq_getElem _ _ hrlt, List.getElem_append_right (by simp; omega)]
          simp
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrlt)]; omega
  · simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := (B.var j).isLt
    omega

private theorem rawReduceNodeStep_preserves {n m : ℕ} (B : OBDD n m) (v i : ℕ) (hi : i < B.size)
    (st : List (ℕ × ℕ × ℕ) × List ℕ) (hinv : ReduceInv B v i st) :
    ReduceInv B v (i + 1) (rawReduceNodeStep v B.rawNodes st i) := by
  obtain ⟨hR, hcard, hlen2, h0, h1, hlt2, hsem⟩ := hinv
  have hproc_sub : processedNodes B v i ⊆ processedNodes B v (i + 1) := by
    intro j hj
    simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with h | ⟨heq, hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨heq, by omega⟩
  have hcard_le : (processedNodes B v i).card ≤ (processedNodes B v (i + 1)).card :=
    Finset.card_le_card hproc_sub
  unfold rawReduceNodeStep
  rw [B.getD_rawNodes hi]
  by_cases hvar : (B.var ⟨i, hi⟩).val = v
  · simp only [hvar, beq_self_eq_true, ↓reduceIte]
    set idx : Fin B.size := ⟨i, hi⟩
    set h' := st.2.getD (encodeRef (B.hi idx)) 0
    set l' := st.2.getD (encodeRef (B.lo idx)) 0
    have hh'_lt : h' < st.1.length + 2 := hlt2 _
    have hl'_lt : l' < st.1.length + 2 := hlt2 _
    have hh'_sem : v < rawLevel n st.1 h' ∧
        ∀ x, (mkOBDD n 0 st.1 [] hR.1 rfl).evalNode x (decodeRef st.1.length h') =
          B.evalNode x (B.hi idx) := by
      cases hh : B.hi idx with
      | leaf b =>
        cases b
        · simp only [h', hh, encodeRef_leaf_false, h0, rawLevel_of_lt_two _ (by omega : 0 < 2),
            decodeRef_zero]
          exact ⟨by rw [← hvar]; exact (B.var idx).isLt,
            fun x => (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hR.1 rfl) x false).trans
              (OBDD.evalNode_leaf (B := B) x false).symm⟩
        · simp only [h', hh, encodeRef_leaf_true, h1, rawLevel_of_lt_two _ (by omega : 1 < 2),
            decodeRef_one]
          exact ⟨by rw [← hvar]; exact (B.var idx).isLt,
            fun x => (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hR.1 rfl) x true).trans
              (OBDD.evalNode_leaf (B := B) x true).symm⟩
      | node j =>
        have hjmem : j ∈ processedNodes B v i := by
          simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl (by rw [← hvar]; exact B.hi_lt idx j hh)
        obtain ⟨hlvl, hev⟩ := hsem hR.1 j hjmem
        have hlt := B.hi_lt idx j hh
        have hh'_eq : h' = st.2.getD (j.val + 2) 0 := by simp [h', hh, encodeRef_node]
        rw [hh'_eq]
        exact ⟨by rw [← hvar]; exact Nat.lt_of_lt_of_le hlt hlvl, hev⟩
    have hl'_sem : v < rawLevel n st.1 l' ∧
        ∀ x, (mkOBDD n 0 st.1 [] hR.1 rfl).evalNode x (decodeRef st.1.length l') =
          B.evalNode x (B.lo idx) := by
      cases hl : B.lo idx with
      | leaf b =>
        cases b
        · simp only [l', hl, encodeRef_leaf_false, h0, rawLevel_of_lt_two _ (by omega : 0 < 2),
            decodeRef_zero]
          exact ⟨by rw [← hvar]; exact (B.var idx).isLt,
            fun x => (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hR.1 rfl) x false).trans
              (OBDD.evalNode_leaf (B := B) x false).symm⟩
        · simp only [l', hl, encodeRef_leaf_true, h1, rawLevel_of_lt_two _ (by omega : 1 < 2),
            decodeRef_one]
          exact ⟨by rw [← hvar]; exact (B.var idx).isLt,
            fun x => (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hR.1 rfl) x true).trans
              (OBDD.evalNode_leaf (B := B) x true).symm⟩
      | node j =>
        have hjmem : j ∈ processedNodes B v i := by
          simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl (by rw [← hvar]; exact B.lo_lt idx j hl)
        obtain ⟨hlvl, hev⟩ := hsem hR.1 j hjmem
        have hlt := B.lo_lt idx j hl
        have hl'_eq : l' = st.2.getD (j.val + 2) 0 := by simp [l', hl, encodeRef_node]
        rw [hl'_eq]
        exact ⟨by rw [← hvar]; exact Nat.lt_of_lt_of_le hlt hlvl, hev⟩
    have hcard_succ : (processedNodes B v i).card + 1 = (processedNodes B v (i + 1)).card := by
      have hnotmem : idx ∉ processedNodes B v i := by
        simp [processedNodes, idx, hvar]
      have heq : processedNodes B v (i + 1) = insert idx (processedNodes B v i) := by
        ext j
        simp only [processedNodes, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (hgt | ⟨heq, hlt⟩)
          · exact Or.inr (Or.inl hgt)
          · by_cases hji : j.val = i
            · exact Or.inl (Fin.ext hji)
            · exact Or.inr (Or.inr ⟨heq, by omega⟩)
        · rintro (rfl | hgt | ⟨heq, hlt⟩)
          · exact Or.inr ⟨hvar, Nat.lt_succ_self i⟩
          · exact Or.inl hgt
          · exact Or.inr ⟨heq, by omega⟩
      rw [heq, Finset.card_insert_of_notMem hnotmem]
    by_cases hhl : h' = l'
    · simp only [hhl, beq_self_eq_true, ↓reduceIte]
      refine ⟨hR, le_trans hcard hcard_le, by simp [hlen2],
        by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
          ← List.getD_eq_getElem _ _ (by omega), h0],
        by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
          ← List.getD_eq_getElem _ _ (by omega), h1],
        fun r => ?_, fun hV j hj => ?_⟩
      · by_cases hr : r = i + 2
        · subst hr
          rw [List.getD_eq_getElem _ _ (by simp [hlen2, hi]), List.getElem_set_self]
          exact hl'_lt
        · by_cases hrlt : r < st.2.length
          · rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_set_ne (Ne.symm hr),
              ← List.getD_eq_getElem st.2 0 hrlt]
            exact hlt2 r
          · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
      · by_cases hji : j.val = i
        · have hjidx : j = idx := Fin.ext hji
          subst hjidx
          rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_self]
          refine ⟨by rw [hvar]; exact le_of_lt hl'_sem.1, fun x => ?_⟩
          have hsame : B.evalNode x (B.hi idx) = B.evalNode x (B.lo idx) := by
            rw [← hh'_sem.2 x, hhl, hl'_sem.2 x]
          rw [OBDD.evalNode_node, hl'_sem.2 x, hsame, ite_self]
        · have hne : j.val + 2 ≠ i + 2 := by omega
          have hltj : j.val + 2 < st.2.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp [hltj]), List.getElem_set_ne (Ne.symm hne),
            ← List.getD_eq_getElem _ _ hltj]
          exact hsem hV j (by
            simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with h | ⟨heq, hlt⟩
            · exact Or.inl h
            · exact Or.inr ⟨heq, by omega⟩)
    · simp only [beq_iff_eq, hhl, ↓reduceIte]
      rcases hfind : findNodeIdx st.1 (v, h', l') with _ | j0
      · simp only [Option.elim_none]
        have hnotmem : (v, h', l') ∉ st.1 := (findNodeIdx_spec st.1 (v, h', l')).2 hfind
        have hvlt : v < n := by rw [← hvar]; exact (B.var idx).isLt
        have hrawLvl_append : ∀ r < st.1.length + 2,
            rawLevel n (st.1 ++ [(v, h', l')]) r = rawLevel n st.1 r := fun r hr => by
          by_cases hr2 : r < 2
          · rw [rawLevel_of_lt_two _ hr2, rawLevel_of_lt_two _ hr2]
          · rw [rawLevel_of_ge_two _ hr2, rawLevel_of_ge_two _ hr2]
            have hr2' : r - 2 < st.1.length := by omega
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hr2',
              List.getD_eq_getElem _ _ hr2']
        have hV' : IsValidRawOBDD n (st.1 ++ [(v, h', l')]) := by
          intro j hj
          simp only [List.length_append, List.length_singleton] at hj ⊢
          by_cases hjl : j < st.1.length
          · rw [List.getElem_append_left hjl]
            obtain ⟨ha, hb, hc, hd, he⟩ := hR.1 j hjl
            exact ⟨ha, by omega, by omega, by rwa [hrawLvl_append _ hb],
              by rwa [hrawLvl_append _ hc]⟩
          · have hjeq : j = st.1.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            exact ⟨hvlt, by omega, by omega, by rw [hrawLvl_append _ hh'_lt]; exact hh'_sem.1,
              by rw [hrawLvl_append _ hl'_lt]; exact hl'_sem.1⟩
        have hR' : IsReducedRawOBDD n (st.1 ++ [(v, h', l')]) := by
          refine ⟨hV', fun j hj => ?_, ?_⟩
          · by_cases hjl : j < st.1.length
            · rw [List.getElem_append_left hjl]; exact hR.2.1 j hjl
            · have hjeq : j = st.1.length := by simp at hj; omega
              subst hjeq
              simp [hhl]
          · rw [List.nodup_append]
            exact ⟨hR.2.2, List.nodup_singleton _, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hnotmem ha⟩
        refine ⟨hR', by simp; omega, by simp [hlen2],
          by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
            ← List.getD_eq_getElem _ _ (by omega), h0],
          by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
            ← List.getD_eq_getElem _ _ (by omega), h1],
          fun r => ?_, fun hV j hj => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          by_cases hr : r = i + 2
          · subst hr
            rw [List.getD_eq_getElem _ _ (by simp [hlen2]; omega), List.getElem_set_self]
            omega
          · by_cases hrlt : r < st.2.length
            · rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_set_ne (Ne.symm hr),
                ← List.getD_eq_getElem st.2 0 hrlt]
              have := hlt2 r; omega
            · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
        · by_cases hji : j.val = i
          · have hjidx : j = idx := Fin.ext hji
            subst hjidx
            rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_self]
            refine ⟨?_, fun x => ?_⟩
            · rw [hvar, rawLevel_add_two]
              simp
            · have hdec : decodeRef (st.1 ++ [(v, h', l')]).length (st.1.length + 2) =
                  .node ⟨st.1.length, by simp⟩ :=
                decodeRef_add_two (by simp)
              have he1 := OBDD.evalNode_node (B := mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl)
                x ⟨st.1.length, by simp [mkOBDD_size]⟩
              rw [hdec, OBDD.evalNode_node]
              refine he1.trans ?_
              have hvar' : (mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).var
                  ⟨st.1.length, by simp [mkOBDD_size]⟩ = B.var idx := by
                apply Fin.ext
                change (st.1 ++ [(v, h', l')])[st.1.length].1 = (B.var idx).val
                simp [hvar]
              rw [hvar']
              have hhi_ev : (mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).evalNode x
                  ((mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).hi
                    ⟨st.1.length, by simp [mkOBDD_size]⟩) =
                  B.evalNode x (B.hi idx) := by
                have hdef : (mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).hi
                    ⟨st.1.length, by simp [mkOBDD_size]⟩ =
                    decodeRef (st.1 ++ [(v, h', l')]).length h' := by
                  change decodeRef _ (st.1 ++ [(v, h', l')])[st.1.length].2.1 = _
                  simp
                rw [hdef, evalNode_append_preserved hR.1 hV x hh'_lt, hh'_sem.2 x]
              have hlo_ev : (mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).evalNode x
                  ((mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).lo
                    ⟨st.1.length, by simp [mkOBDD_size]⟩) =
                  B.evalNode x (B.lo idx) := by
                have hdef : (mkOBDD n 0 (st.1 ++ [(v, h', l')]) [] hV rfl).lo
                    ⟨st.1.length, by simp [mkOBDD_size]⟩ =
                    decodeRef (st.1 ++ [(v, h', l')]).length l' := by
                  change decodeRef _ (st.1 ++ [(v, h', l')])[st.1.length].2.2 = _
                  simp
                rw [hdef, evalNode_append_preserved hR.1 hV x hl'_lt, hl'_sem.2 x]
              rw [hhi_ev, hlo_ev]
          · have hne : j.val + 2 ≠ i + 2 := by omega
            have hltj : j.val + 2 < st.2.length := by omega
            rw [List.getD_eq_getElem _ _ (by simp [hltj]), List.getElem_set_ne (Ne.symm hne),
              ← List.getD_eq_getElem st.2 0 hltj]
            have hjold : j ∈ processedNodes B v i := by
              simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rcases hj with h | ⟨heq, hlt⟩
              · exact Or.inl h
              · exact Or.inr ⟨heq, by omega⟩
            obtain ⟨hlvl, hev⟩ := hsem hR.1 j hjold
            have hlt_r := hlt2 (j.val + 2)
            refine ⟨by rw [hrawLvl_append _ hlt_r]; exact hlvl, fun x => ?_⟩
            rw [evalNode_append_preserved hR.1 hV x hlt_r, hev x]
      · simp only [Option.elim_some]
        obtain ⟨hj0_lt, hj0_eq⟩ := (findNodeIdx_spec st.1 (v, h', l')).1 j0 hfind
        have hj0_val : st.1[j0]'hj0_lt = (v, h', l') := by simpa [hj0_lt] using hj0_eq
        refine ⟨hR, le_trans hcard hcard_le, by simp [hlen2],
          by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
            ← List.getD_eq_getElem _ _ (by omega), h0],
          by rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_ne (by omega),
            ← List.getD_eq_getElem _ _ (by omega), h1],
          fun r => ?_, fun hV j hj => ?_⟩
        · by_cases hr : r = i + 2
          · subst hr
            rw [List.getD_eq_getElem _ _ (by simp [hlen2, hi]), List.getElem_set_self]
            dsimp only; omega
          · by_cases hrlt : r < st.2.length
            · rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_set_ne (Ne.symm hr),
                ← List.getD_eq_getElem st.2 0 hrlt]
              exact hlt2 r
            · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
        · by_cases hji : j.val = i
          · have hjidx : j = idx := Fin.ext hji
            subst hjidx
            rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_set_self]
            refine ⟨?_, fun x => ?_⟩
            · rw [hvar, rawLevel_add_two, List.getD_eq_getElem _ _ hj0_lt, hj0_val]
            · have hdec : decodeRef st.1.length (j0 + 2) = .node ⟨j0, hj0_lt⟩ :=
                decodeRef_add_two hj0_lt
              have he1 := OBDD.evalNode_node (B := mkOBDD n 0 st.1 [] hV rfl) x ⟨j0, hj0_lt⟩
              rw [hdec, OBDD.evalNode_node]
              refine he1.trans ?_
              have hvar' : (mkOBDD n 0 st.1 [] hV rfl).var ⟨j0, hj0_lt⟩ = B.var idx := by
                apply Fin.ext
                change st.1[j0].1 = (B.var idx).val
                rw [hj0_val, hvar]
              rw [hvar']
              have hhi_ev : (mkOBDD n 0 st.1 [] hV rfl).evalNode x
                  ((mkOBDD n 0 st.1 [] hV rfl).hi ⟨j0, hj0_lt⟩) = B.evalNode x (B.hi idx) := by
                have hdef : (mkOBDD n 0 st.1 [] hV rfl).hi ⟨j0, hj0_lt⟩ =
                    decodeRef st.1.length h' :=
                  congrArg (fun p : ℕ × ℕ × ℕ => decodeRef st.1.length p.2.1) hj0_val
                rw [hdef]
                exact hh'_sem.2 x
              have hlo_ev : (mkOBDD n 0 st.1 [] hV rfl).evalNode x
                  ((mkOBDD n 0 st.1 [] hV rfl).lo ⟨j0, hj0_lt⟩) = B.evalNode x (B.lo idx) := by
                have hdef : (mkOBDD n 0 st.1 [] hV rfl).lo ⟨j0, hj0_lt⟩ =
                    decodeRef st.1.length l' :=
                  congrArg (fun p : ℕ × ℕ × ℕ => decodeRef st.1.length p.2.2) hj0_val
                rw [hdef]
                exact hl'_sem.2 x
              rw [hhi_ev, hlo_ev]
          · have hne : j.val + 2 ≠ i + 2 := by omega
            have hltj : j.val + 2 < st.2.length := by omega
            rw [List.getD_eq_getElem _ _ (by simp [hltj]), List.getElem_set_ne (Ne.symm hne),
              ← List.getD_eq_getElem st.2 0 hltj]
            exact hsem hV j (by
              simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rcases hj with h | ⟨heq, hlt⟩
              · exact Or.inl h
              · exact Or.inr ⟨heq, by omega⟩)
  · simp only [beq_iff_eq, hvar, ↓reduceIte]
    refine ⟨hR, le_trans hcard hcard_le, hlen2, h0, h1, hlt2, fun hV j hj => hsem hV j ?_⟩
    simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with h | ⟨heq, hlt⟩
    · exact Or.inl h
    · by_cases hji : j.val = i
      · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
        exact absurd (by rwa [← hjeq]) hvar
      · exact Or.inr ⟨heq, by omega⟩

private theorem rawReduceLevel_preserves {n m : ℕ} (B : OBDD n m) (v : ℕ)
    (st : List (ℕ × ℕ × ℕ) × List ℕ) (hinv : ReduceInv B v 0 st) :
    ReduceInv B v B.size (rawReduceLevel B.rawNodes st v) := by
  unfold rawReduceLevel
  rw [B.length_rawNodes]
  have hfold : ∀ k ≤ B.size,
      ReduceInv B v k ((List.range k).foldl (rawReduceNodeStep v B.rawNodes) st) := by
    intro k hk
    induction k with
    | zero => simpa only [List.range_zero, List.foldl_nil] using hinv
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact rawReduceNodeStep_preserves B v k (by omega) _ (ih (by omega))
  exact hfold B.size le_rfl

private theorem rawReduceOBDD_inv {n m : ℕ} (B : OBDD n m) :
    let res := rawReduceOBDD n B.rawNodes B.rawOutputs
    IsReducedRawOBDD n res.1 ∧
    res.1.length ≤ B.size ∧
    res.2.length = m ∧
    (∀ o ∈ res.2, o < res.1.length + 2) ∧
    ∀ (hV : IsValidRawOBDD n res.1) (x : BitString n),
      (mkOBDD n m res.1 res.2 hV (by simp [res, rawReduceOBDD, B.length_rawOutputs])).eval x =
        B.eval x := by
  unfold rawReduceOBDD
  have hrev : ∀ k ≤ n,
      let st := ((List.range n).reverse.take k).foldl (rawReduceLevel B.rawNodes)
        ([], [0, 1] ++ List.replicate B.rawNodes.length 0)
      IsReducedRawOBDD n st.1 ∧
      st.1.length ≤ (Finset.univ.filter fun j : Fin B.size => n - k ≤ (B.var j).val).card ∧
      st.2.length = B.size + 2 ∧
      st.2.getD 0 0 = 0 ∧
      st.2.getD 1 0 = 1 ∧
      (∀ r, st.2.getD r 0 < st.1.length + 2) ∧
      (∀ (hV : IsValidRawOBDD n st.1) (j : Fin B.size), n - k ≤ (B.var j).val →
        let r' := st.2.getD (j.val + 2) 0
        (B.var j).val ≤ rawLevel n st.1 r' ∧
        ∀ x, (mkOBDD n 0 st.1 [] hV rfl).evalNode x (decodeRef st.1.length r') =
          B.evalNode x (.node j)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero]
      have h0 := reduceInit_inv B
      rw [B.length_rawNodes]
      obtain ⟨hR, _, hl, h00, h01, hlt, _⟩ := h0
      exact ⟨hR, Nat.zero_le _, hl, h00, h01, hlt,
        fun _ j hj => absurd (B.var j).isLt (Nat.not_lt.mpr hj)⟩
    | succ k ih =>
      have htake : (List.range n).reverse.take (k + 1) =
          (List.range n).reverse.take k ++ [n - 1 - k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1; simp [List.getElem_reverse]
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hR, hcard, hl, h00, h01, hlt, hsem⟩ := ih (by omega)
      have hprev : ReduceInv B (n - 1 - k) 0
          (((List.range n).reverse.take k).foldl (rawReduceLevel B.rawNodes)
            ([], [0, 1] ++ List.replicate B.rawNodes.length 0)) := by
        have hpeq : processedNodes B (n - 1 - k) 0 =
            Finset.univ.filter fun j : Fin B.size => n - k ≤ (B.var j).val := by
          ext j
          simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact ⟨hR, by rwa [hpeq], hl, h00, h01, hlt,
          fun hV j hj => hsem hV j (by rw [hpeq] at hj; exact (Finset.mem_filter.mp hj).2)⟩
      obtain ⟨hR', hcard', hl', h00', h01', hlt', hsem'⟩ :=
        rawReduceLevel_preserves B (n - 1 - k) _ hprev
      have hpeq' : processedNodes B (n - 1 - k) B.size =
          Finset.univ.filter fun j : Fin B.size => n - (k + 1) ≤ (B.var j).val := by
        ext j
        simp only [processedNodes, Finset.mem_filter, Finset.mem_univ, true_and]
        have := j.isLt
        omega
      exact ⟨hR', by rwa [← hpeq'], hl', h00', h01', hlt',
        fun hV j hj => hsem' hV j (by
          rw [hpeq']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  have hfinal := hrev n le_rfl
  have htl : (List.range n).reverse.take n = (List.range n).reverse := by
    simpa only [List.length_reverse, List.length_range] using
      List.take_length (l := (List.range n).reverse)
  dsimp only at hfinal
  rw [htl] at hfinal
  simp only [Nat.sub_self, Nat.zero_le, forall_true_left] at hfinal
  obtain ⟨hR, hcard, _, h00, h01, hlt, hsem⟩ := hfinal
  set st := ((List.range n).reverse).foldl (rawReduceLevel B.rawNodes)
    ([], [0, 1] ++ List.replicate B.rawNodes.length 0)
  have hcard_le : st.1.length ≤ B.size := by
    refine le_trans hcard ?_
    have := Finset.card_le_univ (Finset.univ.filter fun _ : Fin B.size => True)
    simp
  refine ⟨hR, hcard_le, by simp [B.length_rawOutputs], fun o ho => ?_, fun hV x => ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
    exact hlt r
  · ext o
    rw [OBDD.eval_apply, OBDD.eval_apply]
    have hout :
        (B.rawOutputs.map fun r => st.2.getD r 0)[o.val]'(by simp [B.length_rawOutputs]) =
          st.2.getD (encodeRef (B.outputs o)) 0 := by
      rw [List.getElem_map, B.getElem_rawOutputs]
    change (mkOBDD n m st.1 _ hV _).evalNode x
      (decodeRef st.1.length ((B.rawOutputs.map fun r => st.2.getD r 0)[o.val]'(by
        simp [B.length_rawOutputs]))) = _
    rw [hout, mkOBDD_evalNode_indep (outs₂ := []) hV _ rfl]
    cases ho : B.outputs o with
    | leaf b =>
      cases b
      · rw [encodeRef_leaf_false, h00, decodeRef_zero]
        exact (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hV rfl) x false).trans
          (OBDD.evalNode_leaf (B := B) x false).symm
      · rw [encodeRef_leaf_true, h01, decodeRef_one]
        exact (OBDD.evalNode_leaf (B := mkOBDD n 0 st.1 [] hV rfl) x true).trans
          (OBDD.evalNode_leaf (B := B) x true).symm
    | node j =>
      exact (hsem hV j).2 x

/-- **Bryant's bottom-up reduction (`OBDD.reduce`)**: converts any ordered BDD `B` into an
equivalent reduced OBDD (ROBDD) of size `≤ B.size`. -/
def OBDD.reduce {n m : ℕ} (B : OBDD n m) : OBDD n m :=
  mkOBDD n m
    (rawReduceOBDD n B.rawNodes B.rawOutputs).1
    (rawReduceOBDD n B.rawNodes B.rawOutputs).2
    (rawReduceOBDD_inv B).1.1
    (rawReduceOBDD_inv B).2.2.1

theorem OBDD.rawNodes_reduce {n m : ℕ} (B : OBDD n m) :
    B.reduce.rawNodes = (rawReduceOBDD n B.rawNodes B.rawOutputs).1 := by
  apply List.ext_getElem (by rw [OBDD.length_rawNodes, OBDD.reduce, mkOBDD_size])
  intro j hj1 hj2
  rw [OBDD.getElem_rawNodes]
  have hV := (rawReduceOBDD_inv B).1.1 j hj2
  have hvar : (B.reduce.var ⟨j, by simpa using hj1⟩).val =
      (rawReduceOBDD n B.rawNodes B.rawOutputs).1[j].1 :=
    mkOBDD_var_val _ _ _ _ _
  have hhi : B.reduce.hi ⟨j, by simpa using hj1⟩ =
      decodeRef (rawReduceOBDD n B.rawNodes B.rawOutputs).1.length
        (rawReduceOBDD n B.rawNodes B.rawOutputs).1[j].2.1 :=
    mkOBDD_hi _ _ _ _ _
  have hlo : B.reduce.lo ⟨j, by simpa using hj1⟩ =
      decodeRef (rawReduceOBDD n B.rawNodes B.rawOutputs).1.length
        (rawReduceOBDD n B.rawNodes B.rawOutputs).1[j].2.2 :=
    mkOBDD_lo _ _ _ _ _
  rw [hvar, hhi, hlo]
  exact Prod.ext rfl (Prod.ext (encodeRef_decodeRef hV.2.1) (encodeRef_decodeRef hV.2.2.1))

theorem OBDD.rawOutputs_reduce {n m : ℕ} (B : OBDD n m) :
    B.reduce.rawOutputs = (rawReduceOBDD n B.rawNodes B.rawOutputs).2 := by
  set res := rawReduceOBDD n B.rawNodes B.rawOutputs
  have hlen : res.2.length = m := (rawReduceOBDD_inv B).2.2.1
  apply List.ext_getElem (by rw [OBDD.length_rawOutputs, hlen])
  intro o ho1 ho2
  rw [OBDD.getElem_rawOutputs]
  have hout : B.reduce.outputs ⟨o, by simpa using ho1⟩ =
      decodeRef res.1.length (res.2[o]'ho2) :=
    mkOBDD_outputs _ _ _ _ _
  rw [hout]
  exact encodeRef_decodeRef ((rawReduceOBDD_inv B).2.2.2.1 _ (List.getElem_mem ho2))

theorem OBDD.eval_reduce {n m : ℕ} (B : OBDD n m) : B.reduce.eval = B.eval := by
  funext x
  exact (rawReduceOBDD_inv B).2.2.2.2 _ x

theorem OBDD.reduce_isReduced {n m : ℕ} (B : OBDD n m) : B.reduce.IsReduced :=
  isReduced_mkOBDD (rawReduceOBDD_inv B).1 (rawReduceOBDD_inv B).2.2.1

theorem OBDD.size_reduce_le {n m : ℕ} (B : OBDD n m) : B.reduce.size ≤ B.size :=
  (rawReduceOBDD_inv B).2.1

end Papers.arxiv_2211_01776
