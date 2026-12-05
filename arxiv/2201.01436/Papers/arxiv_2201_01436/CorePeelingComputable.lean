module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01436.CorePeelingAlg

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Rational-to-Real Agreement and Turing Computability of Expander $k$-Core Selection

Exact order-isomorphic agreement between `ℚ` and `ℝ` executions and uniform Turing computability
(`_root_.Computable` under `instPrimcodableRat`) of `exactMedianTimed` and `expanderSelectTimed` for
Theorem 6 of Ching-Lueh Chang, *Deterministic metric $1$-median
selection with very few queries* (`arXiv:2201.01436`).

## Main results

* `Papers.arxiv_2201_01436.ret_expanderSelectTimed_ratCast`: `expanderSelectTimed` returns the
  same vertex index on any rational distance list and its coercion to `ℝ`.
* `Papers.arxiv_2201_01436.computable_exactMedianTimed_rat`: uniform computability of exact
  $1$-median selection over rational distance lists.
* `Papers.arxiv_2201_01436.computable_expanderSelectTimed_rat`: uniform computability of
  merge-sort, linear-time `(τ, k)`-core peeling, and binary-search threshold selection over `ℚ`.
-/

public section

namespace Papers.arxiv_2201_01436

open Cslib.Algorithms.Lean (TimeM)

private lemma getD_toArray_eq {α : Type*} (l : List α) (idx : ℕ) (dflt : α) :
    l.toArray.getD idx dflt = l.getD idx dflt := by
  by_cases h : idx < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp [Array.getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [Array.getD, h]

private lemma getD_map_ratCast (arr : Array ℚ) (idx : ℕ) (dflt : ℚ) :
    (arr.map fun q : ℚ ↦ (q : ℝ)).getD idx (dflt : ℝ) = ((arr.getD idx dflt : ℚ) : ℝ) := by
  simp only [Array.getD, Array.size_map]
  split_ifs <;> simp

private lemma ret_mergeSortTimed_ratCast (ws : List ℚ) :
    (mergeSortTimed (ws.map fun q : ℚ ↦ (q : ℝ))).ret =
      (mergeSortTimed ws).ret.map fun q : ℚ ↦ (q : ℝ) := by
  have hp1 : (mergeSortTimed (ws.map fun q : ℚ ↦ (q : ℝ))).ret.Pairwise (· ≤ ·) :=
    mergeSortTimed_pairwise (fun _ _ _ ↦ le_trans) le_total _
  have hp2 : ((mergeSortTimed ws).ret.map fun q : ℚ ↦ (q : ℝ)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((mergeSortTimed_pairwise (fun _ _ _ ↦ le_trans) le_total ws).imp
      fun h ↦ Rat.cast_le.mpr h)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) hp1 hp2 ?_
  exact (mergeSortTimed_perm _).trans ((mergeSortTimed_perm ws).map _).symm

private lemma ret_probeCoreTimed_ratCast (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array ℚ) (τ : ℚ) :
    (probeCoreTimed nbr N D k (wt.map fun q : ℚ ↦ (q : ℝ)) (τ : ℝ)).ret =
      (probeCoreTimed nbr N D k wt τ).ret := by
  have h1 : ∀ u j acc,
      (initDegVertex D u (wt.map fun q : ℚ ↦ (q : ℝ)) (τ : ℝ) j acc).ret =
        (initDegVertex D u wt τ j acc).ret := by
    intro u j acc
    induction j generalizing acc with
    | zero => simp [ret_initDegVertex_zero]
    | succ j ih =>
      simp only [ret_initDegVertex_succ, getD_map_ratCast,
        show decide ((wt.getD (u * D + j) τ : ℝ) ≤ (τ : ℝ)) =
          decide (wt.getD (u * D + j) τ ≤ τ) from decide_eq_decide.mpr Rat.cast_le, ih]
  have h2 : ∀ u deg,
      (initDegAll N D (wt.map fun q : ℚ ↦ (q : ℝ)) (τ : ℝ) u deg).ret =
        (initDegAll N D wt τ u deg).ret := by
    intro u deg
    induction u generalizing deg with
    | zero => simp [ret_initDegAll_zero]
    | succ u ih => simp only [ret_initDegAll_succ, h1, ih]
  have h3 : ∀ v act j deg inSt st,
      (peelScanNeighbors nbr D k v (wt.map fun q : ℚ ↦ (q : ℝ)) (τ : ℝ) act j deg inSt st).ret =
        (peelScanNeighbors nbr D k v wt τ act j deg inSt st).ret := by
    intro v act j deg inSt st
    induction j generalizing deg inSt st with
    | zero => simp [ret_peelScanNeighbors_zero]
    | succ j ih =>
      simp only [ret_peelScanNeighbors_succ, getD_map_ratCast,
        show decide ((wt.getD (v * D + j) τ : ℝ) ≤ (τ : ℝ)) =
          decide (wt.getD (v * D + j) τ ≤ τ) from decide_eq_decide.mpr Rat.cast_le, ih]
  have h4 : ∀ fuel act deg inSt st,
      (peelLoop nbr D k (wt.map fun q : ℚ ↦ (q : ℝ)) (τ : ℝ) fuel act deg inSt st).ret =
        (peelLoop nbr D k wt τ fuel act deg inSt st).ret := by
    intro fuel act deg inSt st
    induction fuel generalizing act deg inSt st with
    | zero => simp [ret_peelLoop_zero]
    | succ fuel ih =>
      cases st with
      | nil => simp [ret_peelLoop_nil]
      | cons v rest => simp only [ret_peelLoop_cons, h3, ih]
  simp [ret_probeCoreTimed_eq, ret_peelCoreTimed_eq, h2, h4]

/-- `expanderSelectTimed` produces identical vertex indices on rational distance lists and their
coercions to `ℝ`. -/
theorem ret_expanderSelectTimed_ratCast (m t : ℕ) (ws : List ℚ) :
    (expanderSelectTimed m t (0 : ℝ) (ws.map fun q : ℚ ↦ (q : ℝ))).ret =
      (expanderSelectTimed m t (0 : ℚ) ws).ret := by
  have hbs : ∀ (wt sorted : Array ℚ) (fuel lo hi : ℕ),
      (bsearchCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        (wt.map fun q : ℚ ↦ (q : ℝ)) (sorted.map fun q : ℚ ↦ (q : ℝ)) (0 : ℝ) fuel lo hi).ret =
      (bsearchCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        wt sorted (0 : ℚ) fuel lo hi).ret := by
    intro wt sorted fuel
    induction fuel with
    | zero =>
      intro lo hi
      have hg := getD_map_ratCast sorted hi 0
      simp only [ret_bsearchCoreTimed_zero, Rat.cast_zero] at hg ⊢
      rw [hg, ret_probeCoreTimed_ratCast]
    | succ fuel ih =>
      intro lo hi
      have hghi := getD_map_ratCast sorted hi 0
      have hgmid := getD_map_ratCast sorted ((lo + hi) / 2) 0
      simp only [Rat.cast_zero] at hghi hgmid
      simp only [ret_bsearchCoreTimed_succ,
        hghi, hgmid, ret_probeCoreTimed_ratCast, ih]
  have hwt : (ws.map fun q : ℚ ↦ (q : ℝ)).toArray = ws.toArray.map fun q : ℚ ↦ (q : ℝ) := by simp
  have hsr : (mergeSortTimed (ws.map fun q : ℚ ↦ (q : ℝ))).ret.toArray =
      (mergeSortTimed ws).ret.toArray.map fun q : ℚ ↦ (q : ℝ) := by
    rw [ret_mergeSortTimed_ratCast]; simp
  simp only [ret_expanderSelectTimed_eq, hwt, hsr, Array.size_map, hbs]

private lemma primrec_list_set {α : Type*} [Primcodable α] :
    Primrec fun p : (List α × ℕ) × α ↦ p.1.1.set p.1.2 p.2 := by
  open Primrec in
  have hl : Primrec fun p : (List α × ℕ) × α ↦ p.1.1 := fst.comp fst
  have hi : Primrec fun p : (List α × ℕ) × α ↦ p.1.2 := snd.comp fst
  have hx : Primrec fun p : (List α × ℕ) × α ↦ p.2 := snd
  have hlen := list_length.comp hl
  have hrng := list_range.comp hlen
  refine (Primrec.ite (nat_lt.comp hi hlen)
    (listFilterMap hrng (Primrec.ite (Primrec.eq.comp snd (hi.comp fst))
      (option_some.comp (hx.comp fst))
      (list_getElem?.comp (hl.comp fst) snd)).to₂)
    hl).of_eq fun ⟨⟨l, i⟩, x⟩ ↦ ?_
  by_cases hlt : i < l.length
  · simp only [hlt, ↓reduceIte]
    have hfm : ∀ (xs : List ℕ), (∀ j ∈ xs, j < l.length) →
        xs.filterMap (fun j ↦ if j = i then some x else l[j]?) =
          xs.map fun j ↦ if j = i then x else l.getD j x := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons j js ih =>
        have hj : j < l.length := hxs j List.mem_cons_self
        rw [List.filterMap_cons, List.map_cons, ih (fun k hk ↦ hxs k (List.mem_cons_of_mem j hk))]
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hfm (List.range l.length) (fun _ hj ↦ List.mem_range.mp hj)]
    apply List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    have hjl : j < l.length := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, Ne.symm hji, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  · simp [hlt, List.set_eq_of_length_le (Nat.le_of_not_lt hlt)]

private lemma primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) := by
  have h : Primrec fun p : ℕ × α ↦ List.replicate p.1 p.2 :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst).to₂).of_eq fun ⟨n, a⟩ ↦ by
        apply List.ext_getElem (by simp) fun i _ _ ↦ by simp
  exact h.to₂

/-- `List.take` is primitive recursive. -/
theorem primrec_list_take {α : Type*} [Primcodable α] :
    Primrec₂ (List.take : ℕ → List α → List α) := by
  have h : Primrec fun p : ℕ × List α ↦ p.2.take p.1 :=
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
      fun ⟨n, l⟩ ↦ by
        dsimp only
        induction n generalizing l with
        | zero => simp
        | succ n ih =>
          cases l with
          | nil => simp
          | cons a rest =>
            rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
            simpa [Function.comp_def] using ih rest
  exact h.to₂

private def insertSortedRat (acc : List ℚ) (x : ℚ) : List ℚ :=
  (acc.filter fun y ↦ decide (y < x)) ++ (x :: acc.filter fun y ↦ decide (x ≤ y))

private lemma insertSortedRat_perm (acc : List ℚ) (x : ℚ) :
    (insertSortedRat acc x).Perm (x :: acc) := by
  dsimp only [insertSortedRat]
  refine List.perm_middle.trans (List.Perm.cons x ?_)
  have hpart : (acc.filter fun y ↦ decide (x ≤ y)) = acc.filter fun y ↦ !decide (y < x) := by
    refine List.filter_congr fun y _ ↦ ?_
    by_cases h : x ≤ y
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  rw [hpart]
  exact List.filter_append_perm _ acc

private lemma insertSortedRat_pairwise {acc : List ℚ} (hacc : acc.Pairwise (· ≤ ·)) (x : ℚ) :
    (insertSortedRat acc x).Pairwise (· ≤ ·) := by
  dsimp only [insertSortedRat]
  have h1 : (acc.filter fun y ↦ decide (y < x)).Pairwise (· ≤ ·) := hacc.filter _
  have h2 : (x :: acc.filter fun y ↦ decide (x ≤ y)).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun y hy ↦ of_decide_eq_true (List.mem_filter.mp hy).2, hacc.filter _⟩
  refine List.pairwise_append.mpr ⟨h1, h2, fun a ha b hb ↦ ?_⟩
  have hax : a ≤ x := (of_decide_eq_true (List.mem_filter.mp ha).2).le
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hax
  · exact hax.trans (of_decide_eq_true (List.mem_filter.mp hb').2)

private lemma computable_mergeSort_rat :
    _root_.Computable (mergeSortPure (α := ℚ)) := by
  open _root_.Computable in
  have hnil : _root_.Computable fun _ : List ℚ ↦ ([] : List ℚ) :=
    (computable_list_map (const ([] : List ℕ))
      (computable_rat_ofNat.comp snd).to₂).of_eq fun _ ↦ rfl
  have hins : _root_.Computable₂ insertSortedRat := by
    have hflt1 : _root_.Computable fun p : List ℚ × ℚ ↦ p.1.filter fun y ↦ decide (y < p.2) := by
      have hsingle : _root_.Computable₂ fun (p : List ℚ × ℚ) (y : ℚ) ↦
          bif !decide (p.2 ≤ y) then [y] else ([] : List ℚ) := by
        have hx : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ w.1.2 := snd.comp fst
        have hy : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ w.2 := snd
        have hc := Primrec.not.to_comp.comp (computablePred_rat_le.decide.comp (hx.pair hy))
        have hn : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ ([] : List ℚ) :=
          hnil.comp (fst.comp fst)
        exact (cond hc (list_cons.comp hy hn) hn).to₂
      refine (Primrec.list_flatten.to_comp.comp
        (computable_list_map fst hsingle)).of_eq fun ⟨l, x⟩ ↦ ?_
      induction l with
      | nil => rfl
      | cons y ys ih =>
        have heq : (!decide (x ≤ y)) = decide (y < x) := by
          by_cases h : x ≤ y
          · simp [h, not_lt.mpr h]
          · simp [h, not_le.mp h]
        rw [List.map_cons, List.flatten_cons, heq, ih, List.filter_cons]
        cases decide (y < x) <;> rfl
    have hflt2 : _root_.Computable fun p : List ℚ × ℚ ↦ p.1.filter fun y ↦ decide (p.2 ≤ y) := by
      have hsingle : _root_.Computable₂ fun (p : List ℚ × ℚ) (y : ℚ) ↦
          bif decide (p.2 ≤ y) then [y] else ([] : List ℚ) := by
        have hx : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ w.1.2 := snd.comp fst
        have hy : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ w.2 := snd
        have hc := computablePred_rat_le.decide.comp (hx.pair hy)
        have hn : _root_.Computable fun w : (List ℚ × ℚ) × ℚ ↦ ([] : List ℚ) :=
          hnil.comp (fst.comp fst)
        exact (cond hc (list_cons.comp hy hn) hn).to₂
      refine (Primrec.list_flatten.to_comp.comp
        (computable_list_map fst hsingle)).of_eq fun ⟨l, x⟩ ↦ ?_
      induction l with
      | nil => rfl
      | cons y ys ih =>
        rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
        cases decide (x ≤ y) <;> rfl
    exact (Primrec.list_append.to_comp.comp hflt1 (list_cons.comp snd hflt2)).to₂
  have hfold_step : _root_.Computable₂ fun (_ : List ℚ) (p : List ℚ × ℚ) ↦
      insertSortedRat p.1 p.2 := (hins.comp (fst.comp snd) (snd.comp snd)).to₂
  refine (computable_list_foldl _root_.Computable.id hnil hfold_step).of_eq fun ws ↦ ?_
  have hfold_spec : ∀ l : List ℚ,
      (l.foldl insertSortedRat []).Perm l ∧ (l.foldl insertSortedRat []).Pairwise (· ≤ ·) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨List.Perm.refl [], List.Pairwise.nil⟩
    | append_singleton ys x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨(insertSortedRat_perm _ x).trans ?_, insertSortedRat_pairwise ih.2 x⟩
      exact (ih.1.cons x).trans (List.perm_append_singleton x ys).symm
  obtain ⟨hpm, hpw⟩ := hfold_spec ws
  have hp_ms : (mergeSortPure ws).Pairwise (· ≤ ·) :=
    ret_mergeSortTimed ws ▸ mergeSortTimed_pairwise (fun _ _ _ ↦ le_trans) le_total ws
  have hpm_ms : (mergeSortPure ws).Perm ws :=
    ret_mergeSortTimed ws ▸ mergeSortTimed_perm ws
  exact (List.Perm.eq_of_pairwise
    (fun _ _ _ _ ↦ le_antisymm) hp_ms hpw (hpm_ms.trans hpm.symm)).symm

private lemma computable_rat_zero : _root_.Computable fun _ : ℕ ↦ (0 : ℚ) :=
  computable_rat_ofNat.comp (_root_.Computable.const (0 : ℕ))

private lemma computable_rat_getD0 :
    _root_.Computable fun p : List ℚ × ℕ ↦ p.1.getD p.2 0 := by
  open _root_.Computable in
  refine (Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp fst snd)
    (computable_rat_zero.comp snd)).of_eq fun _ ↦ List.getD_eq_getElem?_getD.symm

private lemma computable_list_sum_rat :
    _root_.Computable fun l : List ℚ ↦ l.foldl (· + ·) (0 : ℚ) := by
  open _root_.Computable in
  have hz : _root_.Computable fun l : List ℚ ↦ (0 : ℚ) :=
    computable_rat_zero.comp (Primrec.list_length.to_comp)
  have hst : _root_.Computable₂ fun (_ : List ℚ) (p : ℚ × ℚ) ↦ p.1 + p.2 :=
    (computable_rat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (computable_list_foldl _root_.Computable.id hz hst).of_eq fun _ ↦ rfl

private lemma computable_rowSumTimed_rat :
    _root_.Computable fun q : (ℕ × List ℚ) × ℕ ↦
      (rowSumTimed q.1.1 q.2 q.1.2.toArray q.1.1 0).ret := by
  open _root_.Computable in
  have hrowList : _root_.Computable fun q : (ℕ × List ℚ) × ℕ ↦
      (List.range q.1.1).map fun j ↦ q.1.2.getD (q.2 * q.1.1 + j) 0 := by
    have hrng : _root_.Computable fun q : (ℕ × List ℚ) × ℕ ↦ List.range q.1.1 :=
      Primrec.list_range.to_comp.comp (fst.comp fst)
    have hidx : _root_.Computable fun w : ((ℕ × List ℚ) × ℕ) × ℕ ↦
        w.1.2 * w.1.1.1 + w.2 :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (snd.comp fst) (fst.comp (fst.comp fst))) snd
    have hws : _root_.Computable fun w : ((ℕ × List ℚ) × ℕ) × ℕ ↦ w.1.1.2 :=
      snd.comp (fst.comp fst)
    exact computable_list_map hrng (computable_rat_getD0.comp (hws.pair hidx)).to₂
  refine (computable_list_sum_rat.comp hrowList).of_eq fun ⟨⟨n, ws⟩, i⟩ ↦ ?_
  dsimp only
  have hgen : ∀ m acc, (rowSumTimed n i ws.toArray m acc).ret =
      acc + (rowSumTimed n i ws.toArray m 0).ret := by
    intro m
    induction m with
    | zero => intro acc; simp [ret_rowSumTimed_zero]
    | succ m ihm =>
      intro acc
      simp only [ret_rowSumTimed_succ, zero_add]
      rw [ihm (acc + _), ihm (ws.toArray.getD _ 0), add_assoc]
  have hrev : ∀ m,
      ((List.range m).map fun j ↦ ws.getD (i * n + j) 0).foldl (· + ·) 0 =
        (rowSumTimed n i ws.toArray m 0).ret := by
    intro m
    induction m with
    | zero => simp [ret_rowSumTimed_zero]
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ihm,
        ret_rowSumTimed_succ, zero_add, hgen m (ws.toArray.getD _ 0), getD_toArray_eq, add_comm]
  exact hrev n

/-- `exactMedianTimed` over `ℚ` is computable on `ℕ × List ℚ`. -/
theorem computable_exactMedianTimed_rat :
    _root_.Computable fun p : ℕ × List ℚ ↦ (exactMedianTimed p.1 p.2).ret := by
  open _root_.Computable in
  have hc0 : _root_.Computable fun p : ℕ × List ℚ ↦ (rowSumTimed p.1 0 p.2.toArray p.1 0).ret :=
    (computable_rowSumTimed_rat.comp
      ((fst.pair snd).pair (const (0 : ℕ)))).of_eq fun _ ↦ rfl
  have hstepB : _root_.Computable₂ fun (p : ℕ × List ℚ) (ih : ℕ × (ℕ × ℚ)) ↦
      let i := p.1 - 1 - ih.1
      let c := (rowSumTimed p.1 i p.2.toArray p.1 0).ret
      bif decide (c ≤ ih.2.2) then (i, c) else ih.2 := by
    have hp1 : _root_.Computable fun w : (ℕ × List ℚ) × (ℕ × (ℕ × ℚ)) ↦ w.1.1 := fst.comp fst
    have hi := Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp hp1 (const (1 : ℕ))) (fst.comp snd)
    have hc := computable_rowSumTimed_rat.comp (fst.pair hi)
    have hst : _root_.Computable fun w : (ℕ × List ℚ) × (ℕ × (ℕ × ℚ)) ↦ w.2.2 := snd.comp snd
    have hle := computablePred_rat_le.decide.comp (hc.pair (snd.comp hst))
    exact (cond hle (hi.pair hc) hst).to₂
  have hinit : _root_.Computable fun p : ℕ × List ℚ ↦
      ((0 : ℕ), (rowSumTimed p.1 0 p.2.toArray p.1 0).ret) := (const (0 : ℕ)).pair hc0
  refine (fst.comp (nat_rec fst hinit hstepB)).of_eq fun ⟨n, ws⟩ ↦ ?_
  dsimp only
  have hloop : ∀ k ≤ n, ∀ bIdx bCost,
      (Nat.rec (motive := fun _ ↦ ℕ × ℚ) (bIdx, bCost) (fun t (st : ℕ × ℚ) ↦
        let i := k - 1 - t
        let c := (rowSumTimed n i ws.toArray n 0).ret
        bif decide (c ≤ st.2) then (i, c) else st) k).1 =
      (bestRowLoop n ws.toArray k bIdx bCost).ret := by
    intro k _ bIdx bCost
    induction k generalizing bIdx bCost with
    | zero => simp [ret_bestRowLoop_zero]
    | succ k ih =>
      have hshift : ∀ m (b : ℕ × ℚ),
          Nat.rec (motive := fun _ ↦ ℕ × ℚ) b (fun t (st : ℕ × ℚ) ↦
            let i := k - t
            let c := (rowSumTimed n i ws.toArray n 0).ret
            bif decide (c ≤ st.2) then (i, c) else st) (m + 1) =
          Nat.rec (motive := fun _ ↦ ℕ × ℚ)
            (let c := (rowSumTimed n k ws.toArray n 0).ret
             bif decide (c ≤ b.2) then (k, c) else b)
            (fun t (st : ℕ × ℚ) ↦
              let i := k - 1 - t
              let c := (rowSumTimed n i ws.toArray n 0).ret
              bif decide (c ≤ st.2) then (i, c) else st) m := by
        intro m b
        induction m with
        | zero => simp
        | succ m ihm =>
          change (let i := k - (m + 1)
            let c := (rowSumTimed n i ws.toArray n 0).ret
            bif decide (c ≤ _) then (i, c) else _) = _
          rw [ihm, show k - (m + 1) = k - 1 - m by omega]
      simp only [Nat.add_sub_cancel, hshift k (bIdx, bCost), ret_bestRowLoop_succ]
      cases decide ((rowSumTimed n k ws.toArray n 0).ret ≤ bCost) <;> exact ih (by omega) _ _
  rw [ret_exactMedianTimed_eq]
  exact hloop n le_rfl 0 _

private lemma primrec_range_rev_foldl {α σ : Type*} [Primcodable α] [Primcodable σ]
    {bound : α → ℕ} {init : α → σ} {step : α → ℕ → σ → σ}
    (hb : Primrec bound) (hi : Primrec init)
    (hs : Primrec fun p : (α × ℕ) × σ ↦ step p.1.1 p.1.2 p.2) :
    Primrec fun a ↦
      ((List.range (bound a)).reverse).foldl (fun s j ↦ step a j s) (init a) :=
  Primrec.list_foldl
    (Primrec.list_reverse.comp (Primrec.list_range.comp hb))
    hi
    (hs.comp ((Primrec.fst.pair (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.fst.comp Primrec.snd))).to₂

private lemma foldl_range_reverse_succ {σ : Type*} (step : ℕ → σ → σ) (k : ℕ) (s : σ) :
    (List.range (k + 1)).reverse.foldl (fun acc j ↦ step j acc) s =
      (List.range k).reverse.foldl (fun acc j ↦ step j acc) (step k s) := by
  rw [List.range_succ, List.reverse_append]
  rfl

private lemma getD_goodMask (ws : List ℚ) (τ : ℚ) (idx : ℕ) :
    (ws.map fun w ↦ decide (w ≤ τ)).getD idx true = decide (ws.getD idx τ ≤ τ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[idx]? with
  | none => simp
  | some w => rfl

private lemma computable_goodMask_rat :
    _root_.Computable fun p : List ℚ × ℚ ↦ p.1.map fun w ↦ decide (w ≤ p.2) := by
  open _root_.Computable in
  exact computable_list_map fst
    (computablePred_rat_le.decide.comp (snd.pair (snd.comp fst))).to₂

private def initDegVertexMask (D : ℕ) (mask : List Bool) (u : ℕ) : ℕ :=
  (List.range D).reverse.foldl
    (fun a idx ↦ bif mask.getD (u * D + idx) true then a + 1 else a) 0

private lemma initDegVertexMask_eq (D : ℕ) (ws : List ℚ) (τ : ℚ) (u : ℕ) :
    initDegVertexMask D (ws.map fun w ↦ decide (w ≤ τ)) u =
      (initDegVertex D u ws.toArray τ D 0).ret := by
  have h : ∀ j acc,
      (List.range j).reverse.foldl
        (fun a idx ↦ bif (ws.map fun w ↦ decide (w ≤ τ)).getD (u * D + idx) true then
          a + 1 else a) acc =
      (initDegVertex D u ws.toArray τ j acc).ret := by
    intro j acc
    induction j generalizing acc with
    | zero => simp [ret_initDegVertex_zero]
    | succ j ih =>
      rw [foldl_range_reverse_succ, getD_goodMask, ih]
      simp only [ret_initDegVertex_succ, getD_toArray_eq]
      cases decide (ws.getD (u * D + j) τ ≤ τ) <;> rfl
  exact h D 0

private lemma primrec_initDegVertexMask (D : ℕ) :
    Primrec fun x : List Bool × ℕ ↦ initDegVertexMask D x.1 x.2 := by
  open Primrec in
  refine primrec_range_rev_foldl (const D) (const (0 : ℕ)) ?_
  have hmask : Primrec fun p : ((List Bool × ℕ) × ℕ) × ℕ ↦ p.1.1.1 :=
    fst.comp (fst.comp fst)
  have hu : Primrec fun p : ((List Bool × ℕ) × ℕ) × ℕ ↦ p.1.1.2 :=
    snd.comp (fst.comp fst)
  have hj : Primrec fun p : ((List Bool × ℕ) × ℕ) × ℕ ↦ p.1.2 := snd.comp fst
  have hidx := nat_add.comp (nat_mul.comp hu (const D)) hj
  exact cond ((list_getD true).comp hmask hidx) (succ.comp snd) snd

private def initDegAllMask (D N : ℕ) (mask : List Bool) : List ℕ :=
  (List.range N).reverse.foldl
    (fun l idx ↦ l.set idx (initDegVertexMask D mask idx)) (List.replicate N 0)

private lemma initDegAllMask_eq (D N : ℕ) (ws : List ℚ) (τ : ℚ) :
    initDegAllMask D N (ws.map fun w ↦ decide (w ≤ τ)) =
      (initDegAll N D ws.toArray τ N (Array.replicate N 0)).ret.toList := by
  have h : ∀ u (arr : Array ℕ),
      (List.range u).reverse.foldl
        (fun l idx ↦ l.set idx (initDegVertexMask D (ws.map fun w ↦ decide (w ≤ τ)) idx))
        arr.toList =
      (initDegAll N D ws.toArray τ u arr).ret.toList := by
    intro u arr
    induction u generalizing arr with
    | zero => simp [ret_initDegAll_zero]
    | succ u ih =>
      rw [foldl_range_reverse_succ, initDegVertexMask_eq, ← Array.toList_setIfInBounds, ih,
        ret_initDegAll_succ]
  simpa only [initDegAllMask, Array.toList_replicate] using h N (Array.replicate N 0)

private lemma primrec_initDegAllMask (D : ℕ) :
    Primrec fun p : ℕ × List Bool ↦ initDegAllMask D (p.1 * p.1) p.2 := by
  open Primrec in
  have hN : Primrec fun p : ℕ × List Bool ↦ p.1 * p.1 := nat_mul.comp fst fst
  refine primrec_range_rev_foldl hN (primrec_list_replicate.comp hN (const (0 : ℕ))) ?_
  have hdv : Primrec fun q : ((ℕ × List Bool) × ℕ) × List ℕ ↦
      initDegVertexMask D q.1.1.2 q.1.2 :=
    (primrec_initDegVertexMask D).comp ((snd.comp (fst.comp fst)).pair (snd.comp fst))
  exact primrec_list_set.comp ((snd.pair (snd.comp fst)).pair hdv)

private def initStackMask (k N : ℕ) (degL : List ℕ) : List Bool × List ℕ :=
  (List.range N).reverse.foldl
    (fun (s : List Bool × List ℕ) idx ↦
      bif decide (degL.getD idx 0 < k) then (s.1.set idx true, idx :: s.2) else s)
    (List.replicate N false, [])

private lemma initStackMask_eq (k N : ℕ) (deg : Array ℕ) :
    initStackMask k N deg.toList =
      let r := (initStackLoop k deg N (Array.replicate N false) []).ret
      (r.1.toList, r.2) := by
  have h : ∀ u (inSt : Array Bool) (st : List ℕ),
      (List.range u).reverse.foldl
        (fun (s : List Bool × List ℕ) idx ↦
          bif decide (deg.toList.getD idx 0 < k) then (s.1.set idx true, idx :: s.2) else s)
        (inSt.toList, st) =
      let r := (initStackLoop k deg u inSt st).ret
      (r.1.toList, r.2) := by
    intro u inSt st
    induction u generalizing inSt st with
    | zero => simp [ret_initStackLoop_zero]
    | succ u ih =>
      rw [foldl_range_reverse_succ]
      dsimp only
      rw [ret_initStackLoop_succ, getD_toArray_eq]
      by_cases hlt : deg.toList.getD u 0 < k
      · simp only [hlt, decide_true, Bool.cond_true, ↓reduceIte, ← Array.toList_setIfInBounds]
        exact ih (inSt.setIfInBounds u true) (u :: st)
      · simp only [hlt, decide_false, Bool.cond_false, ↓reduceIte]
        exact ih inSt st
  simpa only [initStackMask, Array.toList_replicate] using h N (Array.replicate N false) []

private lemma primrec_initStackMask (D k : ℕ) :
    Primrec fun p : ℕ × List Bool ↦
      initStackMask k (p.1 * p.1) (initDegAllMask D (p.1 * p.1) p.2) := by
  open Primrec in
  have hN : Primrec fun p : ℕ × List Bool ↦ p.1 * p.1 := nat_mul.comp fst fst
  refine primrec_range_rev_foldl hN
    ((primrec_list_replicate.comp hN (const false)).pair (const ([] : List ℕ))) ?_
  let Q := ((ℕ × List Bool) × ℕ) × (List Bool × List ℕ)
  have hdl : Primrec fun q : Q ↦ initDegAllMask D (q.1.1.1 * q.1.1.1) q.1.1.2 :=
    (primrec_initDegAllMask D).comp (fst.comp fst)
  have hu : Primrec fun q : Q ↦ q.1.2 := snd.comp fst
  have hin : Primrec fun q : Q ↦ q.2.1 := fst.comp snd
  have hst : Primrec fun q : Q ↦ q.2.2 := snd.comp snd
  have hlt := nat_lt.decide.comp ((list_getD (0 : ℕ)).comp hdl hu) (const k)
  exact cond hlt
    ((primrec_list_set.comp ((hin.pair hu).pair (const true))).pair (list_cons.comp hu hst))
    snd

private abbrev PeelSub := List ℕ × (List Bool × List ℕ)
private abbrev PeelSt := List Bool × PeelSub

private def peelScanMask (m t D k v : ℕ) (mask actL : List Bool) (sb0 : PeelSub) : PeelSub :=
  (List.range D).reverse.foldl
    (fun (sb : PeelSub) idx ↦
      let u := shearPowNeighborNat m t v idx
      bif (actL.getD u false && mask.getD (v * D + idx) true) then
        let du := (sb.1.getD u 0).pred
        let d' := sb.1.set u du
        bif (!sb.2.1.getD u false && decide (du < k)) then
          (d', (sb.2.1.set u true, u :: sb.2.2))
        else (d', sb.2)
      else sb)
    sb0

private lemma peelScanMask_eq (m t D k v : ℕ) (ws : List ℚ) (τ : ℚ) (actL : List Bool)
    (dA : Array ℕ) (iA : Array Bool) (sL : List ℕ) :
    peelScanMask m t D k v (ws.map fun w ↦ decide (w ≤ τ)) actL (dA.toList, (iA.toList, sL)) =
      let r := (peelScanNeighbors (shearPowNeighborNat m t) D k v ws.toArray τ
        actL.toArray D dA iA sL).ret
      (r.1.toList, (r.2.1.toList, r.2.2)) := by
  have h : ∀ j (dB : Array ℕ) (iB : Array Bool) (sB : List ℕ),
      (List.range j).reverse.foldl
        (fun (sb : PeelSub) idx ↦
          let u := shearPowNeighborNat m t v idx
          bif (actL.getD u false &&
              (ws.map fun w ↦ decide (w ≤ τ)).getD (v * D + idx) true) then
            let du := (sb.1.getD u 0).pred
            let d' := sb.1.set u du
            bif (!sb.2.1.getD u false && decide (du < k)) then
              (d', (sb.2.1.set u true, u :: sb.2.2))
            else (d', sb.2)
          else sb)
        (dB.toList, (iB.toList, sB)) =
      let r := (peelScanNeighbors (shearPowNeighborNat m t) D k v ws.toArray τ
        actL.toArray j dB iB sB).ret
      (r.1.toList, (r.2.1.toList, r.2.2)) := by
    intro j dB iB sB
    induction j generalizing dB iB sB with
    | zero => simp [ret_peelScanNeighbors_zero]
    | succ j ih =>
      rw [foldl_range_reverse_succ]
      dsimp only
      have hgdN : ∀ (a : Array ℕ) i d, a.getD i d = a.toList.getD i d :=
        fun a i d ↦ by cases a; exact getD_toArray_eq _ i d
      have hgdB : ∀ (a : Array Bool) i d, a.getD i d = a.toList.getD i d :=
        fun a i d ↦ by cases a; exact getD_toArray_eq _ i d
      rw [getD_goodMask, ret_peelScanNeighbors_succ]
      simp only [getD_toArray_eq, hgdN, hgdB]
      cases hc1 : (actL.getD (shearPowNeighborNat m t v j) false &&
          decide (ws.getD (v * D + j) τ ≤ τ))
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        exact ih dB iB sB
      · simp only [Bool.cond_true, ↓reduceIte]
        have hpred : (dB.toList.getD (shearPowNeighborNat m t v j) 0).pred =
            dB.toList.getD (shearPowNeighborNat m t v j) 0 - 1 := rfl
        rw [hpred]
        cases hc2 : (!iB.toList.getD (shearPowNeighborNat m t v j) false &&
            decide (dB.toList.getD (shearPowNeighborNat m t v j) 0 - 1 < k))
        · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
          simpa only [← Array.toList_setIfInBounds] using
            ih (dB.setIfInBounds (shearPowNeighborNat m t v j)
              (dB.toList.getD (shearPowNeighborNat m t v j) 0 - 1)) iB sB
        · simp only [Bool.cond_true, ↓reduceIte]
          simpa only [← Array.toList_setIfInBounds] using
            ih (dB.setIfInBounds (shearPowNeighborNat m t v j)
              (dB.toList.getD (shearPowNeighborNat m t v j) 0 - 1))
              (iB.setIfInBounds (shearPowNeighborNat m t v j) true)
              (shearPowNeighborNat m t v j :: sB)
  exact h D dA iA sL

private lemma primrec_peelScanMask (t D k : ℕ) :
    Primrec fun x : ((ℕ × List Bool) × ℕ) × PeelSt ↦
      let actL := x.2.1
      (actL, peelScanMask x.1.1.1 t D k x.1.2 x.1.1.2 actL x.2.2) := by
  open Primrec in
  have hnbr : Primrec fun q : ℕ × (ℕ × ℕ) ↦ shearPowNeighborNat q.1 t q.2.1 q.2.2 :=
    fst.comp (primrec_shearPowRotNat t)
  have hsub : Primrec fun x : ((ℕ × List Bool) × ℕ) × PeelSt ↦
      peelScanMask x.1.1.1 t D k x.1.2 x.1.1.2 x.2.1 x.2.2 := by
    refine primrec_range_rev_foldl (const D) (snd.comp snd) ?_
    let W := ((((ℕ × List Bool) × ℕ) × PeelSt) × ℕ) × PeelSub
    have hm : Primrec fun w : W ↦ w.1.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp (fst.comp fst)))
    have hmask : Primrec fun w : W ↦ w.1.1.1.1.2 :=
      snd.comp (fst.comp (fst.comp (fst.comp fst)))
    have hv : Primrec fun w : W ↦ w.1.1.1.2 :=
      snd.comp (fst.comp (fst.comp fst))
    have hact : Primrec fun w : W ↦ w.1.1.2.1 :=
      fst.comp (snd.comp (fst.comp fst))
    have hj : Primrec fun w : W ↦ w.1.2 := snd.comp fst
    have hdeg : Primrec fun w : W ↦ w.2.1 := fst.comp snd
    have hin : Primrec fun w : W ↦ w.2.2.1 := fst.comp (snd.comp snd)
    have hst : Primrec fun w : W ↦ w.2.2.2 := snd.comp (snd.comp snd)
    have hu := hnbr.comp (hm.pair (hv.pair hj))
    have hidx := nat_add.comp (nat_mul.comp hv (const D)) hj
    have hc1 := Primrec.and.comp ((list_getD false).comp hact hu) ((list_getD true).comp hmask hidx)
    have hdu := pred.comp ((list_getD (0 : ℕ)).comp hdeg hu)
    have hdeg' := primrec_list_set.comp ((hdeg.pair hu).pair hdu)
    have hc2 := Primrec.and.comp
      (Primrec.not.comp ((list_getD false).comp hin hu))
      (nat_lt.decide.comp hdu (const k))
    have hbr := cond hc2
      (hdeg'.pair ((primrec_list_set.comp ((hin.pair hu).pair (const true))).pair
        (list_cons.comp hu hst)))
      (hdeg'.pair (hin.pair hst))
    exact cond hc1 hbr snd
  exact (fst.comp snd).pair hsub

private lemma nat_rec_iter_succ {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    Nat.rec (motive := fun _ ↦ α) x (fun _ s ↦ f s) (n + 1) =
      Nat.rec (motive := fun _ ↦ α) (f x) (fun _ s ↦ f s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private def peelStepMask (t D k m : ℕ) (mask : List Bool) (s : PeelSt) : PeelSt :=
  List.casesOn s.2.2.2 s fun v rest ↦
    let act' := s.1.set v false
    (act', peelScanMask m t D k v mask act' (s.2.1, (s.2.2.1, rest)))

private def probeCoreMask (t m : ℕ) (mask : List Bool) : ℕ × ℕ :=
  let N := m * m
  let D := 16 ^ t
  let k := 3 * (D / 4)
  let deg0 := initDegAllMask D N mask
  let st0 := initStackMask k N deg0
  let init : PeelSt := (List.replicate N true, (deg0, st0))
  let actL := (Nat.rec (motive := fun _ ↦ PeelSt) init
    (fun _ s ↦ peelStepMask t D k m mask s) N).1
  (List.range N).reverse.foldl
    (fun (cp : ℕ × ℕ) idx ↦ bif actL.getD idx false then (cp.1 + 1, idx) else cp) (0, 0)

private lemma primrec_probeCoreMask (t : ℕ) :
    Primrec fun p : ℕ × List Bool ↦ probeCoreMask t p.1 p.2 := by
  open Primrec in
  let D : ℕ := 16 ^ t
  let k : ℕ := 3 * (D / 4)
  have hN : Primrec fun p : ℕ × List Bool ↦ p.1 * p.1 := nat_mul.comp fst fst
  have hinit : Primrec fun p : ℕ × List Bool ↦
      ((List.replicate (p.1 * p.1) true,
        (initDegAllMask D (p.1 * p.1) p.2,
          initStackMask k (p.1 * p.1) (initDegAllMask D (p.1 * p.1) p.2))) : PeelSt) :=
    (primrec_list_replicate.comp hN (const true)).pair
      ((primrec_initDegAllMask D).pair (primrec_initStackMask D k))
  have hstepP : Primrec₂ fun (p : ℕ × List Bool) (ih : ℕ × PeelSt) ↦
      peelStepMask t D k p.1 p.2 ih.2 := by
    have hst : Primrec fun w : (ℕ × List Bool) × (ℕ × PeelSt) ↦ w.2.2.2.2.2 :=
      snd.comp (snd.comp (snd.comp (snd.comp snd)))
    have hcons : Primrec₂ fun (w : (ℕ × List Bool) × (ℕ × PeelSt)) (vr : ℕ × List ℕ) ↦
        let act' := w.2.2.1.set vr.1 false
        (act', peelScanMask w.1.1 t D k vr.1 w.1.2 act'
          (w.2.2.2.1, (w.2.2.2.2.1, vr.2))) := by
      let W := ((ℕ × List Bool) × (ℕ × PeelSt)) × (ℕ × List ℕ)
      have hp : Primrec fun x : W ↦ x.1.1 := fst.comp fst
      have hs : Primrec fun x : W ↦ x.1.2.2 := snd.comp (snd.comp fst)
      have hv : Primrec fun x : W ↦ x.2.1 := fst.comp snd
      have hrest : Primrec fun x : W ↦ x.2.2 := snd.comp snd
      have hact' := primrec_list_set.comp (((fst.comp hs).pair hv).pair (const false))
      have hs' := hact'.pair ((fst.comp (snd.comp hs)).pair
        ((fst.comp (snd.comp (snd.comp hs))).pair hrest))
      exact ((primrec_peelScanMask t D k).comp ((hp.pair hv).pair hs')).to₂
    exact (list_casesOn hst (snd.comp snd) hcons).to₂
  have hactL : Primrec fun p : ℕ × List Bool ↦
      (Nat.rec (motive := fun _ ↦ PeelSt)
        (List.replicate (p.1 * p.1) true,
          (initDegAllMask D (p.1 * p.1) p.2,
            initStackMask k (p.1 * p.1) (initDegAllMask D (p.1 * p.1) p.2)))
        (fun _ s ↦ peelStepMask t D k p.1 p.2 s) (p.1 * p.1)).1 :=
    fst.comp (nat_rec' hN hinit hstepP)
  refine primrec_range_rev_foldl hN (const ((0 : ℕ), (0 : ℕ))) ?_
  let Q := ((ℕ × List Bool) × ℕ) × (ℕ × ℕ)
  have hact : Primrec fun q : Q ↦ _ := hactL.comp (fst.comp fst)
  have hu : Primrec fun q : Q ↦ q.1.2 := snd.comp fst
  exact cond ((list_getD false).comp hact hu) ((succ.comp (fst.comp snd)).pair hu) snd

private lemma probeCoreMask_eq (t m : ℕ) (ws : List ℚ) (τ : ℚ) :
    probeCoreMask t m (ws.map fun w ↦ decide (w ≤ τ)) =
      (probeCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        ws.toArray τ).ret := by
  let N := m * m
  let D := 16 ^ t
  let k := 3 * (D / 4)
  let mask := ws.map fun w ↦ decide (w ≤ τ)
  have hloop : ∀ fuel (aA : Array Bool) (dA : Array ℕ) (iA : Array Bool) (sL : List ℕ),
      (Nat.rec (motive := fun _ ↦ PeelSt) (aA.toList, (dA.toList, (iA.toList, sL)))
        (fun _ s ↦ peelStepMask t D k m mask s) fuel).1 =
      (peelLoop (shearPowNeighborNat m t) D k ws.toArray τ fuel aA dA iA sL).ret.toList := by
    intro fuel
    induction fuel with
    | zero => intros; simp [ret_peelLoop_zero]
    | succ fuel ih =>
      intro aA dA iA sL
      rw [nat_rec_iter_succ (peelStepMask t D k m mask) fuel]
      cases sL with
      | nil =>
        have hfix : ∀ n (a : List Bool) d i,
            Nat.rec (motive := fun _ ↦ PeelSt) (a, (d, (i, ([] : List ℕ))))
              (fun _ s ↦ peelStepMask t D k m mask s) n =
              (a, (d, (i, []))) := by
          intro n a d i
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [nat_rec_iter_succ (peelStepMask t D k m mask) n]
            exact ihn
        have hnil_step : peelStepMask t D k m mask (aA.toList, (dA.toList, (iA.toList, []))) =
            (aA.toList, (dA.toList, (iA.toList, []))) := rfl
        rw [hnil_step, hfix]
        simp [ret_peelLoop_nil]
      | cons v rest =>
        have hcons_step :
            peelStepMask t D k m mask (aA.toList, (dA.toList, (iA.toList, v :: rest))) =
              (aA.toList.set v false,
                peelScanMask m t D k v mask (aA.toList.set v false)
                  (dA.toList, (iA.toList, rest))) := rfl
        rw [hcons_step]
        have hsc := peelScanMask_eq m t D k v ws τ (aA.toList.set v false) dA iA rest
        dsimp only at hsc
        rw [hsc]
        have htb : ∀ (a : Array Bool), a.toList.toArray = a := fun a ↦ by cases a; rfl
        simp only [ret_peelLoop_cons, ← Array.toList_setIfInBounds, htb]
        exact ih _ _ _ _
  have hact_eq :
      (Nat.rec (motive := fun _ ↦ PeelSt)
        (List.replicate N true, (initDegAllMask D N mask,
          initStackMask k N (initDegAllMask D N mask)))
        (fun _ s ↦ peelStepMask t D k m mask s) N).1 =
      (peelCoreTimed (shearPowNeighborNat m t) N D k ws.toArray τ).ret.toList := by
    rw [initDegAllMask_eq, initStackMask_eq, ret_peelCoreTimed_eq]
    simpa only [Array.toList_replicate] using hloop N (Array.replicate N true)
      (initDegAll N D ws.toArray τ N (Array.replicate N 0)).ret
      (initStackLoop k (initDegAll N D ws.toArray τ N (Array.replicate N 0)).ret
        N (Array.replicate N false) []).ret.1
      (initStackLoop k (initDegAll N D ws.toArray τ N (Array.replicate N 0)).ret
        N (Array.replicate N false) []).ret.2
  have hcnt : ∀ (act : Array Bool) u cnt pick,
      (List.range u).reverse.foldl
        (fun (cp : ℕ × ℕ) idx ↦ bif act.toList.getD idx false then (cp.1 + 1, idx) else cp)
        (cnt, pick) =
      (countPickLoop act u cnt pick).ret := by
    intro act u cnt pick
    induction u generalizing cnt pick with
    | zero => simp [ret_countPickLoop_zero]
    | succ u ih =>
      rw [foldl_range_reverse_succ]
      dsimp only
      have hgd : act.getD u false = act.toList.getD u false := by
        cases act; exact getD_toArray_eq _ u false
      rw [ret_countPickLoop_succ, hgd]
      cases h : act.toList.getD u false
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        exact ih cnt pick
      · simp only [Bool.cond_true, ↓reduceIte]
        exact ih (cnt + 1) u
  dsimp only [probeCoreMask]
  change (List.range N).reverse.foldl _ (0, 0) = _
  rw [hact_eq, ret_probeCoreTimed_eq]
  exact hcnt _ N 0 0

private lemma computable_probeCoreTimed_rat (t : ℕ) :
    _root_.Computable fun p : (ℕ × List ℚ) × ℚ ↦
      (probeCoreTimed (shearPowNeighborNat p.1.1 t) (p.1.1 * p.1.1) (16 ^ t)
        (3 * (16 ^ t / 4)) p.1.2.toArray p.2).ret := by
  open _root_.Computable in
  have hmask : _root_.Computable fun p : (ℕ × List ℚ) × ℚ ↦
      p.1.2.map fun w ↦ decide (w ≤ p.2) :=
    (computable_goodMask_rat.comp ((snd.comp fst).pair snd)).of_eq fun _ ↦ rfl
  have hm : _root_.Computable fun p : (ℕ × List ℚ) × ℚ ↦ p.1.1 := fst.comp fst
  exact ((primrec_probeCoreMask t).to_comp.comp (hm.pair hmask)).of_eq
    fun p ↦ probeCoreMask_eq t p.1.1 p.1.2 p.2

private lemma computable_nat_clog2 : _root_.Computable (Nat.clog 2) := by
  open Primrec in
  let P (n k : ℕ) : Prop := n ≤ 2 ^ k
  have hpow : Primrec fun k : ℕ ↦ 2 ^ k :=
    (nat_rec' Primrec.id (const (1 : ℕ)) (nat_mul.comp (snd.comp snd) (const (2 : ℕ))).to₂).of_eq
      fun k ↦ by
        dsimp only [id]
        induction k with
        | zero => rfl
        | succ k ih =>
          change Nat.rec 1 (fun _ IH ↦ IH * 2) k * 2 = 2 ^ (k + 1)
          rw [ih, Nat.pow_succ]
  have hP : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2 :=
    (nat_le.comp fst (hpow.comp snd)).computablePred
  have hex : ∀ n : ℕ, ∃ k : ℕ, P n k := fun n ↦ ⟨n, Nat.lt_two_pow_self.le⟩
  refine (_root_.Computable.find hP hex).of_eq fun n ↦ le_antisymm ?_ ?_
  · exact Nat.find_min' (hex n) (Nat.le_pow_clog (by decide) n)
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.find_spec (hex n))

private def bsearchStepRat (t m : ℕ) (ws sr : List ℚ) (lh : ℕ × ℕ) : ℕ × ℕ :=
  bif decide (lh.2 ≤ lh.1) then lh
  else
    let mid := (lh.1 + lh.2) / 2
    let τ := sr.getD mid 0
    let cnt := (probeCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t)
      (3 * (16 ^ t / 4)) ws.toArray τ).ret.1
    bif decide (m * m < 2 * cnt) then (lh.1, mid) else (mid + 1, lh.2)

private lemma computable_bsearchStep_rat (t : ℕ) :
    _root_.Computable₂ fun (p : ℕ × List ℚ) (ih : ℕ × (ℕ × ℕ)) ↦
      bsearchStepRat t p.1 p.2 (mergeSortPure p.2) ih.2 := by
  open _root_.Computable in
  let Q := (ℕ × List ℚ) × (ℕ × (ℕ × ℕ))
  have hlo : _root_.Computable fun q : Q ↦ q.2.2.1 := fst.comp (snd.comp snd)
  have hhi : _root_.Computable fun q : Q ↦ q.2.2.2 := snd.comp (snd.comp snd)
  have hmid := Primrec.nat_div.to_comp.comp
    (Primrec.nat_add.to_comp.comp hlo hhi) (const (2 : ℕ))
  have hsr : _root_.Computable fun q : Q ↦ mergeSortPure q.1.2 :=
    computable_mergeSort_rat.comp (snd.comp fst)
  have hτ := computable_rat_getD0.comp (hsr.pair hmid)
  have hcnt := fst.comp ((computable_probeCoreTimed_rat t).comp (fst.pair hτ))
  have hm : _root_.Computable fun q : Q ↦ q.1.1 := fst.comp fst
  have hN := Primrec.nat_mul.to_comp.comp hm hm
  have hmaj := Primrec.nat_lt.decide.to_comp.comp hN
    (Primrec.nat_mul.to_comp.comp (const (2 : ℕ)) hcnt)
  exact (cond (Primrec.nat_le.decide.to_comp.comp hhi hlo) (hlo.pair hhi)
    (cond hmaj (hlo.pair hmid) ((Primrec.succ.to_comp.comp hmid).pair hhi))).to₂

/-- `expanderSelectTimed` over `ℚ` is computable on `ℕ × List ℚ` for every fixed `t`. -/
theorem computable_expanderSelectTimed_rat (t : ℕ) :
    _root_.Computable fun p : ℕ × List ℚ ↦ (expanderSelectTimed p.1 t (0 : ℚ) p.2).ret := by
  open _root_.Computable in
  have hsorted : _root_.Computable fun p : ℕ × List ℚ ↦ mergeSortPure p.2 :=
    computable_mergeSort_rat.comp snd
  have hsz := Primrec.list_length.to_comp.comp hsorted
  have hfuel := Primrec.succ.to_comp.comp (computable_nat_clog2.comp hsz)
  have hbounds := nat_rec hfuel ((const (0 : ℕ)).pair hsz) (computable_bsearchStep_rat t)
  have hτ_fin := computable_rat_getD0.comp (hsorted.pair (snd.comp hbounds))
  refine (snd.comp ((computable_probeCoreTimed_rat t).comp
    ((fst.pair snd).pair hτ_fin))).of_eq fun ⟨m, ws⟩ ↦ ?_
  dsimp only
  set sr := mergeSortPure ws
  have hbs : ∀ fl lo hi,
      let fin := Nat.rec (motive := fun _ ↦ ℕ × ℕ) (lo, hi)
        (fun _ lh ↦ bsearchStepRat t m ws sr lh) fl
      (probeCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        ws.toArray (sr.getD fin.2 0)).ret.2 =
      (bsearchCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        ws.toArray sr.toArray 0 fl lo hi).ret := by
    intro fl
    induction fl with
    | zero =>
      intro lo hi
      simp [ret_bsearchCoreTimed_zero]
    | succ fl ih =>
      intro lo hi
      have hsucc := nat_rec_iter_succ (bsearchStepRat t m ws sr) fl (lo, hi)
      change (probeCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        ws.toArray (sr.getD
          (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (lo, hi)
            (fun _ lh ↦ bsearchStepRat t m ws sr lh) (fl + 1)).2 0)).ret.2 = _
      rw [hsucc, ret_bsearchCoreTimed_succ]
      simp only [getD_toArray_eq]
      by_cases hle : hi ≤ lo
      · have hstep_le : bsearchStepRat t m ws sr (lo, hi) = (lo, hi) := by
          simp [bsearchStepRat, hle]
        have hfix : ∀ n, Nat.rec (motive := fun _ ↦ ℕ × ℕ) (lo, hi)
            (fun _ lh ↦ bsearchStepRat t m ws sr lh) n = (lo, hi) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [nat_rec_iter_succ (bsearchStepRat t m ws sr) n, hstep_le, ihn]
        rw [hstep_le, hfix fl]
        simp [hle]
      · simp only [bsearchStepRat, hle, decide_false, Bool.cond_false, ↓reduceIte]
        by_cases hmaj : m * m < 2 * (probeCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t)
            (3 * (16 ^ t / 4)) ws.toArray (sr.getD ((lo + hi) / 2) 0)).ret.1
        · simp only [hmaj, decide_true, Bool.cond_true, ↓reduceIte]
          exact ih lo ((lo + hi) / 2)
        · simp only [hmaj, decide_false, Bool.cond_false, ↓reduceIte]
          exact ih ((lo + hi) / 2 + 1) hi
  simpa [ret_expanderSelectTimed_eq, ret_mergeSortTimed, sr] using
    hbs (Nat.clog 2 sr.length + 1) 0 sr.length

end Papers.arxiv_2201_01436
