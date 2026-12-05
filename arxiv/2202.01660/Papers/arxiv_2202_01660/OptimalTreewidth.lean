module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2202_01660.Defs
public import Papers.arxiv_2202_01660.Elimination
public import Papers.arxiv_2202_01660.TreewidthAlgo

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 3b): Theorem 3 (`cor:opt`) — Exactness on Treewidth `≤ 2`

This module completes the formalization of **Theorem 3** (`cor:opt`, `main.tex:481-492`) of
`arXiv:2202.01660`:

> If the dependency graph of every voter has maximum in-degree at most `1` and the undirected
> version of the global dependency graph has treewidth at most `2`, then Conditional Minisum
> (CMS) is optimally solvable in polynomial time.

## Main results

* `theorem3_opt_correct`: on every well-formed profile `P` with `P.InDegreeLe 1` and
  `P.globalUndirGraph.treewidth ≤ 2`, `solveTreewidthTwo P` returns an outcome of length
  `P.numIssues` achieving the exact optimum `P.optCost`.
* `theorem3_cor_opt`: combined statement pairing `theorem3_opt_polyTime` (from `TreewidthAlgo`)
  with `theorem3_opt_correct`.
-/

public section

namespace Papers.arxiv_2202_01660

open SimpleGraph Turing.MultiTapeTM

/-! ### Correctness invariant for `solveTreewidthTwo` (`main.tex:481-492`) -/

/-- Total cost represented by an `ElimState` on assignment `s`. -/
private def stateCost (m : ℕ) (st : ElimState) (s : ℕ → Bool) : ℕ :=
  (∑ u : Fin m,
    if st.active.getD u.val false then evalUnary (st.unary.getD u.val (0, 0)) (s u.val) else 0) +
  ∑ u : Fin m, ∑ v : Fin m,
    if u.val < v.val ∧ st.active.getD u.val false = true ∧ st.active.getD v.val false = true then
      ((st.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
    else 0

/-- Active graph on `{u : Fin m // st.active.getD u.val false = true}` induced by a symmetric
adjacency table `st.adj`. -/
private def activeGraph (m : ℕ) (st : ElimState)
    (hsym : ∀ u v : ℕ, u < m → v < m →
      (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false) :
    SimpleGraph { u : Fin m // st.active.getD u.val false = true } where
  Adj u v := u ≠ v ∧ (st.adj.getD u.val.val []).getD v.val.val false = true
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rw [← hsym u.val.val v.val.val u.val.isLt v.val.isLt]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Structural and semantic invariant preserved across the `m` steps of `elimStep`. -/
private structure ElimInv (P : Profile) (t : ℕ) (st : ElimState) : Prop where
  active_len : st.active.length = P.numIssues
  adj_len : st.adj.length = P.numIssues
  adj_row_len : ∀ r ∈ st.adj, r.length = P.numIssues
  unary_len : st.unary.length = P.numIssues
  pair_len : st.pair.length = P.numIssues
  pair_row_len : ∀ r ∈ st.pair, r.length = P.numIssues
  adj_symm : ∀ u v : ℕ, u < P.numIssues → v < P.numIssues →
    (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false
  active_count : (st.active.countP id) + t = P.numIssues
  tw_le : (activeGraph P.numIssues st adj_symm).treewidth ≤ 2
  zero_nonadj : ∀ u v : ℕ, u < P.numIssues → v < P.numIssues → u < v →
    st.active.getD u false = true → st.active.getD v false = true →
    (st.adj.getD u []).getD v false = false →
    (st.pair.getD u []).getD v PairCost.zero = PairCost.zero
  const_cost : ∃ C : ℕ,
    (∀ s : ℕ → Bool, stateCost P.numIssues st s + C ≤ P.totalDissat s) ∧
    (∀ s_rem : List Bool, s_rem.length = P.numIssues →
      let s_full := st.stack.foldl applyBackSubRule s_rem
      s_full.length = P.numIssues ∧
      (∀ u < P.numIssues, st.active.getD u false = true →
        s_full.getD u false = s_rem.getD u false) ∧
      P.totalDissatList s_full = stateCost P.numIssues st (fun u => s_rem.getD u false) + C)

private theorem mem_of_mem_set {α : Type*} {l : List α} {i : ℕ} {v x : α}
    (h : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
    | succ i' =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hmem with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

private theorem getD_set_eq {α : Type*} (l : List α) (i j : ℕ) (v d : α) (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji
    have hlt : j < (l.set j v).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_set_self]
    simp
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < l.length
    · have hlt : j < (l.set i v).length := by simp [hj]
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hj,
        List.getElem_set_ne (Ne.symm hji)]
    · have hge : (l.set i v).length ≤ j := by simp; omega
      rw [List.getD_eq_default _ _ hge, List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]

private theorem countP_id_set_false (l : List Bool) {y : ℕ} (hy : y < l.length)
    (htrue : l.getD y false = true) :
    (l.set y false).countP id + 1 = l.countP id := by
  induction l generalizing y with
  | nil => simp at hy
  | cons b bs ih =>
    cases y with
    | zero =>
      simp only [List.getD_cons_zero] at htrue
      subst htrue
      simp only [List.set, List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    | succ y' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hy
      simp only [List.getD_cons_succ] at htrue
      simp only [List.set, List.countP_cons]
      have h := ih hy htrue
      cases b <;> simp <;> omega

private theorem activeNbrs_pairwise_lt (m : ℕ) (active : List Bool) (adj : List (List Bool))
    (y : ℕ) : (activeNbrs m active adj y).Pairwise (· < ·) := by
  rw [activeNbrs_eq]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem activeNbrs_nodup (m : ℕ) (active : List Bool) (adj : List (List Bool)) (y : ℕ) :
    (activeNbrs m active adj y).Nodup := by
  rw [activeNbrs_eq]
  exact List.Nodup.filter _ List.nodup_range

private theorem mem_activeNbrs_iff (m : ℕ) (active : List Bool) (adj : List (List Bool))
    (y u : ℕ) :
    u ∈ activeNbrs m active adj y ↔
      u < m ∧ u ≠ y ∧ active.getD u false = true ∧ (adj.getD y []).getD u false = true := by
  rw [activeNbrs_eq]
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  tauto

private theorem length_activeNbrs_eq_degree (m : ℕ) (st : ElimState)
    (hsym : ∀ u v : ℕ, u < m → v < m →
      (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false)
    (y : { u : Fin m // st.active.getD u.val false = true })
    [DecidableRel (activeGraph m st hsym).Adj] :
    (activeNbrs m st.active st.adj y.val.val).length = (activeGraph m st hsym).degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (activeNbrs_nodup m st.active st.adj y.val.val)]
  refine Finset.card_bij
    (fun u hu =>
      let hm := (mem_activeNbrs_iff m st.active st.adj y.val.val u).mp (List.mem_toFinset.mp hu)
      ⟨⟨u, hm.1⟩, hm.2.2.1⟩) ?_ ?_ ?_
  · intro u hu
    have hm := (mem_activeNbrs_iff m st.active st.adj y.val.val u).mp (List.mem_toFinset.mp hu)
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => hm.2.1 (congrArg (fun w => w.val.val) h).symm, hm.2.2.2⟩
  · intro u₁ _ u₂ _ h
    exact congrArg (fun w => w.val.val) h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    refine ⟨v.val.val, List.mem_toFinset.mpr ((mem_activeNbrs_iff ..).mpr
      ⟨v.val.isLt, fun h => hv.1 (Subtype.ext (Fin.ext h.symm)), v.property, hv.2⟩), rfl⟩

private theorem lookupPair_eq_zero_of_nonadj {m : ℕ} {st : ElimState}
    (hsym : ∀ u v : ℕ, u < m → v < m →
      (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false)
    (hzero : ∀ u v : ℕ, u < m → v < m → u < v →
      st.active.getD u false = true → st.active.getD v false = true →
      (st.adj.getD u []).getD v false = false →
      (st.pair.getD u []).getD v PairCost.zero = PairCost.zero)
    {u v : ℕ} (hu : u < m) (hv : v < m)
    (hau : st.active.getD u false = true) (hav : st.active.getD v false = true)
    (hno : (st.adj.getD v []).getD u false = false) (a b : Bool) :
    lookupPair st.pair u v a b = 0 := by
  rw [lookupPair_eq]
  split_ifs with h1 h2
  · have hno' : (st.adj.getD u []).getD v false = false := by
      rw [hsym u v hu hv]; exact hno
    rw [hzero u v hu hv h1 hau hav hno', PairCost.eval_zero]
  · rw [hzero v u hv hu h2 hav hau hno, PairCost.eval_zero]
  · rfl

/-- `stateCost` depends only on the assignment values at currently active vertices. -/
private theorem stateCost_congr_active (m : ℕ) (st : ElimState) {s₁ s₂ : ℕ → Bool}
    (h : ∀ u < m, st.active.getD u false = true → s₁ u = s₂ u) :
    stateCost m st s₁ = stateCost m st s₂ := by
  unfold stateCost
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    cases hau : st.active.getD u.val false
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, h u.val u.isLt hau]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    cases hau : st.active.getD u.val false
    · simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte]
    · cases hav : st.active.getD v.val false
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      · simp only [and_true, h u.val u.isLt hau, h v.val v.isLt hav]

/-- Deactivating a vertex `y` without adding new edges preserves `treewidth ≤ 2`. -/
private theorem tw_le_of_deactivate {m : ℕ} {st st' : ElimState}
    {hsym : ∀ u v : ℕ, u < m → v < m →
      (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false}
    {y : Fin m} (hy_act : st.active.getD y.val false = true)
    (hact_eq : st'.active = st.active.set y.val false)
    (hadj_eq : st'.adj = st.adj) (hlen : st.active.length = m)
    (htw : (activeGraph m st hsym).treewidth ≤ 2) :
    (activeGraph m st' (hadj_eq ▸ hsym)).treewidth ≤ 2 := by
  have hact'_get : ∀ u : ℕ, st'.active.getD u false =
      if u = y.val then false else st.active.getD u false := fun u => by
    rw [hact_eq]; exact getD_set_eq st.active y.val u false false (hlen ▸ y.isLt)
  let f : { u : Fin m // st'.active.getD u.val false = true } →
      { u : Fin m // st.active.getD u.val false = true } := fun u =>
    ⟨u.val, by
      have h := u.property
      rw [hact'_get] at h
      by_cases huy : u.val.val = y.val
      · simp only [huy, ↓reduceIte, Bool.false_eq_true] at h
      · simpa only [huy, ↓reduceIte] using h⟩
  have hf_inj : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun w => w.val) h)
  have hf_ne : ∀ w, f w ≠ ⟨y, hy_act⟩ := fun w h => by
    have hw := w.property
    rw [hact'_get, congrArg (fun z => z.val.val) h] at hw
    simp only [↓reduceIte, Bool.false_eq_true] at hw
  refine (treewidth_elimVertex_le hf_inj hf_ne (Or.inl fun u v hadj => ?_)).trans htw
  refine ⟨fun h => hadj.1 (hf_inj h), ?_⟩
  have h2 := hadj.2
  rwa [hadj_eq] at h2

/-- Deactivating `y` without changing `adj` or `pair` preserves `zero_nonadj`. -/
private theorem zero_nonadj_of_deactivate {m : ℕ} {st st' : ElimState}
    {y : Fin m} (hact_eq : st'.active = st.active.set y.val false)
    (hadj_eq : st'.adj = st.adj) (hpair_eq : st'.pair = st.pair) (hlen : st.active.length = m)
    (hzero : ∀ u v : ℕ, u < m → v < m → u < v →
      st.active.getD u false = true → st.active.getD v false = true →
      (st.adj.getD u []).getD v false = false →
      (st.pair.getD u []).getD v PairCost.zero = PairCost.zero) :
    ∀ u v : ℕ, u < m → v < m → u < v →
      st'.active.getD u false = true → st'.active.getD v false = true →
      (st'.adj.getD u []).getD v false = false →
      (st'.pair.getD u []).getD v PairCost.zero = PairCost.zero := by
  intro u v hu hv huv hau hav hno
  rw [hact_eq, getD_set_eq st.active y.val u false false (hlen ▸ y.isLt)] at hau
  rw [hact_eq, getD_set_eq st.active y.val v false false (hlen ▸ y.isLt)] at hav
  by_cases huy : u = y.val
  · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hau
  · by_cases hvy : v = y.val
    · simp only [hvy, ↓reduceIte, Bool.false_eq_true] at hav
    · simp only [huy, hvy, ↓reduceIte] at hau hav
      rw [hadj_eq] at hno
      rw [hpair_eq]
      exact hzero u v hu hv huv hau hav hno

private theorem stateCost_deactivate_split (m : ℕ) (st : ElimState) (y : Fin m)
    (hlen : st.active.length = m) (hy_act : st.active.getD y.val false = true)
    (s : ℕ → Bool) :
    let st0 : ElimState := ⟨st.active.set y.val false, st.adj, st.unary, st.pair, st.stack⟩
    stateCost m st s =
      stateCost m st0 s +
      evalUnary (st.unary.getD y.val (0, 0)) (s y.val) +
      ∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
        if st.active.getD u.val false then
          lookupPair st.pair u.val y.val (s u.val) (s y.val)
        else 0 := by
  intro st0
  have hylen : y.val < st.active.length := hlen ▸ y.isLt
  have hact_set : ∀ u : Fin m,
      st0.active.getD u.val false = if u = y then false else st.active.getD u.val false := by
    intro u
    change (st.active.set y.val false).getD u.val false = _
    rw [getD_set_eq st.active y.val u.val false false hylen]
    by_cases huy : u = y
    · subst huy; simp only [↓reduceIte]
    · have hne : u.val ≠ y.val := fun h => huy (Fin.ext h)
      simp only [huy, hne, ↓reduceIte]
  have hun :
      (∑ u : Fin m,
        if st.active.getD u.val false then evalUnary (st.unary.getD u.val (0, 0)) (s u.val)
        else 0) =
      (∑ u : Fin m,
        if st0.active.getD u.val false then evalUnary (st0.unary.getD u.val (0, 0)) (s u.val)
        else 0) + evalUnary (st.unary.getD y.val (0, 0)) (s y.val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase (f := fun u : Fin m =>
        if st0.active.getD u.val false then evalUnary (st0.unary.getD u.val (0, 0)) (s u.val)
        else 0) _ (Finset.mem_univ y)]
    rw [hy_act, hact_set y]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    have hrest :
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st.active.getD u.val false then evalUnary (st.unary.getD u.val (0, 0)) (s u.val)
          else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st0.active.getD u.val false then evalUnary (st0.unary.getD u.val (0, 0)) (s u.val)
          else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u ≠ y := (Finset.mem_erase.mp hu).1
      rw [hact_set u]
      simp only [hne, ↓reduceIte]
      rfl
    rw [hrest, Nat.add_comm]
  have hpair :
      (∑ u : Fin m, ∑ v : Fin m,
        if u.val < v.val ∧ st.active.getD u.val false = true ∧ st.active.getD v.val false = true
        then ((st.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
        else 0) =
      (∑ u : Fin m, ∑ v : Fin m,
        if u.val < v.val ∧ st0.active.getD u.val false = true ∧ st0.active.getD v.val false = true
        then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
        else 0) +
      ∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
        if st.active.getD u.val false then
          lookupPair st.pair u.val y.val (s u.val) (s y.val)
        else 0 := by
    let fOrig : Fin m → Fin m → ℕ := fun u v =>
      if u.val < v.val ∧ st.active.getD u.val false = true ∧ st.active.getD v.val false = true
      then ((st.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val) else 0
    let fNew : Fin m → Fin m → ℕ := fun u v =>
      if u.val < v.val ∧ st0.active.getD u.val false = true ∧ st0.active.getD v.val false = true
      then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val) else 0
    change (∑ u : Fin m, ∑ v : Fin m, fOrig u v) = (∑ u : Fin m, ∑ v : Fin m, fNew u v) + _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase (f := fun u : Fin m => ∑ v : Fin m, fNew u v) _ (Finset.mem_univ y)]
    have hNew_y : (∑ v : Fin m, fNew y v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      dsimp only [fNew]
      rw [hact_set y]
      simp only [↓reduceIte, Bool.false_eq_true, false_and, and_false]
    rw [hNew_y, Nat.zero_add]
    have hOrig_y :
        (∑ v : Fin m, fOrig y v) =
          ∑ v ∈ (Finset.univ : Finset (Fin m)).erase y,
            if y.val < v.val ∧ st.active.getD v.val false = true then
              ((st.pair.getD y.val []).getD v.val PairCost.zero).eval (s y.val) (s v.val)
            else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hself : fOrig y y = 0 := by
        dsimp only [fOrig]
        simp only [lt_self_iff_false, false_and, ↓reduceIte]
      rw [hself, Nat.zero_add]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [fOrig]
      rw [hy_act]
      simp only [true_and]
    have hRest_split :
        ∀ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          (∑ v : Fin m, fOrig u v) =
            (∑ v : Fin m, fNew u v) +
            (if u.val < y.val ∧ st.active.getD u.val false = true then
              ((st.pair.getD u.val []).getD y.val PairCost.zero).eval (s u.val) (s y.val)
            else 0) := by
      intro u hu
      have huy : u ≠ y := (Finset.mem_erase.mp hu).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase (f := fun v : Fin m => fNew u v) _ (Finset.mem_univ y)]
      have hNew_uy : fNew u y = 0 := by
        dsimp only [fNew]
        rw [hact_set y]
        simp only [↓reduceIte, Bool.false_eq_true, and_false]
      have hOrig_uy : fOrig u y =
          if u.val < y.val ∧ st.active.getD u.val false = true then
            ((st.pair.getD u.val []).getD y.val PairCost.zero).eval (s u.val) (s y.val)
          else 0 := by
        dsimp only [fOrig]
        rw [hy_act]
        simp only [and_true]
      have hInner :
          (∑ v ∈ (Finset.univ : Finset (Fin m)).erase y, fOrig u v) =
          ∑ v ∈ (Finset.univ : Finset (Fin m)).erase y, fNew u v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        dsimp only [fOrig, fNew]
        rw [hact_set u, hact_set v]
        simp only [huy, hvy, ↓reduceIte]
        rfl
      rw [hNew_uy, Nat.zero_add, hOrig_uy, hInner, Nat.add_comm]
    rw [hOrig_y, Finset.sum_congr rfl hRest_split, Finset.sum_add_distrib]
    have hCombine :
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if y.val < u.val ∧ st.active.getD u.val false = true then
            ((st.pair.getD y.val []).getD u.val PairCost.zero).eval (s y.val) (s u.val)
          else 0) +
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if u.val < y.val ∧ st.active.getD u.val false = true then
            ((st.pair.getD u.val []).getD y.val PairCost.zero).eval (s u.val) (s y.val)
          else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st.active.getD u.val false then
            lookupPair st.pair u.val y.val (s u.val) (s y.val)
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huy : u.val ≠ y.val := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      cases hau : st.active.getD u.val false
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero]
      · rw [lookupPair_eq]
        by_cases hlt : u.val < y.val
        · have hnot : ¬(y.val < u.val) := by omega
          simp only [hlt, hnot, and_true, ↓reduceIte, Nat.zero_add]
        · have hgt : y.val < u.val := by omega
          simp only [hlt, hgt, and_true, ↓reduceIte, Nat.add_zero]
    omega
  unfold stateCost
  omega

private theorem initElimState_inv {P : Profile} (hP : P.WellFormed) (hdeg1 : P.InDegreeLe 1)
    (htw : P.globalUndirGraph.treewidth ≤ 2) :
    ElimInv P 0 (initElimState P) := by
  let m := P.numIssues
  let st := initElimState P
  have hst_eq := initElimState_eq P
  have hact_len : st.active.length = m := by dsimp [st, m]; rw [hst_eq]; simp
  have hadj_len : st.adj.length = m := by dsimp [st, m]; rw [hst_eq]; simp
  have hadj_row : ∀ r ∈ st.adj, r.length = m := by
    intro r hr
    dsimp [st, m] at hr ⊢
    rw [hst_eq] at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp
  have hun_len : st.unary.length = m := by dsimp [st, m]; rw [hst_eq]; simp
  have hpair_len : st.pair.length = m := by dsimp [st, m]; rw [hst_eq]; simp
  have hpair_row : ∀ r ∈ st.pair, r.length = m := by
    intro r hr
    dsimp [st, m] at hr ⊢
    rw [hst_eq] at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp
  have hact_get : ∀ u < m, st.active.getD u false = true := by
    intro u hu
    have hlt : u < st.active.length := hact_len.symm ▸ hu
    rw [List.getD_eq_getElem _ _ hlt]
    dsimp [st]; simp only [hst_eq, List.getElem_replicate]
  have hadj_get : ∀ u v, u < m → v < m →
      (st.adj.getD u []).getD v false =
        (!(u == v) && (hasDepEdge P u v || hasDepEdge P v u)) := by
    intro u v hu hv
    have hu' : u < st.adj.length := hadj_len.symm ▸ hu
    rw [List.getD_eq_getElem _ _ hu']
    have hv' : v < st.adj[u].length := (hadj_row _ (List.getElem_mem hu')).symm ▸ hv
    rw [List.getD_eq_getElem _ _ hv']
    dsimp [st]; simp only [hst_eq, List.getElem_map, List.getElem_range]
  have hadj_symm : ∀ u v, u < m → v < m →
      (st.adj.getD u []).getD v false = (st.adj.getD v []).getD u false := by
    intro u v hu hv
    rw [hadj_get u v hu hv, hadj_get v u hv hu, Bool.or_comm]
    by_cases huv : u = v
    · subst huv; simp
    · simp [beq_false_of_ne huv, beq_false_of_ne (Ne.symm huv)]
  have hact_count : st.active.countP id + 0 = m := by
    dsimp [st, m]; rw [hst_eq]; simp [List.countP_replicate]
  have htw_le : (activeGraph m st hadj_symm).treewidth ≤ 2 := by
    let e : activeGraph m st hadj_symm ≃g P.globalUndirGraph :=
      { toFun := fun u => u.val
        invFun := fun u => ⟨u, hact_get u.val u.isLt⟩
        left_inv := fun u => by ext; rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro u v
          change P.globalUndirGraph.Adj u.val v.val ↔
            u ≠ v ∧ (st.adj.getD u.val.val []).getD v.val.val false = true
          rw [hadj_get u.val.val v.val.val u.val.isLt v.val.isLt,
            P.globalUndirGraph_adj_iff hP u.val v.val]
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
            Bool.or_eq_true, hasDepEdge_eq_true_iff hP]
          constructor
          · rintro (h | h)
            · have hne : u.val ≠ v.val := by
                intro heq
                rw [heq, Profile.globalDepAdj_iff] at h
                rcases h with ⟨b, hb, hv, hmem⟩
                exact hP.preds_ne hb hv hmem rfl
              exact ⟨fun h' => hne (congrArg Subtype.val h'),
                fun h' => hne (Fin.ext h'), Or.inl h⟩
            · have hne : u.val ≠ v.val := by
                intro heq
                rw [heq, Profile.globalDepAdj_iff] at h
                rcases h with ⟨b, hb, hv, hmem⟩
                exact hP.preds_ne hb hv hmem rfl
              exact ⟨fun h' => hne (congrArg Subtype.val h'),
                fun h' => hne (Fin.ext h'), Or.inr h⟩
          · rintro ⟨_, _, h | h⟩
            · exact Or.inl h
            · exact Or.inr h }
    rw [SimpleGraph.treewidth_le_iff, e.hasTreewidthLe_iff, ← SimpleGraph.treewidth_le_iff]
    exact htw
  have hpair_get : ∀ u v, u < m → v < m → u < v →
      (st.pair.getD u []).getD v PairCost.zero =
        ⟨edgeCost P u v false false + edgeCost P v u false false,
         edgeCost P u v false true + edgeCost P v u true false,
         edgeCost P u v true false + edgeCost P v u false true,
         edgeCost P u v true true + edgeCost P v u true true⟩ := by
    intro u v hu hv huv
    have hu' : u < st.pair.length := hpair_len.symm ▸ hu
    rw [List.getD_eq_getElem _ _ hu']
    have hv' : v < st.pair[u].length := (hpair_row _ (List.getElem_mem hu')).symm ▸ hv
    rw [List.getD_eq_getElem _ _ hv']
    dsimp [st]; simp only [hst_eq, List.getElem_map, List.getElem_range, huv, ↓reduceIte]
  have hzero : ∀ u v, u < m → v < m → u < v →
      st.active.getD u false = true → st.active.getD v false = true →
      (st.adj.getD u []).getD v false = false →
      (st.pair.getD u []).getD v PairCost.zero = PairCost.zero := by
    intro u v hu hv huv _ _ hno
    rw [hadj_get u v hu hv] at hno
    have hne : (u == v) = false := beq_false_of_ne (Nat.ne_of_lt huv)
    simp only [hne, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hno
    have hno1 : ¬P.globalDepAdj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [← hasDepEdge_eq_true_iff hP]; simp [hno.1]
    have hno2 : ¬P.globalDepAdj ⟨v, hv⟩ ⟨u, hu⟩ := by
      rw [← hasDepEdge_eq_true_iff hP]; simp [hno.2]
    rw [hpair_get u v hu hv huv, PairCost.zero_eq]
    ext <;> simp [edgeCost_eq_zero_of_not_globalDepAdj hP hno1,
      edgeCost_eq_zero_of_not_globalDepAdj hP hno2]
  have hcost_eq : ∀ s : ℕ → Bool, stateCost m st s = P.totalDissat s := by
    intro s
    rw [totalDissat_eq_sum_uncond_add_edge hP hdeg1 s]
    unfold stateCost
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [hact_get u.val u.isLt]
      simp only [↓reduceIte]
      have hu' : u.val < st.unary.length := hun_len.symm ▸ u.isLt
      rw [List.getD_eq_getElem _ _ hu']
      dsimp [st]
      simp only [hst_eq, List.getElem_map, List.getElem_range, evalUnary_eq]
      cases s u.val <;> rfl
    · have hpair_eval : ∀ u v : Fin m, u.val < v.val →
          ((st.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val) =
            edgeCost P u.val v.val (s u.val) (s v.val) +
              edgeCost P v.val u.val (s v.val) (s u.val) := by
        intro u v huv
        rw [hpair_get u.val v.val u.isLt v.isLt huv, PairCost.eval_eq]
        cases s u.val <;> cases s v.val <;> rfl
      have hL :
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val ∧ st.active.getD u.val false = true ∧
                st.active.getD v.val false = true
            then ((st.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) =
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val then edgeCost P u.val v.val (s u.val) (s v.val) else 0) +
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val then edgeCost P v.val u.val (s v.val) (s u.val) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hact_get u.val u.isLt, hact_get v.val v.isLt]
        by_cases huv : u.val < v.val
        · simp only [huv, and_self, ↓reduceIte]
          exact hpair_eval u v huv
        · simp only [huv, false_and, ↓reduceIte, Nat.add_zero]
      rw [hL]
      have hswap :
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val then edgeCost P v.val u.val (s v.val) (s u.val) else 0) =
          ∑ u : Fin m, ∑ v : Fin m,
            if v.val < u.val then edgeCost P u.val v.val (s u.val) (s v.val) else 0 := by
        rw [Finset.sum_comm]
      rw [hswap]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
      · have hnot : ¬(v.val < u.val) := by omega
        simp only [hlt, hnot, ↓reduceIte, Nat.add_zero]
      · have hfeq : u = v := Fin.ext heq
        subst hfeq
        simp only [lt_self_iff_false, ↓reduceIte, Nat.add_zero, edgeCost_self_eq_zero hP u]
      · have hnot : ¬(u.val < v.val) := by omega
        simp only [hgt, hnot, ↓reduceIte, Nat.zero_add]
  refine ⟨hact_len, hadj_len, hadj_row, hun_len, hpair_len, hpair_row, hadj_symm, hact_count,
    htw_le, hzero, 0, fun s => by rw [hcost_eq s, Nat.add_zero], fun s_rem hs_len => ?_⟩
  have hstack_nil : (initElimState P).stack = [] := by rw [hst_eq]
  refine ⟨by rw [hstack_nil]; exact hs_len, fun _ _ _ => by rw [hstack_nil]; rfl, ?_⟩
  rw [hstack_nil, List.foldl_nil, Profile.totalDissatList_eq, hcost_eq, Nat.add_zero]

private theorem elimStep_inv {P : Profile} {t : ℕ} {st : ElimState}
    (ht : t < P.numIssues) (hinv : ElimInv P t st) :
    ElimInv P (t + 1) (elimStep P.numIssues st) := by
  classical
  let m := P.numIssues
  let cands := (List.range m).filter fun y =>
    st.active.getD y false && decide ((activeNbrs m st.active st.adj y).length < 3)
  have hnonempty_act : Nonempty { u : Fin m // st.active.getD u.val false = true } := by
    have hpos : 0 < st.active.countP id := by have := hinv.active_count; omega
    have hex : ∃ b ∈ st.active, b = true := by
      by_contra hall
      push Not at hall
      have h0 : st.active.countP id = 0 := List.countP_eq_zero.mpr fun b hb => by
        cases b with
        | false => simp
        | true => exact absurd rfl (hall true hb)
      omega
    rcases hex with ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨i, hi, hget⟩
    have him : i < m := by dsimp [m]; rw [← hinv.active_len]; exact hi
    refine ⟨⟨⟨i, him⟩, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ hi, hget]
  obtain ⟨y0, hy0_deg⟩ :=
    exists_degree_le_treewidth (activeGraph m st hinv.adj_symm)
  have hy0_nbr : (activeNbrs m st.active st.adj y0.val.val).length ≤ 2 := by
    have hdeg := length_activeNbrs_eq_degree m st hinv.adj_symm y0
    have htw : (activeGraph m st hinv.adj_symm).treewidth ≤ 2 := hinv.tw_le
    omega
  have hcands_nonempty : cands ≠ [] := by
    intro hemp
    have hmem : y0.val.val ∈ cands := by
      simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨y0.val.isLt, y0.property, by omega⟩
    rw [hemp] at hmem
    simp at hmem
  have hcands_len_zero : (cands.length == 0) = false := by
    cases h : cands with
    | nil => exact absurd h hcands_nonempty
    | cons _ _ => rfl
  let yNat := cands.headD 0
  have hy_mem : yNat ∈ cands := by
    cases h : cands with
    | nil => exact absurd h hcands_nonempty
    | cons a l => simp [yNat, h]
  have hy_spec : yNat < m ∧ st.active.getD yNat false = true ∧
      (activeNbrs m st.active st.adj yNat).length ≤ 2 := by
    simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hy_mem
    exact ⟨hy_mem.1, hy_mem.2.1, by omega⟩
  let y : Fin m := ⟨yNat, hy_spec.1⟩
  have hy_act_len : y.val < st.active.length := hinv.active_len.symm ▸ y.isLt
  have hact'_len : (st.active.set y.val false).length = m := by simp [hinv.active_len, m]
  have hact'_count : (st.active.set y.val false).countP id + (t + 1) = m := by
    have h1 := countP_id_set_false st.active hy_act_len hy_spec.2.1
    have h2 := hinv.active_count
    omega
  have hact'_get : ∀ u : ℕ, (st.active.set y.val false).getD u false =
      if u = y.val then false else st.active.getD u false := fun u =>
    getD_set_eq st.active y.val u false false hy_act_len
  let st0 : ElimState := ⟨st.active.set y.val false, st.adj, st.unary, st.pair, st.stack⟩
  obtain ⟨C, hC_lb, hC_bs⟩ := hinv.const_cost
  let nbrs := activeNbrs m st.active st.adj y.val
  have hcases : nbrs.length = 0 ∨ nbrs.length = 1 ∨ nbrs.length = 2 := by
    have hnbr_le : nbrs.length ≤ 2 := hy_spec.2.2
    omega
  rcases hcases with h0 | h1 | h2
  · -- Case 1: `|N(y)| = 0`
    let uy := st.unary.getD y.val (0, 0)
    let b := decide (uy.2 < uy.1)
    let rule : BackSubRule := ⟨y.val, 0, 0, b, b, b, b⟩
    let st' : ElimState := ⟨st.active.set y.val false, st.adj, st.unary, st.pair, rule :: st.stack⟩
    have hstep_eq : elimStep m st = st' := by
      rw [elimStep_eq]
      dsimp only
      change (if (cands.length == 0) = true then st else _) = st'
      simp only [hcands_len_zero, Bool.false_eq_true, ↓reduceIte]
      change (if (nbrs.length == 0) = true then _ else _) = st'
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [hstep_eq]
    have htw' : (activeGraph m st' hinv.adj_symm).treewidth ≤ 2 :=
      tw_le_of_deactivate (st := st) (st' := st') hy_spec.2.1 rfl rfl hinv.active_len hinv.tw_le
    have hzero' := zero_nonadj_of_deactivate (st' := st') rfl rfl rfl
      hinv.active_len hinv.zero_nonadj
    have hsum_zero : ∀ s : ℕ → Bool,
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st.active.getD u.val false then
            lookupPair st.pair u.val y.val (s u.val) (s y.val)
          else 0) = 0 := by
      intro s
      refine Finset.sum_eq_zero fun u hu => ?_
      cases hau : st.active.getD u.val false
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have hno : (st.adj.getD y.val []).getD u.val false = false := by
          cases hadj : (st.adj.getD y.val []).getD u.val false
          · rfl
          · exfalso
            have hmem : u.val ∈ nbrs := (mem_activeNbrs_iff ..).mpr
              ⟨u.isLt, fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h), hau, hadj⟩
            rw [List.eq_nil_of_length_eq_zero h0] at hmem
            simp at hmem
        exact lookupPair_eq_zero_of_nonadj hinv.adj_symm hinv.zero_nonadj
          u.isLt y.isLt hau hy_spec.2.1 hno _ _
    have hcost_rel : ∀ s : ℕ → Bool,
        stateCost m st s = stateCost m st' s + evalUnary uy (s y.val) := by
      intro s
      have hsp := stateCost_deactivate_split m st y hinv.active_len hy_spec.2.1 s
      dsimp only at hsp
      rw [hsp, hsum_zero s, Nat.add_zero]
      rfl
    have heval_b : evalUnary uy b = min uy.1 uy.2 := by
      rw [evalUnary_eq]
      dsimp only [b]
      by_cases hlt : uy.2 < uy.1
      · simp only [hlt, decide_true, ↓reduceIte]; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    refine ⟨hact'_len, hinv.adj_len, hinv.adj_row_len, hinv.unary_len, hinv.pair_len,
      hinv.pair_row_len, hinv.adj_symm, hact'_count, htw', hzero', C + min uy.1 uy.2, ?_, ?_⟩
    · intro s
      have hlb := hC_lb s
      dsimp only [m] at hcost_rel ⊢
      rw [hcost_rel s] at hlb
      have hmin : min uy.1 uy.2 ≤ evalUnary uy (s y.val) := by
        cases s y.val <;> simp [evalUnary_eq]
      omega
    · intro s_rem hs_len
      let s_mid := applyBackSubRule s_rem rule
      have hmid_eq : s_mid = s_rem.set y.val b := by
        dsimp only [s_mid]
        rw [applyBackSubRule_eq]
        dsimp only [rule]
        cases s_rem.getD 0 false <;> rfl
      have hmid_len : s_mid.length = m := by rw [hmid_eq]; simp [hs_len, m]
      have hbs := hC_bs s_mid hmid_len
      dsimp only at hbs
      have hmid_get : ∀ u : ℕ, s_mid.getD u false =
          if u = y.val then b else s_rem.getD u false := fun u => by
        rw [hmid_eq, getD_set_eq s_rem y.val u b false (hs_len.symm ▸ y.isLt)]
      refine ⟨hbs.1, ?_, ?_⟩
      · intro u hu hactu
        change (st.active.set y.val false).getD u false = true at hactu
        rw [hact'_get] at hactu
        by_cases huy : u = y.val
        · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hactu
        · simp only [huy, ↓reduceIte] at hactu
          change (st.stack.foldl applyBackSubRule s_mid).getD u false = s_rem.getD u false
          rw [hbs.2.1 u hu hactu, hmid_get u]
          simp only [huy, ↓reduceIte]
      · change P.totalDissatList (st.stack.foldl applyBackSubRule s_mid) = _
        rw [hbs.2.2, hcost_rel]
        have hsame_rem : stateCost m st' (fun u => s_mid.getD u false) =
            stateCost m st' (fun u => s_rem.getD u false) :=
          stateCost_congr_active m st' fun u _ hau => by
            change (st.active.set y.val false).getD u false = true at hau
            rw [hact'_get] at hau
            by_cases huy : u = y.val
            · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hau
            · rw [hmid_get u]; simp only [huy, ↓reduceIte]
        rw [hsame_rem, hmid_get y.val]
        simp only [↓reduceIte, heval_b]
        dsimp only [m] at *
        omega
  · -- Case 2: `|N(y)| = 1`
    let x := nbrs.headD 0
    have hx_mem : x ∈ nbrs := by
      cases h : nbrs with
      | nil => rw [h] at h1; simp at h1
      | cons a l => simp [x, h]
    have hx_spec := (mem_activeNbrs_iff ..).mp hx_mem
    have hnbrs_eq : nbrs = [x] := by
      cases h : nbrs with
      | nil => rw [h] at h1; simp at h1
      | cons a l =>
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by rw [h] at h1; simpa using h1)
        subst hl
        have ha : x = a := by simp [x, h]
        rw [ha]
    let uy := st.unary.getD y.val (0, 0)
    let tFF := uy.1 + lookupPair st.pair x y.val false false
    let tFT := uy.2 + lookupPair st.pair x y.val false true
    let tTF := uy.1 + lookupPair st.pair x y.val true false
    let tTT := uy.2 + lookupPair st.pair x y.val true true
    let cF := min tFF tFT
    let cT := min tTF tTT
    let bF := decide (tFT < tFF)
    let bT := decide (tTT < tTF)
    let ux := st.unary.getD x (0, 0)
    let unary' := st.unary.set x (ux.1 + cF, ux.2 + cT)
    let rule : BackSubRule := ⟨y.val, x, 0, bF, bF, bT, bT⟩
    let st' : ElimState := ⟨st.active.set y.val false, st.adj, unary', st.pair, rule :: st.stack⟩
    have h10 : ((1 : ℕ) == 0) = false := rfl
    have hstep_eq : elimStep m st = st' := by
      rw [elimStep_eq]
      dsimp only
      change (if (cands.length == 0) = true then st else _) = st'
      simp only [hcands_len_zero, Bool.false_eq_true, ↓reduceIte]
      change (if (nbrs.length == 0) = true then _
        else if (nbrs.length == 1) = true then _ else _) = st'
      simp only [h1, h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
    rw [hstep_eq]
    have hun'_len : unary'.length = m := by simp [unary', hinv.unary_len, m]
    have htw' : (activeGraph m st' hinv.adj_symm).treewidth ≤ 2 :=
      tw_le_of_deactivate (st := st) (st' := st') hy_spec.2.1 rfl rfl hinv.active_len hinv.tw_le
    have hzero' := zero_nonadj_of_deactivate (st' := st') rfl rfl rfl
      hinv.active_len hinv.zero_nonadj
    have hsum_one : ∀ s : ℕ → Bool,
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st.active.getD u.val false then
            lookupPair st.pair u.val y.val (s u.val) (s y.val)
          else 0) = lookupPair st.pair x y.val (s x) (s y.val) := by
      intro s
      have hx_mem_e : (⟨x, hx_spec.1⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)).erase y :=
        Finset.mem_erase.mpr ⟨fun h => hx_spec.2.1 (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨x, hx_spec.1⟩]
      · dsimp only; rw [hx_spec.2.2.1]; simp only [↓reduceIte]
      · intro u hu hne
        cases hau : st.active.getD u.val false
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          have hno : (st.adj.getD y.val []).getD u.val false = false := by
            cases hadj : (st.adj.getD y.val []).getD u.val false
            · rfl
            · exfalso
              have hmem : u.val ∈ nbrs := (mem_activeNbrs_iff ..).mpr
                ⟨u.isLt, fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h), hau, hadj⟩
              rw [hnbrs_eq, List.mem_singleton] at hmem
              exact hne (Fin.ext hmem)
          exact lookupPair_eq_zero_of_nonadj hinv.adj_symm hinv.zero_nonadj
            u.isLt y.isLt hau hy_spec.2.1 hno _ _
      · intro h; exact absurd hx_mem_e h
    have hcost_st' : ∀ s : ℕ → Bool,
        stateCost m st' s = stateCost m st0 s + (if s x then cT else cF) := by
      intro s
      unfold stateCost
      have hpair_eq :
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val ∧ st'.active.getD u.val false = true ∧
                st'.active.getD v.val false = true
            then ((st'.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) =
          ∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val ∧ st0.active.getD u.val false = true ∧
                st0.active.getD v.val false = true
            then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0 := rfl
      rw [hpair_eq]
      let fx : Fin m := ⟨x, hx_spec.1⟩
      have hx_act' : st'.active.getD x false = true := by
        change (st.active.set y.val false).getD x false = true
        rw [hact'_get]; simp only [hx_spec.2.1, ↓reduceIte, hx_spec.2.2.1]
      have hun_diff :
          (∑ u : Fin m,
            if st'.active.getD u.val false then
              evalUnary (st'.unary.getD u.val (0, 0)) (s u.val)
            else 0) =
          (∑ u : Fin m,
            if st0.active.getD u.val false then
              evalUnary (st0.unary.getD u.val (0, 0)) (s u.val)
            else 0) + (if s x then cT else cF) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fx),
          ← Finset.add_sum_erase (f := fun u : Fin m =>
            if st0.active.getD u.val false then
              evalUnary (st0.unary.getD u.val (0, 0)) (s u.val)
            else 0) _ (Finset.mem_univ fx)]
        have hfx_eq :
            (if st'.active.getD fx.val false then
              evalUnary (st'.unary.getD fx.val (0, 0)) (s fx.val) else 0) =
            (if st0.active.getD fx.val false then
              evalUnary (st0.unary.getD fx.val (0, 0)) (s fx.val) else 0) +
              (if s x then cT else cF) := by
          have hx_ul : x < st.unary.length := hinv.unary_len.symm ▸ hx_spec.1
          change (if st'.active.getD x false then
              evalUnary (unary'.getD x (0, 0)) (s x) else 0) = _
          rw [hx_act']
          simp only [↓reduceIte, unary', getD_set_eq st.unary x x _ _ hx_ul]
          cases s x <;> simp only [evalUnary_eq, ↓reduceIte, Bool.false_eq_true] <;> rfl
        have hrest_eq :
            (∑ u ∈ (Finset.univ : Finset (Fin m)).erase fx,
              if st'.active.getD u.val false then
                evalUnary (st'.unary.getD u.val (0, 0)) (s u.val) else 0) =
            ∑ u ∈ (Finset.univ : Finset (Fin m)).erase fx,
              if st0.active.getD u.val false then
                evalUnary (st0.unary.getD u.val (0, 0)) (s u.val) else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u.val ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
          have hx_ul : x < st.unary.length := hinv.unary_len.symm ▸ hx_spec.1
          change (if st0.active.getD u.val false then
              evalUnary (unary'.getD u.val (0, 0)) (s u.val) else 0) = _
          simp only [unary', getD_set_eq st.unary x u.val _ _ hx_ul, hne, ↓reduceIte]
          rfl
        rw [hfx_eq, hrest_eq]
        omega
      omega
    have hcost_st : ∀ s : ℕ → Bool,
        stateCost m st s =
          stateCost m st0 s + evalUnary uy (s y.val) +
            lookupPair st.pair x y.val (s x) (s y.val) := fun s => by
      have hsp := stateCost_deactivate_split m st y hinv.active_len hy_spec.2.1 s
      dsimp only at hsp
      rw [hsp, hsum_one s]
    refine ⟨hact'_len, hinv.adj_len, hinv.adj_row_len, hun'_len, hinv.pair_len,
      hinv.pair_row_len, hinv.adj_symm, hact'_count, htw', hzero', C, ?_, ?_⟩
    · intro s
      have hlb := hC_lb s
      rw [hcost_st' s]
      rw [hcost_st s] at hlb
      have hmin : (if s x then cT else cF) ≤
          evalUnary uy (s y.val) + lookupPair st.pair x y.val (s x) (s y.val) := by
        cases s x <;> cases s y.val <;> simp [cF, cT, tFF, tFT, tTF, tTT, evalUnary_eq]
      omega
    · intro s_rem hs_len
      let s_mid := applyBackSubRule s_rem rule
      let vy := if s_rem.getD x false then bT else bF
      have hmid_eq : s_mid = s_rem.set y.val vy := by
        dsimp only [s_mid]
        rw [applyBackSubRule_eq]
        dsimp only [rule, vy]
        cases s_rem.getD x false <;> cases s_rem.getD 0 false <;> rfl
      have hmid_len : s_mid.length = m := by rw [hmid_eq]; simp [hs_len, m]
      have hbs := hC_bs s_mid hmid_len
      dsimp only at hbs
      have hmid_get : ∀ u : ℕ, s_mid.getD u false =
          if u = y.val then vy else s_rem.getD u false := fun u => by
        rw [hmid_eq, getD_set_eq s_rem y.val u vy false (hs_len.symm ▸ y.isLt)]
      refine ⟨hbs.1, ?_, ?_⟩
      · intro u hu hactu
        change (st.active.set y.val false).getD u false = true at hactu
        rw [hact'_get] at hactu
        by_cases huy : u = y.val
        · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hactu
        · simp only [huy, ↓reduceIte] at hactu
          change (st.stack.foldl applyBackSubRule s_mid).getD u false = s_rem.getD u false
          rw [hbs.2.1 u hu hactu, hmid_get u]
          simp only [huy, ↓reduceIte]
      · change P.totalDissatList (st.stack.foldl applyBackSubRule s_mid) = _
        rw [hbs.2.2, hcost_st, hcost_st']
        have hsame_st0 : stateCost m st0 (fun u => s_mid.getD u false) =
            stateCost m st0 (fun u => s_rem.getD u false) :=
          stateCost_congr_active m st0 fun u _ hau => by
            change (st.active.set y.val false).getD u false = true at hau
            rw [hact'_get] at hau
            by_cases huy : u = y.val
            · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hau
            · rw [hmid_get u]; simp only [huy, ↓reduceIte]
        rw [hsame_st0, hmid_get y.val, hmid_get x]
        simp only [↓reduceIte, hx_spec.2.1]
        have hopt :
            evalUnary uy vy + lookupPair st.pair x y.val (s_rem.getD x false) vy =
              if s_rem.getD x false then cT else cF := by
          cases hax : s_rem.getD x false
          · simp only [vy, hax, Bool.false_eq_true, ↓reduceIte, cF, bF]
            by_cases hlt : tFT < tFF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [vy, hax, ↓reduceIte, cT, bT]
            by_cases hlt : tTT < tTF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
        omega
  · -- Case 3: `|N(y)| = 2`
    let x := nbrs.getD 0 0
    let z := nbrs.getD 1 0
    have hnbrs_eq : nbrs = [x, z] := by
      cases h : nbrs with
      | nil => rw [h] at h2; simp at h2
      | cons a rest =>
        cases rest with
        | nil => rw [h] at h2; simp at h2
        | cons b tail =>
          have htail : tail = [] := List.eq_nil_of_length_eq_zero (by rw [h] at h2; simpa using h2)
          subst htail
          have ha : x = a := by simp [x, h]
          have hb : z = b := by simp [z, h]
          rw [ha, hb]
    have hx_mem : x ∈ nbrs := by rw [hnbrs_eq]; simp
    have hz_mem : z ∈ nbrs := by rw [hnbrs_eq]; simp
    have hx_spec := (mem_activeNbrs_iff ..).mp hx_mem
    have hz_spec := (mem_activeNbrs_iff ..).mp hz_mem
    have hxz : x < z := by
      have hp := activeNbrs_pairwise_lt m st.active st.adj y.val
      change nbrs.Pairwise (· < ·) at hp
      rw [hnbrs_eq] at hp
      simpa using hp
    let uy := st.unary.getD y.val (0, 0)
    let tFFF := uy.1 + lookupPair st.pair x y.val false false +
      lookupPair st.pair z y.val false false
    let tFFT := uy.2 + lookupPair st.pair x y.val false true + lookupPair st.pair z y.val false true
    let tFTF := uy.1 + lookupPair st.pair x y.val false false +
      lookupPair st.pair z y.val true false
    let tFTT := uy.2 + lookupPair st.pair x y.val false true + lookupPair st.pair z y.val true true
    let tTFF := uy.1 + lookupPair st.pair x y.val true false +
      lookupPair st.pair z y.val false false
    let tTFT := uy.2 + lookupPair st.pair x y.val true true + lookupPair st.pair z y.val false true
    let tTTF := uy.1 + lookupPair st.pair x y.val true false + lookupPair st.pair z y.val true false
    let tTTT := uy.2 + lookupPair st.pair x y.val true true + lookupPair st.pair z y.val true true
    let delta : PairCost := ⟨min tFFF tFFT, min tFTF tFTT, min tTFF tTFT, min tTTF tTTT⟩
    let bFF := decide (tFFT < tFFF)
    let bFT := decide (tFTT < tFTF)
    let bTF := decide (tTFT < tTFF)
    let bTT := decide (tTTT < tTTF)
    let oldRow := st.pair.getD x []
    let oldCell := oldRow.getD z PairCost.zero
    let pair' := st.pair.set x (oldRow.set z (oldCell.add delta))
    let adj1 := st.adj.set x ((st.adj.getD x []).set z true)
    let adj' := adj1.set z ((adj1.getD z []).set x true)
    let rule : BackSubRule := ⟨y.val, x, z, bFF, bFT, bTF, bTT⟩
    let st' : ElimState := ⟨st.active.set y.val false, adj', st.unary, pair', rule :: st.stack⟩
    have h20 : ((2 : ℕ) == 0) = false := rfl
    have h21 : ((2 : ℕ) == 1) = false := rfl
    have hstep_eq : elimStep m st = st' := by
      rw [elimStep_eq]
      dsimp only
      change (if (cands.length == 0) = true then st else _) = st'
      simp only [hcands_len_zero, Bool.false_eq_true, ↓reduceIte]
      change (if (nbrs.length == 0) = true then _
        else if (nbrs.length == 1) = true then _ else _) = st'
      simp only [h2, h20, h21, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hstep_eq]
    have hx_adj_l : x < st.adj.length := hinv.adj_len.symm ▸ hx_spec.1
    have hadj1_len : adj1.length = m := by simp [adj1, hinv.adj_len, m]
    have hadj'_len : adj'.length = m := by simp [adj', hadj1_len]
    have hadj1_row : ∀ r ∈ adj1, r.length = m := by
      intro r hr
      rcases mem_of_mem_set hr with hmem | rfl
      · exact hinv.adj_row_len r hmem
      · rw [List.length_set, List.getD_eq_getElem _ _ hx_adj_l]
        exact hinv.adj_row_len _ (List.getElem_mem hx_adj_l)
    have hadj'_row : ∀ r ∈ adj', r.length = m := by
      intro r hr
      rcases mem_of_mem_set hr with hmem | rfl
      · exact hadj1_row r hmem
      · have hz1 : z < adj1.length := hadj1_len.symm ▸ hz_spec.1
        rw [List.length_set, List.getD_eq_getElem _ _ hz1]
        exact hadj1_row _ (List.getElem_mem hz1)
    have hpair'_len : pair'.length = m := by simp [pair', hinv.pair_len, m]
    have hpair'_row : ∀ r ∈ pair', r.length = m := by
      intro r hr
      rcases mem_of_mem_set hr with hmem | rfl
      · exact hinv.pair_row_len r hmem
      · have hx_pl : x < st.pair.length := hinv.pair_len.symm ▸ hx_spec.1
        rw [List.length_set]
        dsimp only [oldRow]
        rw [List.getD_eq_getElem _ _ hx_pl]
        exact hinv.pair_row_len _ (List.getElem_mem hx_pl)
    have hadj'_get : ∀ u v, u < m → v < m →
        (adj'.getD u []).getD v false =
          if (u = x ∧ v = z) ∨ (u = z ∧ v = x) then true
          else (st.adj.getD u []).getD v false := by
      intro u v hu hv
      have hxz_ne : x ≠ z := Nat.ne_of_lt hxz
      have hz1 : z < adj1.length := hadj1_len.symm ▸ hz_spec.1
      have hrow_x_len : (st.adj.getD x []).length = m := by
        rw [List.getD_eq_getElem _ _ hx_adj_l]
        exact hinv.adj_row_len _ (List.getElem_mem hx_adj_l)
      have hrow_z_len : (adj1.getD z []).length = m := by
        rw [List.getD_eq_getElem _ _ hz1]
        exact hadj1_row _ (List.getElem_mem hz1)
      have hadj1_get : ∀ a b, a < m → b < m →
          (adj1.getD a []).getD b false =
            if a = x ∧ b = z then true else (st.adj.getD a []).getD b false := by
        intro a b _ _
        simp only [adj1, getD_set_eq st.adj x a _ _ hx_adj_l]
        by_cases hax : a = x
        · subst hax
          simp only [↓reduceIte, true_and]
          rw [getD_set_eq (st.adj.getD x []) z b true false (hrow_x_len.symm ▸ hz_spec.1)]
        · simp only [hax, ↓reduceIte, false_and]
      simp only [adj', getD_set_eq adj1 z u _ _ hz1]
      by_cases huz : u = z
      · subst huz
        simp only [↓reduceIte, hxz_ne.symm, false_and, true_and, false_or]
        rw [getD_set_eq (adj1.getD z []) x v true false (hrow_z_len.symm ▸ hx_spec.1)]
        by_cases hvx : v = x
        · simp only [hvx, ↓reduceIte]
        · simp only [hvx, ↓reduceIte]
          rw [hadj1_get z v hu hv]
          simp only [hxz_ne.symm, false_and, ↓reduceIte]
      · simp only [huz, ↓reduceIte, false_and, or_false]
        exact hadj1_get u v hu hv
    have hadj'_symm : ∀ u v, u < m → v < m →
        (adj'.getD u []).getD v false = (adj'.getD v []).getD u false := by
      intro u v hu hv
      rw [hadj'_get u v hu hv, hadj'_get v u hv hu, hinv.adj_symm u v hu hv]
      by_cases h1 : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
      · have h2 : (v = x ∧ u = z) ∨ (v = z ∧ u = x) := by tauto
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬((v = x ∧ u = z) ∨ (v = z ∧ u = x)) := by tauto
        simp only [h1, h2, ↓reduceIte]
    have htw' : (activeGraph m st' hadj'_symm).treewidth ≤ 2 := by
      let f : { u : Fin m // st'.active.getD u.val false = true } →
          { u : Fin m // st.active.getD u.val false = true } := fun u =>
        ⟨u.val, by
          have h := u.property
          change (st.active.set y.val false).getD u.val false = true at h
          rw [hact'_get] at h
          by_cases huy : u.val.val = y.val
          · simp only [huy, ↓reduceIte, Bool.false_eq_true] at h
          · simpa only [huy, ↓reduceIte] using h⟩
      have hf_inj : Function.Injective f := fun a b h =>
        Subtype.ext (congrArg (fun w => w.val) h)
      have hf_ne : ∀ w, f w ≠ ⟨y, hy_spec.2.1⟩ := fun w h => by
        have hw := w.property
        change (st.active.set y.val false).getD w.val.val false = true at hw
        rw [hact'_get, congrArg (fun z => z.val.val) h] at hw
        simp only [↓reduceIte, Bool.false_eq_true] at hw
      let x₀ : { u : Fin m // st'.active.getD u.val false = true } :=
        ⟨⟨x, hx_spec.1⟩, by
          change (st.active.set y.val false).getD x false = true
          rw [hact'_get]; simp only [hx_spec.2.1, ↓reduceIte, hx_spec.2.2.1]⟩
      let z₀ : { u : Fin m // st'.active.getD u.val false = true } :=
        ⟨⟨z, hz_spec.1⟩, by
          change (st.active.set y.val false).getD z false = true
          rw [hact'_get]; simp only [hz_spec.2.1, ↓reduceIte, hz_spec.2.2.1]⟩
      have hx₀z₀ : x₀ ≠ z₀ := fun h => Nat.ne_of_lt hxz (congrArg (fun w => w.val.val) h)
      have hadj_x : (activeGraph m st hinv.adj_symm).Adj (f x₀) ⟨y, hy_spec.2.1⟩ :=
        ⟨fun h => hx_spec.2.1 (congrArg (fun w => w.val.val) h),
          by rw [hinv.adj_symm x y.val hx_spec.1 y.isLt]; exact hx_spec.2.2.2⟩
      have hadj_z : (activeGraph m st hinv.adj_symm).Adj (f z₀) ⟨y, hy_spec.2.1⟩ :=
        ⟨fun h => hz_spec.2.1 (congrArg (fun w => w.val.val) h),
          by rw [hinv.adj_symm z y.val hz_spec.1 y.isLt]; exact hz_spec.2.2.2⟩
      refine (treewidth_elimVertex_le hf_inj hf_ne
        (Or.inr ⟨x₀, z₀, hx₀z₀, hadj_x, hadj_z, fun u v hadj => ?_⟩)).trans hinv.tw_le
      have hget := hadj'_get u.val.val v.val.val u.val.isLt v.val.isLt
      have h2 := hadj.2
      change (adj'.getD u.val.val []).getD v.val.val false = true at h2
      rw [hget] at h2
      by_cases hcase : (u.val.val = x ∧ v.val.val = z) ∨ (u.val.val = z ∧ v.val.val = x)
      · rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inr (Or.inl ⟨Subtype.ext (Fin.ext hu), Subtype.ext (Fin.ext hv)⟩)
        · exact Or.inr (Or.inr ⟨Subtype.ext (Fin.ext hu), Subtype.ext (Fin.ext hv)⟩)
      · simp only [hcase, ↓reduceIte] at h2
        exact Or.inl ⟨fun h => hadj.1 (hf_inj h), h2⟩
    have hpair'_get : ∀ u v, u < m → v < m →
        (pair'.getD u []).getD v PairCost.zero =
          if u = x ∧ v = z then oldCell.add delta
          else (st.pair.getD u []).getD v PairCost.zero := by
      intro u v _ _
      have hx_pl : x < st.pair.length := hinv.pair_len.symm ▸ hx_spec.1
      have hrow_len : oldRow.length = m := by
        dsimp only [oldRow]
        rw [List.getD_eq_getElem _ _ hx_pl]
        exact hinv.pair_row_len _ (List.getElem_mem hx_pl)
      simp only [pair', getD_set_eq st.pair x u _ _ hx_pl]
      by_cases hux : u = x
      · subst hux
        simp only [↓reduceIte, true_and]
        rw [getD_set_eq oldRow z v _ PairCost.zero (hrow_len.symm ▸ hz_spec.1)]
      · simp only [hux, ↓reduceIte, false_and]
    have hzero' : ∀ u v, u < m → v < m → u < v →
        st'.active.getD u false = true → st'.active.getD v false = true →
        (st'.adj.getD u []).getD v false = false →
        (st'.pair.getD u []).getD v PairCost.zero = PairCost.zero := by
      intro u v hu hv huv hau hav hno
      change (st.active.set y.val false).getD u false = true at hau
      change (st.active.set y.val false).getD v false = true at hav
      rw [hact'_get] at hau hav
      by_cases huy : u = y.val
      · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hau
      · by_cases hvy : v = y.val
        · simp only [hvy, ↓reduceIte, Bool.false_eq_true] at hav
        · simp only [huy, hvy, ↓reduceIte] at hau hav
          change (adj'.getD u []).getD v false = false at hno
          rw [hadj'_get u v hu hv] at hno
          have hnot_xz : ¬((u = x ∧ v = z) ∨ (u = z ∧ v = x)) := by
            intro h; simp only [h, ↓reduceIte, Bool.true_eq_false] at hno
          simp only [hnot_xz, ↓reduceIte] at hno
          change (pair'.getD u []).getD v PairCost.zero = PairCost.zero
          rw [hpair'_get u v hu hv]
          have hnot1 : ¬(u = x ∧ v = z) := fun h => hnot_xz (Or.inl h)
          simp only [hnot1, ↓reduceIte]
          exact hinv.zero_nonadj u v hu hv huv hau hav hno
    have hsum_two : ∀ s : ℕ → Bool,
        (∑ u ∈ (Finset.univ : Finset (Fin m)).erase y,
          if st.active.getD u.val false then
            lookupPair st.pair u.val y.val (s u.val) (s y.val)
          else 0) =
        lookupPair st.pair x y.val (s x) (s y.val) +
          lookupPair st.pair z y.val (s z) (s y.val) := by
      intro s
      let fx : Fin m := ⟨x, hx_spec.1⟩
      let fz : Fin m := ⟨z, hz_spec.1⟩
      have hfx_mem : fx ∈ (Finset.univ : Finset (Fin m)).erase y :=
        Finset.mem_erase.mpr ⟨fun h => hx_spec.2.1 (congrArg Fin.val h), Finset.mem_univ _⟩
      have hfz_mem : fz ∈ ((Finset.univ : Finset (Fin m)).erase y).erase fx :=
        Finset.mem_erase.mpr ⟨fun h => Nat.ne_of_lt hxz (congrArg Fin.val h).symm,
          Finset.mem_erase.mpr ⟨fun h => hz_spec.2.1 (congrArg Fin.val h), Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hfx_mem, ← Finset.add_sum_erase _ _ hfz_mem]
      have hrest :
          (∑ u ∈ (((Finset.univ : Finset (Fin m)).erase y).erase fx).erase fz,
            if st.active.getD u.val false then
              lookupPair st.pair u.val y.val (s u.val) (s y.val)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnez : u ≠ fz := (Finset.mem_erase.mp hu).1
        have hnex : u ≠ fx := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hney : u ≠ y :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).1
        cases hau : st.active.getD u.val false
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          have hno : (st.adj.getD y.val []).getD u.val false = false := by
            cases hadj : (st.adj.getD y.val []).getD u.val false
            · rfl
            · exfalso
              have hmem : u.val ∈ nbrs := (mem_activeNbrs_iff ..).mpr
                ⟨u.isLt, fun h => hney (Fin.ext h), hau, hadj⟩
              rw [hnbrs_eq, List.mem_cons, List.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · exact hnex (Fin.ext h1)
              · exact hnez (Fin.ext h2)
          exact lookupPair_eq_zero_of_nonadj hinv.adj_symm hinv.zero_nonadj
            u.isLt y.isLt hau hy_spec.2.1 hno _ _
      rw [hrest, Nat.add_zero]
      dsimp only [fx, fz]
      rw [hx_spec.2.2.1, hz_spec.2.2.1]
      simp only [↓reduceIte]
    have hcost_st' : ∀ s : ℕ → Bool,
        stateCost m st' s = stateCost m st0 s + delta.eval (s x) (s z) := by
      intro s
      unfold stateCost
      have hun_eq :
          (∑ u : Fin m,
            if st'.active.getD u.val false then
              evalUnary (st'.unary.getD u.val (0, 0)) (s u.val) else 0) =
          ∑ u : Fin m,
            if st0.active.getD u.val false then
              evalUnary (st0.unary.getD u.val (0, 0)) (s u.val) else 0 := rfl
      rw [hun_eq]
      let fx : Fin m := ⟨x, hx_spec.1⟩
      let fz : Fin m := ⟨z, hz_spec.1⟩
      have hx_act' : st'.active.getD x false = true := by
        change (st.active.set y.val false).getD x false = true
        rw [hact'_get]; simp only [hx_spec.2.1, ↓reduceIte, hx_spec.2.2.1]
      have hz_act' : st'.active.getD z false = true := by
        change (st.active.set y.val false).getD z false = true
        rw [hact'_get]; simp only [hz_spec.2.1, ↓reduceIte, hz_spec.2.2.1]
      have hpair_diff :
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val ∧ st'.active.getD u.val false = true ∧
                st'.active.getD v.val false = true
            then ((st'.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) =
          (∑ u : Fin m, ∑ v : Fin m,
            if u.val < v.val ∧ st0.active.getD u.val false = true ∧
                st0.active.getD v.val false = true
            then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) + delta.eval (s x) (s z) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fx),
          ← Finset.add_sum_erase (f := fun u : Fin m => ∑ v : Fin m,
            if u.val < v.val ∧ st0.active.getD u.val false = true ∧
                st0.active.getD v.val false = true
            then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) _ (Finset.mem_univ fx)]
        have hfx_row :
            (∑ v : Fin m,
              if fx.val < v.val ∧ st'.active.getD fx.val false = true ∧
                  st'.active.getD v.val false = true
              then ((st'.pair.getD fx.val []).getD v.val PairCost.zero).eval (s fx.val) (s v.val)
              else 0) =
            (∑ v : Fin m,
              if fx.val < v.val ∧ st0.active.getD fx.val false = true ∧
                  st0.active.getD v.val false = true
              then ((st0.pair.getD fx.val []).getD v.val PairCost.zero).eval (s fx.val) (s v.val)
              else 0) + delta.eval (s x) (s z) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fz),
            ← Finset.add_sum_erase (f := fun v : Fin m =>
              if fx.val < v.val ∧ st0.active.getD fx.val false = true ∧
                  st0.active.getD v.val false = true
              then ((st0.pair.getD fx.val []).getD v.val PairCost.zero).eval (s fx.val) (s v.val)
              else 0) _ (Finset.mem_univ fz)]
          have hcell :
              (if fx.val < fz.val ∧ st'.active.getD fx.val false = true ∧
                  st'.active.getD fz.val false = true
              then ((st'.pair.getD fx.val []).getD fz.val PairCost.zero).eval (s fx.val) (s fz.val)
              else 0) =
              (if fx.val < fz.val ∧ st0.active.getD fx.val false = true ∧
                  st0.active.getD fz.val false = true
              then ((st0.pair.getD fx.val []).getD fz.val PairCost.zero).eval (s fx.val) (s fz.val)
              else 0) + delta.eval (s x) (s z) := by
            have hcond : fx.val < fz.val ∧ st'.active.getD fx.val false = true ∧
                st'.active.getD fz.val false = true := ⟨hxz, hx_act', hz_act'⟩
            have hcond0 : st0.active.getD fx.val false = true ∧
                st0.active.getD fz.val false = true := ⟨hx_act', hz_act'⟩
            simp only [hcond, hcond0, and_true, ↓reduceIte]
            change ((pair'.getD x []).getD z PairCost.zero).eval (s x) (s z) =
              ((st.pair.getD x []).getD z PairCost.zero).eval (s x) (s z) + delta.eval (s x) (s z)
            rw [hpair'_get x z hx_spec.1 hz_spec.1]
            simp only [and_self, ↓reduceIte, PairCost.eval_add]
            rfl
          have hrest_v :
              (∑ v ∈ (Finset.univ : Finset (Fin m)).erase fz,
                if fx.val < v.val ∧ st'.active.getD fx.val false = true ∧
                    st'.active.getD v.val false = true
                then ((st'.pair.getD fx.val []).getD v.val PairCost.zero).eval (s fx.val) (s v.val)
                else 0) =
              ∑ v ∈ (Finset.univ : Finset (Fin m)).erase fz,
                if fx.val < v.val ∧ st0.active.getD fx.val false = true ∧
                    st0.active.getD v.val false = true
                then ((st0.pair.getD fx.val []).getD v.val PairCost.zero).eval (s fx.val) (s v.val)
                else 0 := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v.val ≠ z := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
            change (if fx.val < v.val ∧ st0.active.getD fx.val false = true ∧
                st0.active.getD v.val false = true
              then ((pair'.getD x []).getD v.val PairCost.zero).eval (s x) (s v.val) else 0) = _
            rw [hpair'_get x v.val hx_spec.1 v.isLt]
            simp only [hne, and_false, ↓reduceIte]
            rfl
          rw [hcell, hrest_v]
          omega
        have hrest_u :
            (∑ u ∈ (Finset.univ : Finset (Fin m)).erase fx, ∑ v : Fin m,
              if u.val < v.val ∧ st'.active.getD u.val false = true ∧
                  st'.active.getD v.val false = true
              then ((st'.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
              else 0) =
            ∑ u ∈ (Finset.univ : Finset (Fin m)).erase fx, ∑ v : Fin m,
              if u.val < v.val ∧ st0.active.getD u.val false = true ∧
                  st0.active.getD v.val false = true
              then ((st0.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
              else 0 := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
          have hne : u.val ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
          change (if u.val < v.val ∧ st0.active.getD u.val false = true ∧
              st0.active.getD v.val false = true
            then ((pair'.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
            else 0) = _
          rw [hpair'_get u.val v.val u.isLt v.isLt]
          have hne' : ¬(u.val = x ∧ v.val = z) := fun h => hne h.1
          simp only [hne', ↓reduceIte]
          rfl
        rw [hfx_row, hrest_u]
        omega
      omega
    have hcost_st : ∀ s : ℕ → Bool,
        stateCost m st s =
          stateCost m st0 s + evalUnary uy (s y.val) +
            (lookupPair st.pair x y.val (s x) (s y.val) +
              lookupPair st.pair z y.val (s z) (s y.val)) := fun s => by
      have hsp := stateCost_deactivate_split m st y hinv.active_len hy_spec.2.1 s
      dsimp only at hsp
      rw [hsp, hsum_two s]
    refine ⟨hact'_len, hadj'_len, hadj'_row, hinv.unary_len, hpair'_len, hpair'_row, hadj'_symm,
      hact'_count, htw', hzero', C, ?_, ?_⟩
    · intro s
      have hlb := hC_lb s
      rw [hcost_st' s]
      rw [hcost_st s] at hlb
      have hmin : delta.eval (s x) (s z) ≤
          evalUnary uy (s y.val) +
            (lookupPair st.pair x y.val (s x) (s y.val) +
              lookupPair st.pair z y.val (s z) (s y.val)) := by
        cases s x <;> cases s z <;> cases s y.val <;>
          simp [delta, PairCost.eval_eq, tFFF, tFFT, tFTF, tFTT, tTFF, tTFT, tTTF, tTTT,
            evalUnary_eq, Nat.add_assoc]
      omega
    · intro s_rem hs_len
      let s_mid := applyBackSubRule s_rem rule
      let vy := if s_rem.getD x false then (if s_rem.getD z false then bTT else bTF)
                else (if s_rem.getD z false then bFT else bFF)
      have hmid_eq : s_mid = s_rem.set y.val vy := by
        dsimp only [s_mid]; rw [applyBackSubRule_eq]
      have hmid_len : s_mid.length = m := by rw [hmid_eq]; simp [hs_len, m]
      have hbs := hC_bs s_mid hmid_len
      dsimp only at hbs
      have hmid_get : ∀ u : ℕ, s_mid.getD u false =
          if u = y.val then vy else s_rem.getD u false := fun u => by
        rw [hmid_eq, getD_set_eq s_rem y.val u vy false (hs_len.symm ▸ y.isLt)]
      refine ⟨hbs.1, ?_, ?_⟩
      · intro u hu hactu
        change (st.active.set y.val false).getD u false = true at hactu
        rw [hact'_get] at hactu
        by_cases huy : u = y.val
        · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hactu
        · simp only [huy, ↓reduceIte] at hactu
          change (st.stack.foldl applyBackSubRule s_mid).getD u false = s_rem.getD u false
          rw [hbs.2.1 u hu hactu, hmid_get u]
          simp only [huy, ↓reduceIte]
      · change P.totalDissatList (st.stack.foldl applyBackSubRule s_mid) = _
        rw [hbs.2.2, hcost_st, hcost_st']
        have hsame_st0 : stateCost m st0 (fun u => s_mid.getD u false) =
            stateCost m st0 (fun u => s_rem.getD u false) :=
          stateCost_congr_active m st0 fun u _ hau => by
            change (st.active.set y.val false).getD u false = true at hau
            rw [hact'_get] at hau
            by_cases huy : u = y.val
            · simp only [huy, ↓reduceIte, Bool.false_eq_true] at hau
            · rw [hmid_get u]; simp only [huy, ↓reduceIte]
        rw [hsame_st0, hmid_get y.val, hmid_get x, hmid_get z]
        simp only [↓reduceIte, hx_spec.2.1, hz_spec.2.1]
        have hopt :
            evalUnary uy vy +
              (lookupPair st.pair x y.val (s_rem.getD x false) vy +
                lookupPair st.pair z y.val (s_rem.getD z false) vy) =
            delta.eval (s_rem.getD x false) (s_rem.getD z false) := by
          cases hax : s_rem.getD x false <;> cases haz : s_rem.getD z false
          · simp only [vy, hax, haz, Bool.false_eq_true, ↓reduceIte, delta, PairCost.eval_eq, bFF]
            by_cases hlt : tFFT < tFFF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [vy, hax, haz, Bool.false_eq_true, ↓reduceIte, delta, PairCost.eval_eq, bFT]
            by_cases hlt : tFTT < tFTF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [vy, hax, haz, Bool.false_eq_true, ↓reduceIte, delta, PairCost.eval_eq, bTF]
            by_cases hlt : tTFT < tTFF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [vy, hax, haz, ↓reduceIte, delta, PairCost.eval_eq, bTT]
            by_cases hlt : tTTT < tTTF
            · simp only [hlt, decide_true, evalUnary_eq, ↓reduceIte]; omega
            · simp only [hlt, decide_false, evalUnary_eq, Bool.false_eq_true, ↓reduceIte]; omega
        omega

/-- **Theorem 3 (exactness, `cor:opt`, `main.tex:481-484`)**: when `P` is well-formed, every
voter has maximum in-degree at most `1`, and `P.globalUndirGraph` has treewidth at most `2`,
`solveTreewidthTwo P` outputs a valid outcome of length `P.numIssues` achieving the exact
minimum total dissatisfaction `P.optCost`. -/
theorem theorem3_opt_correct {P : Profile} (hP : P.WellFormed) (hdeg1 : P.InDegreeLe 1)
    (htw : P.globalUndirGraph.treewidth ≤ 2) :
    (solveTreewidthTwo P).length = P.numIssues ∧
    P.totalDissatList (solveTreewidthTwo P) = P.optCost := by
  have htrace : ∀ t ≤ P.numIssues, ElimInv P t ((elimStep P.numIssues)^[t] (initElimState P)) := by
    intro t ht
    induction t with
    | zero => exact initElimState_inv hP hdeg1 htw
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact elimStep_inv (by omega) (ih (by omega))
  have hfin := htrace P.numIssues le_rfl
  set stF := (elimStep P.numIssues)^[P.numIssues] (initElimState P)
  have hno_active : ∀ u < P.numIssues, stF.active.getD u false = false := by
    have h0 : stF.active.countP id = 0 := by have := hfin.active_count; omega
    have hall := List.countP_eq_zero.mp h0
    intro u hu
    have hu' : u < stF.active.length := hfin.active_len.symm ▸ hu
    rw [List.getD_eq_getElem _ _ hu']
    cases h : stF.active[u]
    · rfl
    · exfalso
      have hmem : true ∈ stF.active := h ▸ List.getElem_mem hu'
      exact hall true hmem rfl
  have hzero_cost : ∀ s : ℕ → Bool, stateCost P.numIssues stF s = 0 := by
    intro s
    unfold stateCost
    have h1 : (∑ u : Fin P.numIssues,
        if stF.active.getD u.val false then
          evalUnary (stF.unary.getD u.val (0, 0)) (s u.val) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [hno_active u.val u.isLt]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : (∑ u : Fin P.numIssues, ∑ v : Fin P.numIssues,
        if u.val < v.val ∧ stF.active.getD u.val false = true ∧
            stF.active.getD v.val false = true
        then ((stF.pair.getD u.val []).getD v.val PairCost.zero).eval (s u.val) (s v.val)
        else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [hno_active u.val u.isLt]
        simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte]
    rw [h1, h2]
  obtain ⟨C, hC_lb, hC_bs⟩ := hfin.const_cost
  have hbs := hC_bs (List.replicate P.numIssues false) (List.length_replicate)
  dsimp only at hbs
  rw [solveTreewidthTwo_eq, backSub_eq]
  refine ⟨hbs.1, le_antisymm ?_ (P.optCost_le_list _)⟩
  obtain ⟨sOpt, hsOpt⟩ := P.exists_optimal
  have hlb := hC_lb sOpt
  rw [hzero_cost, Nat.zero_add, hsOpt] at hlb
  rw [hbs.2.2, hzero_cost, Nat.zero_add]
  exact hlb

/-- **Theorem 3 (`cor:opt`, `main.tex:481-484`)**: combined polynomial-time computability and
exact optimality of `solveTreewidthTwo` on all well-formed profiles with `Δ_i ≤ 1` and
`P.globalUndirGraph.treewidth ≤ 2`. -/
theorem theorem3_cor_opt :
    ComputableInPolyTime solveTreewidthTwo encProfile (encList encBool) ∧
    ∀ {P : Profile}, P.WellFormed → P.InDegreeLe 1 → P.globalUndirGraph.treewidth ≤ 2 →
      (solveTreewidthTwo P).length = P.numIssues ∧
      P.totalDissatList (solveTreewidthTwo P) = P.optCost :=
  ⟨theorem3_opt_polyTime, fun hP hdeg1 htw => theorem3_opt_correct hP hdeg1 htw⟩

end Papers.arxiv_2202_01660
