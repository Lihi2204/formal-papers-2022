module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.IncrementGadget
public import CslibFrontier.Computability.CellProbe.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predecessor Time–Space Tradeoff Reduction (`arXiv:2206.10383`, Theorem 2 & Appendix B)

This module formalizes Theorem 2 (`thm:time_space_tradeoff`, `main.tex:138-139`) and
Appendix B (`main.tex:447-459`) of Philip Bille, Inge Li Gørtz, and Tord Stordalen,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`):

* `predReductionString` & `predReductionString_spec`: encoding any set $X \subseteq [2, u]$ of
  size $m$ into a length-$2u^2$ string over `IncAlpha` with $q = 2$, $d \le 8m$, and
  `lmco S incQ x = (Cslib.DataStructure.OrderedSet.predecessor X (x + 1)).getD 0` for all
  $x \le u$.
* `StaticCellProbeDS`: static cell-probe data structure built on `Cslib.CellProbe.{Mem,ProbeTree}`.
* `predecessor_reduction_lmco` & `predecessor_reduction_co`: Theorem 2 reductions from static
  predecessor queries to `lmco` (`S` cells, `t` probes) and `co` (`S + 1` cells, `2t + 1` probes).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.CellProbe

/-- Predecessor-reduction run list of Appendix B (`main.tex:450`): for sorted
`X = {x_0 < x_1 < ⋯ < x_{m-1}}`, produces `(x_0, x_0), (x_1, x_1 - x_0), …`. -/
def predReductionRuns (X : Finset ℕ) : List (ℕ × ℕ) :=
  let xs := X.sort (· ≤ ·)
  (List.range xs.length).map fun i =>
    let x := xs.getD i 0
    let prev := if i = 0 then 0 else xs.getD (i - 1) 0
    (x, x - prev)

/-- Predecessor-reduction gadget string of Appendix B (`main.tex:450`), padded to fixed length
`2 * u^2`. -/
def predReductionString (u : ℕ) (X : Finset ℕ) : List IncAlpha :=
  let gs := ((predReductionRuns X).map (fun p => List.replicate p.2 p.1)).flatten
  incStringPad u gs (2 * u * u - incOffset u gs gs.length)

/-- Core correctness of Appendix B's gadget string (`main.tex:452-458`):
for any `X ⊆ [2, u]`, `S = predReductionString u X` has exact length `2 * u^2`,
`paramD S incQ ≤ 8 * X.card`, and `lmco S incQ x = (OrderedSet.predecessor X (x + 1)).getD 0`
for every `x ≤ u`. -/
theorem predReductionString_spec {u : ℕ} {X : Finset ℕ} (hX : ∀ x ∈ X, 2 ≤ x ∧ x ≤ u) :
    let S := predReductionString u X
    S.length = 2 * u * u ∧
    paramD S incQ ≤ 8 * X.card ∧
    (∀ x ≤ u,
      lmco S incQ x = (Cslib.DataStructure.OrderedSet.predecessor X (x + 1)).getD 0) := by
  intro S
  set xs := X.sort (· ≤ ·)
  have hxs_len : xs.length = X.card := Finset.length_sort _
  have hxs_nd : xs.Nodup := X.sort_nodup (· ≤ ·)
  have hxs_pw : xs.Pairwise (· < ·) :=
    ((X.pairwise_sort (· ≤ ·)).and hxs_nd).imp (by intro a b ⟨hab, hne⟩; omega)
  have hxs_mono : ∀ a b (ha : a < xs.length) (hb : b < xs.length),
      a < b → xs[a]'ha < xs[b]'hb :=
    List.pairwise_iff_getElem.mp hxs_pw
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ X := fun x => Finset.mem_sort _
  let runs := predReductionRuns X
  let gs := (runs.map (fun p => List.replicate p.2 p.1)).flatten
  have hruns_fst : runs.map Prod.fst = xs := by
    apply List.ext_getElem (by simp [runs, predReductionRuns, xs])
    intro i hi _
    simp only [runs, predReductionRuns, List.getElem_map, List.getElem_range]
    have hi' : i < xs.length := by simpa [runs, predReductionRuns, xs] using hi
    change xs.getD i 0 = xs[i]'hi'
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have hruns_pos : ∀ p ∈ runs, 0 < p.2 := by
    intro p hp
    simp only [runs, predReductionRuns, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩
    dsimp only
    change 0 < xs.getD i 0 - if i = 0 then 0 else xs.getD (i - 1) 0
    have hi' : i < xs.length := hi
    have hget : xs.getD i 0 = xs[i]'hi' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte, Nat.sub_zero, hget]
      have := hX _ ((hxs_mem _).mp (List.getElem_mem hi')); omega
    · simp only [hi0, ↓reduceIte, hget]
      have hget' : xs.getD (i - 1) 0 = xs[i - 1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i - 1 < xs.length)]
      rw [hget']
      have := hxs_mono (i - 1) i (by omega) hi' (by omega)
      omega
  have hruns_range : ∀ p ∈ runs, 2 ≤ p.1 ∧ p.1 ≤ u := by
    intro p hp
    have : p.1 ∈ runs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hruns_fst, hxs_mem] at this
    exact hX p.1 this
  have hgs_len_le : gs.length ≤ u := by
    have hsum_tele : ∀ t ≤ xs.length,
        ((List.range t).map (fun i =>
          xs.getD i 0 - if i = 0 then 0 else xs.getD (i - 1) 0)).sum =
        if t = 0 then 0 else xs.getD (t - 1) 0 := by
      intro t ht
      induction t with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih (by omega)]
        cases k with
        | zero => simp
        | succ m =>
          have h1 : xs.getD m 0 = xs[m]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < xs.length)]
          have h2 : xs.getD (m + 1) 0 = xs[m + 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : m + 1 < xs.length)]
          have hlt := hxs_mono m (m + 1) (by omega) (by omega) (Nat.lt_succ_self m)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1, h2]
          omega
    have hgl : gs.length = (runs.map Prod.snd).sum := by
      simp only [gs, List.length_flatten, List.map_map]
      congr 1; ext p; simp
    rw [hgl]
    have hmap : runs.map Prod.snd =
        (List.range xs.length).map (fun i =>
          xs.getD i 0 - if i = 0 then 0 else xs.getD (i - 1) 0) := by
      simp only [runs, predReductionRuns, List.map_map]; rfl
    rw [hmap, hsum_tele xs.length le_rfl]
    split_ifs with h0
    · exact Nat.zero_le u
    · have hl : xs.length - 1 < xs.length := by omega
      have hget : xs.getD (xs.length - 1) 0 = xs[xs.length - 1]'hl := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      rw [hget]
      exact (hX _ ((hxs_mem _).mp (List.getElem_mem hl))).2
  have hgs_valid : ∀ g ∈ gs, 2 ≤ g ∧ g ≤ u := by
    intro g hg
    simp only [gs, List.mem_flatten, List.mem_map] at hg
    rcases hg with ⟨_, ⟨p, hp, rfl⟩, hmem⟩
    rw [List.eq_of_mem_replicate hmem]
    exact hruns_range p hp
  have hoff_le : incOffset u gs gs.length ≤ 2 * u * u := by
    have h1 := incOffset_le_two_mul (u := u) (fun g hg => (hgs_valid g hg).2)
    exact le_trans h1 (Nat.mul_le_mul_left (2 * u) hgs_len_le)
  have hgs_toFin : gs.toFinset = X := by
    ext g
    simp only [gs, List.mem_toFinset, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hmem⟩
      rw [List.eq_of_mem_replicate hmem]
      have : p.1 ∈ runs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rwa [hruns_fst, hxs_mem] at this
    · intro hgX
      have hg_fst : g ∈ runs.map Prod.fst := by rw [hruns_fst, hxs_mem]; exact hgX
      rcases List.mem_map.mp hg_fst with ⟨p, hp, rfl⟩
      exact ⟨List.replicate p.2 p.1, ⟨p, hp, rfl⟩,
        List.mem_replicate.mpr ⟨Nat.ne_of_gt (hruns_pos p hp), rfl⟩⟩
  obtain ⟨hdelta, _, hupp, _⟩ :=
    incStringPad_delta_and_paramD hgs_valid (2 * u * u - incOffset u gs gs.length)
  have hgs_count_at : ∀ i (hi : i < xs.length),
      gs.count (xs[i]'hi) = xs[i]'hi - if i = 0 then 0 else xs.getD (i - 1) 0 := by
    intro i hi
    have hgen : ∀ (L : List (ℕ × ℕ)) (p : ℕ × ℕ),
        (L.map Prod.fst).Nodup → p ∈ L →
        ((L.map (fun q => List.replicate q.2 q.1)).flatten).count p.1 = p.2 := by
      intro L p hnd hpL
      induction L with
      | nil => cases hpL
      | cons a t ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_replicate]
        rcases List.mem_cons.mp hpL with rfl | hpt
        · have hrest0 : ((t.map (fun q => List.replicate q.2 q.1)).flatten).count p.1 = 0 := by
            rw [List.count_eq_zero]
            simp only [List.mem_flatten, List.mem_map, not_exists, not_and]
            rintro _ ⟨q, hq, rfl⟩ hm
            exact hnd.1 (List.mem_map.mpr ⟨q, hq, (List.eq_of_mem_replicate hm).symm⟩)
          simp [hrest0]
        · have hne : a.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨p, hpt, rfl⟩)
          simp only [beq_iff_eq, hne, ↓reduceIte, zero_add]
          exact ih hnd.2 hpt
    have hget : xs.getD i 0 = xs[i]'hi := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    let p : ℕ × ℕ := (xs[i]'hi, xs[i]'hi - if i = 0 then 0 else xs.getD (i - 1) 0)
    have hp_mem : p ∈ runs := by
      simp only [runs, predReductionRuns, List.mem_map, List.mem_range]
      refine ⟨i, hi, ?_⟩
      change (xs.getD i 0, xs.getD i 0 - if i = 0 then 0 else xs.getD (i - 1) 0) = p
      rw [hget]
    exact hgen runs p (by rw [hruns_fst]; exact hxs_nd) hp_mem
  have hgs_count_zero : ∀ e, e ∉ X → gs.count e = 0 := by
    intro e he
    rw [List.count_eq_zero]
    intro hmem
    exact he (hgs_toFin ▸ List.mem_toFinset.mpr hmem)
  refine ⟨?_, ?_, ?_⟩
  · change (incStringPad u gs (2 * u * u - incOffset u gs gs.length)).length = 2 * u * u
    rw [incStringPad_length (fun g hg => (hgs_valid g hg).1)]; omega
  · cases hX0 : X.card with
    | zero =>
      have hXemp : X = ∅ := Finset.card_eq_zero.mp hX0
      have hgs0 : gs = [] := by
        rw [← List.toFinset_eq_empty_iff, hgs_toFin, hXemp]
      have hnum0 : numMinimal S incQ = 0 := by
        rw [numMinimal_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_minimalSet] at hp
        change IsMinimal (incStringPad u gs _) incQ p.1 p.2 at hp
        rw [isMinimal_incStringPad_iff (fun g hg => (hgs_valid g hg).1)] at hp
        rcases hp with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> simp [hgs0] at hk
      have hZ0 : nonzeroSet S incQ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases mem_nonzeroSet.mp hw with ⟨hw2, _, hne⟩
        rw [delta_eq_sum_minimal S hw2, hnum0] at hne
        simp at hne
      simp [paramD_eq_card, hZ0]
    | succ m =>
      change paramD (incStringPad u gs (2 * u * u - incOffset u gs gs.length)) incQ ≤ 8 * (m + 1)
      rw [hgs_toFin, hX0] at hupp
      omega
  · intro x hx
    have hsum_int : (lmco S incQ x : ℤ) = ∑ w ∈ X.filter (· ≤ x), (gs.count w : ℤ) := by
      rw [lmco_eq_sum_delta S (by rw [incQ_card]) x]
      trans (∑ w ∈ Finset.Icc 2 x, (gs.count w : ℤ))
      · exact Finset.sum_congr rfl fun w hw =>
          hdelta w (mem_Icc.mp hw).1 (le_trans (mem_Icc.mp hw).2 hx)
      symm
      refine Finset.sum_subset ?_ ?_
      · intro w hw
        rw [mem_filter] at hw
        rw [mem_Icc]
        exact ⟨(hX w hw.1).1, hw.2⟩
      · intro w hw hnot
        rw [mem_Icc] at hw
        have hnotX : w ∉ X := fun h => hnot (mem_filter.mpr ⟨h, hw.2⟩)
        simp [hgs_count_zero w hnotX]
    cases hp : Cslib.DataStructure.OrderedSet.predecessor X (x + 1) with
    | none =>
      have hall := Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff.mp hp
      have hemp : X.filter (· ≤ x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have := hall w (mem_filter.mp hw).1
        have := (mem_filter.mp hw).2
        omega
      rw [hemp, Finset.sum_empty] at hsum_int
      exact Int.ofNat.inj hsum_int
    | some z =>
      obtain ⟨hzX, hzx, hzmax⟩ := Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff.mp hp
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem z).mpr hzX)
      have hsum_range : ∑ w ∈ X.filter (· ≤ x), (gs.count w : ℤ) =
          ∑ i ∈ Finset.range (idx + 1), (gs.count (xs.getD i 0) : ℤ) := by
        symm
        refine Finset.sum_bij (fun i _ => xs.getD i 0) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi
          rw [mem_range] at hi
          have hi' : i < xs.length := by omega
          have hget : xs.getD i 0 = xs[i]'hi' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          rw [hget, mem_filter]
          refine ⟨(hxs_mem _).mp (List.getElem_mem hi'), ?_⟩
          rcases eq_or_lt_of_le (by omega : i ≤ idx) with rfl | hlt
          · omega
          · have := hxs_mono i idx hi' hidx hlt; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [mem_range] at hi₁ hi₂
          have hi₁' : i₁ < xs.length := by omega
          have hi₂' : i₂ < xs.length := by omega
          have hg1 : xs.getD i₁ 0 = xs[i₁]'hi₁' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁']
          have hg2 : xs.getD i₂ 0 = xs[i₂]'hi₂' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂']
          rw [hg1, hg2] at heq
          exact (List.Nodup.getElem_inj_iff hxs_nd).mp heq
        · intro w hw
          rw [mem_filter] at hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem w).mpr hw.1)
          have hle_z : xs[j]'hj ≤ xs[idx]'hidx := hzmax _ hw.1 (by omega)
          have hj_le : j ≤ idx := by
            by_contra hgt
            have := hxs_mono idx j hidx hj (by omega); omega
          refine ⟨j, mem_range.mpr (by omega), ?_⟩
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have htele : ∀ t (ht : t < xs.length),
          (∑ i ∈ Finset.range (t + 1), (gs.count (xs.getD i 0) : ℤ)) = (xs[t]'ht : ℤ) := by
        intro t
        induction t with
        | zero =>
          intro ht
          rw [Nat.zero_add, Finset.sum_range_one]
          have hget : xs.getD 0 0 = xs[0]'ht := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
          rw [hget, hgs_count_at 0 ht]
          simp only [↓reduceIte, Nat.sub_zero]
        | succ m ih =>
          intro ht
          rw [Finset.sum_range_succ, ih (by omega)]
          have hget : xs.getD (m + 1) 0 = xs[m + 1]'ht := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
          have hgetm : xs.getD m 0 = xs[m]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < xs.length)]
          rw [hget, hgs_count_at (m + 1) ht]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hgetm]
          have hlt := hxs_mono m (m + 1) (by omega) ht (Nat.lt_succ_self m)
          have hcast : ((xs[m + 1]'ht - xs[m]'(by omega) : ℕ) : ℤ) =
              (xs[m + 1]'ht : ℤ) - (xs[m]'(by omega) : ℤ) := by omega
          rw [hcast]; ring
      rw [hsum_range, htele idx hidx] at hsum_int
      exact Int.ofNat.inj hsum_int

/-- A static cell-probe data structure (`Cslib.CellProbe`) over input family `Inst`, query type
`Query`, and answer type `Ans`, using `cells` cells of `wordBits`-bit words and worst-case
`queryProbes` adaptive cell probes per query. -/
structure StaticCellProbeDS (Inst Query : Type*) (Ans : Type) (cells wordBits queryProbes : ℕ)
    where
  /-- Preprocessing maps each instance to a memory state of `cells` `wordBits`-bit words. -/
  table : Inst → Mem cells wordBits
  /-- Each query is answered by a deterministic adaptive cell-probe decision tree. -/
  query : Query → ProbeTree cells wordBits Ans
  /-- Worst-case probe depth bound. -/
  depth_le : ∀ q, (query q).depth ≤ queryProbes

/-- Answer produced by a static cell-probe data structure `ds` on instance `I` and query `q`. -/
def StaticCellProbeDS.answer {Inst Query : Type*} {Ans : Type} {cells wordBits queryProbes : ℕ}
    (ds : StaticCellProbeDS Inst Query Ans cells wordBits queryProbes) (I : Inst) (q : Query) :
    Ans :=
  (ds.query q).eval (ds.table I)

theorem StaticCellProbeDS.answer_eq {Inst Query : Type*} {Ans : Type}
    {cells wordBits queryProbes : ℕ}
    (ds : StaticCellProbeDS Inst Query Ans cells wordBits queryProbes) (I : Inst) (q : Query) :
    ds.answer I q = (ds.query q).eval (ds.table I) := by rfl

/-- Convert an arbitrary `ProbeTree S w α` (possibly issuing writes) into an equivalent read-only
`ProbeTree (S + 1) w α` of no greater depth by caching writes locally. -/
private def toReadOnlyTree {S w : ℕ} {α : Type} (cache : Fin S → Option (Fin (2 ^ w))) :
    ProbeTree S w α → ProbeTree (S + 1) w α
  | .pure a => .pure a
  | .liftBind (.read i) k =>
    match cache i with
    | some v => toReadOnlyTree cache (k v)
    | none => .liftBind (.read ⟨i.val, by omega⟩) (fun v => toReadOnlyTree cache (k v))
  | .liftBind (.write i v) k =>
    toReadOnlyTree (Function.update cache i (some v)) (k PUnit.unit)

private theorem toReadOnlyTree_depth_le {S w : ℕ} {α : Type}
    (cache : Fin S → Option (Fin (2 ^ w))) (tr : ProbeTree S w α) :
    (toReadOnlyTree cache tr).depth ≤ tr.depth := by
  induction tr generalizing cache with
  | pure a => simp [toReadOnlyTree, ProbeTree.depth]
  | liftBind op k ih =>
    cases op with
    | read i =>
      simp only [toReadOnlyTree, ProbeTree.depth]
      cases hci : cache i with
      | some v =>
        exact le_trans (ih v cache)
          (le_trans (Finset.le_sup (f := fun r => ProbeTree.depth (k r)) (mem_univ v))
            (Nat.le_succ _))
      | none =>
        simp only [ProbeTree.depth]
        exact Nat.succ_le_succ (Finset.sup_le fun v _ =>
          le_trans (ih v cache)
            (Finset.le_sup (f := fun r => ProbeTree.depth (k r)) (mem_univ v)))
    | write i v =>
      simp only [toReadOnlyTree, ProbeTree.depth]
      exact le_trans (ih PUnit.unit _) (Nat.le_succ _)

private theorem toReadOnlyTree_run {S w : ℕ} {α : Type}
    (cache : Fin S → Option (Fin (2 ^ w))) (tr : ProbeTree S w α)
    (mBase : Mem (S + 1) w) (mSim : Mem S w)
    (hagree : ∀ i : Fin S, match cache i with
      | some v => mSim i = v
      | none => mSim i = mBase ⟨i.val, by omega⟩) :
    (toReadOnlyTree cache tr).run mBase = (tr.eval mSim, mBase) := by
  induction tr generalizing cache mSim with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | read i =>
      simp only [toReadOnlyTree, ProbeTree.eval, ProbeTree.run]
      have hi := hagree i
      cases hci : cache i with
      | some v =>
        rw [hci] at hi; rw [hi]
        exact ih v cache mSim hagree
      | none =>
        rw [hci] at hi
        simp only [ProbeTree.run]
        rw [hi]
        exact ih (mBase ⟨i.val, by omega⟩) cache mSim hagree
    | write i v =>
      simp only [toReadOnlyTree, ProbeTree.eval, ProbeTree.run]
      refine ih PUnit.unit (Function.update cache i (some v)) (Function.update mSim i v) ?_
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji]; exact hagree j

/-- **Theorem 2 (`lmco` version)** (`thm:time_space_tradeoff`, `main.tex:138-139,447-459`):
Any static cell-probe data structure solving `lmco` on length-`2u²` strings with `q = 2` and
`d ≤ 8m` in `S` cells of `w`-bit words and `t` worst-case probes yields a static cell-probe
data structure for `Cslib.DataStructure.OrderedSet.predecessor` on subsets `X ⊆ [2, u]` of size
`≤ m` in `S` cells of `w`-bit words and `t` probes. -/
theorem predecessor_reduction_lmco {u m S w t : ℕ}
    (ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
      paramD str incQ ≤ 8 * m } ℕ ℕ S w t)
    (hcorrect : ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = lmco str.1 incQ q) :
    ∃ pds : StaticCellProbeDS
        { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ) S w t,
      ∀ X, ∀ x ≤ u,
        pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) := by
  let encodeX : { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } →
      { str : List IncAlpha // str.length = 2 * u * u ∧ paramD str incQ ≤ 8 * m } :=
    fun X =>
      have hsp := predReductionString_spec (u := u) X.2.2
      ⟨predReductionString u X.1, hsp.1, le_trans hsp.2.1 (by have := X.2.1; omega)⟩
  let qTree : ℕ → ProbeTree S w (Option ℕ) := fun x =>
    (fun r => if r = 0 then none else some r) <$> (ds.query x)
  have hdepth : ∀ x, (qTree x).depth ≤ t := fun x => by
    simp only [qTree, ProbeTree.depth_map]
    exact ds.depth_le x
  refine ⟨⟨fun X => ds.table (encodeX X), qTree, hdepth⟩, ?_⟩
  intro X x hx
  have hsp := predReductionString_spec (u := u) X.2.2
  have hx_le : x ≤ 2 * u * u := by
    by_cases hu0 : u = 0
    · subst hu0; omega
    · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
      have : u ≤ 2 * u * u := by nlinarith
      omega
  have hans := hcorrect (encodeX X) x hx_le
  simp only [StaticCellProbeDS.answer, qTree, ProbeTree.eval, ProbeTree.run_map]
  change (if ds.answer (encodeX X) x = 0 then none else some (ds.answer (encodeX X) x)) = _
  rw [hans]
  change (if lmco (predReductionString u X.1) incQ x = 0 then none else
    some (lmco (predReductionString u X.1) incQ x)) = _
  rw [hsp.2.2 x hx]
  cases hp : Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) with
  | none => rfl
  | some z =>
    have hz := (Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff.mp hp).1
    have hz2 := (X.2.2 z hz).1
    simp [show z ≠ 0 by omega]

/-- **Theorem 2 (`co` version)** (`thm:time_space_tradeoff`, `main.tex:138-139,299-304,447-459`):
Any static cell-probe data structure solving `co` on length-`2u²` strings with `q = 2` and
`d ≤ 8m` in `S` cells of `w`-bit words (`2u² + 1 < 2^w`) and `t` worst-case probes yields a
static cell-probe data structure for `Cslib.DataStructure.OrderedSet.predecessor` on subsets
`X ⊆ [2, u]` of size `≤ m` in `S + 1` cells of `w`-bit words and `2 * t + 1` probes. -/
theorem predecessor_reduction_co {u m S w t : ℕ}
    (hw : 2 * u * u + 1 < 2 ^ w)
    (ds : StaticCellProbeDS { str : List IncAlpha // str.length = 2 * u * u ∧
      paramD str incQ ≤ 8 * m } ℕ ℕ S w t)
    (hcorrect : ∀ str, ∀ q ≤ 2 * u * u, ds.answer str q = co str.1 incQ q) :
    ∃ pds : StaticCellProbeDS
        { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ)
        (S + 1) w (2 * t + 1),
      ∀ X, ∀ x ≤ u,
        pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) := by
  let encodeX : { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } →
      { str : List IncAlpha // str.length = 2 * u * u ∧ paramD str incQ ≤ 8 * m } :=
    fun X =>
      have hsp := predReductionString_spec (u := u) X.2.2
      ⟨predReductionString u X.1, hsp.1, le_trans hsp.2.1 (by have := X.2.1; omega)⟩
  have hr1_lt : ∀ X : { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u },
      firstRightEndpoint (encodeX X).1 incQ < 2 ^ w := by
    intro X
    have hsp := predReductionString_spec (u := u) X.2.2
    by_cases hnum : 0 < numMinimal (encodeX X).1 incQ
    · rw [firstRightEndpoint_eq]
      have hle := (isMinimal_minLeft_minRight _ _ hnum).isCoOccurrence.right_le_length
      have hlen : (encodeX X).1.length = 2 * u * u := hsp.1
      omega
    · rw [firstRightEndpoint_eq, minRight_of_ge _ _ (by omega)]
      have hlen : (encodeX X).1.length = 2 * u * u := hsp.1
      omega
  let tableX : { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } → Mem (S + 1) w :=
    fun X i =>
      if hi : i.val < S then ds.table (encodeX X) ⟨i.val, hi⟩
      else ⟨firstRightEndpoint (encodeX X).1 incQ, hr1_lt X⟩
  let qTree : ℕ → ProbeTree (S + 1) w (Option ℕ) := fun x =>
    if x = 0 then pure none
    else
      ProbeTree.read ⟨S, Nat.lt_succ_self S⟩ >>= fun r1Val =>
        toReadOnlyTree (fun _ => none) (ds.query x) >>= fun cx =>
          (fun (cxm1 : ℕ) =>
            let ans : ℤ := (cx : ℤ) - (cxm1 : ℤ) + if r1Val.val < x then 1 else 0
            if ans.toNat = 0 then none else some ans.toNat) <$>
            toReadOnlyTree (fun _ => none) (ds.query (x - 1))
  have hdepth : ∀ x, (qTree x).depth ≤ 2 * t + 1 := by
    intro x
    simp only [qTree]
    split_ifs
    · simp [ProbeTree.depth_pure]
    · refine le_trans (ProbeTree.depth_bind_le _ _ (d := t + t) fun _ => ?_) ?_
      · refine le_trans (ProbeTree.depth_bind_le _ _ (d := t) fun _ => ?_) ?_
        · rw [ProbeTree.depth_map]
          exact le_trans (toReadOnlyTree_depth_le _ _) (ds.depth_le (x - 1))
        · have h3 := le_trans (toReadOnlyTree_depth_le (fun _ => none) (ds.query x)) (ds.depth_le x)
          omega
      · rw [ProbeTree.depth_read]
        omega
  refine ⟨⟨tableX, qTree, hdepth⟩, ?_⟩
  intro X x hx
  have hsp := predReductionString_spec (u := u) X.2.2
  simp only [StaticCellProbeDS.answer, qTree]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceIte, ProbeTree.eval_pure]
    symm
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
    intro y hy
    have := (X.2.2 y hy).1; omega
  · simp only [hx0, ↓reduceIte]
    have hagree : ∀ i : Fin S, match (fun _ : Fin S => (none : Option (Fin (2 ^ w)))) i with
        | some v => ds.table (encodeX X) i = v
        | none => ds.table (encodeX X) i = tableX X ⟨i.val, by omega⟩ := fun i => by
      simp [tableX, i.isLt]
    have hrun_x :=
      toReadOnlyTree_run (fun _ => none) (ds.query x) (tableX X) (ds.table (encodeX X)) hagree
    have hrun_xm1 :=
      toReadOnlyTree_run (fun _ => none) (ds.query (x - 1)) (tableX X) (ds.table (encodeX X)) hagree
    have hr1_read : tableX X ⟨S, Nat.lt_succ_self S⟩ =
        ⟨firstRightEndpoint (encodeX X).1 incQ, hr1_lt X⟩ := by
      simp [tableX]
    simp only [ProbeTree.eval, ProbeTree.run_bind, ProbeTree.run_read, ProbeTree.run_map,
      hr1_read, hrun_x, hrun_xm1]
    change (if ((ds.answer (encodeX X) x : ℤ) - (ds.answer (encodeX X) (x - 1) : ℤ) +
        if firstRightEndpoint (encodeX X).1 incQ < x then 1 else 0).toNat = 0 then none
      else some ((ds.answer (encodeX X) x : ℤ) - (ds.answer (encodeX X) (x - 1) : ℤ) +
        if firstRightEndpoint (encodeX X).1 incQ < x then 1 else 0).toNat) = _
    have hx_le : x ≤ 2 * u * u := by
      have hu1 : 1 ≤ u := by omega
      have : u ≤ 2 * u * u := by nlinarith
      omega
    rw [hcorrect (encodeX X) x hx_le, hcorrect (encodeX X) (x - 1) (by omega)]
    have hlm_id := lmco_eq_co_sub_add_indicator (w := x) (encodeX X).1 (by rw [incQ_card])
      (by omega : 1 ≤ x) (by rw [hsp.1]; exact hx_le)
    rw [← hlm_id, Int.toNat_natCast]
    change (if lmco (predReductionString u X.1) incQ x = 0 then none
      else some (lmco (predReductionString u X.1) incQ x)) = _
    rw [hsp.2.2 x hx]
    cases hp : Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1) with
    | none => rfl
    | some z =>
      have hz := (Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff.mp hp).1
      have hz2 := (X.2.2 z hz).1
      simp [show z ≠ 0 by omega]

end Papers.arxiv_2206_10383
