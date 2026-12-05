module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.EMIndepSet

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Cycle Ranking Core: Specification, RAM Base Case, Contraction Algebra, and Stack Frames

This module supplies the mathematical core and small-instance external-memory primitives for
deterministic `O(sort(L))`-I/O cycle ranking (`EMCycleRank.lean`):
- `IsCycleRanking succ w orig cid rank clen`: exact cycle-ID, modular prefix-weight rank, and
  cycle-weight invariant on any permutation `succ : Fin L ≃ Fin L`.
- `rankSmallPerm` & `emCycleRankBase` (`emCycleRankBase_run`): solves `L ≤ B` in `≤ 2` I/Os inside
  a single RAM frame.
- `ContractData` & `liftCycleRanking`: pure combinatorics of contracting an independent set `inI`,
  retiring collapsed 2-cycles, and lifting a cycle ranking of the `L' ≤ 3L/4` survivor permutation
  back to `succ`.
- `emWriteFrameHdr` & `emReadFrameHdr`: `2`-I/O disk-stack frame header read/write for `O(1)`
  control registers across geometric contraction rounds.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Cycle ranking specification and canonical disk array -/

/-- Canonical `L`-element disk array storing `(x, cid x, rank x, clen x)` for `x : Fin L`. -/
@[expose]
def cycleRankArray (W L : ℕ) [NeZero W] (cid rank clen : Fin L → ℕ) : List (EMElem W) :=
  (List.finRange L).map fun x => mkElem W x.val (cid x) (rank x) (clen x)

theorem cycleRankArray_length (W L : ℕ) [NeZero W] (cid rank clen : Fin L → ℕ) :
    (cycleRankArray W L cid rank clen).length = L := by
  simp [cycleRankArray]

theorem cycleRankArray_eq_map (W L : ℕ) [NeZero W] (cid rank clen : Fin L → ℕ) :
    cycleRankArray W L cid rank clen =
      (List.finRange L).map fun x => mkElem W x.val (cid x) (rank x) (clen x) := rfl

/-- Exact cycle-ranking invariant for a weighted permutation `(succ, w, orig)` on `Fin L`. -/
structure IsCycleRanking {L : ℕ} (succ : Fin L ≃ Fin L) (w orig cid rank clen : Fin L → ℕ) :
    Prop where
  cid_succ : ∀ x, cid (succ x) = cid x
  clen_succ : ∀ x, clen (succ x) = clen x
  clen_pos : ∀ x, 0 < clen x
  rank_lt : ∀ x, rank x < clen x
  rank_succ : ∀ x, rank (succ x) = (rank x + w x) % clen x
  cid_eq_iff : ∀ x y, cid x = cid y ↔ ∃ k : ℕ, (succ^[k]) x = y
  clen_eq_sum : ∀ x, clen x = (Finset.univ.filter fun y => cid y = cid x).sum w
  cid_mem : ∀ x, ∃ z : Fin L, cid x = orig z

theorem IsCycleRanking.cid_iterate {L : ℕ} {succ : Fin L ≃ Fin L} {w orig cid rank clen : Fin L → ℕ}
    (h : IsCycleRanking succ w orig cid rank clen) (x : Fin L) (k : ℕ) :
    cid ((succ^[k]) x) = cid x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.cid_succ, ih]

theorem IsCycleRanking.clen_iterate {L : ℕ} {succ : Fin L ≃ Fin L}
    {w orig cid rank clen : Fin L → ℕ}
    (h : IsCycleRanking succ w orig cid rank clen) (x : Fin L) (k : ℕ) :
    clen ((succ^[k]) x) = clen x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.clen_succ, ih]

theorem IsCycleRanking.clen_le_univ {L : ℕ} {succ : Fin L ≃ Fin L}
    {w orig cid rank clen : Fin L → ℕ}
    (h : IsCycleRanking succ w orig cid rank clen) (x : Fin L) :
    clen x ≤ Finset.univ.sum w := by
  rw [h.clen_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem IsCycleRanking.rank_iterate_unit {L : ℕ} {succ : Fin L ≃ Fin L}
    {orig cid rank clen : Fin L → ℕ}
    (h : IsCycleRanking succ (fun _ => 1) orig cid rank clen) (x : Fin L) (k : ℕ) :
    rank ((succ^[k]) x) = (rank x + k) % clen x := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (h.rank_lt x)]
  | succ k ih =>
      rw [Function.iterate_succ_apply', h.rank_succ, h.clen_iterate, ih,
        Nat.mod_add_mod, Nat.add_assoc]

/-! ### Orbit lemmas for finite bijections on `Fin L` -/

/-- Every element of a finite bijection returns to itself in `1 ≤ k ≤ L` steps. -/
theorem exists_pos_iterate_eq_self {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) :
    ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ (succ^[k]) x = x := by
  have hnotinj : ¬ Function.Injective (fun i : Fin (L + 1) => (succ^[i.val]) x) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hne.symm (by omega)
  refine ⟨b.val - a.val, by omega, by omega, ?_⟩
  have hadd : a.val + (b.val - a.val) = b.val := by omega
  have heq : (succ^[a.val]) ((succ^[b.val - a.val]) x) = (succ^[a.val]) x := by
    rw [← Function.iterate_add_apply, hadd, ← hab]
  exact (succ.injective.iterate a.val) heq

/-- Orbit equivalence is symmetric on any finite bijection. -/
theorem orbit_symm {L : ℕ} (succ : Fin L ≃ Fin L) {x y : Fin L}
    (h : ∃ k : ℕ, (succ^[k]) x = y) : ∃ k : ℕ, (succ^[k]) y = x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨p, hp, _, hper⟩ := exists_pos_iterate_eq_self succ x
  have hmul : ∀ m : ℕ, (succ^[m * p]) x = x := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  refine ⟨(k + 1) * p - k, ?_⟩
  have hle : k ≤ (k + 1) * p := by nlinarith
  rw [← Function.iterate_add_apply, show (k + 1) * p - k + k = (k + 1) * p by omega, hmul]

/-- The minimal positive period `cyclePeriod succ x` of `x` under `succ`. -/
def cyclePeriod {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) : ℕ :=
  Nat.find (exists_pos_iterate_eq_self succ x)

theorem cyclePeriod_pos {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) :
    0 < cyclePeriod succ x :=
  (Nat.find_spec (exists_pos_iterate_eq_self succ x)).1

theorem cyclePeriod_le {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) :
    cyclePeriod succ x ≤ L :=
  (Nat.find_spec (exists_pos_iterate_eq_self succ x)).2.1

theorem iterate_cyclePeriod {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) :
    (succ^[cyclePeriod succ x]) x = x :=
  (Nat.find_spec (exists_pos_iterate_eq_self succ x)).2.2

theorem cyclePeriod_min {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) {k : ℕ}
    (hk0 : 0 < k) (hk : (succ^[k]) x = x) : cyclePeriod succ x ≤ k := by
  by_contra hlt
  have hle : k ≤ L := (Nat.lt_of_not_ge hlt).le.trans (cyclePeriod_le succ x)
  exact Nat.find_min (exists_pos_iterate_eq_self succ x) (Nat.lt_of_not_ge hlt) ⟨hk0, hle, hk⟩

theorem iterate_inj_lt_cyclePeriod {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) {i j : ℕ}
    (hi : i < cyclePeriod succ x) (hj : j < cyclePeriod succ x)
    (heq : (succ^[i]) x = (succ^[j]) x) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hsub : (succ^[j - i]) x = x := by
      have : (succ^[i]) ((succ^[j - i]) x) = (succ^[i]) x := by
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, ← heq]
      exact (succ.injective.iterate i) this
    have := cyclePeriod_min succ x (by omega) hsub
    omega

theorem iterate_mod_cyclePeriod {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) (k : ℕ) :
    (succ^[k]) x = (succ^[k % cyclePeriod succ x]) x := by
  set p := cyclePeriod succ x
  have hmul : ∀ q : ℕ, (succ^[q * p]) x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, iterate_cyclePeriod, ih]
  conv_lhs => rw [← Nat.div_add_mod k p]
  rw [Nat.add_comm, Function.iterate_add_apply, Nat.mul_comm, hmul]

private theorem orbit_eq_image_range {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L)
    [DecidablePred fun y : Fin L => ∃ k : ℕ, (succ^[k]) x = y] :
    (Finset.univ.filter fun y => ∃ k : ℕ, (succ^[k]) x = y) =
      (Finset.range (cyclePeriod succ x)).image (fun k => (succ^[k]) x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % cyclePeriod succ x, Nat.mod_lt _ (cyclePeriod_pos succ x),
      (iterate_mod_cyclePeriod succ x k).symm⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

/-! ### RAM base case (`rankSmallPerm`, `emCycleRankBase`) for `L ≤ B` -/

/-- Walk `fuel` steps along `nxt` from `cur`, collecting the minimum visited index. -/
@[expose]
def smallOrbitMin (nxt : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, best => best
  | fuel + 1, cur, best => smallOrbitMin nxt fuel (nxt cur) (min best cur)

/-- Walk `fuel` steps along `nxt` from `cur` until hitting `start`, returning `(clen, rank)`
for target `target` (accumulating `wAt`, capturing `rank` when `cur = target`). -/
@[expose]
def smallOrbitWalk (nxt wAt : ℕ → ℕ) (start target : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool → ℕ × ℕ
  | 0, _, acc, rk, _ => (acc, rk)
  | fuel + 1, cur, acc, rk, found =>
      let rk' := if !found && cur = target then acc else rk
      let found' := found || decide (cur = target)
      let acc' := acc + wAt cur
      let nx := nxt cur
      if nx = start then (acc', rk')
      else smallOrbitWalk nxt wAt start target fuel nx acc' rk' found'

/-- Pure RAM cycle-ranking function on a single disk block `blk` holding `permArray W L succ w orig`
(`L ≤ B`). Outputs `L` elements `(i, cid, rank, clen)`. -/
@[expose]
def rankSmallPerm {W : ℕ} [NeZero W] (blk : List (EMElem W)) : List (EMElem W) :=
  let L := blk.length
  let nxt (i : ℕ) : ℕ := match blk[i]? with | some e => e.f1.val | none => 0
  let wAt (i : ℕ) : ℕ := match blk[i]? with | some e => e.f2.val | none => 0
  let origAt (i : ℕ) : ℕ := match blk[i]? with | some e => e.f3.val | none => 0
  (List.range L).map fun i =>
    let m := smallOrbitMin nxt L i i
    let (clen, rk) := smallOrbitWalk nxt wAt m i L m 0 0 false
    mkElem W i (origAt m) rk clen

theorem rankSmallPerm_length {W : ℕ} [NeZero W] (blk : List (EMElem W)) :
    (rankSmallPerm blk).length = blk.length := by
  simp [rankSmallPerm]

private theorem smallOrbitMin_eq_fold {L : ℕ} (succ : Fin L ≃ Fin L) (nxt : ℕ → ℕ)
    (hnxt : ∀ i : Fin L, nxt i.val = (succ i).val) :
    ∀ (fuel : ℕ) (cur : Fin L) (best : ℕ),
      smallOrbitMin nxt fuel cur.val best =
        ((List.range fuel).map fun k => ((succ^[k]) cur).val).foldl min best := by
  intro fuel
  induction fuel with
  | zero => intro cur best; simp [smallOrbitMin]
  | succ fuel ih =>
      intro cur best
      simp only [smallOrbitMin, hnxt cur, ih (succ cur) (min best cur.val)]
      rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
      congr 1

private theorem foldl_min_le_mem (l : List ℕ) (init : ℕ) :
    l.foldl min init ≤ init ∧ ∀ a ∈ l, l.foldl min init ≤ a := by
  induction l generalizing init with
  | nil => simp
  | cons x tl ih =>
      simp only [List.foldl_cons, List.mem_cons]
      have ⟨h1, h2⟩ := ih (min init x)
      refine ⟨h1.trans (Nat.min_le_left _ _), ?_⟩
      rintro a (rfl | ha)
      · exact h1.trans (Nat.min_le_right _ _)
      · exact h2 a ha

private theorem foldl_min_mem (l : List ℕ) (init : ℕ) :
    l.foldl min init = init ∨ l.foldl min init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x tl ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rcases ih (min init x) with heq | hmem
      · rw [heq]; by_cases h : init ≤ x
        · exact Or.inl (Nat.min_eq_left h)
        · exact Or.inr (Or.inl (Nat.min_eq_right (by omega)))
      · exact Or.inr (Or.inr hmem)

/-- Canonical minimum-index representative of `x`'s orbit under `succ`. -/
def orbitRep {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) : Fin L :=
  let m := ((List.range L).map fun k => ((succ^[k]) x).val).foldl min x.val
  have hm_le : m ≤ x.val := (foldl_min_le_mem _ _).1
  ⟨m, lt_of_le_of_lt hm_le x.isLt⟩

theorem orbitRep_in_orbit {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) :
    ∃ k : ℕ, (succ^[k]) x = orbitRep succ x := by
  rcases foldl_min_mem ((List.range L).map fun k => ((succ^[k]) x).val) x.val with heq | hmem
  · exact ⟨0, Fin.ext heq.symm⟩
  · simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact ⟨k, Fin.ext hk⟩

theorem orbitRep_le_orbit {L : ℕ} (succ : Fin L ≃ Fin L) (x : Fin L) (k : ℕ) :
    (orbitRep succ x).val ≤ ((succ^[k]) x).val := by
  rw [iterate_mod_cyclePeriod succ x k]
  have hlt : k % cyclePeriod succ x < L :=
    lt_of_lt_of_le (Nat.mod_lt _ (cyclePeriod_pos succ x)) (cyclePeriod_le succ x)
  exact (foldl_min_le_mem _ _).2 _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, rfl⟩)

theorem orbitRep_eq_of_orbit {L : ℕ} (succ : Fin L ≃ Fin L) {x y : Fin L}
    (h : ∃ k : ℕ, (succ^[k]) x = y) : orbitRep succ x = orbitRep succ y := by
  apply Fin.ext
  have h1 : (orbitRep succ x).val ≤ (orbitRep succ y).val := by
    obtain ⟨k1, rfl⟩ := h
    obtain ⟨k2, hk2⟩ := orbitRep_in_orbit succ ((succ^[k1]) x)
    rw [← hk2, ← Function.iterate_add_apply]
    exact orbitRep_le_orbit succ x (k2 + k1)
  have h2 : (orbitRep succ y).val ≤ (orbitRep succ x).val := by
    obtain ⟨k1, hk1⟩ := orbit_symm succ h
    obtain ⟨k2, hk2⟩ := orbitRep_in_orbit succ x
    rw [← hk2, ← hk1, ← Function.iterate_add_apply]
    exact orbitRep_le_orbit succ y (k2 + k1)
  omega

theorem orbitRep_eq_iff {L : ℕ} (succ : Fin L ≃ Fin L) (x y : Fin L) :
    orbitRep succ x = orbitRep succ y ↔ ∃ k : ℕ, (succ^[k]) x = y := by
  constructor
  · intro heq
    obtain ⟨k1, hk1⟩ := orbitRep_in_orbit succ x
    obtain ⟨k2, hk2⟩ := orbit_symm succ (orbitRep_in_orbit succ y)
    rw [← heq] at hk2
    exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩
  · exact orbitRep_eq_of_orbit succ

private theorem smallOrbitWalk_spec {L : ℕ} (succ : Fin L ≃ Fin L) (w : Fin L → ℕ)
    (nxt wAt : ℕ → ℕ) (hnxt : ∀ i : Fin L, nxt i.val = (succ i).val)
    (hwAt : ∀ i : Fin L, wAt i.val = w i)
    (m : Fin L) {t : ℕ} (ht : t < cyclePeriod succ m) :
    ∀ (rem step fuel : ℕ),
      step + rem = cyclePeriod succ m →
      1 ≤ rem → rem ≤ fuel →
      ∀ (acc rk : ℕ) (found : Bool),
        (found = true → step > t) →
        (found = false → step ≤ t) →
        let target := ((succ^[t]) m).val
        let sumRem := (Finset.Ico step (cyclePeriod succ m)).sum fun j => w ((succ^[j]) m)
        let sumToT := (Finset.Ico step t).sum fun j => w ((succ^[j]) m)
        smallOrbitWalk nxt wAt m.val target fuel ((succ^[step]) m).val acc rk found =
          (acc + sumRem, if found then rk else acc + sumToT) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
      intro step fuel hsr _ hrf acc rk found hft hff
      cases fuel with
      | zero => omega
      | succ fuel' =>
          dsimp only [smallOrbitWalk]
          rw [hnxt ((succ^[step]) m), hwAt ((succ^[step]) m)]
          have hstep_lt : step < cyclePeriod succ m := by omega
          have hnx_eq : (succ ((succ^[step]) m)).val = ((succ^[step + 1]) m).val := by
            rw [Function.iterate_succ_apply']
          have hIco_rem : (Finset.Ico step (cyclePeriod succ m)).sum (fun j => w ((succ^[j]) m)) =
              w ((succ^[step]) m) +
                (Finset.Ico (step + 1) (cyclePeriod succ m)).sum (fun j => w ((succ^[j]) m)) :=
            Finset.sum_eq_sum_Ico_succ_bot hstep_lt (fun j => w ((succ^[j]) m))
          have hhit_iff : ((succ^[step]) m).val = ((succ^[t]) m).val ↔ step = t := by
            constructor
            · intro h; exact iterate_inj_lt_cyclePeriod succ m hstep_lt ht (Fin.ext h)
            · rintro rfl; rfl
          cases rem' with
          | zero =>
              have hlast : step + 1 = cyclePeriod succ m := by omega
              have hnx_m : (succ ((succ^[step]) m)).val = m.val := by
                rw [hnx_eq, hlast, iterate_cyclePeriod]
              simp only [hnx_m, ↓reduceIte, hIco_rem, hlast, Finset.Ico_self, Finset.sum_empty,
                Nat.add_zero]
              cases found
              · have hst : step = t := by have := hff rfl; omega
                subst hst
                simp
              · simp
          | succ rem'' =>
              have hnx_ne : (succ ((succ^[step]) m)).val ≠ m.val := by
                intro h
                rw [hnx_eq] at h
                have := iterate_inj_lt_cyclePeriod succ m (by omega) (cyclePeriod_pos succ m)
                  (Fin.ext h)
                omega
              simp only [hnx_ne, ↓reduceIte]
              have hcur' : succ ((succ^[step]) m) = (succ^[step + 1]) m := by
                rw [Function.iterate_succ_apply']
              rw [hcur']
              cases found
              · by_cases hst : step = t
                · subst hst
                  have hih := ih (step + 1) fuel' (by omega) (by omega) (by omega)
                    (acc + w ((succ^[step]) m)) acc true (fun _ => by omega) (fun h => by cases h)
                  simp only [↓reduceIte] at hih
                  simp only [Bool.not_false, Bool.true_and, Bool.false_or, decide_true,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [hih, hIco_rem, Finset.Ico_self, Finset.sum_empty, Nat.add_assoc]
                  simp only [Nat.add_zero]
                · have hst_lt : step < t := by have := hff rfl; omega
                  have hIco_t : (Finset.Ico step t).sum (fun j => w ((succ^[j]) m)) =
                      w ((succ^[step]) m) +
                        (Finset.Ico (step + 1) t).sum (fun j => w ((succ^[j]) m)) :=
                    Finset.sum_eq_sum_Ico_succ_bot hst_lt (fun j => w ((succ^[j]) m))
                  have hih := ih (step + 1) fuel' (by omega) (by omega) (by omega)
                    (acc + w ((succ^[step]) m)) rk false (fun h => by cases h) (fun _ => by omega)
                  simp only [Bool.false_eq_true, ↓reduceIte] at hih
                  simp only [Bool.not_false, Bool.true_and, Bool.false_or, hhit_iff, hst,
                    decide_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hih, hIco_rem, hIco_t, Nat.add_assoc, Nat.add_assoc]
              · have hih := ih (step + 1) fuel' (by omega) (by omega) (by omega)
                  (acc + w ((succ^[step]) m)) rk true (fun _ => by have := hft rfl; omega)
                  (fun h => by cases h)
                simp only [Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true,
                  ↓reduceIte] at hih ⊢
                rw [hih, hIco_rem, Nat.add_assoc]

/-- Exact specification of `rankSmallPerm` on `permArray W L succ w orig`. -/
theorem rankSmallPerm_spec {W L : ℕ} [NeZero W] (hLW : L < W)
    (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ)
    (hw_pos : ∀ x, 1 ≤ w x) (horig_inj : Function.Injective orig)
    (hw_lt : ∀ x, w x < W) (horig_lt : ∀ x, orig x < W) :
    ∃ cid rank clen : Fin L → ℕ,
      IsCycleRanking succ w orig cid rank clen ∧
      rankSmallPerm (permArray W L succ w orig) = cycleRankArray W L cid rank clen := by
  let cid : Fin L → ℕ := fun x => orig (orbitRep succ x)
  let clen : Fin L → ℕ := fun x =>
    let m := orbitRep succ x
    (Finset.range (cyclePeriod succ m)).sum fun j => w ((succ^[j]) m)
  let tOf (x : Fin L) : ℕ :=
    let m := orbitRep succ x
    (Nat.find (orbit_symm succ (orbitRep_in_orbit succ x))) % cyclePeriod succ m
  let rank : Fin L → ℕ := fun x =>
    let m := orbitRep succ x
    (Finset.range (tOf x)).sum fun j => w ((succ^[j]) m)
  have htOf_lt : ∀ x : Fin L, tOf x < cyclePeriod succ (orbitRep succ x) := fun x =>
    Nat.mod_lt _ (cyclePeriod_pos succ (orbitRep succ x))
  have htOf_eq : ∀ x : Fin L, (succ^[tOf x]) (orbitRep succ x) = x := fun x => by
    dsimp only [tOf]
    rw [← iterate_mod_cyclePeriod]
    exact Nat.find_spec (orbit_symm succ (orbitRep_in_orbit succ x))
  have hcid_eq : ∀ x y : Fin L, cid x = cid y ↔ ∃ k : ℕ, (succ^[k]) x = y := fun x y => by
    dsimp only [cid]
    rw [horig_inj.eq_iff, orbitRep_eq_iff]
  have hcid_succ : ∀ x : Fin L, cid (succ x) = cid x := fun x =>
    (hcid_eq (succ x) x).mpr (orbit_symm succ ⟨1, rfl⟩)
  have hrep_succ : ∀ x : Fin L, orbitRep succ (succ x) = orbitRep succ x := fun x =>
    horig_inj (hcid_succ x)
  have hclen_succ : ∀ x : Fin L, clen (succ x) = clen x := fun x => by
    dsimp only [clen]; rw [hrep_succ]
  have hclen_eq_sum : ∀ x : Fin L,
      clen x = (Finset.univ.filter fun y => cid y = cid x).sum w := fun x => by
    classical
    let m := orbitRep succ x
    have hfilt : (Finset.univ.filter fun y => cid y = cid x) =
        (Finset.univ.filter fun y => ∃ k : ℕ, (succ^[k]) m = y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcid_eq]
      constructor
      · intro hy
        have hmx : ∃ k, (succ^[k]) x = m := orbitRep_in_orbit succ x
        obtain ⟨k1, hk1⟩ := orbit_symm succ hmx
        obtain ⟨k2, hk2⟩ := orbit_symm succ hy
        exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨k1, hk1⟩ := orbitRep_in_orbit succ x
        exact orbit_symm succ ⟨k + k1, by rw [Function.iterate_add_apply, hk1]⟩
    rw [hfilt, orbit_eq_image_range, Finset.sum_image]
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    exact iterate_inj_lt_cyclePeriod succ m hi hj heq
  have hclen_pos : ∀ x : Fin L, 0 < clen x := fun x => by
    rw [hclen_eq_sum]
    have hxmem : x ∈ Finset.univ.filter (fun y => cid y = cid x) := by simp
    have hle : w x ≤ (Finset.univ.filter fun y => cid y = cid x).sum w :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hxmem
    have := hw_pos x; omega
  have hrank_lt : ∀ x : Fin L, rank x < clen x := fun x => by
    dsimp only [rank, clen]
    set m := orbitRep succ x
    have hlt := htOf_lt x
    have hsplit : (Finset.range (cyclePeriod succ m)).sum (fun j => w ((succ^[j]) m)) =
        (Finset.range (tOf x)).sum (fun j => w ((succ^[j]) m)) +
        (Finset.Ico (tOf x) (cyclePeriod succ m)).sum (fun j => w ((succ^[j]) m)) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_consecutive (f := fun j => w ((succ^[j]) m)) (Nat.zero_le _) hlt.le]
    have hrem_pos : 0 < (Finset.Ico (tOf x) (cyclePeriod succ m)).sum (fun j => w ((succ^[j]) m)) :=
      by
        have hmem : tOf x ∈ Finset.Ico (tOf x) (cyclePeriod succ m) :=
          Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
        have hle := Finset.single_le_sum (f := fun j => w ((succ^[j]) m))
          (fun _ _ => Nat.zero_le _) hmem
        have := hw_pos ((succ^[tOf x]) m); omega
    omega
  have hrank_succ : ∀ x : Fin L, rank (succ x) = (rank x + w x) % clen x := fun x => by
    set m := orbitRep succ x
    have hrm : orbitRep succ (succ x) = m := hrep_succ x
    have ht_lt : tOf x < cyclePeriod succ m := htOf_lt x
    have ht_s_lt : tOf (succ x) < cyclePeriod succ m := by rw [← hrm]; exact htOf_lt (succ x)
    have ht_s_eq : (succ^[tOf (succ x)]) m = succ x := by rw [← hrm]; exact htOf_eq (succ x)
    by_cases hwrap : tOf x + 1 = cyclePeriod succ m
    · have hsx_m : succ x = m := by
        rw [← htOf_eq x, ← Function.iterate_succ_apply' succ (tOf x) m, Nat.succ_eq_add_one,
          hwrap, iterate_cyclePeriod]
      have hts0 : tOf (succ x) = 0 :=
        iterate_inj_lt_cyclePeriod succ m ht_s_lt (cyclePeriod_pos succ m)
          (by rw [ht_s_eq, hsx_m]; rfl)
      have hsum : rank x + w x = clen x := by
        dsimp only [rank, clen]
        rw [← hwrap, Finset.sum_range_succ, htOf_eq x]
      have hr0 : rank (succ x) = 0 := by dsimp only [rank]; rw [hts0]; simp
      rw [hr0, hsum, Nat.mod_self]
    · have hts_eq : tOf (succ x) = tOf x + 1 :=
        iterate_inj_lt_cyclePeriod succ m ht_s_lt (by omega)
          (by rw [ht_s_eq, Function.iterate_succ_apply', htOf_eq x])
      have hr_eq : rank (succ x) = rank x + w x := by
        dsimp only [rank]
        rw [hrm, hts_eq, Finset.sum_range_succ, htOf_eq x]
      have hlt_clen : rank x + w x < clen x := by
        rw [← hr_eq, ← hclen_succ x]; exact hrank_lt (succ x)
      rw [hr_eq, Nat.mod_eq_of_lt hlt_clen]
  refine ⟨cid, rank, clen,
    ⟨hcid_succ, hclen_succ, hclen_pos, hrank_lt, hrank_succ, hcid_eq, hclen_eq_sum,
      fun x => ⟨orbitRep succ x, rfl⟩⟩, ?_⟩
  apply List.ext_getElem
  · simp [rankSmallPerm, permArray_length, cycleRankArray_length]
  · intro i hi1 hi2
    have hiL : i < L := by
      simp only [rankSmallPerm, permArray_eq_map, List.length_map, List.length_range,
        List.length_finRange] at hi1
      exact hi1
    let x : Fin L := ⟨i, hiL⟩
    let nxt : ℕ → ℕ := fun j =>
      match (permArray W L succ w orig)[j]? with | some e => e.f1.val | none => 0
    let wAt : ℕ → ℕ := fun j =>
      match (permArray W L succ w orig)[j]? with | some e => e.f2.val | none => 0
    have hnxt : ∀ u : Fin L, nxt u.val = (succ u).val := fun u => by
      simp [nxt, permArray_eq_map, finOfNat_val (by omega : (succ u).val < W)]
    have hwAt : ∀ u : Fin L, wAt u.val = w u := fun u => by
      simp [wAt, permArray_eq_map, finOfNat_val (hw_lt u)]
    have horigAt : ∀ u : Fin L,
        (match (permArray W L succ w orig)[u.val]? with | some e => e.f3.val | none => 0) =
          orig u := fun u => by
      simp [permArray_eq_map, finOfNat_val (horig_lt u)]
    have hmin_eq : smallOrbitMin nxt L x.val x.val = (orbitRep succ x).val := by
      rw [smallOrbitMin_eq_fold succ nxt hnxt L x x.val]; rfl
    have hwalk_eq := smallOrbitWalk_spec succ w nxt wAt hnxt hwAt (orbitRep succ x) (htOf_lt x)
      (cyclePeriod succ (orbitRep succ x)) 0 L (by omega) (cyclePeriod_pos succ _)
      (cyclePeriod_le succ _) 0 0 false (fun h => by cases h) (fun _ => Nat.zero_le _)
    simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Function.iterate_zero_apply,
      htOf_eq x, Nat.Ico_zero_eq_range] at hwalk_eq
    simp only [rankSmallPerm, cycleRankArray, permArray_length, List.getElem_map,
      List.getElem_range, List.getElem_finRange]
    change (let m := smallOrbitMin nxt L x.val x.val;
      let p := smallOrbitWalk nxt wAt m x.val L m 0 0 false;
      mkElem W x.val _ p.2 p.1) = mkElem W x.val (cid x) (rank x) (clen x)
    dsimp only
    rw [hmin_eq, hwalk_eq, horigAt (orbitRep succ x)]

/-- External-memory base-case cycle ranker for `L ≤ B` (0 I/Os if `L = 0`, 2 I/Os if `1 ≤ L ≤ B`).
Input: `(L, curBase)`. -/
def emCycleRankBase {W M B : ℕ} [NeZero W] (hF1 : 1 ≤ M / B) :
    EMProg W M B (Fin W × Fin W) Unit where
  Ctrl := Fin 4 × Fin W × Fin W
  init inp := (0, inp.1, inp.2)
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    match c.1.val with
    | 0 => if c.2.1.val = 0 then .halt () else .read c.2.2.val f0 (1, c.2.1, c.2.2)
    | 1 => .internal (2, c.2.1, c.2.2) (updateAt frames f0 (rankSmallPerm (frames f0)))
    | 2 => .write c.2.2.val f0 (3, c.2.1, c.2.2)
    | _ => .halt ()

/-- Operational specification of `emCycleRankBase` (`≤ 2` I/Os when `L ≤ B`). -/
theorem emCycleRankBase_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF1 : 1 ≤ M / B)
    {L : ℕ} (hLW : L < W) (hLB : L ≤ B)
    {succ : Fin L ≃ Fin L} {w orig : Fin L → ℕ}
    (hw_pos : ∀ x, 1 ≤ w x) (horig_inj : Function.Injective orig)
    (hw_lt : ∀ x, w x < W) (horig_lt : ∀ x, orig x < W)
    {curBase : Fin W} {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hperm : DiskSlice cfg.disk B curBase.val (permArray W L succ w orig)) :
    ∃ (cid rank clen : Fin L → ℕ) (cfg' : EMConfig W (M / B)) (io : ℕ),
      IsCycleRanking succ w orig cid rank clen ∧
      (emCycleRankBase (W := W) (M := M) (B := B) hF1).Run (⟨L, hLW⟩, curBase) cfg () cfg' io ∧
      io ≤ 2 ∧
      DiskSlice cfg'.disk B curBase.val (cycleRankArray W L cid rank clen) ∧
      (∀ a, a < curBase.val ∨ curBase.val + numBlocks B L ≤ a → cfg'.disk a = cfg.disk a) := by
  obtain ⟨cid, rank, clen, hcr, hspec⟩ :=
    rankSmallPerm_spec hLW succ w orig hw_pos horig_inj hw_lt horig_lt
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨cid, rank, clen, cfg, 0, hcr, EMExecFrom.halt (by simp [emCycleRankBase]), by omega,
      fun j hj => by simp [cycleRankArray_length, numBlocks_zero] at hj, fun _ _ => rfl⟩
  · have hnb : numBlocks B L = 1 := by
      have h1 : 1 ≤ numBlocks B L := by
        by_contra hlt
        have h0 : numBlocks B L = 0 := by omega
        have := le_numBlocks_mul (B := B) (N := L) hB
        rw [h0, Nat.zero_mul] at this; omega
      have h2 : numBlocks B L ≤ 1 := by
        have := numBlocks_mono (B := B) hLB
        rwa [show numBlocks B B = 1 by
          simpa only [Nat.one_mul] using numBlocks_mul_left (m := 1) hB] at this
      omega
    have hblk0 : cfg.disk curBase.val = permArray W L succ w orig := by
      have h := hperm 0 (by rw [permArray_length, hnb]; omega)
      simp only [Nat.add_zero, Nat.zero_mul, List.drop_zero] at h
      rw [h, List.take_of_length_le (by rw [permArray_length]; exact hLB)]
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let frames₁ := updateAt cfg.frames f0 (cfg.disk curBase.val)
    let frames₂ := updateAt frames₁ f0 (rankSmallPerm (frames₁ f0))
    let disk' := updateAt cfg.disk curBase.val (frames₂ f0)
    have hwf₁ : ∀ s, (frames₁ s).length ≤ B := fun s => by
      by_cases hs : s = f0
      · subst hs; simp [frames₁, hwf.2]
      · simp [frames₁, hs, hwf.1 s]
    have hwf₂ : ∀ s, (frames₂ s).length ≤ B := fun s => by
      by_cases hs : s = f0
      · subst hs; simp [frames₂, rankSmallPerm_length, hwf₁ f0]
      · simp [frames₂, hs, hwf₁ s]
    have hf2_eq : frames₂ f0 = cycleRankArray W L cid rank clen := by
      simp only [frames₂, frames₁, updateAt_self, hblk0, hspec]
    have hrun : (emCycleRankBase (W := W) (M := M) (B := B) hF1).Run (⟨L, hLW⟩, curBase) cfg ()
        ⟨frames₂, disk'⟩ 2 := by
      have hr : (emCycleRankBase (W := W) (M := M) (B := B) hF1).step (0, ⟨L, hLW⟩, curBase)
          cfg.frames = .read curBase.val f0 (1, ⟨L, hLW⟩, curBase) := by
        simp [emCycleRankBase, hL0, f0]
      have hi : (emCycleRankBase (W := W) (M := M) (B := B) hF1).step (1, ⟨L, hLW⟩, curBase)
          frames₁ = .internal (2, ⟨L, hLW⟩, curBase) frames₂ := by
        simp [emCycleRankBase, f0, frames₂]
      have hw : (emCycleRankBase (W := W) (M := M) (B := B) hF1).step (2, ⟨L, hLW⟩, curBase)
          frames₂ = .write curBase.val f0 (3, ⟨L, hLW⟩, curBase) := by
        simp [emCycleRankBase, f0]
      have hh : (emCycleRankBase (W := W) (M := M) (B := B) hF1).step (3, ⟨L, hLW⟩, curBase)
          frames₂ = .halt () := by simp [emCycleRankBase]
      exact EMExecFrom.of_read hr (EMExecFrom.of_internal hi hwf₂
        (EMExecFrom.of_write hw (EMExecFrom.halt hh)))
    refine ⟨cid, rank, clen, ⟨frames₂, disk'⟩, 2, hcr, hrun, le_rfl, ?_, ?_⟩
    · intro j hj
      rw [cycleRankArray_length, hnb] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.add_zero, Nat.zero_mul, List.drop_zero, disk', updateAt_self, hf2_eq]
      rw [List.take_of_length_le (by rw [cycleRankArray_length]; exact hLB)]
    · intro a ha
      rw [hnb] at ha
      have hne : a ≠ curBase.val := by omega
      simp [disk', hne]

/-! ### 2-block disk-stack frame header read/write (`emWriteFrameHdr`, `emReadFrameHdr`) -/

/-- Writes a 2-block stack frame header at `sp` and `sp + 1`:
block `sp` = `[mkElem W prevSp L L' nSpl]`, block `sp + 1` = `[mkElem W nRet 0 0 0]`.
Works for all `B ≥ 1` in exact `2` I/Os. -/
def emWriteFrameHdr {W M B : ℕ} [NeZero W] (hF1 : 1 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit where
  Ctrl := Fin 5 × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
  init inp := (0, inp)
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let (sp, prevSp, lF, l'F, nSpl, nRet) := c.2
    match c.1.val with
    | 0 => .internal (1, c.2) (updateAt frames f0 [mkElem W prevSp.val lF.val l'F.val nSpl.val])
    | 1 => .write sp.val f0 (2, c.2)
    | 2 => .internal (3, c.2) (updateAt frames f0 [mkElem W nRet.val 0 0 0])
    | 3 => .write (sp.val + 1) f0 (4, c.2)
    | _ => .halt ()

theorem emWriteFrameHdr_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF1 : 1 ≤ M / B)
    (sp prevSp lF l'F nSpl nRet : Fin W) {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B) :
    ∃ cfg',
      (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).Run
        (sp, prevSp, lF, l'F, nSpl, nRet) cfg () cfg' 2 ∧
      cfg'.disk sp.val = [mkElem W prevSp.val lF.val l'F.val nSpl.val] ∧
      cfg'.disk (sp.val + 1) = [mkElem W nRet.val 0 0 0] ∧
      (∀ a, a < sp.val ∨ sp.val + 2 ≤ a → cfg'.disk a = cfg.disk a) := by
  let f0 : Fin (M / B) := ⟨0, by omega⟩
  let e0 := mkElem W prevSp.val lF.val l'F.val nSpl.val
  let e1 := mkElem W nRet.val 0 0 0
  let frames₁ := updateAt cfg.frames f0 [e0]
  let disk₁ := updateAt cfg.disk sp.val [e0]
  let frames₂ := updateAt frames₁ f0 [e1]
  let disk₂ := updateAt disk₁ (sp.val + 1) [e1]
  have hwf₁ : ∀ s, (frames₁ s).length ≤ B := fun s => by
    by_cases hs : s = f0
    · subst hs; simp [frames₁, hB]
    · simp [frames₁, hs, hwf.1 s]
  have hwf₂ : ∀ s, (frames₂ s).length ≤ B := fun s => by
    by_cases hs : s = f0
    · subst hs; simp [frames₂, hB]
    · simp [frames₂, hs, hwf₁ s]
  let inp := (sp, prevSp, lF, l'F, nSpl, nRet)
  have hs0 : (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).step (0, inp) cfg.frames =
      .internal (1, inp) frames₁ := rfl
  have hs1 : (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).step (1, inp) frames₁ =
      .write sp.val f0 (2, inp) := rfl
  have hs2 : (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).step (2, inp) frames₁ =
      .internal (3, inp) frames₂ := rfl
  have hs3 : (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).step (3, inp) frames₂ =
      .write (sp.val + 1) f0 (4, inp) := rfl
  have hs4 : (emWriteFrameHdr (W := W) (M := M) (B := B) hF1).step (4, inp) frames₂ =
      .halt () := rfl
  refine ⟨⟨frames₂, disk₂⟩, ?_, ?_, ?_, ?_⟩
  · exact EMExecFrom.of_internal hs0 hwf₁ (EMExecFrom.of_write hs1
      (EMExecFrom.of_internal hs2 hwf₂ (EMExecFrom.of_write hs3 (EMExecFrom.halt hs4))))
  · simp [disk₂, disk₁, e0]
  · exact updateAt_self _ _ _
  · intro a ha
    have h1 : a ≠ sp.val := by omega
    have h2 : a ≠ sp.val + 1 := by omega
    simp [disk₂, disk₁, h1, h2]

/-- Reads a 2-block stack frame header from `sp` and `sp + 1`, returning
`(prevSp, L, L', nSpl, nRet)` in exact `2` I/Os. -/
def emReadFrameHdr {W M B : ℕ} [NeZero W] (hF1 : 1 ≤ M / B) :
    EMProg W M B (Fin W) (Fin W × Fin W × Fin W × Fin W × Fin W) where
  Ctrl := Fin 4 × Fin W × (Fin W × Fin W × Fin W × Fin W)
  init sp :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    (0, sp, (z, z, z, z))
  step c frames :=
    let f0 : Fin (M / B) := ⟨0, by omega⟩
    let z : Fin W := ⟨0, NeZero.pos W⟩
    match c.1.val with
    | 0 => .read c.2.1.val f0 (1, c.2.1, c.2.2)
    | 1 =>
        let r := match frames f0 with
          | e :: _ => (e.f0, e.f1, e.f2, e.f3)
          | [] => (z, z, z, z)
        .internal (2, c.2.1, r) frames
    | 2 => .read (c.2.1.val + 1) f0 (3, c.2.1, c.2.2)
    | _ =>
        let nRet := match frames f0 with | e :: _ => e.f0 | [] => z
        .halt (c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, nRet)

theorem emReadFrameHdr_run {W M B : ℕ} [NeZero W] (hF1 : 1 ≤ M / B)
    (sp prevSp lF l'F nSpl nRet : Fin W) {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (h0 : cfg.disk sp.val = [mkElem W prevSp.val lF.val l'F.val nSpl.val])
    (h1 : cfg.disk (sp.val + 1) = [mkElem W nRet.val 0 0 0]) :
    ∃ frames',
      (emReadFrameHdr (W := W) (M := M) (B := B) hF1).Run sp cfg
        (prevSp, lF, l'F, nSpl, nRet) ⟨frames', cfg.disk⟩ 2 := by
  let f0 : Fin (M / B) := ⟨0, by omega⟩
  let frames₁ := updateAt cfg.frames f0 (cfg.disk sp.val)
  let frames₂ := updateAt frames₁ f0 (cfg.disk (sp.val + 1))
  have hwf₁ : ∀ s, (frames₁ s).length ≤ B := fun s => by
    by_cases hs : s = f0
    · subst hs; simp [frames₁, hwf.2]
    · simp [frames₁, hs, hwf.1 s]
  have he0 : frames₁ f0 = [mkElem W prevSp.val lF.val l'F.val nSpl.val] := by simp [frames₁, h0]
  have he1 : frames₂ f0 = [mkElem W nRet.val 0 0 0] := by simp [frames₂, h1]
  have hf_prev : finOfNat W prevSp.val = prevSp := Fin.ext (finOfNat_val prevSp.isLt)
  have hf_l : finOfNat W lF.val = lF := Fin.ext (finOfNat_val lF.isLt)
  have hf_l' : finOfNat W l'F.val = l'F := Fin.ext (finOfNat_val l'F.isLt)
  have hf_spl : finOfNat W nSpl.val = nSpl := Fin.ext (finOfNat_val nSpl.isLt)
  have hf_ret : finOfNat W nRet.val = nRet := Fin.ext (finOfNat_val nRet.isLt)
  refine ⟨frames₂, ?_⟩
  have hr0 : (emReadFrameHdr (W := W) (M := M) (B := B) hF1).step
      (0, sp, (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))
      cfg.frames = .read sp.val f0
      (1, sp, (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)) := rfl
  have hi1 : (emReadFrameHdr (W := W) (M := M) (B := B) hF1).step
      (1, sp, (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))
      frames₁ = .internal (2, sp, (prevSp, lF, l'F, nSpl)) frames₁ := by
    simp only [emReadFrameHdr, Fin.val_one]
    rw [show frames₁ ⟨0, by omega⟩ = [mkElem W prevSp.val lF.val l'F.val nSpl.val] from he0]
    simp only [mkElem_eq_mk, hf_prev, hf_l, hf_l', hf_spl]
  have hr2 : (emReadFrameHdr (W := W) (M := M) (B := B) hF1).step
      (2, sp, (prevSp, lF, l'F, nSpl)) frames₁ =
      .read (sp.val + 1) f0 (3, sp, (prevSp, lF, l'F, nSpl)) := rfl
  have hh3 : (emReadFrameHdr (W := W) (M := M) (B := B) hF1).step
      (3, sp, (prevSp, lF, l'F, nSpl)) frames₂ = .halt (prevSp, lF, l'F, nSpl, nRet) := by
    change (let nRet' := match frames₂ f0 with | e :: _ => e.f0 | [] => ⟨0, NeZero.pos W⟩
      EMAction.halt (prevSp, lF, l'F, nSpl, nRet')) = _
    rw [he1]; dsimp only; simp only [mkElem_eq_mk, hf_ret]
    rfl
  exact EMExecFrom.of_read hr0 (EMExecFrom.of_internal hi1 hwf₁
    (EMExecFrom.of_read hr2 (EMExecFrom.halt hh3)))

/-! ### Pure contraction & lifting algebra (`ContractData`, `liftCycleRanking`) -/

/-- Jump successor on `Fin L`: skips `succ x` iff `inI (succ x) = true`. -/
@[expose]
def jumpOf {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) : Fin L :=
  if inI (succ x) then succ (succ x) else succ x

/-- Jump weight on `Fin L`: `w x + w (succ x)` iff `inI (succ x) = true`, else `w x`. -/
@[expose]
def wJumpOf {L : ℕ} (succ : Fin L ≃ Fin L) (w : Fin L → ℕ) (inI : Fin L → Bool) (x : Fin L) : ℕ :=
  if inI (succ x) then w x + w (succ x) else w x

/-- A node `x` survives contraction iff `inI x = false` and `jumpOf succ inI x ≠ x`. -/
@[expose]
def isSurvOf {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) : Bool :=
  !inI x && decide (jumpOf succ inI x ≠ x)

/-- A node `x` is retired as a collapsed 2-cycle iff `inI x = false` and `jumpOf succ inI x = x`. -/
@[expose]
def isRetOf {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) : Bool :=
  !inI x && decide (jumpOf succ inI x = x)

theorem jumpOf_eq_ite {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) :
    jumpOf succ inI x = if inI (succ x) then succ (succ x) else succ x := rfl

theorem wJumpOf_eq_ite {L : ℕ} (succ : Fin L ≃ Fin L) (w : Fin L → ℕ) (inI : Fin L → Bool)
    (x : Fin L) :
    wJumpOf succ w inI x = if inI (succ x) then w x + w (succ x) else w x := rfl

theorem isSurvOf_eq_and {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) :
    isSurvOf succ inI x = (!inI x && decide (jumpOf succ inI x ≠ x)) := rfl

theorem isRetOf_eq_and {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) :
    isRetOf succ inI x = (!inI x && decide (jumpOf succ inI x = x)) := rfl

theorem jumpOf_not_inI {L : ℕ} {succ : Fin L ≃ Fin L} {inI : Fin L → Bool}
    (hind : ∀ x, inI x = true → inI (succ x) = false) (x : Fin L) :
    inI (jumpOf succ inI x) = false := by
  dsimp only [jumpOf]
  cases h : inI (succ x)
  · simp only [Bool.false_eq_true, ↓reduceIte, h]
  · simp only [↓reduceIte, hind (succ x) h]

theorem isRetOf_iff_jump_eq {L : ℕ} {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {inI : Fin L → Bool} (hind : ∀ x, inI x = true → inI (succ x) = false) (x : Fin L) :
    isRetOf succ inI x = true ↔ jumpOf succ inI x = x := by
  simp only [isRetOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hne
  have hx : inI x = true := Bool.eq_true_of_not_eq_false hne
  have hsx : inI (succ x) = false := hind x hx
  simp only [jumpOf, hsx, Bool.false_eq_true, ↓reduceIte] at h
  exact hfpf x h

theorem jumpOf_inj_on_keep {L : ℕ} {succ : Fin L ≃ Fin L} {inI : Fin L → Bool}
    {x y : Fin L} (hx : inI x = false) (hy : inI y = false)
    (heq : jumpOf succ inI x = jumpOf succ inI y) : x = y := by
  dsimp only [jumpOf] at heq
  cases hsx : inI (succ x) <;> cases hsy : inI (succ y) <;>
    simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte] at heq
  · exact succ.injective heq
  · have h1 := succ.injective heq
    rw [h1] at hx; rw [hx] at hsy; cases hsy
  · have h1 := succ.injective heq
    rw [← h1] at hy; rw [hy] at hsx; cases hsx
  · exact succ.injective (succ.injective heq)

theorem jumpOf_isSurv {L : ℕ} {succ : Fin L ≃ Fin L} {inI : Fin L → Bool}
    (hind : ∀ x, inI x = true → inI (succ x) = false) {x : Fin L}
    (hx : isSurvOf succ inI x = true) :
    isSurvOf succ inI (jumpOf succ inI x) = true := by
  simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx ⊢
  refine ⟨jumpOf_not_inI hind x, fun heq => hx.2 ?_⟩
  exact jumpOf_inj_on_keep (jumpOf_not_inI hind x) hx.1 heq

/-- Ordered list of surviving indices `x : Fin L` (`isSurvOf succ inI x = true`). -/
@[expose]
def survList {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) : List (Fin L) :=
  (List.finRange L).filter (isSurvOf succ inI)

theorem survList_nodup {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    (survList succ inI).Nodup :=
  (List.nodup_finRange L).filter _

theorem survList_eq_filter {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    survList succ inI = (List.finRange L).filter (isSurvOf succ inI) := rfl

theorem survList_length_le {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    (survList succ inI).length ≤ L := by
  simpa [survList] using List.length_filter_le (isSurvOf succ inI) (List.finRange L)

theorem mem_survList {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) (x : Fin L) :
    x ∈ survList succ inI ↔ isSurvOf succ inI x = true := by
  simp [survList]

theorem survList_length_add_indep {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    (survList succ inI).length + ((List.finRange L).filter inI).length ≤ L := by
  have hdisj : ∀ x : Fin L, ¬ (isSurvOf succ inI x = true ∧ inI x = true) := by
    intro x ⟨h1, h2⟩; simp [isSurvOf, h2] at h1
  have hgen : ∀ l : List (Fin L),
      (l.filter (isSurvOf succ inI)).length + (l.filter inI).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.filter_cons, List.length_cons]
        cases h1 : isSurvOf succ inI a <;> cases h2 : inI a
        · simp; omega
        · simp; omega
        · simp; omega
        · exact absurd ⟨h1, h2⟩ (hdisj a)
  simpa [survList] using hgen (List.finRange L)

/-- Canonical order-preserving bijection `Fin L' ≃ { x : Fin L // isSurvOf succ inI x = true }`. -/
noncomputable def survEquiv {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    Fin (survList succ inI).length ≃ { x : Fin L // isSurvOf succ inI x = true } :=
  let toF : Fin (survList succ inI).length → { x : Fin L // isSurvOf succ inI x = true } :=
    fun i => ⟨(survList succ inI)[i.val]'i.isLt,
      (mem_survList succ inI _).mp (List.getElem_mem i.isLt)⟩
  have hinj : Function.Injective toF := fun i j h => by
    have hv : (survList succ inI)[i.val]'i.isLt = (survList succ inI)[j.val]'j.isLt :=
      congrArg Subtype.val h
    exact (List.nodup_iff_injective_getElem.mp (survList_nodup succ inI)) hv
  have hsurj : Function.Surjective toF := fun ⟨x, hx⟩ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_survList succ inI x).mpr hx)
    exact ⟨⟨i, hi⟩, rfl⟩
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

theorem survEquiv_apply_val {L : ℕ} (succ : Fin L ≃ Fin L) (inI : Fin L → Bool)
    (i : Fin (survList succ inI).length) :
    (survEquiv succ inI i).val = (survList succ inI)[i.val]'i.isLt := by rfl

/-- Induced fixed-point-free permutation on the `L'` surviving vertices. -/
noncomputable def survSucc {L : ℕ} (succ : Fin L ≃ Fin L) {inI : Fin L → Bool}
    (hind : ∀ x, inI x = true → inI (succ x) = false) :
    Fin (survList succ inI).length ≃ Fin (survList succ inI).length :=
  let e := survEquiv succ inI
  let f : Fin (survList succ inI).length → Fin (survList succ inI).length :=
    fun i => e.symm ⟨jumpOf succ inI (e i).val, jumpOf_isSurv hind (e i).2⟩
  have hinj : Function.Injective f := fun i j h => by
    have h1 := congrArg (fun k => (e k).val) h
    simp only [f, Equiv.apply_symm_apply] at h1
    have hi := (e i).2; have hj := (e j).2
    simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
    exact e.injective (Subtype.ext (jumpOf_inj_on_keep hi.1 hj.1 h1))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem survSucc_val {L : ℕ} (succ : Fin L ≃ Fin L) {inI : Fin L → Bool}
    (hind : ∀ x, inI x = true → inI (succ x) = false) (i : Fin (survList succ inI).length) :
    (survEquiv succ inI (survSucc succ hind i)).val =
      jumpOf succ inI (survEquiv succ inI i).val := by
  simp [survSucc]

theorem survSucc_fpf {L : ℕ} (succ : Fin L ≃ Fin L) {inI : Fin L → Bool}
    (hind : ∀ x, inI x = true → inI (succ x) = false) (i : Fin (survList succ inI).length) :
    survSucc succ hind i ≠ i := by
  intro heq
  have h1 := congrArg (fun k => (survEquiv succ inI k).val) heq
  rw [survSucc_val] at h1
  have hs := (survEquiv succ inI i).2
  simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  exact hs.2 h1

theorem wJump_sum_le {L : ℕ} {succ : Fin L ≃ Fin L} {w : Fin L → ℕ} {inI : Fin L → Bool} :
    (Finset.univ.sum fun i : Fin (survList succ inI).length =>
        wJumpOf succ w inI (survEquiv succ inI i).val) ≤ Finset.univ.sum w := by
  let e := survEquiv succ inI
  have hstep : ∀ i : Fin (survList succ inI).length,
      wJumpOf succ w inI (survEquiv succ inI i).val =
        w (e i).val + if inI (succ (e i).val) then w (succ (e i).val) else 0 := fun i => by
    dsimp only [wJumpOf, e]; split_ifs <;> omega
  simp_rw [hstep, Finset.sum_add_distrib]
  let S1 : Finset (Fin L) := Finset.univ.image fun i => (e i).val
  let S2 : Finset (Fin L) :=
    (Finset.univ.filter fun i : Fin (survList succ inI).length => inI (succ (e i).val) = true).image
      fun i => succ (e i).val
  have h1 : (Finset.univ.sum fun i => w (e i).val) = S1.sum w := by
    rw [Finset.sum_image]
    intro a _ b _ h; exact e.injective (Subtype.ext h)
  have h2 : (Finset.univ.sum fun i => if inI (succ (e i).val) then w (succ (e i).val) else 0) =
      S2.sum w := by
    rw [← Finset.sum_filter, Finset.sum_image]
    intro a _ b _ h; exact e.injective (Subtype.ext (succ.injective h))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hx1 hx2
    obtain ⟨i, rfl⟩ := hx1
    obtain ⟨j, hj, heq⟩ := hx2
    have hi := (e i).2
    simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rw [heq] at hj; exact Bool.false_ne_true (hi.1.symm.trans hj)
  rw [h1, h2, ← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- **Contraction-to-Unwind Lifting Theorem (`liftCycleRanking`)**:
Given any valid cycle ranking `(cid', rank', clen')` of the contracted survivor permutation
`survSucc succ hind` with weights `wJumpOf` and original IDs `orig ∘ survEquiv`, lifting to
retired 2-cycles (`cid u = orig u`, `rank u = 0`, `clen u = wJumpOf u`) and spliced-out `I`-nodes
(`u = succ p`: `cid u = cid p`, `rank u = (rank p + w p) % clen p`, `clen u = clen p`) yields a
valid `IsCycleRanking` of the full permutation `(succ, w, orig)`. -/
theorem liftCycleRanking {L : ℕ} {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hw_pos : ∀ x, 1 ≤ w x) (horig_inj : Function.Injective orig)
    {inI : Fin L → Bool} (hind : ∀ x, inI x = true → inI (succ x) = false)
    {cid' rank' clen' : Fin (survList succ inI).length → ℕ}
    (hcr' : IsCycleRanking (survSucc succ hind)
      (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
      (fun i => orig (survEquiv succ inI i).val) cid' rank' clen') :
    let e := survEquiv succ inI
    let baseCid (x : Fin L) : ℕ :=
      if hx : isSurvOf succ inI x = true then cid' (e.symm ⟨x, hx⟩) else orig x
    let baseRank (x : Fin L) : ℕ :=
      if hx : isSurvOf succ inI x = true then rank' (e.symm ⟨x, hx⟩) else 0
    let baseClen (x : Fin L) : ℕ :=
      if hx : isSurvOf succ inI x = true then clen' (e.symm ⟨x, hx⟩) else wJumpOf succ w inI x
    let cid (x : Fin L) : ℕ := if inI x then baseCid (succ.symm x) else baseCid x
    let rank (x : Fin L) : ℕ :=
      if inI x then (baseRank (succ.symm x) + w (succ.symm x)) % baseClen (succ.symm x)
      else baseRank x
    let clen (x : Fin L) : ℕ := if inI x then baseClen (succ.symm x) else baseClen x
    IsCycleRanking succ w orig cid rank clen := by
  dsimp only
  set e := survEquiv succ inI
  set baseCid : Fin L → ℕ := fun x =>
    if hx : isSurvOf succ inI x = true then cid' (e.symm ⟨x, hx⟩) else orig x
  set baseRank : Fin L → ℕ := fun x =>
    if hx : isSurvOf succ inI x = true then rank' (e.symm ⟨x, hx⟩) else 0
  set baseClen : Fin L → ℕ := fun x =>
    if hx : isSurvOf succ inI x = true then clen' (e.symm ⟨x, hx⟩) else wJumpOf succ w inI x
  set cid : Fin L → ℕ := fun x => if inI x then baseCid (succ.symm x) else baseCid x
  set rank : Fin L → ℕ := fun x =>
    if inI x then (baseRank (succ.symm x) + w (succ.symm x)) % baseClen (succ.symm x)
    else baseRank x
  set clen : Fin L → ℕ := fun x => if inI x then baseClen (succ.symm x) else baseClen x
  have hpred_not_inI : ∀ u : Fin L, inI u = true → inI (succ.symm u) = false := fun u hu => by
    by_contra hne
    have hp := Bool.eq_true_of_not_eq_false hne
    have := hind (succ.symm u) hp
    rw [Equiv.apply_symm_apply] at this; rw [hu] at this; cases this
  have hbase_clen_pos : ∀ x : Fin L, 0 < baseClen x := fun x => by
    dsimp only [baseClen]; split_ifs with hx
    · exact hcr'.clen_pos _
    · dsimp only [wJumpOf]; split_ifs <;> have := hw_pos x <;> omega
  have hbase_rank_lt : ∀ x : Fin L, baseRank x < baseClen x := fun x => by
    dsimp only [baseRank, baseClen]; split_ifs with hx
    · exact hcr'.rank_lt _
    · dsimp only [wJumpOf]; split_ifs <;> have := hw_pos x <;> omega
  have hjump_cid : ∀ x : Fin L, inI x = false → baseCid (jumpOf succ inI x) = baseCid x := by
    intro x hx
    by_cases hsurv : isSurvOf succ inI x = true
    · have hjs := jumpOf_isSurv hind hsurv
      have hs_eq : survSucc succ hind (e.symm ⟨x, hsurv⟩) = e.symm ⟨jumpOf succ inI x, hjs⟩ := by
        apply e.injective; apply Subtype.ext
        rw [survSucc_val]; simp [e]
      dsimp only [baseCid]; simp only [hjs, hsurv, ↓reduceDIte]
      rw [← hs_eq, hcr'.cid_succ]
    · have hjeq : jumpOf succ inI x = x := by
        simp only [isSurvOf, hx, Bool.not_false, Bool.true_and, decide_eq_true_eq,
          not_not] at hsurv
        exact hsurv
      rw [hjeq]
  have hjump_clen : ∀ x : Fin L, inI x = false → baseClen (jumpOf succ inI x) = baseClen x := by
    intro x hx
    by_cases hsurv : isSurvOf succ inI x = true
    · have hjs := jumpOf_isSurv hind hsurv
      have hs_eq : survSucc succ hind (e.symm ⟨x, hsurv⟩) = e.symm ⟨jumpOf succ inI x, hjs⟩ := by
        apply e.injective; apply Subtype.ext
        rw [survSucc_val]; simp [e]
      dsimp only [baseClen]; simp only [hjs, hsurv, ↓reduceDIte]
      rw [← hs_eq, hcr'.clen_succ]
    · have hjeq : jumpOf succ inI x = x := by
        simp only [isSurvOf, hx, Bool.not_false, Bool.true_and, decide_eq_true_eq,
          not_not] at hsurv
        exact hsurv
      rw [hjeq]
  have hjump_rank : ∀ x : Fin L, inI x = false →
      baseRank (jumpOf succ inI x) = (baseRank x + wJumpOf succ w inI x) % baseClen x := by
    intro x hx
    by_cases hsurv : isSurvOf succ inI x = true
    · have hjs := jumpOf_isSurv hind hsurv
      have hs_eq : survSucc succ hind (e.symm ⟨x, hsurv⟩) = e.symm ⟨jumpOf succ inI x, hjs⟩ := by
        apply e.injective; apply Subtype.ext
        rw [survSucc_val]; simp [e]
      dsimp only [baseRank, baseClen]
      simp only [hjs, hsurv, ↓reduceDIte]
      rw [← hs_eq, hcr'.rank_succ]
      simp only [e, Equiv.apply_symm_apply]
    · have hjeq : jumpOf succ inI x = x := by
        have h := hsurv
        simp only [isSurvOf, hx, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_not] at h
        exact h
      rw [hjeq]; dsimp only [baseRank, baseClen]
      simp [hsurv]
  have hcid_succ : ∀ x : Fin L, cid (succ x) = cid x := fun x => by
    dsimp only [cid]
    cases hx : inI x
    · cases hsx : inI (succ x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hj : jumpOf succ inI x = succ x := by simp [jumpOf, hsx]
        rw [← hj]; exact hjump_cid x hx
      · simp only [↓reduceIte, Bool.false_eq_true, Equiv.symm_apply_apply]
    · have hsx : inI (succ x) = false := hind x hx
      have hp : inI (succ.symm x) = false := hpred_not_inI x hx
      have hj : jumpOf succ inI (succ.symm x) = succ x := by
        simp [jumpOf, Equiv.apply_symm_apply, hx]
      simp only [hsx, Bool.false_eq_true, ↓reduceIte]
      rw [← hj]
      exact hjump_cid (succ.symm x) hp
  have hclen_succ : ∀ x : Fin L, clen (succ x) = clen x := fun x => by
    dsimp only [clen]
    cases hx : inI x
    · cases hsx : inI (succ x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hj : jumpOf succ inI x = succ x := by simp [jumpOf, hsx]
        rw [← hj]; exact hjump_clen x hx
      · simp only [↓reduceIte, Bool.false_eq_true, Equiv.symm_apply_apply]
    · have hsx : inI (succ x) = false := hind x hx
      have hp : inI (succ.symm x) = false := hpred_not_inI x hx
      have hj : jumpOf succ inI (succ.symm x) = succ x := by
        simp [jumpOf, Equiv.apply_symm_apply, hx]
      simp only [hsx, Bool.false_eq_true, ↓reduceIte]
      rw [← hj]
      exact hjump_clen (succ.symm x) hp
  have hrank_succ : ∀ x : Fin L, rank (succ x) = (rank x + w x) % clen x := fun x => by
    dsimp only [rank, clen]
    cases hx : inI x
    · cases hsx : inI (succ x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hj : jumpOf succ inI x = succ x := by simp [jumpOf, hsx]
        have hwj : wJumpOf succ w inI x = w x := by simp [wJumpOf, hsx]
        rw [← hj, hjump_rank x hx, hwj]
      · simp only [↓reduceIte, Bool.false_eq_true, Equiv.symm_apply_apply]
    · have hsx : inI (succ x) = false := hind x hx
      have hp : inI (succ.symm x) = false := hpred_not_inI x hx
      have hj : jumpOf succ inI (succ.symm x) = succ x := by
        simp [jumpOf, Equiv.apply_symm_apply, hx]
      have hwj : wJumpOf succ w inI (succ.symm x) = w (succ.symm x) + w x := by
        simp [wJumpOf, Equiv.apply_symm_apply, hx]
      simp only [hsx, Bool.false_eq_true, ↓reduceIte]
      rw [← hj, hjump_rank (succ.symm x) hp, hwj, Nat.mod_add_mod, Nat.add_assoc]
  have hcid_iter : ∀ x k, cid ((succ^[k]) x) = cid x := fun x k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hcid_succ, ih]
  have hbase_mem : ∀ x : Fin L, inI x = false →
      (isSurvOf succ inI x = true → ∃ z, isSurvOf succ inI z = true ∧ baseCid x = orig z) ∧
      (isSurvOf succ inI x = false → baseCid x = orig x) := fun x _ => by
    constructor
    · intro hsurv
      dsimp only [baseCid]; simp only [hsurv, ↓reduceDIte]
      obtain ⟨j, hj⟩ := hcr'.cid_mem (e.symm ⟨x, hsurv⟩)
      exact ⟨(e j).val, (e j).2, hj⟩
    · intro hns
      dsimp only [baseCid]; simp only [hns, Bool.false_eq_true, ↓reduceDIte]
  have hsurv_iter : ∀ (i : Fin (survList succ inI).length) (k : ℕ),
      ∃ m : ℕ, (succ^[m]) (e i).val = (e (((survSucc succ hind)^[k]) i)).val := by
    intro i k
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
        obtain ⟨m, hm⟩ := ih
        rw [Function.iterate_succ_apply', survSucc_val]
        dsimp only [jumpOf]
        split_ifs
        · exact ⟨2 + m, by rw [Function.iterate_add_apply, hm]; rfl⟩
        · exact ⟨1 + m, by rw [Function.iterate_add_apply, hm]; rfl⟩
  have hcid_eq_iff : ∀ x y : Fin L, cid x = cid y ↔ ∃ k : ℕ, (succ^[k]) x = y := by
    intro x y
    constructor
    · intro heq
      let x₀ := if inI x then succ.symm x else x
      let y₀ := if inI y then succ.symm y else y
      have hx₀_keep : inI x₀ = false := by
        dsimp only [x₀]; cases h : inI x
        · simp [h]
        · simp [hpred_not_inI x h]
      have hy₀_keep : inI y₀ = false := by
        dsimp only [y₀]; cases h : inI y
        · simp [h]
        · simp [hpred_not_inI y h]
      have hx₀_orb : ∃ k, (succ^[k]) x₀ = x := by
        dsimp only [x₀]; split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, rfl⟩
      have hy₀_orb : ∃ k, (succ^[k]) y₀ = y := by
        dsimp only [y₀]; split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, rfl⟩
      have hbase_eq : baseCid x₀ = baseCid y₀ := by
        dsimp only [cid] at heq; dsimp only [x₀, y₀]
        cases hx : inI x <;> cases hy : inI y <;>
          simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at heq ⊢ <;> exact heq
      have hxy₀ : ∃ k, (succ^[k]) x₀ = y₀ := by
        cases hsx : isSurvOf succ inI x₀ <;> cases hsy : isSurvOf succ inI y₀
        · have h1 := (hbase_mem x₀ hx₀_keep).2 hsx
          have h2 := (hbase_mem y₀ hy₀_keep).2 hsy
          rw [h1, h2] at hbase_eq
          exact ⟨0, horig_inj hbase_eq⟩
        · exfalso
          have h1 := (hbase_mem x₀ hx₀_keep).2 hsx
          obtain ⟨z, hz, h2⟩ := (hbase_mem y₀ hy₀_keep).1 hsy
          rw [h1, h2] at hbase_eq
          have := horig_inj hbase_eq; subst this; rw [hsx] at hz; cases hz
        · exfalso
          obtain ⟨z, hz, h1⟩ := (hbase_mem x₀ hx₀_keep).1 hsx
          have h2 := (hbase_mem y₀ hy₀_keep).2 hsy
          rw [h1, h2] at hbase_eq
          have := horig_inj hbase_eq; subst this; rw [hsy] at hz; cases hz
        · dsimp only [baseCid] at hbase_eq
          simp only [hsx, hsy, ↓reduceDIte] at hbase_eq
          obtain ⟨k, hk⟩ := (hcr'.cid_eq_iff _ _).mp hbase_eq
          obtain ⟨m, hm⟩ := hsurv_iter (e.symm ⟨x₀, hsx⟩) k
          rw [hk] at hm
          simp only [Equiv.apply_symm_apply] at hm
          exact ⟨m, hm⟩
      obtain ⟨k1, hk1⟩ := orbit_symm succ hx₀_orb
      obtain ⟨k2, hk2⟩ := hxy₀
      obtain ⟨k3, hk3⟩ := hy₀_orb
      exact ⟨k3 + k2 + k1, by
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2, hk3]⟩
    · rintro ⟨k, rfl⟩; exact (hcid_iter x k).symm
  have hclen_eq_sum : ∀ x : Fin L,
      clen x = (Finset.univ.filter fun y => cid y = cid x).sum w := by
    intro x
    let x₀ := if inI x then succ.symm x else x
    have hx₀_keep : inI x₀ = false := by
      dsimp only [x₀]; cases h : inI x
      · simp [h]
      · simp [hpred_not_inI x h]
    have hclen_x : clen x = baseClen x₀ := by
      dsimp only [clen, x₀]; cases h : inI x <;> simp
    have hcid_x : cid x = cid x₀ := by
      dsimp only [cid, x₀]; cases h : inI x
      · simp [h]
      · simp [hpred_not_inI x h]
    rw [hclen_x, hcid_x]
    by_cases hsurv : isSurvOf succ inI x₀ = true
    · dsimp only [baseClen]; simp only [hsurv, ↓reduceDIte]
      let i₀ := e.symm ⟨x₀, hsurv⟩
      rw [hcr'.clen_eq_sum i₀]
      let B : Finset (Fin (survList succ inI).length) :=
        Finset.univ.filter fun j => cid' j = cid' i₀
      have hsplit_w : ∀ j : Fin (survList succ inI).length,
          wJumpOf succ w inI (e j).val =
            w (e j).val + if inI (succ (e j).val) then w (succ (e j).val) else 0 := fun j => by
        dsimp only [wJumpOf]; split_ifs <;> omega
      simp_rw [hsplit_w, Finset.sum_add_distrib]
      let A1 : Finset (Fin L) := B.image fun j => (e j).val
      let A2 : Finset (Fin L) :=
        (B.filter fun j => inI (succ (e j).val) = true).image fun j => succ (e j).val
      have hs1 : B.sum (fun j => w (e j).val) = A1.sum w := by
        rw [Finset.sum_image]
        intro a _ b _ h; exact e.injective (Subtype.ext h)
      have hs2 : B.sum (fun j => if inI (succ (e j).val) then w (succ (e j).val) else 0) =
          A2.sum w := by
        rw [← Finset.sum_filter, Finset.sum_image]
        intro a _ b _ h; exact e.injective (Subtype.ext (succ.injective h))
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [A1, A2, Finset.mem_image, Finset.mem_filter] at hu1 hu2
        obtain ⟨a, _, rfl⟩ := hu1
        obtain ⟨b, ⟨_, hb⟩, heq⟩ := hu2
        have ha := (e a).2
        simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [heq] at hb; exact Bool.false_ne_true (ha.1.symm.trans hb)
      rw [hs1, hs2, ← Finset.sum_union hdisj]
      congr 1
      ext y
      simp only [Finset.mem_union, A1, A2, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hjI⟩, rfl⟩)
        · have hj_keep : inI (e j).val = false := by
            have := (e j).2; simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1
          dsimp only [cid]; simp only [hj_keep, hx₀_keep, Bool.false_eq_true, ↓reduceIte]
          dsimp only [baseCid]; simp only [(e j).2, hsurv, ↓reduceDIte]
          simpa [i₀] using hj
        · rw [hcid_succ]
          have hj_keep : inI (e j).val = false := by
            have := (e j).2; simp only [isSurvOf, Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1
          dsimp only [cid]; simp only [hj_keep, hx₀_keep, Bool.false_eq_true, ↓reduceIte]
          dsimp only [baseCid]; simp only [(e j).2, hsurv, ↓reduceDIte]
          simpa [i₀] using hj
      · intro hy_cid
        cases hyI : inI y
        · have hy_surv : isSurvOf succ inI y = true := by
            by_contra hns
            have hns' : isSurvOf succ inI y = false := Bool.eq_false_iff.mpr hns
            have h1 := (hbase_mem y hyI).2 hns'
            obtain ⟨z, hz, h2⟩ := (hbase_mem x₀ hx₀_keep).1 hsurv
            dsimp only [cid] at hy_cid
            simp only [hyI, hx₀_keep, Bool.false_eq_true, ↓reduceIte, h1, h2] at hy_cid
            have := horig_inj hy_cid; subst this; rw [hns'] at hz; cases hz
          left
          refine ⟨e.symm ⟨y, hy_surv⟩, ?_, by simp⟩
          dsimp only [cid] at hy_cid
          simp only [hyI, hx₀_keep, Bool.false_eq_true, ↓reduceIte] at hy_cid
          dsimp only [baseCid] at hy_cid
          simp only [hy_surv, hsurv, ↓reduceDIte] at hy_cid
          exact hy_cid
        · right
          have hp_keep : inI (succ.symm y) = false := hpred_not_inI y hyI
          have hp_cid : cid (succ.symm y) = cid x₀ := by
            rw [← hcid_succ (succ.symm y), Equiv.apply_symm_apply]; exact hy_cid
          have hp_surv : isSurvOf succ inI (succ.symm y) = true := by
            by_contra hns
            have hns' : isSurvOf succ inI (succ.symm y) = false := Bool.eq_false_iff.mpr hns
            have h1 := (hbase_mem (succ.symm y) hp_keep).2 hns'
            obtain ⟨z, hz, h2⟩ := (hbase_mem x₀ hx₀_keep).1 hsurv
            dsimp only [cid] at hp_cid
            simp only [hp_keep, hx₀_keep, Bool.false_eq_true, ↓reduceIte, h1, h2] at hp_cid
            have := horig_inj hp_cid; subst this; rw [hns'] at hz; cases hz
          refine ⟨e.symm ⟨succ.symm y, hp_surv⟩, ⟨?_, by simp [hyI]⟩, by simp⟩
          dsimp only [cid] at hp_cid
          simp only [hp_keep, hx₀_keep, Bool.false_eq_true, ↓reduceIte] at hp_cid
          dsimp only [baseCid] at hp_cid
          simp only [hp_surv, hsurv, ↓reduceDIte] at hp_cid
          exact hp_cid
    · -- Retired 2-cycle: `jumpOf succ inI x₀ = x₀`, orbit is `{x₀, succ x₀}`
      have hjeq : jumpOf succ inI x₀ = x₀ := by
        have h := hsurv
        simp only [isSurvOf, hx₀_keep, Bool.not_false, Bool.true_and, decide_eq_true_eq,
          not_not] at h
        exact h
      have hsxI : inI (succ x₀) = true := by
        by_contra hne
        have hf := Bool.eq_false_iff.mpr hne
        simp only [jumpOf, hf, Bool.false_eq_true, ↓reduceIte] at hjeq
        exact hfpf x₀ hjeq
      have hssx : succ (succ x₀) = x₀ := by simpa [jumpOf, hsxI] using hjeq
      have hfilt : (Finset.univ.filter fun y => cid y = cid x₀) = {x₀, succ x₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcid_eq_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk⟩
          obtain ⟨k', hk'⟩ := orbit_symm succ ⟨k, hk⟩
          subst hk'
          have hpar : ∀ n : ℕ, (succ^[n]) x₀ = x₀ ∨ (succ^[n]) x₀ = succ x₀ := by
            intro n; induction n with
            | zero => exact Or.inl rfl
            | succ n ih =>
                rw [Function.iterate_succ_apply']
                rcases ih with h | h
                · exact Or.inr (by rw [h])
                · exact Or.inl (by rw [h, hssx])
          exact hpar k'
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, hssx⟩
      dsimp only [baseClen]
      rw [dite_eq_right_of_eq_false (eq_false hsurv), hfilt, Finset.sum_pair (hfpf x₀).symm]
      simp [wJumpOf, hsxI]
  refine ⟨hcid_succ, hclen_succ, ?_, ?_, hrank_succ, hcid_eq_iff, hclen_eq_sum, ?_⟩
  · intro x; dsimp only [clen]; split_ifs <;> exact hbase_clen_pos _
  · intro x; dsimp only [rank, clen]; split_ifs
    · exact Nat.mod_lt _ (hbase_clen_pos _)
    · exact hbase_rank_lt _
  · intro x; dsimp only [cid]; split_ifs with hx
    · have hp := hpred_not_inI x hx
      cases hsurv : isSurvOf succ inI (succ.symm x)
      · exact ⟨succ.symm x, (hbase_mem _ hp).2 hsurv⟩
      · obtain ⟨z, _, hz⟩ := (hbase_mem _ hp).1 hsurv; exact ⟨z, hz⟩
    · have hx' : inI x = false := Bool.eq_false_iff.mpr hx
      cases hsurv : isSurvOf succ inI x
      · exact ⟨x, (hbase_mem _ hx').2 hsurv⟩
      · obtain ⟨z, _, hz⟩ := (hbase_mem _ hx').1 hsurv; exact ⟨z, hz⟩

end Papers.arxiv_2210_13057
