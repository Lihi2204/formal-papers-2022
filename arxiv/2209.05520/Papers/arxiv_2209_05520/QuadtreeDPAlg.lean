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

public import Papers.arxiv_2209_05520.QuadtreeDPLeafAlg
public import Papers.arxiv_2209_05520.QuadtreeDPGluePoly
public import Papers.arxiv_2209_05520.QuadtreeSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Arora–Asano Bounded-Tours Dynamic Program (`runShiftDP`)

Combines leaf tables (`QuadtreeDPLeafAlg`) with single-color gluing (`QuadtreeDPGluePoly`) across
all `2 * L.size` levels of the dyadic dissection tree:
- `glueK`, `mergeBoxEntries`: merges sibling `K`-color DP tables with minimum-cost deduplication.
- `pairAdjacent`, `dpLevelStep`, `dissectionLeaves`, `runShiftDP`: bottom-up level iteration via
  `ComputableInPolyTime.iterateWith_spec`, using `2 ^ (2 * L.size) ≤ (2 * L + 1) ^ 2` for an
  unconditional polynomial size bound in unary `L`.
- `extractRootSol`: extracts the minimum-cost feasible `≤ K`-tour CVRP solution from the root DP
  table, together with `computableInPolyTime_extractRootSol`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### `K`-Color Gluing and Sibling Table Merge (`glueK`, `mergeBoxEntries`) -/

/-- Glues `K` colors componentwise across a split of direction `isVert` by recursion on the
constant tour count `K`. -/
@[expose] def glueK (m0 rSide maxDem : ℕ) (isVert : Bool) :
    ℕ → List ColorState → List (List (List (Option ℕ))) →
    List ColorState → List (List (List (Option ℕ))) →
    List (List ColorState × List (List (List (Option ℕ))))
  | 0, _, _, _, _ => [([], [])]
  | k + 1, s1, w1, s2, w2 =>
    let c1 := (s1.headD (((0, false), []), 0), w1.headD [])
    let c2 := (s2.headD (((0, false), []), 0), w2.headD [])
    let headOpts := glueColorStep m0 rSide maxDem isVert c1 c2
    let restOpts := glueK m0 rSide maxDem isVert k s1.tail w1.tail s2.tail w2.tail
    headOpts.flatMap fun h => restOpts.map fun r => (h.1 :: r.1, h.2 :: r.2)

@[simp] theorem glueK_zero (m0 rSide maxDem : ℕ) (isVert : Bool)
    (s1 : List ColorState) (w1 : List (List (List (Option ℕ))))
    (s2 : List ColorState) (w2 : List (List (List (Option ℕ)))) :
    glueK m0 rSide maxDem isVert 0 s1 w1 s2 w2 = [([], [])] := rfl

theorem glueK_succ (m0 rSide maxDem : ℕ) (isVert : Bool) (k : ℕ)
    (s1 : List ColorState) (w1 : List (List (List (Option ℕ))))
    (s2 : List ColorState) (w2 : List (List (List (Option ℕ)))) :
    glueK m0 rSide maxDem isVert (k + 1) s1 w1 s2 w2 =
      let c1 := (s1.headD (((0, false), []), 0), w1.headD [])
      let c2 := (s2.headD (((0, false), []), 0), w2.headD [])
      let headOpts := glueColorStep m0 rSide maxDem isVert c1 c2
      let restOpts := glueK m0 rSide maxDem isVert k s1.tail w1.tail s2.tail w2.tail
      headOpts.flatMap fun h => restOpts.map fun r => (h.1 :: r.1, h.2 :: r.2) := rfl

/-- Merges sibling DP tables `t1` and `t2` across a split of direction `isVert`, deduplicating by
`K`-color state and retaining minimum integer-scaled cost. -/
@[expose] def mergeBoxEntries (K rSide m0 maxDem : ℕ) (isVert : Bool)
    (t1 t2 : List DPEntry) : List DPEntry :=
  dedupKeepMin (t1.flatMap fun e1 =>
    t2.flatMap fun e2 =>
      (glueK m0 rSide maxDem isVert K e1.1 e1.2.2 e2.1 e2.2.2).map fun res =>
        (res.1, (e1.2.1 + e2.2.1, res.2)))

theorem mergeBoxEntries_eq (K rSide m0 maxDem : ℕ) (isVert : Bool) (t1 t2 : List DPEntry) :
    mergeBoxEntries K rSide m0 maxDem isVert t1 t2 =
      dedupKeepMin (t1.flatMap fun e1 =>
        t2.flatMap fun e2 =>
          (glueK m0 rSide maxDem isVert K e1.1 e1.2.2 e2.1 e2.2.2).map fun res =>
            (res.1, (e1.2.1 + e2.2.1, res.2))) := rfl

/-- One bottom-up level step of the Arora–Asano DP on `(isVert, levelTables)`. -/
@[expose] def dpLevelStep (K rSide m0 maxDem : ℕ) (st : Bool × List (List DPEntry)) :
    Bool × List (List DPEntry) :=
  (!st.1, (pairAdjacent st.2).map fun p => mergeBoxEntries K rSide m0 maxDem st.1 p.1 p.2)

theorem dpLevelStep_eq (K rSide m0 maxDem : ℕ) (st : Bool × List (List DPEntry)) :
    dpLevelStep K rSide m0 maxDem st =
      (!st.1,
        (pairAdjacent st.2).map fun p => mergeBoxEntries K rSide m0 maxDem st.1 p.1 p.2) := rfl

/-- Dissection leaves for a bounding square of half-width `L` (`2 * L.size` splits). -/
@[expose] def dissectionLeaves (L : ℕ) : List DBox :=
  splitLevel^[2 * L.size] [rootDBox L]

theorem dissectionLeaves_eq (L : ℕ) :
    dissectionLeaves L = splitLevel^[2 * L.size] [rootDBox L] := rfl

/-- Executes the full bottom-up Arora–Asano `K`-color DP for a single grid shift and returns the
root box DP table. -/
@[expose] def runShiftDP (K rSide : ℕ) (prec L m0 maxDem : ℕ) (depotCell : ℕ × ℕ)
    (items : List ((ℕ × ℕ) × (ℕ × ℕ))) : List DPEntry :=
  let leaves := dissectionLeaves L
  let initTbl := leaves.map (leafBoxEntries K rSide prec m0 maxDem depotCell items)
  let finalSt := (dpLevelStep K rSide m0 maxDem)^[2 * L.size] (false, initTbl)
  finalSt.2.headD []

theorem runShiftDP_eq (K rSide : ℕ) (prec L m0 maxDem : ℕ) (depotCell : ℕ × ℕ)
    (items : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    runShiftDP K rSide prec L m0 maxDem depotCell items =
      let leaves := dissectionLeaves L
      let initTbl := leaves.map (leafBoxEntries K rSide prec m0 maxDem depotCell items)
      let finalSt := (dpLevelStep K rSide m0 maxDem)^[2 * L.size] (false, initTbl)
      finalSt.2.headD [] := rfl

/-- Extracts the minimum-cost all-closed `K`-color root DP entry and rotates each tour so it starts
at the depot, dropping empty tours. -/
@[expose] def extractRootSol (K : ℕ) (tbl : List DPEntry) : Option (ℕ × CVRPSolution) :=
  let good := tbl.filter fun e =>
    decide (e.1.length = K) &&
      e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2
  match good with
  | [] => none
  | hd :: tl =>
    let best := argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd tl
    let tours := (best.2.2.map fun ws => rotateClosedToTour (ws.headD [])).filter
      fun t => !t.isEmpty
    some (best.2.1, tours)

theorem extractRootSol_eq (K : ℕ) (tbl : List DPEntry) :
    extractRootSol K tbl =
      let good := tbl.filter fun e =>
        decide (e.1.length = K) &&
          e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2
      match good with
      | [] => none
      | hd :: tl =>
        let best := argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd tl
        let tours := (best.2.2.map fun ws => rotateClosedToTour (ws.headD [])).filter
          fun t => !t.isEmpty
        some (best.2.1, tours) := rfl

/-! ### Pure Syntactic Size Invariants for `glueColorStep`, `leafBoxEntries`, and `dpLevelStep` -/

/-- Purely syntactic size invariant for a single-color `(st, ws)` pair used to certify uniform
polynomial intermediate-state size in `iterateWith_spec`. -/
@[expose] def ColorRawInv (m0 rSide maxDem maxFlLen : ℕ) (validIdx : ℕ → Prop)
    (c : ColorState × List (List (Option ℕ))) : Prop :=
  c.1 ∈ allColorStates m0 rSide maxDem ∧
  c.2.length ≤ 2 * rSide + 1 ∧
  c.2.flatten.length ≤ maxFlLen ∧
  ∀ w ∈ c.2, ∀ o ∈ w, ∀ j, o = some j → validIdx j

private theorem contractOne_raw_perm {k : ℕ} {segs : List GlueSeg} {st : ContractState}
    (h : contractOne k (Sum.inl segs) = some st) :
    (match st with
      | Sum.inl segs' => (segs'.map Prod.snd).flatten
      | Sum.inr w => w).Perm (segs.map Prod.snd).flatten := by
  rw [contractOne_inl] at h
  dsimp only at h
  set inc := segs.filter fun e => decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k))
  set rest := segs.filter fun e => !decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k))
  have hpart : (inc ++ rest).Perm segs := by
    have h1 := List.perm_append_comm (l₁ := inc) (l₂ := rest)
    have h2 : (rest ++ inc).Perm segs := by
      have hp : ∀ (l : List GlueSeg) (p : GlueSeg → Bool),
          (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
        intro l p; induction l with
        | nil => simp
        | cons a as ih =>
          cases hpa : p a <;>
            simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
              Bool.false_eq_true, List.cons_append]
          · exact ih.cons a
          · exact List.perm_middle.trans (ih.cons a)
      exact hp segs (fun e => decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k)))
    exact h1.trans h2
  have hfl_part : ((inc.map Prod.snd).flatten ++ (rest.map Prod.snd).flatten).Perm
      (segs.map Prod.snd).flatten := by
    rw [← List.flatten_append, ← List.map_append]
    exact (hpart.map Prod.snd).flatten
  cases hinc : inc with
  | nil => rw [hinc] at h; simp at h
  | cons s0 r0 =>
    cases r0 with
    | nil =>
      rcases s0 with ⟨⟨u, v⟩, w⟩
      rw [hinc] at h
      by_cases hc : u = (0, k) ∧ v = (0, k) ∧ rest.isEmpty = true
      · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hrest0 : rest = [] := List.isEmpty_iff.mp hc.2.2
        rw [hinc, hrest0] at hfl_part
        simpa using hfl_part
      · simp only [hc, ↓reduceIte] at h; cases h
    | cons s1 r1 =>
      cases r1 with
      | nil =>
        rcases s0 with ⟨⟨u1, v1⟩, w1⟩
        rcases s1 with ⟨⟨u2, v2⟩, w2⟩
        rw [hinc] at h
        by_cases hbad : (u1 = (0, k) ∧ v1 = (0, k)) ∨ (u2 = (0, k) ∧ v2 = (0, k))
        · simp only [hbad, ↓reduceIte] at h; cases h
        · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hwa : (if v1 = (0, k) then (u1, w1) else (v1, w1.reverse)).2.Perm w1 := by
            split_ifs
            · exact List.Perm.refl _
            · exact List.reverse_perm _
          have hwb : (if u2 = (0, k) then (v2, w2) else (u2, w2.reverse)).2.Perm w2 := by
            split_ifs
            · exact List.Perm.refl _
            · exact List.reverse_perm _
          rw [hinc] at hfl_part
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.append_assoc] at hfl_part ⊢
          exact (hwa.append (hwb.append (List.Perm.refl _))).trans hfl_part
      | cons s2 r2 => rw [hinc] at h; simp at h

private theorem contractAll_raw_perm (a : ℕ) {segs : List GlueSeg} {st : ContractState}
    (h : contractAll a segs = some st) :
    (match st with
      | Sum.inl segs' => (segs'.map Prod.snd).flatten
      | Sum.inr w => w).Perm (segs.map Prod.snd).flatten := by
  induction a generalizing st with
  | zero =>
    rw [contractAll_eq] at h; simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h
    subst h; exact List.Perm.refl _
  | succ a ih =>
    rw [contractAll_eq] at h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hprev :
        (List.range a).foldl (fun s k => s.bind (contractOne k)) (some (Sum.inl segs)) with
    | none => rw [hprev] at h; simp at h
    | some st0 =>
      rw [hprev] at h
      have hih := ih (st := st0) hprev
      cases st0 with
      | inr w => simp at h
      | inl segs0 => exact (contractOne_raw_perm h).trans hih

theorem glueColorStep_rawInv {m0 rSide maxDem maxL1 maxL2 : ℕ} {validIdx : ℕ → Prop}
    {isVert : Bool} {c1 c2 cP : ColorState × List (List (Option ℕ))}
    (h1 : ColorRawInv m0 rSide maxDem maxL1 validIdx c1)
    (h2 : ColorRawInv m0 rSide maxDem maxL2 validIdx c2)
    (hmem : cP ∈ glueColorStep m0 rSide maxDem isVert c1 c2) :
    ColorRawInv m0 rSide maxDem (maxL1 + maxL2) validIdx cP := by
  rw [glueColorStep_eq] at hmem; dsimp only at hmem
  by_cases hdem : maxDem < c1.1.2 + c2.1.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdem)] at hmem; simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false hdem)] at hmem
  by_cases h00 : c1.1.1.1.1 = 0 ∧ c2.1.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h00)] at hmem
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨mem_allColorStates_zero _ _ _, by simp, by simp, fun _ h => by simp at h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h00)] at hmem
  by_cases h10 : c1.1.1.1.1 = 1 ∧ c2.1.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h10)] at hmem
    split_ifs at hmem with hhd1
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨mem_allColorStates_closed (by omega), h1.2.1,
        h1.2.2.1.trans (Nat.le_add_right _ _), h1.2.2.2⟩
    · simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false h10)] at hmem
  by_cases h01 : c1.1.1.1.1 = 0 ∧ c2.1.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h01)] at hmem
    split_ifs at hmem with hhd2
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact ⟨mem_allColorStates_closed (by omega), h2.2.1,
        h2.2.2.1.trans (Nat.le_add_left _ _), h2.2.2.2⟩
    · simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false h01)] at hmem
  by_cases h1x : c1.1.1.1.1 = 1 ∨ c2.1.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1x)] at hmem; simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1x)] at hmem
  split at hmem
  · simp at hmem
  · split at hmem
    · simp at hmem
    · rw [List.mem_filterMap] at hmem
      obtain ⟨π, _, hres⟩ := hmem
      split at hres
      · simp at hres
      · set raw1 := (c1.1.1.2.zip c1.2).map fun e =>
          ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
        set raw2 := (c2.1.1.2.zip c2.2).map fun e =>
          ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
        have hzip_sub : ∀ {α β : Type} (l1 : List α) (l2 : List β),
            ∀ x ∈ (l1.zip l2).map Prod.snd, x ∈ l2 := by
          intro _ _ l1 l2 x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact (List.of_mem_zip hp).2
        have hzip_len : ∀ (l1 : List (ℕ × ℕ)) (l2 : List (List (Option ℕ))),
            ((l1.zip l2).map Prod.snd).flatten.length ≤ l2.flatten.length := by
          intro l1; induction l1 with
          | nil => intro _; simp
          | cons a as ih =>
            intro l2; cases l2 with
            | nil => simp
            | cons b bs =>
              simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons, List.length_append]
              have := ih bs; omega
        have hraw1_snd : raw1.map Prod.snd = (c1.1.1.2.zip c1.2).map Prod.snd := by
          simp [raw1, List.map_map]
        have hraw2_snd : raw2.map Prod.snd = (c2.1.1.2.zip c2.2).map Prod.snd := by
          simp [raw2, List.map_map]
        have hsegs_snd :
            ∀ (f : ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ)) × ℕ →
                GlueEnd × GlueEnd)
              (r : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ))),
            (r.zipIdx.map fun pe => (f pe, pe.1.2)).map Prod.snd = r.map Prod.snd := by
          intro f r
          rw [List.map_map]
          apply List.ext_getElem (by simp)
          intro i h1' h2'; simp
        cases hc : contractAll _ _ with
        | none => rw [hc] at hres; simp at hres
        | some st =>
          rw [hc] at hres
          have hperm := contractAll_raw_perm _ hc
          rw [List.map_append, List.flatten_append, hsegs_snd, hsegs_snd, hraw1_snd, hraw2_snd]
            at hperm
          have hfl_bound : (match st with
              | Sum.inl segs' => (segs'.map Prod.snd).flatten
              | Sum.inr w => w).length ≤ maxL1 + maxL2 := by
            rw [hperm.length_eq, List.length_append]
            have ha := (hzip_len c1.1.1.2 c1.2).trans h1.2.2.1
            have hb := (hzip_len c2.1.1.2 c2.2).trans h2.2.2.1
            omega
          have hmem_idx : ∀ o ∈ (match st with
              | Sum.inl segs' => (segs'.map Prod.snd).flatten
              | Sum.inr w => w), ∀ j, o = some j → validIdx j := by
            intro o ho j hj
            have hm := hperm.mem_iff.mp ho
            rcases List.mem_append.mp hm with hm1 | hm2
            · obtain ⟨w, hw, how⟩ := List.mem_flatten.mp hm1
              exact h1.2.2.2 w (hzip_sub _ _ w hw) o how j hj
            · obtain ⟨w, hw, how⟩ := List.mem_flatten.mp hm2
              exact h2.2.2.2 w (hzip_sub _ _ w hw) o how j hj
          cases st with
          | inr w =>
            dsimp only at hres
            split at hres
            · simp only [Option.some.injEq] at hres; subst hres
              refine ⟨mem_allColorStates_closed (by omega), by simp, by simpa using hfl_bound, ?_⟩
              intro w' hw' o ho j hj
              simp only [List.mem_singleton] at hw'; subst hw'
              exact hmem_idx o ho j hj
            · simp at hres
          | inl finalSegs =>
            dsimp only at hres
            split at hres
            · simp at hres
            · split at hres
              · rename_i _ hvp
                simp only [Option.some.injEq] at hres; subst hres
                set sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
                have hp_mem : sorted.map Prod.fst ∈ allValidPairs m0 rSide :=
                  sortPairSegs_mem_allValidPairs hvp
                have hplen : (sorted.map Prod.snd).length ≤ 2 * rSide + 1 := by
                  rw [validPairs_eq] at hvp
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
                  simp only [List.length_map] at hvp ⊢; omega
                have hsp : (sorted.map Prod.snd).flatten.Perm
                    (finalSegs.map Prod.snd).flatten := by
                  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β),
                      l.flatMap f = (l.map f).flatten := by
                    intro _ _ l f; induction l with
                    | nil => simp
                    | cons a as ih => simp [ih]
                  have h0 := sortPairSegs_flatten_perm
                    (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
                  rw [hfm, hfm] at h0
                  have hmap_snd :
                      ((finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2)).map Prod.snd) =
                      finalSegs.map Prod.snd := by rw [List.map_map]; rfl
                  simpa only [sorted, hmap_snd] using h0
                refine ⟨mem_allColorStates_open hp_mem (by omega), hplen, ?_, ?_⟩
                · rw [hsp.length_eq]; exact hfl_bound
                · intro w hw o ho j hj
                  exact hmem_idx o (hsp.mem_iff.mp (List.mem_flatten.mpr ⟨w, hw, ho⟩)) j hj
              · simp at hres

/-- Purely syntactic invariant for a `K`-color DP table `tbl` at level `i`. -/
@[expose] def TableRawInv (K m0 rSide maxDem maxCost maxFlLen : ℕ) (validIdx : ℕ → Prop)
    (tbl : List DPEntry) : Prop :=
  (tbl.map Prod.fst).Nodup ∧
  ∀ e ∈ tbl,
    e.1.length = K ∧ e.2.2.length = K ∧ e.2.1 ≤ maxCost ∧
    ∀ c < K,
      ColorRawInv m0 rSide maxDem maxFlLen validIdx
        (e.1.getD c (((0, false), []), 0), e.2.2.getD c [])

theorem glueK_rawInv {m0 rSide maxDem maxL1 maxL2 : ℕ} {validIdx : ℕ → Prop} {isVert : Bool} :
    ∀ (k : ℕ) (s1 : List ColorState) (w1 : List (List (List (Option ℕ))))
      (s2 : List ColorState) (w2 : List (List (List (Option ℕ)))),
      s1.length = k → w1.length = k → s2.length = k → w2.length = k →
      (∀ c < k,
        ColorRawInv m0 rSide maxDem maxL1 validIdx
          (s1.getD c (((0, false), []), 0), w1.getD c [])) →
      (∀ c < k,
        ColorRawInv m0 rSide maxDem maxL2 validIdx
          (s2.getD c (((0, false), []), 0), w2.getD c [])) →
      ∀ res ∈ glueK m0 rSide maxDem isVert k s1 w1 s2 w2,
        res.1.length = k ∧ res.2.length = k ∧
        ∀ c < k,
          ColorRawInv m0 rSide maxDem (maxL1 + maxL2) validIdx
            (res.1.getD c (((0, false), []), 0), res.2.getD c []) := by
  intro k
  induction k with
  | zero =>
    intro s1 w1 s2 w2 _ _ _ _ _ _ res hres
    simp only [glueK, List.mem_singleton] at hres; subst hres
    exact ⟨rfl, rfl, fun _ hc => by omega⟩
  | succ k ih =>
    intro s1 w1 s2 w2 hs1 hw1 hs2 hw2 h1 h2 res hres
    cases s1 with | nil => simp at hs1 | cons a1 as1 =>
    cases w1 with | nil => simp at hw1 | cons b1 bs1 =>
    cases s2 with | nil => simp at hs2 | cons a2 as2 =>
    cases w2 with | nil => simp at hw2 | cons b2 bs2 =>
    simp only [glueK, List.headD_cons, List.tail_cons, List.mem_flatMap, List.mem_map] at hres
    obtain ⟨hd, hhd, tl, htl, rfl⟩ := hres
    have hhd_inv := glueColorStep_rawInv
      (by simpa only [List.getD_cons_zero] using h1 0 (Nat.zero_lt_succ k))
      (by simpa only [List.getD_cons_zero] using h2 0 (Nat.zero_lt_succ k)) hhd
    have htl_inv := ih as1 bs1 as2 bs2 (by simpa using hs1) (by simpa using hw1)
      (by simpa using hs2) (by simpa using hw2)
      (fun c hc => by simpa only [List.getD_cons_succ] using h1 (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using h2 (c + 1) (Nat.succ_lt_succ hc))
      tl htl
    refine ⟨by simp [htl_inv.1], by simp [htl_inv.2.1], fun c hc => ?_⟩
    cases c with
    | zero => simpa only [List.getD_cons_zero] using hhd_inv
    | succ c =>
      simpa only [List.getD_cons_succ] using htl_inv.2.2 c (Nat.lt_of_succ_lt_succ hc)

theorem mergeBoxEntries_rawInv {K rSide m0 maxDem maxC1 maxC2 maxL1 maxL2 : ℕ}
    {validIdx : ℕ → Prop} {isVert : Bool} {t1 t2 : List DPEntry}
    (h1 : TableRawInv K m0 rSide maxDem maxC1 maxL1 validIdx t1)
    (h2 : TableRawInv K m0 rSide maxDem maxC2 maxL2 validIdx t2) :
    TableRawInv K m0 rSide maxDem (maxC1 + maxC2) (maxL1 + maxL2) validIdx
      (mergeBoxEntries K rSide m0 maxDem isVert t1 t2) := by
  unfold mergeBoxEntries
  refine ⟨nodup_map_fst_dedupKeepMin _, fun e he => ?_⟩
  have hmem := mem_dedupKeepMin_imp he
  rw [List.mem_flatMap] at hmem; obtain ⟨e1, he1, hmem2⟩ := hmem
  rw [List.mem_flatMap] at hmem2; obtain ⟨e2, he2, hmem3⟩ := hmem2
  rw [List.mem_map] at hmem3; obtain ⟨res, hres, rfl⟩ := hmem3
  obtain ⟨hs1, hw1, hc1, hcol1⟩ := h1.2 e1 he1
  obtain ⟨hs2, hw2, hc2, hcol2⟩ := h2.2 e2 he2
  obtain ⟨hr1, hr2, hrcol⟩ := glueK_rawInv K e1.1 e1.2.2 e2.1 e2.2.2 hs1 hw1 hs2 hw2 hcol1 hcol2
    res hres
  exact ⟨hr1, hr2, by dsimp only; omega, hrcol⟩

private theorem leafDetourWalks_flatten_le (prec m0 : ℕ) (b : DBox) (ps : List (ℕ × ℕ))
    (visFlag : Bool) (visList : List (Option ℕ)) :
    (leafDetourWalks prec m0 b ps visFlag visList).flatten.length ≤ visList.length ∧
    ∀ w ∈ leafDetourWalks prec m0 b ps visFlag visList, ∀ o ∈ w, o ∈ visList := by
  cases visFlag with
  | false =>
    rw [leafDetourWalks_eq]
    simp only [Bool.not_false, ↓reduceIte, List.flatten_replicate_nil, List.length_nil,
      Nat.zero_le, true_and]
    intro w hw o ho
    rw [List.mem_replicate] at hw
    rw [hw.2] at ho; simp at ho
  | true =>
    cases hps : ps.length with
    | zero =>
      rw [leafDetourWalks_eq]
      simp [hps]
    | succ m =>
      have hperm := leafDetourWalks_flatten_perm (prec := prec) (m0 := m0) (b := b) (pairs := ps)
        (vis := true) (visList := visList) (by simp) (fun _ => by omega)
      refine ⟨by rw [hperm.length_eq], fun w hw o ho => ?_⟩
      exact hperm.mem_iff.mp (List.mem_flatten.mpr ⟨w, hw, ho⟩)

private theorem leafColorOptions_rawInv {prec m0 rSide maxDem : ℕ} {b : DBox}
    {isDepot hasTerm : Bool} {d maxFl : ℕ} {vis : List (Option ℕ)} {validIdx : ℕ → Prop}
    (hd : d ≤ maxDem) (hvis_len : vis.length ≤ maxFl)
    (hvis_idx : ∀ o ∈ vis, ∀ j, o = some j → validIdx j)
    {o : ColorState × (ℕ × List (List (Option ℕ)))}
    (ho : o ∈ leafColorOptions prec m0 b (allValidPairs m0 rSide) isDepot hasTerm d vis) :
    ColorRawInv m0 rSide maxDem (maxFl + 1) validIdx (o.1, o.2.2) := by
  have hps_len : ∀ ps ∈ allValidPairs m0 rSide, ps.length ≤ 2 * rSide := fun ps hps => by
    rw [allValidPairs_eq] at hps
    have hvp := (List.mem_filter.mp hps).2
    rw [validPairs_eq] at hvp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
    exact hvp.1.1.2
  rw [leafColorOptions_eq] at ho
  split_ifs at ho with hdep hht
  · rcases List.mem_cons.mp ho with rfl | ho'
    · refine ⟨mem_allColorStates_closed hd, by simp, by simp; omega, ?_⟩
      intro w hw x hx j hj
      simp only [List.mem_singleton] at hw; subst hw
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases hj
      · exact hvis_idx x hx' j hj
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho'
      obtain ⟨hfl, hmem⟩ := leafDetourWalks_flatten_le prec m0 b ps true (none :: vis)
      refine ⟨mem_allColorStates_open hps hd, ?_, ?_, ?_⟩
      · rw [leafDetourWalks_length]; have := hps_len ps hps; omega
      · exact hfl.trans (by simp; omega)
      · intro w hw x hx j hj
        rcases List.mem_cons.mp (hmem w hw x hx) with rfl | hx'
        · cases hj
        · exact hvis_idx x hx' j hj
  · rcases List.mem_cons.mp ho with rfl | ho'
    · exact ⟨mem_allColorStates_zero _ _ _, by simp, by simp, fun _ h => by simp at h⟩
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho'
      obtain ⟨hfl, hmem⟩ := leafDetourWalks_flatten_le prec m0 b ps false []
      refine ⟨mem_allColorStates_open hps (Nat.zero_le _), ?_, ?_, ?_⟩
      · rw [leafDetourWalks_length]; have := hps_len ps hps; omega
      · exact hfl.trans (by simp)
      · intro w hw x hx; exact absurd (hmem w hw x hx) (by simp)
  · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hfl, hmem⟩ := leafDetourWalks_flatten_le prec m0 b ps true vis
    refine ⟨mem_allColorStates_open hps hd, ?_, ?_, ?_⟩
    · rw [leafDetourWalks_length]; have := hps_len ps hps; omega
    · exact hfl.trans (by omega)
    · intro w hw x hx j hj; exact hvis_idx x (hmem w hw x hx) j hj

private theorem expandLeafK_rawInv {prec m0 rSide maxDem maxFl : ℕ} {b : DBox} {isDepot : Bool}
    {validIdx : ℕ → Prop} :
    ∀ (k : ℕ) (bs : List Bool) (ds : List ℕ) (vs : List (List (Option ℕ))),
      bs.length = k → ds.length = k → vs.length = k →
      (∀ c < k, ds.getD c 0 ≤ maxDem) →
      (∀ c < k, (vs.getD c []).length ≤ maxFl) →
      (∀ c < k, ∀ o ∈ vs.getD c [], ∀ j, o = some j → validIdx j) →
      ∀ e ∈ expandLeafK prec m0 b (allValidPairs m0 rSide) isDepot k bs ds vs,
        e.1.length = k ∧ e.2.2.length = k ∧
        ∀ c < k,
          ColorRawInv m0 rSide maxDem (maxFl + 1) validIdx
            (e.1.getD c (((0, false), []), 0), e.2.2.getD c []) := by
  intro k; induction k with
  | zero =>
    intro bs ds vs _ _ _ _ _ _ e he
    simp only [expandLeafK_zero, List.mem_singleton] at he; subst he
    exact ⟨rfl, rfl, fun _ hc => by omega⟩
  | succ k ih =>
    intro bs ds vs hbs hds hvs hd_le hlen hidx e he
    cases bs with | nil => simp at hbs | cons b0 bs' =>
    cases ds with | nil => simp at hds | cons d0 ds' =>
    cases vs with | nil => simp at hvs | cons v0 vs' =>
    simp only [expandLeafK_succ, List.headD_cons, List.tail_cons, List.mem_flatMap,
      List.mem_map] at he
    obtain ⟨o, ho, r, hr, rfl⟩ := he
    have ho_inv := leafColorOptions_rawInv
      (by simpa only [List.getD_cons_zero] using hd_le 0 (Nat.zero_lt_succ k))
      (by simpa only [List.getD_cons_zero] using hlen 0 (Nat.zero_lt_succ k))
      (by simpa only [List.getD_cons_zero] using hidx 0 (Nat.zero_lt_succ k)) ho
    have hr_inv := ih bs' ds' vs' (by simpa using hbs) (by simpa using hds) (by simpa using hvs)
      (fun c hc => by simpa only [List.getD_cons_succ] using hd_le (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hlen (c + 1) (Nat.succ_lt_succ hc))
      (fun c hc => by simpa only [List.getD_cons_succ] using hidx (c + 1) (Nat.succ_lt_succ hc))
      r hr
    refine ⟨by simp [hr_inv.1], by simp [hr_inv.2.1], fun c hc => ?_⟩
    cases c with
    | zero => simpa only [List.getD_cons_zero] using ho_inv
    | succ c =>
      simpa only [List.getD_cons_succ] using hr_inv.2.2 c (Nat.lt_of_succ_lt_succ hc)

private theorem mem_length_le_flatten {α : Type} {l : List (List α)} {w : List α} (hw : w ∈ l) :
    w.length ≤ l.flatten.length := by
  induction l with
  | nil => simp at hw
  | cons a as ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hw with rfl | hw'
    · omega
    · have := ih hw'; omega

private theorem leafBoxEntries_rawInv {K rSide prec m0 maxDem maxCost : ℕ}
    {depotCell : ℕ × ℕ} {items : List ((ℕ × ℕ) × (ℕ × ℕ))} {b : DBox}
    (hcost : ∀ e ∈ leafBoxEntries K rSide prec m0 maxDem depotCell items b, e.2.1 ≤ maxCost) :
    TableRawInv K m0 rSide maxDem maxCost (items.length + 1)
      (fun j => j ∈ items.map fun it => it.2.1)
      (leafBoxEntries K rSide prec m0 maxDem depotCell items b) := by
  rw [leafBoxEntries_eq]
  refine ⟨nodup_map_fst_dedupKeepMin _, fun e he => ?_⟩
  have hce : e.2.1 ≤ maxCost := hcost e he
  have hmem := mem_dedupKeepMin_imp he
  rw [List.mem_flatMap] at hmem
  obtain ⟨a, ha, hexp⟩ := hmem
  set termsIn := (items.filter fun it => decide (it.1 = b.1)).map Prod.snd
  have hinv_all := leafAssignTerms_inv K maxDem termsIn
  obtain ⟨hl1, hl2, hl3, _, hcol, hmem_o, hfl, _⟩ := hinv_all.2 a ha
  have hterms_le : termsIn.length ≤ items.length := by
    simp only [termsIn, List.length_map]; exact List.length_filter_le _ _
  have hres := expandLeafK_rawInv (maxFl := items.length)
    (validIdx := fun j => j ∈ items.map fun it => it.2.1)
    K a.1.1 a.1.2 a.2.2 hl1 hl2 hl3
    (fun c hc => (hcol c hc).2)
    (fun c hc => by
      have hget : a.2.2.getD c [] = a.2.2[c]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]
      have hm : a.2.2[c]'(by omega) ∈ a.2.2 := List.getElem_mem _
      have h1 := mem_length_le_flatten hm
      have h2 : a.2.2.flatten.length = termsIn.length := by simpa using hfl.length_eq
      omega)
    (fun c hc o ho j hj => by
      have hget : a.2.2.getD c [] = a.2.2[c]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget] at ho
      obtain ⟨j', hj', heq⟩ := hmem_o _ (List.getElem_mem _) o ho
      rw [hj] at heq; injection heq with hjj; subst hjj
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hj'
      obtain ⟨it0, hit0, rfl⟩ := List.mem_map.mp hit
      exact List.mem_map.mpr ⟨it0, (List.mem_filter.mp hit0).1, rfl⟩)
    e hexp
  exact ⟨hres.1, hres.2.1, hce, hres.2.2⟩

/-! ### `ComputableInPolyTime` for `glueK`, `mergeBoxEntries`, `dpLevelStep`, `runShiftDP` -/

private abbrev GlueKP := ((ℕ × ℕ) × Bool) ×
  ((List ColorState × List (List (List (Option ℕ)))) ×
    (List ColorState × List (List (List (Option ℕ)))))

private abbrev MergeP := ((ℕ × ℕ) × Bool) × (List DPEntry × List DPEntry)
private abbrev MergeQ := (MergeP × DPEntry) × DPEntry
private abbrev StepP := (ℕ × ℕ) × (Bool × List (List DPEntry))
private abbrev RunDPP := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))

theorem computableInPolyTime_glueK (K rSide : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × Bool) ×
          ((List ColorState × List (List (List (Option ℕ)))) ×
            (List ColorState × List (List (List (Option ℕ)))))) =>
        glueK p.1.1.1 rSide p.1.1.2 p.1.2 K p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encNat encNat) encBool)
        (encPair (encPair (encList encColorState) (encList encWalks))
          (encPair (encList encColorState) (encList encWalks))))
      (encList (encPair (encList encColorState) (encList encWalks))) := by
  let encS := encPair (encList encColorState) (encList encWalks)
  let encCfg := encPair (encPair encNat encNat) encBool
  let encIn := encPair encCfg (encPair encS encS)
  induction K with
  | zero =>
    exact computableInPolyTime_congr
      (ComputableInPolyTime.const [(([] : List ColorState), ([] : List (List (List (Option ℕ)))))])
      fun _ => rfl
  | succ k ih =>
    have hcfg : ComputableInPolyTime (fun p : GlueKP => p.1) encIn encCfg := by fun_prop
    have hs1 : ComputableInPolyTime (fun p : GlueKP => p.2.1.1) encIn (encList encColorState) := by
      fun_prop
    have hw1 : ComputableInPolyTime (fun p : GlueKP => p.2.1.2) encIn (encList encWalks) := by
      fun_prop
    have hs2 : ComputableInPolyTime (fun p : GlueKP => p.2.2.1) encIn (encList encColorState) := by
      fun_prop
    have hw2 : ComputableInPolyTime (fun p : GlueKP => p.2.2.2) encIn (encList encWalks) := by
      fun_prop
    let st0 : ColorState := (((0, false), []), 0)
    have h1s := ComputableInPolyTime.listGetDWithInput hs1 (ComputableInPolyTime.const 0) st0
    have h1w := ComputableInPolyTime.listGetDWithInput hw1 (ComputableInPolyTime.const 0) []
    have h2s := ComputableInPolyTime.listGetDWithInput hs2 (ComputableInPolyTime.const 0) st0
    have h2w := ComputableInPolyTime.listGetDWithInput hw2 (ComputableInPolyTime.const 0) []
    have hhead : ComputableInPolyTime
        (fun p : GlueKP =>
          glueColorStep p.1.1.1 rSide p.1.1.2 p.1.2
            (p.2.1.1.headD st0, p.2.1.2.headD [])
            (p.2.2.1.headD st0, p.2.2.2.headD []))
        encIn (encList (encPair encColorState encWalks)) :=
      computableInPolyTime_congr
        ((computableInPolyTime_glueColorStep rSide).comp
          (hcfg.prod ((h1s.prod h1w).prod (h2s.prod h2w))))
        fun p => by
          dsimp only [Function.comp_apply]
          congr 1
          · congr 1
            · cases p.2.1.1 <;> rfl
            · cases p.2.1.2 <;> rfl
          · congr 1
            · cases p.2.2.1 <;> rfl
            · cases p.2.2.2 <;> rfl
    have hrest : ComputableInPolyTime
        (fun p : GlueKP =>
          glueK p.1.1.1 rSide p.1.1.2 p.1.2 k
            p.2.1.1.tail p.2.1.2.tail p.2.2.1.tail p.2.2.2.tail)
        encIn (encList encS) :=
      ih.comp (hcfg.prod
        ((((ComputableInPolyTime.listTail encColorState).comp hs1).prod
          ((ComputableInPolyTime.listTail encWalks).comp hw1)).prod
         (((ComputableInPolyTime.listTail encColorState).comp hs2).prod
          ((ComputableInPolyTime.listTail encWalks).comp hw2))))
    let encH := encPair encColorState encWalks
    let encPH := encPair encIn encH
    let encPHR := encPair encPH encS
    let combFn : (GlueKP × (ColorState × List (List (Option ℕ)))) →
        (List ColorState × List (List (List (Option ℕ)))) →
        (List ColorState × List (List (List (Option ℕ)))) :=
      fun ph r => (ph.2.1 :: r.1, ph.2.2 :: r.2)
    have hcomb : ComputableInPolyTime
        (fun q : (GlueKP × (ColorState × List (List (Option ℕ)))) ×
            (List ColorState × List (List (List (Option ℕ)))) => combFn q.1 q.2)
        encPHR encS := by
      have ha : ComputableInPolyTime
          (fun q : (GlueKP × (ColorState × List (List (Option ℕ)))) ×
              (List ColorState × List (List (List (Option ℕ)))) => q.1.2.1)
          encPHR encColorState := by fun_prop
      have hb : ComputableInPolyTime
          (fun q : (GlueKP × (ColorState × List (List (Option ℕ)))) ×
              (List ColorState × List (List (List (Option ℕ)))) => q.2.1)
          encPHR (encList encColorState) := by fun_prop
      have hc : ComputableInPolyTime
          (fun q : (GlueKP × (ColorState × List (List (Option ℕ)))) ×
              (List ColorState × List (List (List (Option ℕ)))) => q.1.2.2)
          encPHR encWalks := by fun_prop
      have hd : ComputableInPolyTime
          (fun q : (GlueKP × (ColorState × List (List (Option ℕ)))) ×
              (List ColorState × List (List (List (Option ℕ)))) => q.2.2)
          encPHR (encList encWalks) := by fun_prop
      exact (ComputableInPolyTime.cons' ha hb).prod (ComputableInPolyTime.cons' hc hd)
    let restFn : GlueKP × (ColorState × List (List (Option ℕ))) →
        List (List ColorState × List (List (List (Option ℕ)))) :=
      fun q => glueK q.1.1.1.1 rSide q.1.1.1.2 q.1.1.2 k
        q.1.2.1.1.tail q.1.2.1.2.tail q.1.2.2.1.tail q.1.2.2.2.tail
    have hrest_q : ComputableInPolyTime restFn encPH (encList encS) :=
      computableInPolyTime_congr (hrest.comp (ComputableInPolyTime.fst encIn encH)) fun _ => rfl
    have hinner := ComputableInPolyTime.mapWithInput (f := combFn) hrest_q hcomb
    let outerFn : GlueKP → (ColorState × List (List (Option ℕ))) →
        List (List ColorState × List (List (List (Option ℕ)))) :=
      fun p h => (restFn (p, h)).map (combFn (p, h))
    have hinner' : ComputableInPolyTime
        (fun q : GlueKP × (ColorState × List (List (Option ℕ))) => outerFn q.1 q.2)
        encPH (encList encS) :=
      computableInPolyTime_congr hinner fun _ => rfl
    exact computableInPolyTime_congr
      (ComputableInPolyTime.flatMapWithInput (f := outerFn) hhead hinner')
      fun p => by simp only [outerFn, restFn, combFn, glueK, st0]

private def mergeInner (K rSide : ℕ) (p : MergeP × DPEntry) (e2 : DPEntry) : List DPEntry :=
  (glueK p.1.1.1.1 rSide p.1.1.1.2 p.1.1.2 K
    p.2.1 p.2.2.2 e2.1 e2.2.2).map fun res =>
    (res.1, (p.2.2.1 + e2.2.1, res.2))

private def mergeOuter (K rSide : ℕ) (p : MergeP) (e1 : DPEntry) : List DPEntry :=
  p.2.2.flatMap fun e2 => mergeInner K rSide (p, e1) e2

theorem computableInPolyTime_mergeBoxEntries (K rSide : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × Bool) × (List DPEntry × List DPEntry) =>
        mergeBoxEntries K rSide p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat encNat) encBool)
        (encPair (encList encDPEntry) (encList encDPEntry)))
      (encList encDPEntry) := by
  let encCfg := encPair (encPair encNat encNat) encBool
  let encIn := encPair encCfg (encPair (encList encDPEntry) (encList encDPEntry))
  let encP1 := encPair encIn encDPEntry
  let encP2 := encPair encP1 encDPEntry
  let encS := encPair (encList encColorState) (encList encWalks)
  have hgl : ComputableInPolyTime
      (fun q : (MergeP × DPEntry) × DPEntry => mergeInner K rSide q.1 q.2)
      encP2 (encList encDPEntry) := by
    have hcfg : ComputableInPolyTime (fun q : MergeQ => q.1.1.1) encP2 encCfg := by fun_prop
    have hs1 : ComputableInPolyTime (fun q : MergeQ => (q.1.2.1, q.1.2.2.2)) encP2 encS := by
      fun_prop
    have hs2 : ComputableInPolyTime (fun q : MergeQ => (q.2.1, q.2.2.2)) encP2 encS := by fun_prop
    have hlist := (computableInPolyTime_glueK K rSide).comp (hcfg.prod (hs1.prod hs2))
    let encQR := encPair encP2 encS
    have hc1 : ComputableInPolyTime
        (fun r : MergeQ × (List ColorState × List (List (List (Option ℕ)))) => r.1.1.2.2.1)
        encQR encNat := by fun_prop
    have hc2 : ComputableInPolyTime
        (fun r : MergeQ × (List ColorState × List (List (List (Option ℕ)))) => r.1.2.2.1)
        encQR encNat := by fun_prop
    have hr1 : ComputableInPolyTime
        (fun r : MergeQ × (List ColorState × List (List (List (Option ℕ)))) => r.2.1)
        encQR (encList encColorState) := by fun_prop
    have hr2 : ComputableInPolyTime
        (fun r : MergeQ × (List ColorState × List (List (List (Option ℕ)))) => r.2.2)
        encQR (encList encWalks) := by fun_prop
    let mapFn : MergeQ → (List ColorState × List (List (List (Option ℕ)))) → DPEntry :=
      fun q res => (res.1, (q.1.2.2.1 + q.2.2.1, res.2))
    exact computableInPolyTime_congr
      (ComputableInPolyTime.mapWithInput (f := mapFn) hlist
        (hr1.prod ((ComputableInPolyTime.binary_add' hc1 hc2).prod hr2)))
      fun _ => rfl
  have ht2 : ComputableInPolyTime (fun r : MergeP × DPEntry => r.1.2.2)
      encP1 (encList encDPEntry) := by fun_prop
  have hmid : ComputableInPolyTime
      (fun r : MergeP × DPEntry => mergeOuter K rSide r.1 r.2)
      encP1 (encList encDPEntry) :=
    computableInPolyTime_congr
      (ComputableInPolyTime.flatMapWithInput (f := mergeInner K rSide) ht2 hgl)
      fun _ => rfl
  have ht1 : ComputableInPolyTime (fun p : MergeP => p.2.1) encIn (encList encDPEntry) := by
    fun_prop
  have hall := ComputableInPolyTime.flatMapWithInput (f := mergeOuter K rSide) ht1 hmid
  exact computableInPolyTime_congr
    ((computableInPolyTime_dedupKeepMin (encList encColorState) (encList encWalks)).comp hall)
    fun _ => rfl

private theorem pairAdjacent_eq_range {α : Type} (d : α) (l : List α) :
    pairAdjacent l = (List.range (l.length / 2)).map fun i =>
      (l.getD (2 * i) d, l.getD (2 * i + 1) d) := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: rest =>
    have hih := pairAdjacent_eq_range d rest
    simp only [pairAdjacent_cons_cons, List.length_cons]
    have hdiv : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
    rw [hdiv, List.range_succ_eq_map, List.map_cons, List.map_map, hih]
    simp only [Nat.mul_zero, zero_add, List.getD_cons_zero, List.getD_cons_succ]
    refine congrArg (List.cons (a, b)) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, show 2 * (i + 1) = 2 * i + 2 by omega, List.getD_cons_succ]

theorem computableInPolyTime_pairAdjacent {α : Type} (encA : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (pairAdjacent (α := α)) (encList encA) (encList (encPair encA encA)) := by
  have hlenU : ComputableInPolyTime (List.length : List α → ℕ) (encList encA) encUnary :=
    ComputableInPolyTime.length encA
  have hlen : ComputableInPolyTime (fun l : List α => l.length / 2) (encList encA) encUnary := by
    have hb := ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hlenU)
      (ComputableInPolyTime.const 2)
    exact computableInPolyTime_nat_to_unary_of_le hb hlenU (fun l => Nat.div_le_self _ _)
  have hrng := ComputableInPolyTime.range.comp hlen
  let encQ := encPair (encList encA) encUnary
  have hi2 : ComputableInPolyTime (fun q : List α × ℕ => 2 * q.2) encQ encUnary := by
    have h := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.snd (encList encA) encUnary)
      (ComputableInPolyTime.snd (encList encA) encUnary)
    exact computableInPolyTime_congr h fun q => by omega
  have hi21 := ComputableInPolyTime.unary_add' hi2 (ComputableInPolyTime.const 1)
  have hg1 := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.fst (encList encA) encUnary) hi2 d
  have hg2 := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.fst (encList encA) encUnary) hi21 d
  exact computableInPolyTime_congr
    (ComputableInPolyTime.mapWithInput hrng (hg1.prod hg2))
    fun l => (pairAdjacent_eq_range d l).symm

theorem computableInPolyTime_dpLevelStep (K rSide : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Bool × List (List DPEntry)) =>
        dpLevelStep K rSide p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encPair encBool (encList (encList encDPEntry))))
      (encPair encBool (encList (encList encDPEntry))) := by
  let encSt := encPair encBool (encList (encList encDPEntry))
  let encIn := encPair (encPair encNat encNat) encSt
  have hflip : ComputableInPolyTime (fun p : StepP => !p.2.1) encIn encBool := by fun_prop
  have hpairs := (computableInPolyTime_pairAdjacent (encList encDPEntry) []).comp
    (by fun_prop : ComputableInPolyTime (fun p : StepP => p.2.2) encIn
      (encList (encList encDPEntry)))
  let encQ := encPair encIn (encPair (encList encDPEntry) (encList encDPEntry))
  have hcfg : ComputableInPolyTime
      (fun q : StepP × (List DPEntry × List DPEntry) => (q.1.1, q.1.2.1))
      encQ (encPair (encPair encNat encNat) encBool) := by fun_prop
  have hbody := (computableInPolyTime_mergeBoxEntries K rSide).comp
    (hcfg.prod (ComputableInPolyTime.snd encIn (encPair (encList encDPEntry) (encList encDPEntry))))
  exact computableInPolyTime_congr
    (hflip.prod (ComputableInPolyTime.mapWithInput hpairs hbody))
    fun _ => rfl

private theorem two_pow_size_le (L : ℕ) : 2 ^ L.size ≤ 2 * L + 1 := by
  cases L with
  | zero => simp
  | succ m =>
    have hpos : 0 < (m + 1).size := Nat.size_pos.mpr (Nat.succ_pos m)
    have hlo : 2 ^ ((m + 1).size - 1) ≤ m + 1 := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ (m + 1).size = 2 * 2 ^ ((m + 1).size - 1) := by
      have heq : (m + 1).size = ((m + 1).size - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ, Nat.mul_comm]
    omega

theorem two_pow_two_size_le (L : ℕ) : 2 ^ (2 * L.size) ≤ (2 * L + 1) ^ 2 := by
  have h1 := two_pow_size_le L
  calc 2 ^ (2 * L.size) = (2 ^ L.size) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (2 * L + 1) ^ 2 := Nat.pow_le_pow_left h1 2

private theorem splitLevel_length (l : List DBox) : (splitLevel l).length = 2 * l.length := by
  rw [splitLevel_eq]
  rw [List.length_flatMap]
  have hm : ∀ b : DBox, ([b.child1, b.child2] : List DBox).length = 2 := fun _ => rfl
  simp only [hm, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem computableInPolyTime_dissectionLeaves :
    ComputableInPolyTime dissectionLeaves encUnary (encList encDBox) := by
  have hcnt : ComputableInPolyTime (fun L : ℕ => 2 * L.size) encUnary encUnary := by
    have hs := ComputableInPolyTime.binary_size.comp ComputableInPolyTime.unary_to_binary
    exact computableInPolyTime_congr (ComputableInPolyTime.unary_add' hs hs) fun L => by
      dsimp only [Function.comp_apply]; omega
  have hinit : ComputableInPolyTime (fun L : ℕ => [rootDBox L]) encUnary (encList encDBox) := by
    have h2L : ComputableInPolyTime (fun L : ℕ => 2 * L) encUnary encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        ComputableInPolyTime.unary_to_binary
    have hbox : ComputableInPolyTime rootDBox encUnary encDBox :=
      computableInPolyTime_congr ((ComputableInPolyTime.const (0, 0)).prod (h2L.prod h2L))
        fun _ => rfl
    exact ComputableInPolyTime.cons' hbox (ComputableInPolyTime.const [])
  let boxBound : ℕ → ℕ := fun L => 9 * (2 * L + 1) + 4
  let szBound : ℕ → ℕ := fun L => (2 * L + 1) ^ 2 * (2 * boxBound L + 1)
  have hpoly : PolyBounded (fun L : ℕ => (encUnary L).length) szBound := by
    have hL : PolyBounded (fun L : ℕ => (encUnary L).length) (fun L => L) := by
      simpa [encUnary_apply, List.length_replicate] using PolyBounded.self
    dsimp only [szBound, boxBound]
    exact ((((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)).pow 2).mul
      (((PolyBounded.const 2).mul
        (((PolyBounded.const 9).mul
          (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1))).add
          (PolyBounded.const 4))).add (PolyBounded.const 1))
  refine ComputableInPolyTime.iterate hcnt hinit computableInPolyTime_splitLevel hpoly ?_
  intro L i hi
  have hinv : ∀ j : ℕ,
      (splitLevel^[j] [rootDBox L]).length = 2 ^ j ∧
      ∀ b ∈ splitLevel^[j] [rootDBox L],
        b.1.1 + b.2.1 ≤ 2 * L ∧ b.1.2 + b.2.2 ≤ 2 * L := by
    intro j; induction j with
    | zero => simp [rootDBox_eq]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [splitLevel_length, ih.1, pow_succ']
      · intro b hb
        have hmem := List.mem_flatMap.mp (show b ∈ (splitLevel^[j] [rootDBox L]).flatMap
          (fun x => [x.child1, x.child2]) from hb)
        obtain ⟨b0, hb0, hb_mem⟩ := hmem
        obtain ⟨hxw, hyh⟩ := ih.2 b0 hb0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
        rcases hb_mem with rfl | rfl
        · rw [DBox.child1_eq]; split_ifs <;> dsimp only <;> omega
        · rw [DBox.child2_eq]; split_ifs <;> dsimp only <;> omega
  obtain ⟨hlen, hcoords⟩ := hinv i
  have hlen_le : (splitLevel^[i] [rootDBox L]).length ≤ (2 * L + 1) ^ 2 := by
    rw [hlen]
    exact (Nat.pow_le_pow_right (by omega) hi).trans (two_pow_two_size_le L)
  have hbox_le : ∀ b ∈ splitLevel^[i] [rootDBox L], (encDBox b).length ≤ boxBound L := by
    intro b hb
    obtain ⟨hxw, hyh⟩ := hcoords b hb
    have h1 := (length_encNat_le_add_one b.1.1).trans (by omega : b.1.1 + 1 ≤ 2 * L + 1)
    have h2 := (length_encNat_le_add_one b.1.2).trans (by omega : b.1.2 + 1 ≤ 2 * L + 1)
    have h3 := (length_encNat_le_add_one b.2.1).trans (by omega : b.2.1 + 1 ≤ 2 * L + 1)
    have h4 := (length_encNat_le_add_one b.2.2).trans (by omega : b.2.2 + 1 ≤ 2 * L + 1)
    change (encPair (encPair encNat encNat) (encPair encNat encNat) b).length ≤ boxBound L
    simp only [length_encPair, boxBound]
    omega
  exact (length_encList_le_mul encDBox _ (boxBound L) hbox_le).trans
    (Nat.mul_le_mul_right _ hlen_le)

private theorem length_encColorState_le {m0 rSide maxDem : ℕ} {st : ColorState}
    (hst : st ∈ allColorStates m0 rSide maxDem) :
    (encColorState st).length ≤
      2 * (2 * 9 + 1 + 2 * rSide * (2 * (2 * (4 * (2 * m0 + 1) + 1) + 1 +
        (4 * (2 * m0 + 1) + 1)) + 1)) + 1 + (maxDem + 1) := by
  rw [allColorStates_eq] at hst
  have hcs : (st.1.1.1 ≤ 2) ∧ (st.2 ≤ maxDem) ∧
      (st.1.2.length ≤ 2 * rSide ∧
        ∀ p ∈ st.1.2, p.1 < 4 * (2 * m0 + 1) ∧ p.2 < 4 * (2 * m0 + 1)) := by
    rcases List.mem_append.mp hst with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact ⟨by decide, Nat.zero_le _, by simp⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1'
        exact ⟨by simp, by have := List.mem_range.mp hd; omega, by simp⟩
    · obtain ⟨ps, hps, h2'⟩ := List.mem_flatMap.mp h2
      obtain ⟨hd, _, h2''⟩ := List.mem_flatMap.mp h2'
      obtain ⟨d, hd_r, rfl⟩ := List.mem_map.mp h2''
      have hvp : validPairs m0 rSide ps = true := by
        rw [allValidPairs_eq] at hps; exact (List.mem_filter.mp hps).2
      rw [validPairs_eq, totalPortals_eq, sidePortals_eq] at hvp
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvp
      exact ⟨by simp, by have := List.mem_range.mp hd_r; omega, hvp.1.1.2, hvp.1.2⟩
  obtain ⟨hm, hd, hplen, hpelt⟩ := hcs
  have hm_l : (encNat st.1.1.1).length ≤ 3 :=
    (length_encNat_le_add_one _).trans (by omega)
  have hb_l : (encBool st.1.1.2).length ≤ 1 := by cases st.1.1.2 <;> decide
  have hd_l : (encNat st.2).length ≤ maxDem + 1 :=
    (length_encNat_le_add_one _).trans (by omega)
  have hps_l : (encList (encPair encNat encNat) st.1.2).length ≤
      2 * rSide * (2 * (2 * (4 * (2 * m0 + 1) + 1) + 1 + (4 * (2 * m0 + 1) + 1)) + 1) := by
    have h1 := length_encList_le_mul (encPair encNat encNat) st.1.2
      (2 * (4 * (2 * m0 + 1) + 1) + 1 + (4 * (2 * m0 + 1) + 1)) fun p hp => by
        obtain ⟨hpa, hpb⟩ := hpelt p hp
        have ha := (length_encNat_le_add_one p.1).trans (by omega : p.1 + 1 ≤ 4 * (2 * m0 + 1) + 1)
        have hb := (length_encNat_le_add_one p.2).trans (by omega : p.2 + 1 ≤ 4 * (2 * m0 + 1) + 1)
        simp only [length_encPair]; omega
    exact h1.trans (Nat.mul_le_mul_right _ hplen)
  change (encPair (encPair (encPair encNat encBool)
    (encList (encPair encNat encNat))) encNat st).length ≤ _
  simp only [length_encPair]
  omega

private theorem pairAdjacent_length_le {α : Type} (l : List α) :
    (pairAdjacent l).length ≤ l.length := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: rest =>
    simp only [pairAdjacent_cons_cons, List.length_cons]
    have := pairAdjacent_length_le rest; omega

private theorem pairAdjacent_mem {α : Type} {l : List α} {p : α × α} (hp : p ∈ pairAdjacent l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] => simp at hp
  | [a] => simp at hp
  | a :: b :: rest =>
    simp only [pairAdjacent_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := pairAdjacent_mem hp'
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

private theorem dissectionLeaves_length (L : ℕ) :
    (dissectionLeaves L).length = 2 ^ (2 * L.size) := by
  unfold dissectionLeaves
  suffices ∀ j : ℕ, (splitLevel^[j] [rootDBox L]).length = 2 ^ j from this _
  intro j; induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', splitLevel_length, ih, pow_succ']

private def leafBoxForRun (K rSide : ℕ) (p : RunDPP) (b : DBox) : List DPEntry :=
  leafBoxEntries K rSide p.1.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 b

private def dpStepPar (K rSide : ℕ) (par : ℕ × ℕ) (st : Bool × List (List DPEntry)) :
    Bool × List (List DPEntry) :=
  dpLevelStep K rSide par.1 par.2 st

theorem computableInPolyTime_runShiftDP (K rSide : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))) =>
        runShiftDP K rSide p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
        (encPair (encPair encNat encNat)
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
      (encList encDPEntry) := by
  let encItem := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encIn := encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
    (encPair (encPair encNat encNat) (encList encItem))
  let encSt := encPair encBool (encList (encList encDPEntry))
  have hLU : ComputableInPolyTime (fun p : RunDPP => p.1.1.2) encIn encUnary := by fun_prop
  have hm0U : ComputableInPolyTime (fun p : RunDPP => p.1.2.1) encIn encUnary := by fun_prop
  have hm0B : ComputableInPolyTime (fun p : RunDPP => p.1.2.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm0U
  have hmaxDU : ComputableInPolyTime (fun p : RunDPP => p.1.2.2) encIn encUnary := by fun_prop
  have hmaxDB : ComputableInPolyTime (fun p : RunDPP => p.1.2.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmaxDU
  have hitems : ComputableInPolyTime (fun p : RunDPP => p.2.2) encIn (encList encItem) := by
    fun_prop
  have hleaves := computableInPolyTime_dissectionLeaves.comp hLU
  have hinitTbl : ComputableInPolyTime
      (fun p : RunDPP => (dissectionLeaves p.1.1.2).map (leafBoxForRun K rSide p))
      encIn (encList (encList encDPEntry)) := by
    let encQ := encPair encIn encDBox
    have hcfg : ComputableInPolyTime
        (fun q : RunDPP × DBox => (((q.1.1.1.1, q.1.1.2.1), q.1.1.2.2), (q.1.2.1, q.1.2.2)))
        encQ (encPair (encPair (encPair encNat encUnary) encUnary)
          (encPair (encPair encNat encNat) (encList encItem))) := by fun_prop
    have hbox : ComputableInPolyTime
        (fun q : RunDPP × DBox => leafBoxForRun K rSide q.1 q.2)
        encQ (encList encDPEntry) :=
      computableInPolyTime_congr
        ((computableInPolyTime_leafBoxEntries K rSide).comp
          (hcfg.prod (ComputableInPolyTime.snd encIn encDBox)))
        fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (f := leafBoxForRun K rSide) hleaves hbox
  have hinitSt := (ComputableInPolyTime.const (encIn := encIn) (encOut := encBool) false).prod
    hinitTbl
  have hcnt : ComputableInPolyTime (fun p : RunDPP => 2 * p.1.1.2.size) encIn encUnary := by
    have hs := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hLU)
    exact computableInPolyTime_congr (ComputableInPolyTime.unary_add' hs hs) fun p => by
      dsimp only [Function.comp_apply]; omega
  have hpar := hm0B.prod hmaxDB
  -- Polynomial upper bound on intermediate `(isVert, levelTables)` encoded sizes
  let leafCostMax : RunDPP → ℕ := fun p =>
    (encList (encList encDPEntry)
      ((dissectionLeaves p.1.1.2).map (leafBoxForRun K rSide p))).length
  have hpoly_initLen : PolyBounded (fun p : RunDPP => (encIn p).length) leafCostMax :=
    hinitTbl.polyBounded_length
  have hpoly_L : PolyBounded (fun p : RunDPP => (encIn p).length) (fun p => p.1.1.2) :=
    hLU.polyBounded
  have hpoly_m0 : PolyBounded (fun p : RunDPP => (encIn p).length) (fun p => p.1.2.1) :=
    hm0U.polyBounded
  have hpoly_maxD : PolyBounded (fun p : RunDPP => (encIn p).length) (fun p => p.1.2.2) :=
    hmaxDU.polyBounded
  have hpoly_n : PolyBounded (fun p : RunDPP => (encIn p).length) (fun p => p.2.2.length) :=
    ((ComputableInPolyTime.length encItem).comp hitems).polyBounded
  have hpoly_vpLen : PolyBounded (fun p : RunDPP => (encIn p).length)
      (fun p => (allValidPairs p.1.2.1 rSide).length) := by
    have hv := (computableInPolyTime_allValidPairs rSide).comp hm0U
    exact ((ComputableInPolyTime.length (encList (encPair encNat encNat))).comp hv).polyBounded
  let csCard : RunDPP → ℕ := fun p =>
    1 + (p.1.2.2 + 1) + 2 * (allValidPairs p.1.2.1 rSide).length * (p.1.2.2 + 1)
  let boxTblLen : RunDPP → ℕ := fun p => (csCard p) ^ K
  let stLenB : RunDPP → ℕ := fun p =>
    2 * (2 * 9 + 1 + 2 * rSide * (2 * (2 * (4 * (2 * p.1.2.1 + 1) + 1) + 1 +
      (4 * (2 * p.1.2.1 + 1) + 1)) + 1)) + 1 + (p.1.2.2 + 1)
  let costLenB : RunDPP → ℕ := fun p => 2 * p.1.1.2 + leafCostMax p + 2
  let maxFlB : RunDPP → ℕ := fun p => (2 * p.1.1.2 + 1) ^ 2 * (p.2.2.length + 1)
  let walkLenB : RunDPP → ℕ := fun p =>
    (2 * rSide + 1) * (2 * (maxFlB p * (2 * ((encIn p).length + 1) + 1)) + 1)
  let entryLenB : RunDPP → ℕ := fun p =>
    2 * (K * (2 * stLenB p + 1)) + 1 + (2 * costLenB p + 1 + K * (2 * walkLenB p + 1))
  let tblLenB : RunDPP → ℕ := fun p => boxTblLen p * (2 * entryLenB p + 1)
  let stateLenB : RunDPP → ℕ := fun p => 3 + ((2 * p.1.1.2 + 1) ^ 2) * (2 * tblLenB p + 1)
  have hpoly_sz : PolyBounded (fun p : RunDPP => (encIn p).length) stateLenB := by
    have hcs : PolyBounded (fun p : RunDPP => (encIn p).length) csCard := by
      dsimp only [csCard]
      exact ((PolyBounded.const 1).add (hpoly_maxD.add (PolyBounded.const 1))).add
        (((PolyBounded.const 2).mul hpoly_vpLen).mul (hpoly_maxD.add (PolyBounded.const 1)))
    have hbt : PolyBounded (fun p : RunDPP => (encIn p).length) boxTblLen := hcs.pow K
    have hsl : PolyBounded (fun p : RunDPP => (encIn p).length) stLenB := by
      dsimp only [stLenB]
      have h4 := ((PolyBounded.const 4).mul
        (((PolyBounded.const 2).mul hpoly_m0).add (PolyBounded.const 1))).add (PolyBounded.const 1)
      have hmid := (((PolyBounded.const 2).mul h4).add (PolyBounded.const 1)).add h4
      have hpair := ((PolyBounded.const 2).mul hmid).add (PolyBounded.const 1)
      exact (((PolyBounded.const 2).mul
        ((PolyBounded.const (2 * 9 + 1)).add ((PolyBounded.const (2 * rSide)).mul hpair))).add
        (PolyBounded.const 1)).add (hpoly_maxD.add (PolyBounded.const 1))
    have hcl : PolyBounded (fun p : RunDPP => (encIn p).length) costLenB := by
      dsimp only [costLenB]
      exact (((PolyBounded.const 2).mul hpoly_L).add hpoly_initLen).add (PolyBounded.const 2)
    have hmfl : PolyBounded (fun p : RunDPP => (encIn p).length) maxFlB := by
      dsimp only [maxFlB]
      exact ((((PolyBounded.const 2).mul hpoly_L).add (PolyBounded.const 1)).pow 2).mul
        (hpoly_n.add (PolyBounded.const 1))
    have hwl : PolyBounded (fun p : RunDPP => (encIn p).length) walkLenB := by
      dsimp only [walkLenB]
      exact (PolyBounded.const (2 * rSide + 1)).mul
        (((PolyBounded.const 2).mul
          (hmfl.mul (((PolyBounded.const 2).mul
            (PolyBounded.self.add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1))
    have hel : PolyBounded (fun p : RunDPP => (encIn p).length) entryLenB := by
      dsimp only [entryLenB]
      exact (((PolyBounded.const 2).mul
        ((PolyBounded.const K).mul (((PolyBounded.const 2).mul hsl).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)).add
        ((((PolyBounded.const 2).mul hcl).add (PolyBounded.const 1)).add
          ((PolyBounded.const K).mul (((PolyBounded.const 2).mul hwl).add (PolyBounded.const 1))))
    have htl : PolyBounded (fun p : RunDPP => (encIn p).length) tblLenB :=
      hbt.mul (((PolyBounded.const 2).mul hel).add (PolyBounded.const 1))
    dsimp only [stateLenB]
    exact (PolyBounded.const 3).add
      (((((PolyBounded.const 2).mul hpoly_L).add (PolyBounded.const 1)).pow 2).mul
        (((PolyBounded.const 2).mul htl).add (PolyBounded.const 1)))
  -- Prove leaf-level raw invariant + `iterateWith` size bound
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (Bool × List (List DPEntry)) => dpStepPar K rSide q.1 q.2)
      (encPair (encPair encNat encNat) encSt) encSt :=
    computableInPolyTime_congr (computableInPolyTime_dpLevelStep K rSide) fun _ => rfl
  have hiter : ComputableInPolyTime
      (fun p : RunDPP =>
        (dpStepPar K rSide (p.1.2.1, p.1.2.2))^[2 * p.1.1.2.size]
          (false, (dissectionLeaves p.1.1.2).map (leafBoxForRun K rSide p)))
      encIn encSt := by
    refine ComputableInPolyTime.iterateWith (step := dpStepPar K rSide)
      hpar hcnt hinitSt hstep hpoly_sz ?_
    intro p i hi
    set initTbl := (dissectionLeaves p.1.1.2).map (leafBoxForRun K rSide p)
    set validIdx : ℕ → Prop := fun j => j ∈ p.2.2.map fun it => it.2.1
    have hvalid_enc : ∀ j, validIdx j → (encNat j).length ≤ (encIn p).length := by
      intro j hj
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hj
      have h1 : (encNat it.2.1).length ≤ (encItem it).length := by
        simp only [encItem, length_encPair]; omega
      have h2 : (encItem it).length ≤ (encList encItem p.2.2).length := by
        rw [length_encList]
        have := List.single_le_sum (fun _ _ => Nat.zero_le _)
          (2 * (encItem it).length + 1)
          (List.mem_map_of_mem (f := fun x => 2 * (encItem x).length + 1) hit)
        omega
      have h3 : (encList encItem p.2.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      omega
    have hleaf_cost : ∀ tbl ∈ initTbl, ∀ e ∈ tbl, e.2.1 ≤ 2 ^ (leafCostMax p) := by
      intro tbl htbl e he
      have h1 : (encNat e.2.1).length ≤ (encDPEntry e).length := by
        change (encNat e.2.1).length ≤
          (encPair (encList encColorState) (encPair encNat (encList encWalks)) e).length
        simp only [length_encPair]; omega
      have h2 : (encDPEntry e).length ≤ (encList encDPEntry tbl).length := by
        rw [length_encList]
        have := List.single_le_sum (fun _ _ => Nat.zero_le _)
          (2 * (encDPEntry e).length + 1)
          (List.mem_map_of_mem (f := fun x => 2 * (encDPEntry x).length + 1) he)
        omega
      have h3 : (encList encDPEntry tbl).length ≤ leafCostMax p := by
        change (encList encDPEntry tbl).length ≤ (encList (encList encDPEntry) initTbl).length
        rw [length_encList (encList encDPEntry)]
        have := List.single_le_sum (fun _ _ => Nat.zero_le _)
          (2 * (encList encDPEntry tbl).length + 1)
          (List.mem_map_of_mem (f := fun x => 2 * (encList encDPEntry x).length + 1) htbl)
        omega
      have hlt : e.2.1 < 2 ^ (encNat e.2.1).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self e.2.1
      exact le_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hinv : ∀ j : ℕ,
        let st := (dpStepPar K rSide (p.1.2.1, p.1.2.2))^[j] (false, initTbl)
        st.2.length ≤ (2 * p.1.1.2 + 1) ^ 2 ∧
        ∀ tbl ∈ st.2,
          TableRawInv K p.1.2.1 rSide p.1.2.2 (2 ^ (j + leafCostMax p))
            (2 ^ j * (p.2.2.length + 1)) validIdx tbl := by
      intro j; induction j with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_add, pow_zero, one_mul]
        refine ⟨?_, ?_⟩
        · simp only [initTbl, List.length_map, dissectionLeaves_length]
          exact two_pow_two_size_le p.1.1.2
        · intro tbl htbl
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp htbl
          exact leafBoxEntries_rawInv (hleaf_cost _ htbl)
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        set st := (dpStepPar K rSide (p.1.2.1, p.1.2.2))^[j] (false, initTbl)
        obtain ⟨hlen, hall⟩ := ih
        refine ⟨?_, ?_⟩
        · simp only [dpStepPar, dpLevelStep, List.length_map]
          exact (pairAdjacent_length_le st.2).trans hlen
        · intro tbl htbl
          simp only [dpStepPar, dpLevelStep, List.mem_map] at htbl
          obtain ⟨pr, hpr, rfl⟩ := htbl
          obtain ⟨h1, h2⟩ := pairAdjacent_mem hpr
          have hm := mergeBoxEntries_rawInv (isVert := st.1) (hall pr.1 h1) (hall pr.2 h2)
          have hpow1 : 2 ^ (j + leafCostMax p) + 2 ^ (j + leafCostMax p) =
              2 ^ (j + 1 + leafCostMax p) := by
            rw [show j + 1 + leafCostMax p = (j + leafCostMax p) + 1 by omega, pow_succ]; ring
          have hpow2 : 2 ^ j * (p.2.2.length + 1) + 2 ^ j * (p.2.2.length + 1) =
              2 ^ (j + 1) * (p.2.2.length + 1) := by
            rw [pow_succ]; ring
          simpa only [hpow1, hpow2] using hm
    obtain ⟨hst_len, hst_tbls⟩ := hinv i
    set st := (dpStepPar K rSide (p.1.2.1, p.1.2.2))^[i] (false, initTbl)
    have hpow_i : 2 ^ i ≤ (2 * p.1.1.2 + 1) ^ 2 :=
      (Nat.pow_le_pow_right (by omega) hi).trans (two_pow_two_size_le p.1.1.2)
    have hsize_le : p.1.1.2.size ≤ p.1.1.2 := Nat.size_le.mpr Nat.lt_two_pow_self
    have htbl_enc : ∀ tbl ∈ st.2, (encList encDPEntry tbl).length ≤ tblLenB p := by
      intro tbl htbl
      obtain ⟨hnodup, hentries⟩ := hst_tbls tbl htbl
      have hpool : ∀ ks ∈ tbl.map Prod.fst,
          ks ∈ allListOf (allColorStates p.1.2.1 rSide p.1.2.2) K := by
        intro ks hks
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hks
        obtain ⟨hl1, _, _, hcol⟩ := hentries e he
        exact mem_allListOf_iff.mpr ⟨hl1, fun s hs => by
          obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hs
          have hget : e.1.getD c (((0, false), []), 0) = e.1[c]'hc := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
          have hcK : c < K := by omega
          simpa only [hget] using (hcol c hcK).1⟩
      have hlen_tbl : tbl.length ≤ boxTblLen p := by
        have h1 := nodup_length_le_of_subset hnodup hpool
        rw [List.length_map, allListOf_length] at h1
        exact h1.trans (Nat.pow_le_pow_left (allColorStates_length_le _ _ _) K)
      have hentry_enc : ∀ e ∈ tbl, (encDPEntry e).length ≤ entryLenB p := by
        intro e he
        obtain ⟨hl1, hl2, hcost_le, hcol⟩ := hentries e he
        have hsts_l : (encList encColorState e.1).length ≤ K * (2 * stLenB p + 1) := by
          have h1 := length_encList_le_mul encColorState e.1 (stLenB p) fun s hs => by
            obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hs
            have hget : e.1.getD c (((0, false), []), 0) = e.1[c]'hc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
            have hcK : c < K := by omega
            exact length_encColorState_le (by simpa only [hget] using (hcol c hcK).1)
          rw [hl1] at h1; exact h1
        have hcost_l : (encNat e.2.1).length ≤ costLenB p := by
          have hlt : e.2.1 < 2 ^ (2 * p.1.1.2 + leafCostMax p + 1) :=
            hcost_le.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
          exact (length_encNat_le_of_lt_two_pow hlt).trans (by dsimp only [costLenB]; omega)
        have hws_l : (encList encWalks e.2.2).length ≤ K * (2 * walkLenB p + 1) := by
          have h1 := length_encList_le_mul encWalks e.2.2 (walkLenB p) fun ws hws => by
            obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hws
            have hget : e.2.2.getD c [] = e.2.2[c]'hc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
            have hcK : c < K := by omega
            obtain ⟨_, hwlen, hfl, hidx⟩ := hcol c hcK
            rw [hget] at hwlen hfl hidx
            have hfl' : (e.2.2[c]'hc).flatten.length ≤ maxFlB p :=
              hfl.trans (Nat.mul_le_mul_right _ hpow_i)
            have h2 := length_encList_le_mul (encList encOptionNat) (e.2.2[c]'hc)
              (maxFlB p * (2 * ((encIn p).length + 1) + 1)) fun w hw => by
                have hw_l : w.length ≤ maxFlB p := (mem_length_le_flatten hw).trans hfl'
                have ho_l : ∀ o ∈ w, (encOptionNat o).length ≤ (encIn p).length + 1 :=
                  fun o ho => length_encOption_le encNat o (encIn p).length
                    fun j hj => hvalid_enc j (hidx w hw o ho j hj)
                exact (length_encList_le_mul encOptionNat w ((encIn p).length + 1) ho_l).trans
                  (Nat.mul_le_mul_right _ hw_l)
            exact h2.trans (Nat.mul_le_mul_right _ hwlen)
          rw [hl2] at h1; exact h1
        change (encPair (encList encColorState)
          (encPair encNat (encList encWalks)) e).length ≤ entryLenB p
        simp only [length_encPair, entryLenB]
        omega
      exact (length_encList_le_mul encDPEntry tbl (entryLenB p) hentry_enc).trans
        (Nat.mul_le_mul_right _ hlen_tbl)
    have hlist_enc := (length_encList_le_mul (encList encDPEntry) st.2 (tblLenB p) htbl_enc).trans
      (Nat.mul_le_mul_right _ hst_len)
    have hb_enc : (encBool st.1).length = 1 := by cases st.1 <;> decide
    simp only [encSt, length_encPair, hb_enc, stateLenB]
    omega
  have hhead : ComputableInPolyTime
      (fun st : Bool × List (List DPEntry) => st.2.headD [])
      encSt (encList encDPEntry) :=
    computableInPolyTime_congr
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd encBool (encList (encList encDPEntry)))
        (ComputableInPolyTime.const 0) [])
      fun st => by cases st.2 <;> rfl
  exact computableInPolyTime_congr (hhead.comp hiter) fun _ => rfl

theorem computableInPolyTime_extractRootSol (K : ℕ) :
    ComputableInPolyTime (extractRootSol K)
      (encList encDPEntry) (encOption (encPair encNat (encList (encList encNat)))) := by
  let encSol := encPair encNat (encList (encList encNat))
  have hpred : ComputableInPolyTime
      (fun e : DPEntry =>
        decide (e.1.length = K) && e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2)
      encDPEntry encBool := by
    have hlen := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length encColorState).comp
        (ComputableInPolyTime.fst (encList encColorState) (encPair encNat (encList encWalks))))
      (ComputableInPolyTime.const K)
    have hst_ok : ComputableInPolyTime
        (fun q : DPEntry × ColorState => decide (q.2.1.1.1 = 1) && q.2.1.1.2)
        (encPair encDPEntry encColorState) encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_eq'
          (by fun_prop : ComputableInPolyTime (fun q : DPEntry × ColorState => q.2.1.1.1)
            (encPair encDPEntry encColorState) encNat)
          (ComputableInPolyTime.const 1))
        (by fun_prop : ComputableInPolyTime (fun q : DPEntry × ColorState => q.2.1.1.2)
          (encPair encDPEntry encColorState) encBool)
    have hall := ComputableInPolyTime.allWithInput
      (test := fun (_ : DPEntry) (st : ColorState) => decide (st.1.1.1 = 1) && st.1.1.2)
      (ComputableInPolyTime.fst (encList encColorState) (encPair encNat (encList encWalks)))
      hst_ok
    exact ComputableInPolyTime.bool_and' hlen hall
  have hgood := ComputableInPolyTime.filterWithInput
    (test := fun (_ : List DPEntry) (e : DPEntry) =>
      decide (e.1.length = K) && e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2)
    ComputableInPolyTime.id'
    (computableInPolyTime_congr
      (hpred.comp (ComputableInPolyTime.snd (encList encDPEntry) encDPEntry)) fun _ => rfl)
  have hhd := (ComputableInPolyTime.head? encDPEntry).comp hgood
  have htl := (ComputableInPolyTime.listTail encDPEntry).comp hgood
  let pickSol : List DPEntry → DPEntry → Option (ℕ × CVRPSolution) := fun tbl hd =>
    let best := argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd
      ((tbl.filter fun e =>
        decide (e.1.length = K) && e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2).tail)
    let tours := (best.2.2.map fun ws => rotateClosedToTour (ws.headD [])).filter
      fun t => !t.isEmpty
    some (best.2.1, tours)
  have hbody : ComputableInPolyTime
      (fun q : List DPEntry × DPEntry => pickSol q.1 q.2)
      (encPair (encList encDPEntry) encDPEntry) (encOption encSol) := by
    let encQ := encPair (encList encDPEntry) encDPEntry
    have htl_q : ComputableInPolyTime
        (fun q : List DPEntry × DPEntry =>
          (q.1.filter fun e =>
            decide (e.1.length = K) &&
              e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2).tail)
        encQ (encList encDPEntry) :=
      computableInPolyTime_congr
        (htl.comp (ComputableInPolyTime.fst (encList encDPEntry) encDPEntry)) fun _ => rfl
    have hsc_q : ComputableInPolyTime
        (fun r : (List DPEntry × DPEntry) × DPEntry => r.2.2.1)
        (encPair encQ encDPEntry) encNat := by fun_prop
    have hbest := computableInPolyTime_argminBy
      (score := fun _ e => e.2.1) (lt := fun a b => decide (a < b))
      htl_q (ComputableInPolyTime.snd (encList encDPEntry) encDPEntry)
      hsc_q ComputableInPolyTime.binary_lt
    have hcost : ComputableInPolyTime (fun e : DPEntry => e.2.1) encDPEntry encNat := by fun_prop
    have hrot : ComputableInPolyTime
        (fun ws : List (List (Option ℕ)) => rotateClosedToTour (ws.headD []))
        encWalks (encList encNat) :=
      computableInPolyTime_rotateClosedToTour.comp
        (computableInPolyTime_congr
          (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
            (ComputableInPolyTime.const 0) [])
          fun ws => by cases ws <;> rfl)
    have htours : ComputableInPolyTime
        (fun e : DPEntry =>
          (e.2.2.map fun ws => rotateClosedToTour (ws.headD [])).filter fun t => !t.isEmpty)
        encDPEntry (encList (encList encNat)) := by
      have hws : ComputableInPolyTime (fun e : DPEntry => e.2.2) encDPEntry (encList encWalks) := by
        fun_prop
      have hmapped := (ComputableInPolyTime.map hrot).comp hws
      have hne : ComputableInPolyTime
          (fun q : DPEntry × List ℕ => !q.2.isEmpty)
          (encPair encDPEntry (encList encNat)) encBool := by fun_prop
      exact ComputableInPolyTime.filterWithInput hmapped hne
    exact computableInPolyTime_congr
      ((ComputableInPolyTime.optionSome encSol).comp ((hcost.prod htours).comp hbest))
      fun _ => rfl
  have helim := ComputableInPolyTime.optionElimWithInput (body := pickSol)
    hhd (ComputableInPolyTime.const none) hbody
  refine computableInPolyTime_congr helim fun tbl => ?_
  unfold extractRootSol; dsimp only [Function.comp_apply]
  cases hf : tbl.filter fun e =>
      decide (e.1.length = K) && e.1.all fun st => decide (st.1.1.1 = 1) && st.1.1.2 with
  | nil => rfl
  | cons hd tl => simp only [pickSol, hf, List.tail_cons]; rfl

end Papers.arxiv_2209_05520
