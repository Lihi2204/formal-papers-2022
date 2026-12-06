module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Friederich, Matthew Graham, Anirban
   Ghosh, Brian Hicks, Ronald Shevchenko, "Experiments with Unit Disk Cover Algorithms for
   Covering Massive Pointsets", arXiv:2205.01716, https://arxiv.org/abs/2205.01716. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01716.Defs
public import Papers.arxiv_2205_01716.Approximation
public import Papers.arxiv_2205_01716.Complexity
public import Papers.arxiv_2205_01716.Heuristics
public import Papers.arxiv_2205_01716.DynHashMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Expected `O(n)` Time and `O(s)` Extra Space Analysis of `FastCover++`

Formalizes the expected-time complexity claim for Heuristic 2 (`FastCover++`, Algorithm 8,
`main.tex:540, 545-599, 626`) from Friederich, Graham, Ghosh, Hicks, and Shevchenko
(`arXiv:2205.01716`): executing all three phases of `FastCover++` directly on a dynamic doubling
multiply-shift hash map `DynHashMap` storing `(cell, BoundingBox)` entries—driving all control
flow from hash-map lookups, traversing the hash buckets to generate the Phase 2 cell order, and
scanning remaining hash buckets in Phase 3—computes a valid coalesced cover in `≤ 3 * s + 1 = O(s)`
extra space and `O(n)` expected time (`≤ 109 * n` when `P ≠ []`, `≤ 2` when `P = []`).

## Main definitions

- `fastCoverPPDynPhase1Step`, `fastCoverPPDynPhase2Step`, `fastCoverPPDynRun`: authentic
  hash-map-backed execution of Phases 1, 2, and 3 of Algorithm 8 (`FastCover++`).
- `fastCoverPPDynBucketOrder`: cell traversal order extracted directly from `H₁`'s hash buckets.

## Main results

- `fastCoverPPDynRun_expected_time_le`: Algorithm 8 executed on `DynHashMap` computes the exact
  coalesced cover for the hash-bucket traversal order in `≤ 3 * (fastCover P.toFinset).card + 1`
  extra space for every seed and `O(n)` expected steps (`≤ 109 * P.length` when `P ≠ []`, `≤ 2`
  when `P = []`, `main.tex:540`).
-/

public section

namespace Papers.arxiv_2205_01716

open Cslib.Algorithms.Lean
open Cslib.Probability

/-! ### Authentic Hash-Map-Backed Execution of `FastCover++` (Algorithm 8) -/

/-- Check cardinal neighbor cell `d` under coordinate filter `guard` in Phase 1 of Algorithm 8:
only if `guard` passes, query `H` via `dynMapLookup`, branch on the lookup result, check
`p ∈ gridDisk d`, and update `d`'s bounding box in `H` via `dynMapUpdateExisting`. -/
private noncomputable def tryCardinalNeighbor {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
    (p : Point2) (d : ℤ × ℤ) (guard : Bool) :
    TimeM ℕ (Option (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))) := by
  classical
  exact if guard then
    let q := dynMapLookup b H (enc d)
    match q.ret with
    | some (_, Bd) =>
      if p ∈ gridDisk d then
        let upd := dynMapUpdateExisting b H (enc d) (d, Bd.insert p)
        ⟨some upd.ret, q.time + upd.time⟩
      else ⟨none, q.time⟩
    | none => ⟨none, q.time⟩
  else ⟨none, 0⟩

/-- Sequential short-circuit evaluation of cardinal neighbor checks `(d, guard)` in Phase 1,
falling back to `fallback` (inserting `gridCell p`) if none covers `p`. -/
private noncomputable def evalTryChain {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)) (p : Point2)
    (accTime : ℕ) (fallback : TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))) :
    List ((ℤ × ℤ) × Bool) → TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
  | [] => ⟨fallback.ret, accTime + fallback.time⟩
  | (d, g) :: rest =>
    let t := tryCardinalNeighbor enc b H p d g
    match t.ret with
    | some H' => ⟨H', accTime + t.time⟩
    | none => evalTryChain enc b H p (accTime + t.time) fallback rest

/-- Phase 1 hash-map step of Algorithm 8 (`FastCover++`, `main.tex:553-584`) metered in `TimeM ℕ`
on `DynHashMap`: queries `(i, j)` and cardinal neighbors `E, W, N, S` (guarded by the inner-square
coordinate filters), driving all control flow from `dynMapLookup` return values and updating or
inserting `(cell, BoundingBox)` directly in `H`. -/
noncomputable def fastCoverPPDynPhase1Step {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)) (p : Point2) :
    TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)) := by
  classical
  let c := gridCell p
  let q0 := dynMapLookup b H (enc c)
  exact match q0.ret with
  | some (_, Bc) =>
    let upd := dynMapUpdateExisting b H (enc c) (c, Bc.insert p)
    ⟨upd.ret, q0.time + upd.time⟩
  | none =>
    let branches : List ((ℤ × ℤ) × Bool) :=
      [ ((c.1 + 1, c.2), decide (Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ≤ p 0)),
        ((c.1 - 1, c.2), decide (p 0 ≤ Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1)),
        ((c.1, c.2 + 1), decide (Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1 ≤ p 1)),
        ((c.1, c.2 - 1), decide (p 1 ≤ Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1)) ]
    let ins := dynMapInsertNew b H (enc c) (c, BoundingBox.singleton p)
    evalTryChain enc b H p q0.time ins branches

/-- Probe a list of adjacent candidate cells in `H` via `dynMapLookup` for the first active
neighbor `d` whose stored bounding box `Bd` satisfies `(Bc.union Bd).diagLen ≤ 2`. -/
noncomputable def findCoalescePartner {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
    (Bc : BoundingBox) : List (ℤ × ℤ) → TimeM ℕ (Option ((ℤ × ℤ) × BoundingBox))
  | [] => ⟨none, 0⟩
  | d :: ds => by
    classical
    let qd := dynMapLookup b H (enc d)
    exact match qd.ret with
    | some (_, Bd) =>
      if (Bc.union Bd).diagLen ≤ 2 then
        ⟨some (d, Bd), qd.time⟩
      else
        let rest := findCoalescePartner enc b H Bc ds
        ⟨rest.ret, qd.time + rest.time⟩
    | none =>
      let rest := findCoalescePartner enc b H Bc ds
      ⟨rest.ret, qd.time + rest.time⟩

/-- Phase 2 coalescing step of Algorithm 8 (`FastCover++`, `main.tex:586-591`) metered in
`TimeM ℕ` on `DynHashMap`: looks up `c` in `H`, probes `adjacentCells c` in `H` if `c` is active,
and deletes both `c` and its partner `d` from `H` while emitting `(Bc.union Bd).center`. -/
noncomputable def fastCoverPPDynPhase2Step {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1)))
    (st : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) × List Point2) (c : ℤ × ℤ) :
    TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) × List Point2) :=
  let qc := dynMapLookup b st.1 (enc c)
  match qc.ret with
  | none => ⟨st, qc.time⟩
  | some (_, Bc) =>
    let probe := findCoalescePartner enc b st.1 Bc (adjacentCells c)
    match probe.ret with
    | none => ⟨st, qc.time + probe.time⟩
    | some (d, Bd) =>
      let del1 := dynMapDelete b st.1 (enc c)
      let del2 := dynMapDelete b del1.ret (enc d)
      ⟨(del2.ret, (Bc.union Bd).center :: st.2),
        qc.time + probe.time + del1.time + del2.time⟩

/-- Full hash-map-backed execution of Algorithm 8 (`FastCover++`, `main.tex:545-599`):
1. Phase 1 populates `H₁ : DynHashMap` with active cells and bounding boxes.
2. Bucket traversal `dynMapEntries H₁` extracts the Phase 2 cell traversal order from `H₁`'s
   hash buckets (charged `2 ^ H₁.logCap + H₁.size`).
3. Phase 2 coalesces adjacent pairs in `H₁` and deletes coalesced cells.
4. Phase 3 scans remaining buckets of `H₂` via `dynMapEntries` (charged `2 ^ H₂.logCap + H₂.size`)
   and appends their grid-disk centers. -/
noncomputable def fastCoverPPDynRun {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (P : List Point2) :
    TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) × List Point2) :=
  let p1 := P.foldl (fun m p ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H p)
    (pure (dynMapEmpty w₀ ((ℤ × ℤ) × BoundingBox)))
  let scan1 := dynMapEntries p1.ret
  let order := scan1.ret.map (fun e ↦ e.2.1)
  let p2 := order.foldl
    (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
    (pure (p1.ret, []))
  let scan3 := dynMapEntries p2.ret.1
  let finalCenters := p2.ret.2 ++ scan3.ret.map (fun e ↦ gridDiskCenter e.2.1)
  ⟨(p2.ret.1, finalCenters), p1.time + scan1.time + p2.time + scan3.time⟩

/-- The cell traversal order extracted from `H₁`'s hash buckets at the end of Phase 1. -/
noncomputable def fastCoverPPDynBucketOrder {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (P : List Point2) : List (ℤ × ℤ) :=
  let p1 := P.foldl (fun m p ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H p)
    (pure (dynMapEmpty w₀ ((ℤ × ℤ) × BoundingBox)))
  (dynMapEntries p1.ret).ret.map (fun e ↦ e.2.1)

private lemma tryCardinalNeighbor_spec {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (hinv : DynHashMapInv b (cells.image enc) (stateValOf enc cells boxOf) cells.card H)
    (hinj : Set.InjOn enc cells)
    (hdom : ∀ x ∈ cells, ∃ B, boxOf x = some B)
    (p : Point2) (d : ℤ × ℤ) (guard : Bool)
    (hcross : ∀ c' ∈ cells, enc d = enc c' → d = c') :
    let res := tryCardinalNeighbor enc b H p d guard
    (guard = true ∧ d ∈ cells ∧ p ∈ gridDisk d →
      ∃ Bd, boxOf d = some Bd ∧
        res.ret = some (dynMapUpdateExisting b H (enc d) (d, Bd.insert p)).ret ∧
        res.time = 2 * (dynMapLookup b H (enc d)).time) ∧
    (¬ (guard = true ∧ d ∈ cells ∧ p ∈ gridDisk d) →
      res.ret = none ∧ res.time ≤ (dynMapLookup b H (enc d)).time) := by
  classical
  by_cases hg : guard = true
  · have hres : tryCardinalNeighbor enc b H p d guard =
        (let q := dynMapLookup b H (enc d)
         match q.ret with
         | some (_, Bd) =>
           if p ∈ gridDisk d then
             let upd := dynMapUpdateExisting b H (enc d) (d, Bd.insert p)
             ⟨some upd.ret, q.time + upd.time⟩
           else ⟨none, q.time⟩
         | none => ⟨none, q.time⟩) := by
      simp [tryCardinalNeighbor, hg]
    rw [hres]
    dsimp only
    rw [dynMapLookup_ret hinv (enc d)]
    by_cases hd : d ∈ cells
    · obtain ⟨Bd, hBd⟩ := hdom d hd
      have hval : stateValOf enc cells boxOf (enc d) = some (d, Bd) := by
        rw [stateValOf_eq_some_of_mem enc cells boxOf hinj hd, hBd]; rfl
      rw [hval]
      dsimp only
      by_cases hdisk : p ∈ gridDisk d
      · have hite : (if p ∈ gridDisk d then
            let upd := dynMapUpdateExisting b H (enc d) (d, Bd.insert p)
            (⟨some upd.ret, (dynMapLookup b H (enc d)).time + upd.time⟩ :
              TimeM ℕ (Option (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))))
          else ⟨none, (dynMapLookup b H (enc d)).time⟩) =
            let upd := dynMapUpdateExisting b H (enc d) (d, Bd.insert p)
            ⟨some upd.ret, (dynMapLookup b H (enc d)).time + upd.time⟩ := by
          simp [hdisk]
        rw [hite]
        dsimp only
        refine ⟨fun _ ↦ ⟨Bd, hBd, rfl, ?_⟩, fun hnot ↦ absurd ⟨hg, hd, hdisk⟩ hnot⟩
        have ht := (dynMapUpdateExisting_spec hinv (Finset.mem_image_of_mem enc hd)
          (d, Bd.insert p)).2
        omega
      · have hite : (if p ∈ gridDisk d then
            let upd := dynMapUpdateExisting b H (enc d) (d, Bd.insert p)
            (⟨some upd.ret, (dynMapLookup b H (enc d)).time + upd.time⟩ :
              TimeM ℕ (Option (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))))
          else ⟨none, (dynMapLookup b H (enc d)).time⟩) =
            ⟨none, (dynMapLookup b H (enc d)).time⟩ := by
          simp [hdisk]
        rw [hite]
        exact ⟨fun h ↦ absurd h.2.2 hdisk, fun _ ↦ ⟨rfl, le_rfl⟩⟩
    · have hnot : ∀ c' ∈ cells, enc c' ≠ enc d := fun c' hc' heq ↦
        hd (hcross c' hc' heq.symm ▸ hc')
      have hval : stateValOf enc cells boxOf (enc d) = none :=
        stateValOf_eq_none_of_not_exists enc cells boxOf hnot
      rw [hval]
      exact ⟨fun h ↦ absurd h.2.1 hd, fun _ ↦ ⟨rfl, le_rfl⟩⟩
  · have hres : tryCardinalNeighbor enc b H p d guard = ⟨none, 0⟩ := by
      simp [tryCardinalNeighbor, hg]
    rw [hres]
    exact ⟨fun h ↦ absurd h.1 hg, fun _ ↦ ⟨rfl, Nat.zero_le _⟩⟩

private lemma evalTryChain_spec {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
    (cells : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (hinv : DynHashMapInv b (cells.image enc) (stateValOf enc cells boxOf) cells.card H)
    (hinj : Set.InjOn enc cells)
    (hdom : ∀ x ∈ cells, ∃ B, boxOf x = some B)
    (p : Point2) (fallback : TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)))
    (pred : (ℤ × ℤ) → Bool) (hpred : ∀ d, pred d = true ↔ d ∈ cells ∧ p ∈ gridDisk d) :
    ∀ (L : List ((ℤ × ℤ) × Bool)) (accTime : ℕ),
      (∀ x ∈ L, ∀ c' ∈ cells, enc x.1 = enc c' → x.1 = c') →
      let res := evalTryChain enc b H p accTime fallback L
      match L.find? (fun x ↦ x.2 && pred x.1) with
      | some (d, _) =>
        ∃ (_hd : d ∈ cells) (Bd : BoundingBox), boxOf d = some Bd ∧
          res.ret = (dynMapUpdateExisting b H (enc d) (d, Bd.insert p)).ret ∧
          res.time ≤ accTime + (L.map (fun x ↦ (dynMapLookup b H (enc x.1)).time)).sum +
            (dynMapLookup b H (enc d)).time
      | none =>
        res.ret = fallback.ret ∧
        res.time ≤ accTime + (L.map (fun x ↦ (dynMapLookup b H (enc x.1)).time)).sum +
          fallback.time := by
  classical
  intro L
  induction L with
  | nil =>
    intro accTime _
    simp [evalTryChain]
  | cons x xs ih =>
    intro accTime hcross
    have hcross_x : ∀ c' ∈ cells, enc x.1 = enc c' → x.1 = c' :=
      hcross x List.mem_cons_self
    have hcross_xs : ∀ y ∈ xs, ∀ c' ∈ cells, enc y.1 = enc c' → y.1 = c' :=
      fun y hy ↦ hcross y (List.mem_cons_of_mem _ hy)
    have htry := tryCardinalNeighbor_spec enc b H cells boxOf hinv hinj hdom p x.1 x.2 hcross_x
    dsimp only [evalTryChain]
    by_cases hx : x.2 = true ∧ x.1 ∈ cells ∧ p ∈ gridDisk x.1
    · have hpredx : (x.2 && pred x.1) = true := by
        simp [hx.1, (hpred x.1).mpr hx.2]
      obtain ⟨Bd, hBd, hret, htime⟩ := htry.1 hx
      rw [hret]
      rw [List.find?_cons_of_pos (p := fun y : (ℤ × ℤ) × Bool ↦ y.2 && pred y.1) hpredx]
      simp only [List.map_cons, List.sum_cons]
      refine ⟨hx.2.1, Bd, hBd, rfl, ?_⟩
      omega
    · have hpredx : (x.2 && pred x.1) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hg : x.2 = true
        · right; exact Bool.eq_false_iff.mpr (fun h ↦ hx ⟨hg, (hpred x.1).mp h⟩)
        · left; exact Bool.eq_false_iff.mpr hg
      obtain ⟨hret, htime⟩ := htry.2 hx
      rw [hret]
      rw [List.find?_cons_of_neg (p := fun y : (ℤ × ℤ) × Bool ↦ y.2 && pred y.1)
        (Bool.eq_false_iff.mp hpredx)]
      simp only [List.map_cons, List.sum_cons]
      have hrec := ih (accTime + (tryCardinalNeighbor enc b H p x.1 x.2).time) hcross_xs
      cases hfind : xs.find? (fun y ↦ y.2 && pred y.1) with
      | none =>
        rw [hfind] at hrec
        refine ⟨hrec.1, ?_⟩
        omega
      | some dy =>
        rw [hfind] at hrec
        rcases hrec with ⟨hd, Bd, hBd, hret', htime'⟩
        refine ⟨hd, Bd, hBd, hret', ?_⟩
        omega

private lemma fastCoverPPPhase1Step_inv_aux (st0 : FastCoverPPPhase1State) (p : Point2)
    (hdom : ∀ c ∈ st0.cells, ∃ B, st0.boxOf c = some B)
    (hbox_sub : ∀ c B, st0.boxOf c = some B → c ∈ st0.cells) :
    let st1 := fastCoverPPPhase1Step st0 p
    (∀ c ∈ st1.cells, ∃ B, st1.boxOf c = some B) ∧
    (∀ c B, st1.boxOf c = some B → c ∈ st1.cells) := by
  have hsp := heuristic1Assign_spec st0.cells p
  let res := heuristic1Assign st0.cells p
  have hcells_eq := fastCoverPPPhase1Step_cells st0 p
  have hbox_eq := fastCoverPPPhase1Step_boxOf st0 p
  dsimp only
  rw [hcells_eq, hbox_eq]
  cases hnew : res.2
  · have hmem : res.1 ∈ st0.cells := hsp.2.2 hnew
    simp only [res, hnew, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro c hc
      by_cases heq : c = res.1
      · subst heq; exact ⟨_, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne heq]; exact hdom c hc
    · intro c B hcB
      by_cases heq : c = res.1
      · subst heq; exact hmem
      · rw [Function.update_of_ne heq] at hcB; exact hbox_sub c B hcB
  · simp only [res, hnew, ↓reduceIte]
    constructor
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc0
      · exact ⟨_, Function.update_self _ _ _⟩
      · by_cases heq : c = res.1
        · subst heq; exact ⟨_, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne heq]; exact hdom c hc0
    · intro c B hcB
      by_cases heq : c = res.1
      · subst heq; exact Finset.mem_insert_self _ _
      · rw [Function.update_of_ne heq] at hcB
        exact Finset.mem_insert_of_mem (hbox_sub c B hcB)

private lemma fastCoverPPDynPhase1_inv {w₀ : ℕ} (hw₀ : 0 < w₀)
    (enc : ℤ × ℤ → Fin (2 ^ w₀)) (P : List Point2)
    (hinj : Set.InjOn enc (cellSetNeighborhood (fastCoverCells P.toFinset))) :
    ∀ (st0 : FastCoverPPPhase1State)
      (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)),
      (∀ c ∈ st0.cells, ∃ B, st0.boxOf c = some B) →
      (∀ c B, st0.boxOf c = some B → c ∈ st0.cells) →
      (∀ d ∈ cellSetNeighborhood (fastCoverCells P.toFinset), ∀ c' ∈ st0.cells,
        enc d = enc c' → d = c') →
      Set.InjOn enc st0.cells →
      (∀ b, DynHashMapInv b (st0.cells.image enc) (stateValOf enc st0.cells st0.boxOf)
        st0.cells.card (tblOf b)) →
      let runOf := fun b ↦
        P.foldl (fun m p ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H p) (pure (tblOf b))
      let stf := P.foldl fastCoverPPPhase1Step st0
      (∀ b, DynHashMapInv b (stf.cells.image enc) (stateValOf enc stf.cells stf.boxOf)
        stf.cells.card (runOf b).ret) ∧
      (∑ b : Fin (2 ^ (w₀ - 1)), (runOf b).time) +
          2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak st0.cells.card) ≤
        2 ^ (w₀ - 1) *
          (24 * P.length + (stf.cells.card - st0.cells.card) +
            rehashPotential (logCapOfPeak stf.cells.card)) := by
  classical
  induction P with
  | nil =>
    intro st0 tblOf _ _ _ _ hinv
    refine ⟨hinv, ?_⟩
    simp
  | cons p ps ih =>
    intro st0 tblOf hdom hsub hcross hinj0 hinv
    have hps_sub : cellSetNeighborhood (fastCoverCells ps.toFinset) ⊆
        cellSetNeighborhood (fastCoverCells (p :: ps).toFinset) :=
      cellSetNeighborhood_mono (by
        intro c hc
        rw [List.toFinset_cons, fastCoverCells_insert]
        exact Finset.mem_insert_of_mem hc)
    have hp_mem : gridCell p ∈ fastCoverCells (p :: ps).toFinset := by
      rw [List.toFinset_cons, fastCoverCells_insert]
      exact Finset.mem_insert_self _ _
    have hp_nbr : gridCell p ∈ cellSetNeighborhood (fastCoverCells (p :: ps).toFinset) :=
      mem_cellSetNeighborhood_self hp_mem
    have hcard_nbr := cardinal_mem_cellSetNeighborhood hp_mem
    have hfold : ∀ b,
        (p :: ps).foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
          (pure (tblOf b)) =
        let st1 := fastCoverPPDynPhase1Step enc b (tblOf b) p
        let rest := ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
          (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := fun b ↦ by
      simp only [List.foldl_cons, pure_bind]
      exact foldl_timeM_split (fastCoverPPDynPhase1Step enc b) ps _
    let c := gridCell p
    have hq0_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc c)
    have hqE_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc (c.1 + 1, c.2))
    have hqW_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc (c.1 - 1, c.2))
    have hqN_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc (c.1, c.2 + 1))
    have hqS_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc (c.1, c.2 - 1))
    let st1 := fastCoverPPPhase1Step st0 p
    have hst1_aux := fastCoverPPPhase1Step_inv_aux st0 p hdom hsub
    by_cases hc0 : c ∈ st0.cells
    · obtain ⟨Bc, hBc⟩ := hdom c hc0
      have hassign : heuristic1Assign st0.cells p = (c, false) :=
        heuristic1Assign_of_mem hc0
      have hst1_cells : st1.cells = st0.cells := by
        simp [st1, fastCoverPPPhase1Step_cells, hassign]
      have hst1_box : st1.boxOf = Function.update st0.boxOf c (some (Bc.insert p)) := by
        dsimp only [st1]
        rw [fastCoverPPPhase1Step_boxOf, hassign]
        simp [hBc]
      let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) :=
        fun b ↦ (dynMapUpdateExisting b (tblOf b) (enc c) (c, Bc.insert p)).ret
      have hstep : ∀ b, fastCoverPPDynPhase1Step enc b (tblOf b) p =
          ⟨tbl1 b, (dynMapLookup b (tblOf b) (enc c)).time +
            (dynMapUpdateExisting b (tblOf b) (enc c) (c, Bc.insert p)).time⟩ := fun b ↦ by
        dsimp only [fastCoverPPDynPhase1Step]
        rw [dynMapLookup_ret (hinv b) (enc c),
          stateValOf_eq_some_of_mem enc st0.cells _ hinj0 hc0, hBc]
        rfl
      have hinv1 : ∀ b, DynHashMapInv b (st1.cells.image enc) (stateValOf enc st1.cells st1.boxOf)
          st1.cells.card (tbl1 b) := fun b ↦ by
        rw [hst1_cells, hst1_box, stateValOf_update enc st0.cells st0.boxOf hinj0 hc0]
        exact (dynMapUpdateExisting_spec (hinv b) (Finset.mem_image_of_mem enc hc0)
          (c, Bc.insert p)).1
      have hrec := ih (hinj.mono hps_sub) st1 tbl1 hst1_aux.1 hst1_aux.2
        (fun d hd c' hc' ↦ hcross d (hps_sub hd) c' (hst1_cells ▸ hc'))
        (hst1_cells ▸ hinj0) hinv1
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold b, hstep b, List.foldl_cons]
        exact hrec.1 b
      · dsimp only
        have hsum :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((p :: ps).foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                (pure (tblOf b))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynMapLookup b (tblOf b) (enc c)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (dynMapUpdateExisting b (tblOf b) (enc c) (c, Bc.insert p)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                (pure (tbl1 b))).time) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold b, hstep b]
        have hupd_sum : ∑ b : Fin (2 ^ (w₀ - 1)),
            (dynMapUpdateExisting b (tblOf b) (enc c) (c, Bc.insert p)).time ≤
            4 * 2 ^ (w₀ - 1) := by
          have hEq : ∀ b, (dynMapUpdateExisting b (tblOf b) (enc c) (c, Bc.insert p)).time =
              (dynMapLookup b (tblOf b) (enc c)).time := fun b ↦
            (dynMapUpdateExisting_spec (hinv b) (Finset.mem_image_of_mem enc hc0) _).2
          simp_rw [hEq]
          exact hq0_sum
        rw [hsum, List.foldl_cons, List.length_cons]
        have hrec2 := hrec.2
        rw [hst1_cells] at hrec2
        simp only [mul_add, mul_one, Nat.mul_comm (2 ^ (w₀ - 1)) 24] at hrec2 ⊢
        linarith [Nat.zero_le (2 ^ (w₀ - 1))]
    · have hq0_none : ∀ b, (dynMapLookup b (tblOf b) (enc c)).ret = none := fun b ↦ by
        rw [dynMapLookup_ret (hinv b) (enc c)]
        exact stateValOf_eq_none_of_not_exists enc st0.cells _ (fun c' hc' heq ↦
          hc0 (hcross c hp_nbr c' hc' heq.symm ▸ hc'))
      let branches : List ((ℤ × ℤ) × Bool) :=
        [ ((c.1 + 1, c.2), decide (Real.sqrt 2 * ((c.1 : ℝ) + 3 / 2) - 1 ≤ p 0)),
          ((c.1 - 1, c.2), decide (p 0 ≤ Real.sqrt 2 * ((c.1 : ℝ) - 1 / 2) + 1)),
          ((c.1, c.2 + 1), decide (Real.sqrt 2 * ((c.2 : ℝ) + 3 / 2) - 1 ≤ p 1)),
          ((c.1, c.2 - 1), decide (p 1 ≤ Real.sqrt 2 * ((c.2 : ℝ) - 1 / 2) + 1)) ]
      have hbranches_cross : ∀ x ∈ branches, ∀ c' ∈ st0.cells, enc x.1 = enc c' → x.1 = c' := by
        intro x hx c' hc' heq
        simp only [branches, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hcross _ hcard_nbr.1 c' hc' heq
        · exact hcross _ hcard_nbr.2.1 c' hc' heq
        · exact hcross _ hcard_nbr.2.2.1 c' hc' heq
        · exact hcross _ hcard_nbr.2.2.2 c' hc' heq
      have hbranches_sum : ∀ b,
          (branches.map (fun x ↦ (dynMapLookup b (tblOf b) (enc x.1)).time)).sum =
          (dynMapLookup b (tblOf b) (enc (c.1 + 1, c.2))).time +
          (dynMapLookup b (tblOf b) (enc (c.1 - 1, c.2))).time +
          (dynMapLookup b (tblOf b) (enc (c.1, c.2 + 1))).time +
          (dynMapLookup b (tblOf b) (enc (c.1, c.2 - 1))).time := fun b ↦ by
        simp [branches, Nat.add_assoc]
      let pred : (ℤ × ℤ) → Bool := fun d ↦ decide (d ∈ st0.cells ∧ p ∈ gridDisk d)
      have hpred : ∀ d, pred d = true ↔ d ∈ st0.cells ∧ p ∈ gridDisk d := fun d ↦ by
        simp [pred]
      have hchain := fun b ↦ evalTryChain_spec enc b (tblOf b) st0.cells st0.boxOf (hinv b)
        hinj0 hdom p (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p))
        pred hpred branches (dynMapLookup b (tblOf b) (enc c)).time hbranches_cross
      have hstep_unfold : ∀ b, fastCoverPPDynPhase1Step enc b (tblOf b) p =
          evalTryChain enc b (tblOf b) p (dynMapLookup b (tblOf b) (enc c)).time
            (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)) branches :=
        fun b ↦ by
          dsimp only [fastCoverPPDynPhase1Step]
          rw [hq0_none b]
      cases hfind : branches.find? (fun x ↦ x.2 && pred x.1) with
      | some dg =>
        have hd_pos : (dg.2 && pred dg.1) = true :=
          List.find?_some (p := fun x : (ℤ × ℤ) × Bool ↦ x.2 && pred x.1) hfind
        simp only [Bool.and_eq_true, hpred] at hd_pos
        have hd : dg.1 ∈ st0.cells := hd_pos.2.1
        have hassign : heuristic1Assign st0.cells p = (dg.1, false) := by
          rw [heuristic1Assign_of_notMem hc0 pred hpred, hfind]
        obtain ⟨Bd, hBd⟩ := hdom dg.1 hd
        have hst1_cells : st1.cells = st0.cells := by
          simp [st1, fastCoverPPPhase1Step_cells, hassign]
        have hst1_box : st1.boxOf = Function.update st0.boxOf dg.1 (some (Bd.insert p)) := by
          dsimp only [st1]
          rw [fastCoverPPPhase1Step_boxOf, hassign]
          simp [hBd]
        let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) :=
          fun b ↦ (dynMapUpdateExisting b (tblOf b) (enc dg.1) (dg.1, Bd.insert p)).ret
        have hinv1 : ∀ b, DynHashMapInv b (st1.cells.image enc)
            (stateValOf enc st1.cells st1.boxOf) st1.cells.card (tbl1 b) := fun b ↦ by
          rw [hst1_cells, hst1_box, stateValOf_update enc st0.cells st0.boxOf hinj0 hd]
          exact (dynMapUpdateExisting_spec (hinv b) (Finset.mem_image_of_mem enc hd)
            (dg.1, Bd.insert p)).1
        have hrec := ih (hinj.mono hps_sub) st1 tbl1 hst1_aux.1 hst1_aux.2
          (fun d' hd' c' hc' ↦ hcross d' (hps_sub hd') c' (hst1_cells ▸ hc'))
          (hst1_cells ▸ hinj0) hinv1
        have hstep_b : ∀ b, (fastCoverPPDynPhase1Step enc b (tblOf b) p).ret = tbl1 b ∧
            (fastCoverPPDynPhase1Step enc b (tblOf b) p).time ≤
              (dynMapLookup b (tblOf b) (enc c)).time +
              (dynMapLookup b (tblOf b) (enc (c.1 + 1, c.2))).time +
              (dynMapLookup b (tblOf b) (enc (c.1 - 1, c.2))).time +
              (dynMapLookup b (tblOf b) (enc (c.1, c.2 + 1))).time +
              (dynMapLookup b (tblOf b) (enc (c.1, c.2 - 1))).time +
              (dynMapLookup b (tblOf b) (enc dg.1)).time := fun b ↦ by
          have hb := hchain b
          rw [hfind] at hb
          rcases hb with ⟨_, Bd', hBd', hret', htime'⟩
          have hBdeq : Bd' = Bd := Option.some.inj (hBd'.symm.trans hBd)
          rw [hstep_unfold b, hret', hBdeq, hbranches_sum b] at *
          exact ⟨rfl, by omega⟩
        refine ⟨fun b ↦ ?_, ?_⟩
        · dsimp only
          rw [hfold b]
          change DynHashMapInv b _ _ _
            (ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
              (pure (fastCoverPPDynPhase1Step enc b (tblOf b) p).ret)).ret
          rw [(hstep_b b).1]
          exact hrec.1 b
        · have hqd_sum := sum_dynMapLookup_time_le hw₀ tblOf hinv (enc dg.1)
          have hstep_sum : ∑ b : Fin (2 ^ (w₀ - 1)),
              (fastCoverPPDynPhase1Step enc b (tblOf b) p).time ≤ 24 * 2 ^ (w₀ - 1) := by
            calc ∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverPPDynPhase1Step enc b (tblOf b) p).time
                ≤ ∑ b : Fin (2 ^ (w₀ - 1)),
                    ((dynMapLookup b (tblOf b) (enc c)).time +
                     (dynMapLookup b (tblOf b) (enc (c.1 + 1, c.2))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1 - 1, c.2))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1, c.2 + 1))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1, c.2 - 1))).time +
                     (dynMapLookup b (tblOf b) (enc dg.1)).time) :=
                  Finset.sum_le_sum (fun b _ ↦ (hstep_b b).2)
              _ ≤ 24 * 2 ^ (w₀ - 1) := by
                  simp only [Finset.sum_add_distrib]
                  linarith
          have hsum :
              (∑ b : Fin (2 ^ (w₀ - 1)),
                ((p :: ps).foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                  (pure (tblOf b))).time) =
              (∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverPPDynPhase1Step enc b (tblOf b) p).time) +
              (∑ b : Fin (2 ^ (w₀ - 1)),
                (ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                  (pure (tbl1 b))).time) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun b _ ↦ ?_)
            rw [hfold b]
            simp only [tbl1]
            rw [(hstep_b b).1]
          rw [hsum, List.foldl_cons, List.length_cons]
          have hrec2 := hrec.2
          rw [hst1_cells] at hrec2
          simp only [mul_add, mul_one, Nat.mul_comm (2 ^ (w₀ - 1)) 24] at hrec2 ⊢
          linarith
      | none =>
        have hassign : heuristic1Assign st0.cells p = (c, true) := by
          rw [heuristic1Assign_of_notMem hc0 pred hpred, hfind]
        have hbox_none : st0.boxOf c = none := by
          by_contra hne
          obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp hne
          exact hc0 (hsub c B hB)
        have hst1_cells : st1.cells = insert c st0.cells := by
          simp [st1, fastCoverPPPhase1Step_cells, hassign]
        have hst1_box : st1.boxOf =
            Function.update st0.boxOf c (some (BoundingBox.singleton p)) := by
          dsimp only [st1]
          rw [fastCoverPPPhase1Step_boxOf, hassign]
          simp [hbox_none]
        have hnotmem_img : enc c ∉ st0.cells.image enc := by
          intro h
          rcases Finset.mem_image.mp h with ⟨c', hc', heq⟩
          exact hc0 (hcross c hp_nbr c' hc' heq.symm ▸ hc')
        let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashMap w₀ ((ℤ × ℤ) × BoundingBox) :=
          fun b ↦ (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).ret
        have hinj1 : Set.InjOn enc st1.cells := by
          rw [hst1_cells]
          intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc₁ hc₂
          rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
          · rfl
          · exact hcross c hp_nbr c₂ hc₂ heq
          · exact (hcross c hp_nbr c₁ hc₁ heq.symm).symm
          · exact hinj0 hc₁ hc₂ heq
        have hcross1 : ∀ d ∈ cellSetNeighborhood (fastCoverCells ps.toFinset),
            ∀ c' ∈ st1.cells, enc d = enc c' → d = c' := by
          intro d hd c' hc' heq
          rw [hst1_cells] at hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc'
          · exact hinj (hps_sub hd) hp_nbr heq
          · exact hcross d (hps_sub hd) c' hc' heq
        have hcard1 : st1.cells.card = st0.cells.card + 1 := by
          rw [hst1_cells, Finset.card_insert_of_notMem hc0]
        have hcard_img : (st0.cells.image enc).card = st0.cells.card :=
          Finset.card_image_of_injOn hinj0
        have hinv1 : ∀ b, DynHashMapInv b (st1.cells.image enc)
            (stateValOf enc st1.cells st1.boxOf) st1.cells.card (tbl1 b) := fun b ↦ by
          have hins := (dynMapInsertNew_spec (hinv b) hnotmem_img
            (c, BoundingBox.singleton p)).1
          rw [hcard_img] at hins
          have hmax : max st0.cells.card (st0.cells.card + 1) = st0.cells.card + 1 := by omega
          rw [hmax, ← hcard1] at hins
          have hinj_ins : Set.InjOn enc (insert c st0.cells : Finset (ℤ × ℤ)) := by
            simpa only [← hst1_cells] using hinj1
          rw [hst1_cells, hst1_box, Finset.image_insert,
            stateValOf_insert enc st0.cells st0.boxOf hinj_ins hc0]
          simpa only [hst1_cells] using hins
        have hins_time : ∀ b,
            (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).time +
              rehashPotential (logCapOfPeak st0.cells.card) =
            1 + rehashPotential (logCapOfPeak st1.cells.card) := fun b ↦ by
          have ht := (dynMapInsertNew_spec (hinv b) hnotmem_img
            (c, BoundingBox.singleton p)).2
          rw [(hinv b).logCap_eq, (hinv1 b).logCap_eq] at ht
          exact ht
        have hstep_b : ∀ b, (fastCoverPPDynPhase1Step enc b (tblOf b) p).ret = tbl1 b ∧
            (fastCoverPPDynPhase1Step enc b (tblOf b) p).time ≤
              (dynMapLookup b (tblOf b) (enc c)).time +
              (dynMapLookup b (tblOf b) (enc (c.1 + 1, c.2))).time +
              (dynMapLookup b (tblOf b) (enc (c.1 - 1, c.2))).time +
              (dynMapLookup b (tblOf b) (enc (c.1, c.2 + 1))).time +
              (dynMapLookup b (tblOf b) (enc (c.1, c.2 - 1))).time +
              (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).time :=
          fun b ↦ by
            have hb := hchain b
            rw [hfind] at hb
            rw [hstep_unfold b, hb.1, hbranches_sum b] at *
            exact ⟨rfl, by omega⟩
        have hrec := ih (hinj.mono hps_sub) st1 tbl1 hst1_aux.1 hst1_aux.2 hcross1 hinj1 hinv1
        refine ⟨fun b ↦ ?_, ?_⟩
        · dsimp only
          rw [hfold b]
          change DynHashMapInv b _ _ _
            (ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
              (pure (fastCoverPPDynPhase1Step enc b (tblOf b) p).ret)).ret
          rw [(hstep_b b).1]
          exact hrec.1 b
        · dsimp only
          have hsum :
              (∑ b : Fin (2 ^ (w₀ - 1)),
                ((p :: ps).foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                  (pure (tblOf b))).time) =
              (∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverPPDynPhase1Step enc b (tblOf b) p).time) +
              (∑ b : Fin (2 ^ (w₀ - 1)),
                (ps.foldl (fun m q ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H q)
                  (pure (tbl1 b))).time) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun b _ ↦ ?_)
            rw [hfold b]
            simp only [tbl1]
            rw [(hstep_b b).1]
          have hstep_sum :
              (∑ b : Fin (2 ^ (w₀ - 1)),
                (fastCoverPPDynPhase1Step enc b (tblOf b) p).time) ≤
              20 * 2 ^ (w₀ - 1) +
              ∑ b : Fin (2 ^ (w₀ - 1)),
                (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).time := by
            calc ∑ b : Fin (2 ^ (w₀ - 1)),
                  (fastCoverPPDynPhase1Step enc b (tblOf b) p).time
                ≤ ∑ b : Fin (2 ^ (w₀ - 1)),
                    ((dynMapLookup b (tblOf b) (enc c)).time +
                     (dynMapLookup b (tblOf b) (enc (c.1 + 1, c.2))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1 - 1, c.2))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1, c.2 + 1))).time +
                     (dynMapLookup b (tblOf b) (enc (c.1, c.2 - 1))).time +
                     (dynMapInsertNew b (tblOf b) (enc c)
                       (c, BoundingBox.singleton p)).time) :=
                  Finset.sum_le_sum (fun b _ ↦ (hstep_b b).2)
              _ ≤ 20 * 2 ^ (w₀ - 1) + _ := by
                  simp only [Finset.sum_add_distrib]
                  linarith
          have hsum_ins :
              (∑ b : Fin (2 ^ (w₀ - 1)),
                (dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).time) +
                2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak st0.cells.card) =
              2 ^ (w₀ - 1) * (1 + rehashPotential (logCapOfPeak st1.cells.card)) := by
            have h1 :
                ∑ b : Fin (2 ^ (w₀ - 1)),
                  ((dynMapInsertNew b (tblOf b) (enc c) (c, BoundingBox.singleton p)).time +
                    rehashPotential (logCapOfPeak st0.cells.card)) =
                ∑ _b : Fin (2 ^ (w₀ - 1)), (1 + rehashPotential (logCapOfPeak st1.cells.card)) :=
              Finset.sum_congr rfl (fun b _ ↦ hins_time b)
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul] at h1
            rw [← mul_add] at h1
            exact h1
          have hcard_le_final :
              st1.cells.card ≤ (ps.foldl fastCoverPPPhase1Step st1).cells.card :=
            Finset.card_le_card (fastCoverPPPhase1_foldl_cells_subset ps st1)
          have hsub_eq :
              1 + ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st1.cells.card) =
              (ps.foldl fastCoverPPPhase1Step st1).cells.card - st0.cells.card := by omega
          rw [hsum, List.foldl_cons, List.length_cons]
          have hrec2 := hrec.2
          have hmul_sub : 2 ^ (w₀ - 1) *
              (1 + ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st1.cells.card)) =
              2 ^ (w₀ - 1) * ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st0.cells.card) :=
            by rw [hsub_eq]
          simp only [mul_add, mul_one, Nat.mul_comm (2 ^ (w₀ - 1)) 24]
            at hstep_sum hsum_ins hrec2 hmul_sub ⊢
          linarith [Nat.zero_le (2 ^ (w₀ - 1))]

private lemma findCoalescePartner_spec {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (H : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox))
    (active : Finset (ℤ × ℤ)) (boxOf : ℤ × ℤ → Option BoundingBox)
    (peak : ℕ) (S_sup : Finset (Fin (2 ^ w₀)))
    (hinv : DynHashMapInv b (active.image enc) (stateValOf enc active boxOf) peak H)
    (hsub : active.image enc ⊆ S_sup) {M : ℕ} (hM : H.logCap = M)
    (hinj_act : Set.InjOn enc active)
    (hdom : ∀ x ∈ active, ∃ B, boxOf x = some B)
    (Bc : BoundingBox) (adj : List (ℤ × ℤ))
    (hcross_adj : ∀ d ∈ adj, ∀ c' ∈ active, enc d = enc c' → d = c') :
    let res := findCoalescePartner enc b H Bc adj
    res.ret = ((adj.find? (canCoalesceWith boxOf active Bc)).bind
      (fun d ↦ (boxOf d).map (d, ·))) ∧
    res.time ≤ (adj.map (fun d ↦ chainBound w₀ M b S_sup (enc d))).sum := by
  classical
  induction adj with
  | nil => simp [findCoalescePartner]
  | cons d ds ih =>
    have hcross_ds : ∀ d' ∈ ds, ∀ c' ∈ active, enc d' = enc c' → d' = c' :=
      fun d' hd' ↦ hcross_adj d' (List.mem_cons_of_mem _ hd')
    have hrec := ih hcross_ds
    dsimp only [findCoalescePartner]
    rw [dynMapLookup_ret hinv (enc d)]
    have htime_d : (dynMapLookup b H (enc d)).time ≤ chainBound w₀ M b S_sup (enc d) :=
      dynMapLookup_time_le_chainBound hinv hsub hM (enc d)
    by_cases hd : d ∈ active
    · obtain ⟨Bd, hBd⟩ := hdom d hd
      have hval : stateValOf enc active boxOf (enc d) = some (d, Bd) := by
        rw [stateValOf_eq_some_of_mem enc active boxOf hinj_act hd, hBd]; rfl
      rw [hval]
      dsimp only
      by_cases hdiag : (Bc.union Bd).diagLen ≤ 2
      · have hcan : canCoalesceWith boxOf active Bc d = true := by
          rw [canCoalesceWith_eq_true_iff]
          exact ⟨hd, by simp [hBd, hdiag]⟩
        rw [List.find?_cons_of_pos (p := canCoalesceWith boxOf active Bc) hcan]
        simp only [hdiag, ↓reduceIte, Option.bind_some, hBd, Option.map_some, List.map_cons,
          List.sum_cons]
        exact ⟨trivial, Nat.le_add_right_of_le htime_d⟩
      · have hcan : canCoalesceWith boxOf active Bc d = false := by
          rw [Bool.eq_false_iff, ne_eq, canCoalesceWith_eq_true_iff]
          rintro ⟨_, h⟩
          simp only [hBd] at h
          exact hdiag h
        rw [List.find?_cons_of_neg (p := canCoalesceWith boxOf active Bc)
          (Bool.eq_false_iff.mp hcan)]
        simp only [hdiag, ↓reduceIte, List.map_cons, List.sum_cons]
        exact ⟨hrec.1, Nat.add_le_add htime_d hrec.2⟩
    · have hnot : ∀ c' ∈ active, enc c' ≠ enc d := fun c' hc' heq ↦
        hd (hcross_adj d List.mem_cons_self c' hc' heq.symm ▸ hc')
      rw [stateValOf_eq_none_of_not_exists enc active boxOf hnot]
      have hcan : canCoalesceWith boxOf active Bc d = false := by
        rw [Bool.eq_false_iff, ne_eq, canCoalesceWith_eq_true_iff]
        rintro ⟨hd', _⟩
        exact hd hd'
      rw [List.find?_cons_of_neg (p := canCoalesceWith boxOf active Bc)
        (Bool.eq_false_iff.mp hcan)]
      simp only [List.map_cons, List.sum_cons]
      exact ⟨hrec.1, Nat.add_le_add htime_d hrec.2⟩

/-- Per-cell deterministic upper bound on Phase 2 time in terms of the initial key set `S_init`
and fixed `M = logCapOfPeak peak`. -/
private def phase2CellBound {w₀ : ℕ} (M : ℕ) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (S_init : Finset (Fin (2 ^ w₀))) (c : ℤ × ℤ) : ℕ :=
  2 * chainBound w₀ M b S_init (enc c) +
    2 * ((adjacentCells c).map (fun d ↦ chainBound w₀ M b S_init (enc d))).sum

private lemma fastCoverPPDynPhase2_inv {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (st1_cells : Finset (ℤ × ℤ))
    (boxOf : ℤ × ℤ → Option BoundingBox) (hinj_nbr : Set.InjOn enc (cellSetNeighborhood st1_cells))
    (hdom1 : ∀ c ∈ st1_cells, ∃ B, boxOf c = some B)
    (order : List (ℤ × ℤ)) (horder : ∀ c ∈ order, c ∈ st1_cells) :
    let S_init := st1_cells.image enc
    let M := logCapOfPeak st1_cells.card
    ∀ (active0 : Finset (ℤ × ℤ)) (coal0 : Finset Point2)
      (H0 : DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)) (L0 : List Point2),
      active0 ⊆ st1_cells →
      L0.toFinset = coal0 →
      DynHashMapInv b (active0.image enc) (stateValOf enc active0 boxOf) st1_cells.card H0 →
      let run := order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
        (pure (H0, L0))
      let stf := order.foldl (fastCoverPPCoalesceStep boxOf) (active0, coal0)
      stf.1 ⊆ active0 ∧
      run.ret.2.toFinset = stf.2 ∧
      DynHashMapInv b (stf.1.image enc) (stateValOf enc stf.1 boxOf) st1_cells.card run.ret.1 ∧
      run.time ≤ (order.map (phase2CellBound M enc b S_init)).sum := by
  classical
  intro S_init M
  induction order with
  | nil =>
    intro active0 coal0 H0 L0 _ hL0 hinv
    simp [hL0, hinv]
  | cons c cs ih =>
    intro active0 coal0 H0 L0 hact_sub hL0 hinv
    have hc_st1 : c ∈ st1_cells := horder c List.mem_cons_self
    have hc_nbr : c ∈ cellSetNeighborhood st1_cells := mem_cellSetNeighborhood_self hc_st1
    have hadj_nbr : ∀ d ∈ adjacentCells c, d ∈ cellSetNeighborhood st1_cells := fun d hd ↦
      adjacentCells_mem_cellSetNeighborhood hc_st1 hd
    have hinj_act : Set.InjOn enc active0 :=
      hinj_nbr.mono (fun x hx ↦ mem_cellSetNeighborhood_self (hact_sub hx))
    have hdom_act : ∀ x ∈ active0, ∃ B, boxOf x = some B := fun x hx ↦ hdom1 x (hact_sub hx)
    have hsub_init : active0.image enc ⊆ S_init := Finset.image_subset_image hact_sub
    have hlogM : H0.logCap = M := hinv.logCap_eq
    have hfold :
        (c :: cs).foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st a)
          (pure (H0, L0)) =
        let st1 := fastCoverPPDynPhase2Step enc b (H0, L0) c
        let rest := cs.foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st a)
          (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := by
      simp only [List.foldl_cons, pure_bind]
      exact foldl_timeM_split (fastCoverPPDynPhase2Step enc b) cs _
    have hqc_le : (dynMapLookup b H0 (enc c)).time ≤ chainBound w₀ M b S_init (enc c) :=
      dynMapLookup_time_le_chainBound hinv hsub_init hlogM (enc c)
    let st_step := fastCoverPPCoalesceStep boxOf (active0, coal0) c
    by_cases hc0 : c ∈ active0
    · obtain ⟨Bc, hBc⟩ := hdom_act c hc0
      have hprobe := findCoalescePartner_spec enc b H0 active0 boxOf st1_cells.card S_init
        hinv hsub_init hlogM hinj_act hdom_act Bc (adjacentCells c)
        (fun d hd c' hc' heq ↦
          hinj_nbr (hadj_nbr d hd) (mem_cellSetNeighborhood_self (hact_sub hc')) heq)
      have hqc_val : (dynMapLookup b H0 (enc c)).ret = some (c, Bc) := by
        rw [dynMapLookup_ret hinv (enc c),
          stateValOf_eq_some_of_mem enc active0 boxOf hinj_act hc0, hBc]
        rfl
      cases hfind : (adjacentCells c).find? (canCoalesceWith boxOf active0 Bc) with
      | none =>
        have hprobe_none : (findCoalescePartner enc b H0 Bc (adjacentCells c)).ret = none := by
          rw [hprobe.1, hfind]; rfl
        have hdyn_step : fastCoverPPDynPhase2Step enc b (H0, L0) c =
            ⟨(H0, L0), (dynMapLookup b H0 (enc c)).time +
              (findCoalescePartner enc b H0 Bc (adjacentCells c)).time⟩ := by
          dsimp only [fastCoverPPDynPhase2Step]
          rw [hqc_val]
          dsimp only
          rw [hprobe_none]
        have hco_step : fastCoverPPCoalesceStep boxOf (active0, coal0) c = (active0, coal0) :=
          fastCoverPPCoalesceStep_eq_self boxOf (active0, coal0) c (by
            rintro ⟨Bc', _, d, _, hBc', hfind', _⟩
            rw [hBc] at hBc'
            cases Option.some.inj hBc'
            rw [hfind] at hfind'
            cases hfind')
        have hrec := ih (fun x hx ↦ horder x (List.mem_cons_of_mem _ hx))
          active0 coal0 H0 L0 hact_sub hL0 hinv
        rw [hfold, hdyn_step, List.foldl_cons, hco_step]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        dsimp only
        have htime_step : (dynMapLookup b H0 (enc c)).time +
            (findCoalescePartner enc b H0 Bc (adjacentCells c)).time ≤
            phase2CellBound M enc b S_init c := by
          have hp2 := hprobe.2
          dsimp only [phase2CellBound]
          omega
        simp only [List.map_cons, List.sum_cons]
        have hrec_t := hrec.2.2.2
        omega
      | some d =>
        have hd_prop := (canCoalesceWith_eq_true_iff _ _ _ _).mp (List.find?_some hfind)
        have hd_mem_adj : d ∈ adjacentCells c := List.mem_of_find?_eq_some hfind
        have hdc : d ≠ c := ((mem_adjacentCells_iff c d).mp hd_mem_adj).1
        have hd0 : d ∈ active0 := hd_prop.1
        obtain ⟨Bd, hBd⟩ := hdom_act d hd0
        have hprobe_some : (findCoalescePartner enc b H0 Bc (adjacentCells c)).ret =
            some (d, Bd) := by
          rw [hprobe.1, hfind]
          simp [hBd]
        have hco_step : fastCoverPPCoalesceStep boxOf (active0, coal0) c =
            ((active0.erase c).erase d, insert (Bc.union Bd).center coal0) :=
          fastCoverPPCoalesceStep_eq_coalesce boxOf (active0, coal0) c d Bc Bd hc0 hBc hfind hBd
        let del1 := dynMapDelete b H0 (enc c)
        let del2 := dynMapDelete b del1.ret (enc d)
        have hdyn_step : fastCoverPPDynPhase2Step enc b (H0, L0) c =
            ⟨(del2.ret, (Bc.union Bd).center :: L0),
              (dynMapLookup b H0 (enc c)).time +
              (findCoalescePartner enc b H0 Bc (adjacentCells c)).time +
              del1.time + del2.time⟩ := by
          dsimp only [fastCoverPPDynPhase2Step]
          rw [hqc_val]
          dsimp only
          rw [hprobe_some]
        have himg_erase1 : (active0.erase c).image enc = (active0.image enc).erase (enc c) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨hxc, hx0⟩, rfl⟩
            exact ⟨fun heq ↦ hxc (hinj_act hx0 hc0 heq), x, hx0, rfl⟩
          · rintro ⟨hkc, x, hx0, rfl⟩
            exact ⟨x, ⟨fun hxc ↦ hkc (by rw [hxc]), hx0⟩, rfl⟩
        have hval_erase1 : stateValOf enc (active0.erase c) boxOf =
            Function.update (stateValOf enc active0 boxOf) (enc c) none := by
          funext k
          by_cases hk : k = enc c
          · subst hk
            rw [Function.update_self]
            exact stateValOf_eq_none_of_not_exists enc (active0.erase c) boxOf
              (fun x hx heq ↦ (Finset.mem_erase.mp hx).1
                (hinj_act (Finset.mem_erase.mp hx).2 hc0 heq))
          · rw [Function.update_of_ne hk]
            by_cases hex : ∃ x ∈ active0, enc x = k
            · rcases hex with ⟨x, hx, rfl⟩
              have hxc : x ≠ c := fun h ↦ hk (congrArg enc h)
              rw [stateValOf_eq_some_of_mem enc (active0.erase c) boxOf
                  (hinj_act.mono (Finset.erase_subset _ _)) (Finset.mem_erase.mpr ⟨hxc, hx⟩),
                stateValOf_eq_some_of_mem enc active0 boxOf hinj_act hx]
            · push Not at hex
              rw [stateValOf_eq_none_of_not_exists enc (active0.erase c) boxOf
                  (fun x hx ↦ hex x (Finset.mem_erase.mp hx).2),
                stateValOf_eq_none_of_not_exists enc active0 boxOf hex]
        have hdel1_spec := dynMapDelete_spec hinv (enc c)
        have hinv1 : DynHashMapInv b ((active0.erase c).image enc)
            (stateValOf enc (active0.erase c) boxOf) st1_cells.card del1.ret := by
          rw [himg_erase1, hval_erase1]
          exact hdel1_spec.1
        have hd1 : d ∈ active0.erase c := Finset.mem_erase.mpr ⟨hdc, hd0⟩
        have hinj1 : Set.InjOn enc (active0.erase c) := hinj_act.mono (Finset.erase_subset _ _)
        have himg_erase2 : ((active0.erase c).erase d).image enc =
            ((active0.erase c).image enc).erase (enc d) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨hxd, hx1⟩, rfl⟩
            exact ⟨fun heq ↦ hxd (hinj1 (Finset.mem_erase.mpr hx1) hd1 heq), x, hx1, rfl⟩
          · rintro ⟨hkd, x, hx1, rfl⟩
            exact ⟨x, ⟨fun hxd ↦ hkd (by rw [hxd]), hx1⟩, rfl⟩
        have hval_erase2 : stateValOf enc ((active0.erase c).erase d) boxOf =
            Function.update (stateValOf enc (active0.erase c) boxOf) (enc d) none := by
          funext k
          by_cases hk : k = enc d
          · subst hk
            rw [Function.update_self]
            exact stateValOf_eq_none_of_not_exists enc ((active0.erase c).erase d) boxOf
              (fun x hx heq ↦ (Finset.mem_erase.mp hx).1
                (hinj1 (Finset.mem_erase.mp hx).2 hd1 heq))
          · rw [Function.update_of_ne hk]
            by_cases hex : ∃ x ∈ active0.erase c, enc x = k
            · rcases hex with ⟨x, hx, rfl⟩
              have hxd : x ≠ d := fun h ↦ hk (congrArg enc h)
              rw [stateValOf_eq_some_of_mem enc ((active0.erase c).erase d) boxOf
                  (hinj1.mono (Finset.erase_subset _ _)) (Finset.mem_erase.mpr ⟨hxd, hx⟩),
                stateValOf_eq_some_of_mem enc (active0.erase c) boxOf hinj1 hx]
            · push Not at hex
              rw [stateValOf_eq_none_of_not_exists enc ((active0.erase c).erase d) boxOf
                  (fun x hx ↦ hex x (Finset.mem_erase.mp hx).2),
                stateValOf_eq_none_of_not_exists enc (active0.erase c) boxOf hex]
        have hdel2_spec := dynMapDelete_spec hinv1 (enc d)
        have hinv2 : DynHashMapInv b (((active0.erase c).erase d).image enc)
            (stateValOf enc ((active0.erase c).erase d) boxOf) st1_cells.card del2.ret := by
          rw [himg_erase2, hval_erase2]
          exact hdel2_spec.1
        have hact1_sub : (active0.erase c).erase d ⊆ st1_cells :=
          (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hact_sub)
        have hL1 : ((Bc.union Bd).center :: L0).toFinset = insert (Bc.union Bd).center coal0 := by
          rw [List.toFinset_cons, hL0]
        have hrec := ih (fun x hx ↦ horder x (List.mem_cons_of_mem _ hx))
          ((active0.erase c).erase d) (insert (Bc.union Bd).center coal0)
          del2.ret ((Bc.union Bd).center :: L0) hact1_sub hL1 hinv2
        rw [hfold, hdyn_step, List.foldl_cons, hco_step]
        refine ⟨hrec.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
          hrec.2.1, hrec.2.2.1, ?_⟩
        dsimp only
        have hdel1_le : del1.time ≤ chainBound w₀ M b S_init (enc c) := by
          dsimp only [del1]
          rw [hdel1_spec.2]
          exact hqc_le
        have hdel2_le : del2.time ≤ chainBound w₀ M b S_init (enc d) := by
          dsimp only [del2]
          rw [hdel2_spec.2]
          exact dynMapLookup_time_le_chainBound hinv1
            ((Finset.image_subset_image (Finset.erase_subset _ _)).trans hsub_init)
            (by dsimp only [del1]; rw [dynMapDelete_logCap, hlogM]) (enc d)
        have hd_sum_le : chainBound w₀ M b S_init (enc d) ≤
            ((adjacentCells c).map (fun d' ↦ chainBound w₀ M b S_init (enc d'))).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hd_mem_adj)
        have htime_step : (dynMapLookup b H0 (enc c)).time +
            (findCoalescePartner enc b H0 Bc (adjacentCells c)).time +
            del1.time + del2.time ≤ phase2CellBound M enc b S_init c := by
          have hp2 := hprobe.2
          dsimp only [phase2CellBound]
          omega
        simp only [List.map_cons, List.sum_cons]
        have hrec_t := hrec.2.2.2
        omega
    · have hqc_none : (dynMapLookup b H0 (enc c)).ret = none := by
        rw [dynMapLookup_ret hinv (enc c)]
        exact stateValOf_eq_none_of_not_exists enc active0 boxOf (fun c' hc' heq ↦
          hc0 (hinj_nbr hc_nbr (mem_cellSetNeighborhood_self (hact_sub hc')) heq.symm ▸ hc'))
      have hdyn_step : fastCoverPPDynPhase2Step enc b (H0, L0) c =
          ⟨(H0, L0), (dynMapLookup b H0 (enc c)).time⟩ := by
        dsimp only [fastCoverPPDynPhase2Step]
        rw [hqc_none]
      have hco_step : fastCoverPPCoalesceStep boxOf (active0, coal0) c = (active0, coal0) :=
        fastCoverPPCoalesceStep_eq_self boxOf (active0, coal0) c (fun ⟨_, _, _, hc, _⟩ ↦ hc0 hc)
      have hrec := ih (fun x hx ↦ horder x (List.mem_cons_of_mem _ hx))
        active0 coal0 H0 L0 hact_sub hL0 hinv
      rw [hfold, hdyn_step, List.foldl_cons, hco_step]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      dsimp only
      have htime_step : (dynMapLookup b H0 (enc c)).time ≤ phase2CellBound M enc b S_init c := by
        dsimp only [phase2CellBound]
        omega
      simp only [List.map_cons, List.sum_cons]
      have hrec_t := hrec.2.2.2
      omega

/-- **Expected `O(n)` Time & `O(s)` Space for `FastCover++` (`main.tex:540, 545-599, 626`)**:
executing Algorithm 8 directly on `DynHashMap` (with no shadow state or external traversal order,
and charging both Phase 2 bucket enumeration and Phase 3 output bucket iteration) computes a valid
coalesced cover matching `fastCoverPlusPlusWithOrder P (fastCoverPPDynBucketOrder enc b P)` in
`≤ 3 * (fastCover P.toFinset).card + 1 = O(s)` extra space for every seed `b`, and in at most
`109 * P.length` expected steps when `P ≠ []` (`2` steps when `P = []`). -/
theorem fastCoverPPDynRun_expected_time_le {w₀ : ℕ} (hw₀ : 0 < w₀)
    (enc : ℤ × ℤ → Fin (2 ^ w₀)) (P : List Point2)
    (hinj : Set.InjOn enc (cellSetNeighborhood (fastCoverCells P.toFinset))) :
    (∀ b : Fin (2 ^ (w₀ - 1)),
      let order := fastCoverPPDynBucketOrder enc b P
      order.Nodup ∧
      order.toFinset = (fastCoverPPPhase1 P).cells ∧
      (fastCoverPPDynRun enc b P).ret.2.toFinset = fastCoverPlusPlusWithOrder P order ∧
      IsUnitDiskCover P.toFinset (fastCoverPPDynRun enc b P).ret.2.toFinset ∧
      (fastCoverPPDynRun enc b P).ret.2.toFinset.card ≤ (fastCoverPlus P).card ∧
      dynMapSpace (fastCoverPPDynRun enc b P).ret.1 ≤ 3 * (fastCover P.toFinset).card + 1) ∧
    (∑ b : Fin (2 ^ (w₀ - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
        ((fastCoverPPDynRun enc b P).time : ℝ)) ≤
      (if P.isEmpty then 2 else 109 * (P.length : ℝ)) := by
  classical
  let st0 : FastCoverPPPhase1State := { cells := ∅, boxOf := fun _ ↦ none }
  have hdom0 : ∀ c ∈ st0.cells, ∃ B, st0.boxOf c = some B :=
    fun _ h ↦ absurd h (Finset.notMem_empty _)
  have hsub0 : ∀ c B, st0.boxOf c = some B → c ∈ st0.cells := by
    intro c B h; simp [st0] at h
  have hp1 := fastCoverPPDynPhase1_inv hw₀ enc P hinj st0
    (fun _ ↦ dynMapEmpty w₀ ((ℤ × ℤ) × BoundingBox)) hdom0 hsub0
    (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) (by simp [st0])
    (fun b ↦ by
      have h0 := dynHashMapInv_empty (w₀ := w₀) (Val := (ℤ × ℤ) × BoundingBox) b
      have hval : stateValOf enc (∅ : Finset (ℤ × ℤ)) (fun _ ↦ none) = fun _ ↦ none := by
        funext k
        exact stateValOf_eq_none_of_not_exists enc ∅ _ (fun _ h ↦ absurd h (Finset.notMem_empty _))
      simpa [st0, hval] using h0)
  let st1 := fastCoverPPPhase1 P
  have hst1_eq : P.foldl fastCoverPPPhase1Step st0 = st1 := (fastCoverPPPhase1_eq_foldl P).symm
  have hst1_sub : st1.cells ⊆ fastCoverCells P.toFinset := by
    rw [fastCoverPPPhase1_cells_eq]
    exact fastCoverPlusCells_subset_fastCoverCells P
  have hinj1_nbr : Set.InjOn enc (cellSetNeighborhood st1.cells) :=
    hinj.mono (cellSetNeighborhood_mono hst1_sub)
  have hinj1 : Set.InjOn enc st1.cells :=
    hinj1_nbr.mono (fun _ hc ↦ mem_cellSetNeighborhood_self hc)
  have hdom1 : ∀ c ∈ st1.cells, ∃ B, st1.boxOf c = some B := by
    have haux : ∀ (L : List Point2) (s : FastCoverPPPhase1State),
        (∀ c ∈ s.cells, ∃ B, s.boxOf c = some B) →
        (∀ c B, s.boxOf c = some B → c ∈ s.cells) →
        ∀ c ∈ (L.foldl fastCoverPPPhase1Step s).cells,
          ∃ B, (L.foldl fastCoverPPPhase1Step s).boxOf c = some B := by
      intro L
      induction L with
      | nil => intro s hs _ c hc; exact hs c hc
      | cons x xs ihL =>
        intro s hs hsub_s
        have hstep := fastCoverPPPhase1Step_inv_aux s x hs hsub_s
        exact ihL (fastCoverPPPhase1Step s x) hstep.1 hstep.2
    rw [← hst1_eq]
    exact haux P st0 hdom0 hsub0
  let p1Of : Fin (2 ^ (w₀ - 1)) → TimeM ℕ (DynHashMap w₀ ((ℤ × ℤ) × BoundingBox)) := fun b ↦
    P.foldl (fun m p ↦ m >>= fun H ↦ fastCoverPPDynPhase1Step enc b H p)
      (pure (dynMapEmpty w₀ ((ℤ × ℤ) × BoundingBox)))
  have hinv1 : ∀ b, DynHashMapInv b (st1.cells.image enc)
      (stateValOf enc st1.cells st1.boxOf) st1.cells.card (p1Of b).ret := fun b ↦ by
    simpa [hst1_eq, p1Of] using hp1.1 b
  have horder_props : ∀ b : Fin (2 ^ (w₀ - 1)),
      let order := fastCoverPPDynBucketOrder enc b P
      order.Nodup ∧ order.toFinset = st1.cells ∧ order.length = st1.cells.card := by
    intro b
    have hscan := dynMapEntries_spec (hinv1 b)
    have hnodup : (fastCoverPPDynBucketOrder enc b P).Nodup := by
      dsimp only [fastCoverPPDynBucketOrder]
      change ((dynMapEntries (p1Of b).ret).ret.map (fun e ↦ e.2.1)).Nodup
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      have hlen_map : ((dynMapEntries (p1Of b).ret).ret.map (fun e ↦ e.2.1)).length =
          (dynMapEntries (p1Of b).ret).ret.length := List.length_map _
      have hi' : (i : ℕ) < (dynMapEntries (p1Of b).ret).ret.length := hlen_map ▸ i.isLt
      have hj' : (j : ℕ) < (dynMapEntries (p1Of b).ret).ret.length := hlen_map ▸ j.isLt
      let ei := (dynMapEntries (p1Of b).ret).ret[i.val]'hi'
      let ej := (dynMapEntries (p1Of b).ret).ret[j.val]'hj'
      have hei := hscan.2.1 ei (List.getElem_mem hi')
      have hej := hscan.2.1 ej (List.getElem_mem hj')
      rcases Finset.mem_image.mp hei.1 with ⟨ci, hci, hci_eq⟩
      rcases Finset.mem_image.mp hej.1 with ⟨cj, hcj, hcj_eq⟩
      have hvi : stateValOf enc st1.cells st1.boxOf (enc ci) = some ei.2 := hci_eq ▸ hei.2
      have hvj : stateValOf enc st1.cells st1.boxOf (enc cj) = some ej.2 := hcj_eq ▸ hej.2
      obtain ⟨Bi, hBi⟩ := hdom1 ci hci
      obtain ⟨Bj, hBj⟩ := hdom1 cj hcj
      rw [stateValOf_eq_some_of_mem enc st1.cells _ hinj1 hci, hBi] at hvi
      rw [stateValOf_eq_some_of_mem enc st1.cells _ hinj1 hcj, hBj] at hvj
      have hci_e : ei.2.1 = ci := congrArg Prod.fst (Option.some.inj hvi).symm
      have hcj_e : ej.2.1 = cj := congrArg Prod.fst (Option.some.inj hvj).symm
      have heq_c : ci = cj := by
        simpa [ei, ej, hci_e, hcj_e] using heq
      have heq_k : ei.1 = ej.1 := hci_eq.symm.trans (congrArg enc heq_c |>.trans hcj_eq)
      have hnodup_fst := hscan.1
      rw [List.nodup_iff_injective_getElem] at hnodup_fst
      have hi_fst : (i : ℕ) < ((dynMapEntries (p1Of b).ret).ret.map Prod.fst).length :=
        Nat.lt_of_lt_of_eq hi' (List.length_map _).symm
      have hj_fst : (j : ℕ) < ((dynMapEntries (p1Of b).ret).ret.map Prod.fst).length :=
        Nat.lt_of_lt_of_eq hj' (List.length_map _).symm
      have heq_fin : (⟨i.val, hi_fst⟩ : Fin _) = ⟨j.val, hj_fst⟩ :=
        hnodup_fst (by simpa [ei, ej] using heq_k)
      rw [Fin.ext_iff] at heq_fin
      exact Fin.ext heq_fin
    have hset : (fastCoverPPDynBucketOrder enc b P).toFinset = st1.cells := by
      ext c
      dsimp only [fastCoverPPDynBucketOrder]
      change c ∈ ((dynMapEntries (p1Of b).ret).ret.map (fun e ↦ e.2.1)).toFinset ↔ c ∈ st1.cells
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨e, he, rfl⟩
        have he_prop := hscan.2.1 e he
        rcases Finset.mem_image.mp he_prop.1 with ⟨c', hc', hc'_eq⟩
        have hv : stateValOf enc st1.cells st1.boxOf (enc c') = some e.2 := hc'_eq ▸ he_prop.2
        obtain ⟨B', hB'⟩ := hdom1 c' hc'
        rw [stateValOf_eq_some_of_mem enc st1.cells _ hinj1 hc', hB'] at hv
        have : e.2.1 = c' := congrArg Prod.fst (Option.some.inj hv).symm
        rwa [this]
      · intro hc
        obtain ⟨v, hv, hmem⟩ := hscan.2.2.1 (enc c) (Finset.mem_image_of_mem enc hc)
        obtain ⟨B, hB⟩ := hdom1 c hc
        rw [stateValOf_eq_some_of_mem enc st1.cells _ hinj1 hc, hB] at hv
        have he_fst : v.1 = c := congrArg Prod.fst (Option.some.inj hv).symm
        exact ⟨(enc c, v), hmem, he_fst⟩
    have hlen : (fastCoverPPDynBucketOrder enc b P).length = st1.cells.card := by
      rw [← List.toFinset_card_of_nodup hnodup, hset]
    exact ⟨hnodup, hset, hlen⟩
  have hp2 := fun b ↦
    fastCoverPPDynPhase2_inv enc b st1.cells st1.boxOf hinj1_nbr hdom1
      (fastCoverPPDynBucketOrder enc b P)
      (fun c hc ↦ (horder_props b).2.1 ▸ List.mem_toFinset.mpr hc)
      st1.cells ∅ (p1Of b).ret [] Finset.Subset.rfl rfl (hinv1 b)
  have hs1_le_s : st1.cells.card ≤ (fastCover P.toFinset).card := by
    rw [fastCoverPPPhase1_cells_eq, ← fastCoverPlus_card_eq_cells_card]
    exact fastCoverPlus_card_le_fastCover P
  have hs1_eq : st1.cells.card = (fastCoverPlus P).card := by
    rw [fastCoverPPPhase1_cells_eq, fastCoverPlus_card_eq_cells_card]
  have hs_le_n : (fastCover P.toFinset).card ≤ P.length :=
    (fastCover_card_le_card P.toFinset).trans (List.toFinset_card_le P)
  constructor
  · intro b
    have hord := horder_props b
    have hp2b := hp2 b
    have hscan3 := dynMapEntries_spec hp2b.2.2.1
    set stf := (fastCoverPPDynBucketOrder enc b P).foldl
      (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)
    set p2 := (fastCoverPPDynBucketOrder enc b P).foldl
      (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c) (pure ((p1Of b).ret, []))
    have hrun_ret : (fastCoverPPDynRun enc b P).ret =
        (p2.ret.1, p2.ret.2 ++
          (dynMapEntries p2.ret.1).ret.map (fun e ↦ gridDiskCenter e.2.1)) := by
      rfl
    have hcenters : (fastCoverPPDynRun enc b P).ret.2.toFinset =
        fastCoverPlusPlusWithOrder P (fastCoverPPDynBucketOrder enc b P) := by
      rw [hrun_ret, List.toFinset_append, hp2b.2.1, fastCoverPlusPlusWithOrder_eq]
      congr 1
      ext q
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        have he_prop := hscan3.2.1 e he
        rcases Finset.mem_image.mp he_prop.1 with ⟨c, hc, hc_eq⟩
        have hinj_stf : Set.InjOn enc stf.1 := hinj1.mono hp2b.1
        have hv : stateValOf enc stf.1 st1.boxOf (enc c) = some e.2 := hc_eq ▸ he_prop.2
        obtain ⟨B, hB⟩ := hdom1 c (hp2b.1 hc)
        rw [stateValOf_eq_some_of_mem enc stf.1 _ hinj_stf hc, hB] at hv
        have he_fst : e.2.1 = c := congrArg Prod.fst (Option.some.inj hv).symm
        exact ⟨c, hc, by rw [he_fst]⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨v, hv, hmem⟩ := hscan3.2.2.1 (enc c) (Finset.mem_image_of_mem enc hc)
        have hinj_stf : Set.InjOn enc stf.1 := hinj1.mono hp2b.1
        obtain ⟨B, hB⟩ := hdom1 c (hp2b.1 hc)
        rw [stateValOf_eq_some_of_mem enc stf.1 _ hinj_stf hc, hB] at hv
        have he_fst : v.1 = c := congrArg Prod.fst (Option.some.inj hv).symm
        exact ⟨(enc c, v), hmem, by rw [he_fst]⟩
    refine ⟨hord.1, hord.2.1, hcenters, ?_, ?_, ?_⟩
    · rw [hcenters]
      exact isUnitDiskCover_fastCoverPlusPlusWithOrder P _
    · rw [hcenters]
      exact fastCoverPlusPlusWithOrder_card_le_fastCoverPlus P _
    · rw [hrun_ret]
      dsimp only
      have hsp := dynMapSpace_le_of_inv hp2b.2.2.1
      omega
  · by_cases hPnil : P = []
    · subst hPnil
      have hrun_nil : ∀ b, (fastCoverPPDynRun enc b []).time = 2 := fun b ↦ by
        simp [fastCoverPPDynRun, dynMapEntries_empty_ret, dynMapEntries_empty_time]
      simp only [List.isEmpty_nil, ↓reduceIte, hrun_nil]
      have hpmf : ∑ b : Fin (2 ^ (w₀ - 1)),
          ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) * (2 : ℝ) = 2 := by
        rw [← Finset.sum_mul]
        have hsum1 : (∑ b : Fin (2 ^ (w₀ - 1)),
            (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) = 1 := by
          have hpos : (0 : ℝ) < (2 ^ (w₀ - 1) : ℕ) := by positivity
          have hp : ∀ b : Fin (2 ^ (w₀ - 1)),
              (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal =
                ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ := fun b ↦ by
            simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
          simp_rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hpos]
        rw [hsum1, one_mul]
      exact le_of_eq hpmf
    · have hPne : P.isEmpty = false := List.isEmpty_eq_false_iff.mpr hPnil
      simp only [hPne, Bool.false_eq_true, ↓reduceIte]
      have hs1_pos : 1 ≤ st1.cells.card := by
        cases P with
        | nil => exact absurd rfl hPnil
        | cons p ps =>
          have hc_cov : ∃ c ∈ st1.cells, p ∈ gridDisk c := by
            have hmem : p ∈ (p :: ps).toFinset := by simp
            rw [fastCoverPPPhase1_cells_eq]
            have hcov := (isUnitDiskCover_iff _ _).mp
              (isUnitDiskCover_fastCoverPlus (p :: ps)) p hmem
            rw [fastCoverPlus_eq_image] at hcov
            rcases hcov with ⟨q, hq, hpd⟩
            rw [Finset.mem_image] at hq
            rcases hq with ⟨c, hc, rfl⟩
            exact ⟨c, hc, (mem_gridDisk_iff p c).mpr hpd⟩
          rcases hc_cov with ⟨c, hc, _⟩
          exact Finset.card_pos.mpr ⟨c, hc⟩
      have hpow_le : 2 ^ logCapOfPeak st1.cells.card < 2 * st1.cells.card :=
        pow_logCapOfPeak_le_two_mul st1.cells.card hs1_pos
      have htime1 := hp1.2
      rw [hst1_eq] at htime1
      simp only [st0, Finset.card_empty, rehashPotential_logCapOfPeak_zero, mul_zero, add_zero,
        Nat.sub_zero] at htime1
      have hreh : rehashPotential (logCapOfPeak st1.cells.card) ≤ 6 * st1.cells.card :=
        rehashPotential_logCapOfPeak_le st1.cells.card
      have h1 : ∑ b : Fin (2 ^ (w₀ - 1)), (p1Of b).time ≤
          2 ^ (w₀ - 1) * (24 * P.length + 7 * st1.cells.card) :=
        htime1.trans (Nat.mul_le_mul_left _ (by omega))
      have hscan1_le : ∀ b, (dynMapEntries (p1Of b).ret).time ≤ 3 * st1.cells.card := fun b ↦ by
        have h := (dynMapEntries_spec (hinv1 b)).2.2.2
        have hl := (hinv1 b).logCap_eq
        have hs := (hinv1 b).size_eq
        have hcard : (st1.cells.image enc).card = st1.cells.card :=
          Finset.card_image_of_injOn hinj1
        have hpow_b : 2 ^ (p1Of b).ret.logCap < 2 * st1.cells.card := by
          rw [hl]; exact hpow_le
        omega
      have hscan3_le : ∀ b,
          (dynMapEntries ((fastCoverPPDynBucketOrder enc b P).foldl
            (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
            (pure ((p1Of b).ret, []))).ret.1).time ≤ 3 * st1.cells.card := fun b ↦ by
        have hinv2 := (hp2 b).2.2.1
        have h := (dynMapEntries_spec hinv2).2.2.2
        have hl := hinv2.logCap_eq
        have hs := hinv2.size_eq
        have hcard_le : (((fastCoverPPDynBucketOrder enc b P).foldl
            (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)).1.image enc).card ≤
            st1.cells.card := by
          calc _ ≤ ((fastCoverPPDynBucketOrder enc b P).foldl
                (fastCoverPPCoalesceStep st1.boxOf) (st1.cells, ∅)).1.card := Finset.card_image_le
            _ ≤ st1.cells.card := Finset.card_le_card (hp2 b).1
        have hpow_b : 2 ^ ((fastCoverPPDynBucketOrder enc b P).foldl
            (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
            (pure ((p1Of b).ret, []))).ret.1.logCap < 2 * st1.cells.card := by
          rw [hl]; exact hpow_le
        omega
      set S_init := st1.cells.image enc
      set M := logCapOfPeak st1.cells.card
      have hp2_le_sum : ∀ b,
          ((fastCoverPPDynBucketOrder enc b P).foldl
            (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
            (pure ((p1Of b).ret, []))).time ≤
          ∑ c ∈ st1.cells, phase2CellBound M enc b S_init c := fun b ↦ by
        have hle := (hp2 b).2.2.2
        have hord := horder_props b
        have heq_sum : ((fastCoverPPDynBucketOrder enc b P).map
              (phase2CellBound M enc b S_init)).sum =
            ∑ c ∈ st1.cells, phase2CellBound M enc b S_init c := by
          rw [← List.sum_toFinset _ hord.1, hord.2.1]
        exact heq_sum ▸ hle
      have hMle : M ≤ w₀ := by
        have b0 : Fin (2 ^ (w₀ - 1)) := ⟨0, Nat.two_pow_pos _⟩
        have := (hinv1 b0).logCap_eq
        have := (p1Of b0).ret.hlogCap
        omega
      have hcard_S : S_init.card ≤ 2 ^ M := by
        have : S_init.card ≤ st1.cells.card := Finset.card_image_le
        exact this.trans (pow_logCapOfPeak_ge st1.cells.card)
      have hsum_cell : ∀ c : ℤ × ℤ,
          ∑ b : Fin (2 ^ (w₀ - 1)), phase2CellBound M enc b S_init c ≤ 72 * 2 ^ (w₀ - 1) := by
        intro c
        simp only [phase2CellBound, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcc := sum_chainBound_le hw₀ hMle hcard_S (enc c)
        have hadj_sum : ∑ b : Fin (2 ^ (w₀ - 1)),
            ((adjacentCells c).map (fun d ↦ chainBound w₀ M b S_init (enc d))).sum ≤
            32 * 2 ^ (w₀ - 1) := by
          have hswap : ∀ L : List (ℤ × ℤ),
              ∑ b : Fin (2 ^ (w₀ - 1)),
                (L.map (fun d ↦ chainBound w₀ M b S_init (enc d))).sum ≤
              4 * L.length * 2 ^ (w₀ - 1) := by
            intro L
            induction L with
            | nil => simp
            | cons d ds ihL =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
              have hd := sum_chainBound_le hw₀ hMle hcard_S (enc d)
              linarith
          have h8 := hswap (adjacentCells c)
          rw [adjacentCells_length] at h8
          linarith
        linarith
      have h2 : ∑ b : Fin (2 ^ (w₀ - 1)),
          ((fastCoverPPDynBucketOrder enc b P).foldl
            (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
            (pure ((p1Of b).ret, []))).time ≤ 2 ^ (w₀ - 1) * (72 * st1.cells.card) := by
        calc ∑ b : Fin (2 ^ (w₀ - 1)),
              ((fastCoverPPDynBucketOrder enc b P).foldl
                (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
                (pure ((p1Of b).ret, []))).time
            ≤ ∑ b : Fin (2 ^ (w₀ - 1)), ∑ c ∈ st1.cells, phase2CellBound M enc b S_init c :=
              Finset.sum_le_sum (fun b _ ↦ hp2_le_sum b)
          _ = ∑ c ∈ st1.cells, ∑ b : Fin (2 ^ (w₀ - 1)), phase2CellBound M enc b S_init c :=
              Finset.sum_comm
          _ ≤ ∑ _c ∈ st1.cells, 72 * 2 ^ (w₀ - 1) :=
              Finset.sum_le_sum (fun c _ ↦ hsum_cell c)
          _ = 2 ^ (w₀ - 1) * (72 * st1.cells.card) := by
              rw [Finset.sum_const, smul_eq_mul]; ring
      have hscans : ∑ b : Fin (2 ^ (w₀ - 1)),
          ((dynMapEntries (p1Of b).ret).time +
            (dynMapEntries ((fastCoverPPDynBucketOrder enc b P).foldl
              (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
              (pure ((p1Of b).ret, []))).ret.1).time) ≤
          2 ^ (w₀ - 1) * (6 * st1.cells.card) := by
        calc _ ≤ ∑ _b : Fin (2 ^ (w₀ - 1)), (6 * st1.cells.card) :=
              Finset.sum_le_sum (fun b _ ↦ by
                have := hscan1_le b; have := hscan3_le b; omega)
          _ = 2 ^ (w₀ - 1) * (6 * st1.cells.card) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have htime_eq : ∀ b, (fastCoverPPDynRun enc b P).time =
          (p1Of b).time +
          ((fastCoverPPDynBucketOrder enc b P).foldl
            (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
            (pure ((p1Of b).ret, []))).time +
          ((dynMapEntries (p1Of b).ret).time +
            (dynMapEntries ((fastCoverPPDynBucketOrder enc b P).foldl
              (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc b st c)
              (pure ((p1Of b).ret, []))).ret.1).time) := fun b ↦ by
        dsimp only [fastCoverPPDynRun, fastCoverPPDynBucketOrder, p1Of]
        omega
      have hnat : ∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverPPDynRun enc b P).time ≤
          2 ^ (w₀ - 1) * (109 * P.length) := by
        simp_rw [htime_eq, Finset.sum_add_distrib]
        simp only [Finset.sum_add_distrib] at hscans
        have hcomb : (24 * P.length + 7 * st1.cells.card) +
            72 * st1.cells.card + 6 * st1.cells.card ≤ 109 * P.length := by
          omega
        calc _ ≤ 2 ^ (w₀ - 1) * (24 * P.length + 7 * st1.cells.card) +
                2 ^ (w₀ - 1) * (72 * st1.cells.card) +
                2 ^ (w₀ - 1) * (6 * st1.cells.card) := by
              exact Nat.add_le_add (Nat.add_le_add h1 h2) hscans
          _ = 2 ^ (w₀ - 1) * ((24 * P.length + 7 * st1.cells.card) +
                72 * st1.cells.card + 6 * st1.cells.card) := by
              simp only [mul_add]
          _ ≤ 2 ^ (w₀ - 1) * (109 * P.length) := Nat.mul_le_mul_left _ hcomb
      have hpos : (0 : ℝ) < (2 ^ (w₀ - 1) : ℕ) := by positivity
      have hpmf : ∀ b : Fin (2 ^ (w₀ - 1)),
          (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal = ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ :=
        fun b ↦ by simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      simp_rw [hpmf, ← Finset.mul_sum]
      have hreal : (∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverPPDynRun enc b P).time : ℝ)) ≤
          ((2 ^ (w₀ - 1) : ℕ) : ℝ) * (109 * (P.length : ℝ)) := by
        exact_mod_cast hnat
      calc ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ *
            ∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverPPDynRun enc b P).time : ℝ)
          ≤ ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ * (((2 ^ (w₀ - 1) : ℕ) : ℝ) * (109 * (P.length : ℝ))) := by
            gcongr
        _ = 109 * (P.length : ℝ) := by field_simp [ne_of_gt hpos]

attribute [nolint defsWithUnderscore]
  fastCoverPPDynPhase1Step findCoalescePartner fastCoverPPDynPhase2Step
  fastCoverPPDynRun fastCoverPPDynBucketOrder

end Papers.arxiv_2205_01716
