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
public import Papers.arxiv_2205_01716.Complexity
public import Papers.arxiv_2205_01716.Heuristics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Expected `O(n)` Time and `O(s)` Extra Space Analysis of `FastCover++`

Formalizes the expected-time complexity claim for Heuristic 2 (`FastCover++`, Algorithm 8,
`main.tex:540, 545-599`) from Friederich, Graham, Ghosh, Hicks, and Shevchenko
(`arXiv:2205.01716`): executing Phase 1 and Phase 2 of `FastCover++` on the dynamic doubling
multiply-shift hash table `DynHashTable` computes the exact coalesced cover in
`≤ 3 * s + 1 = O(s)` extra space and `≤ 71 * n = O(n)` expected time.

## Main definitions

- `fastCoverPPDynPhase1Step`: Phase 1 hash-table step (`5` lookups + at most `1` insert).
- `fastCoverPPDynPhase2Step`: Phase 2 coalescing step (`1` lookup + `8` adjacent-cell lookups +
  at most `2` deletions).
- `fastCoverPPDynRun`: full `TimeM ℕ`-metered execution of Algorithm 8 (`FastCover++`).

## Main results

- `fastCoverPPDynRun_expected_time_le`: Algorithm 8 produces `fastCoverPlusPlusWithOrder P order`
  in `≤ 3 * (fastCover P.toFinset).card + 1 = O(s)` extra space for every seed and at most
  `71 * P.length = O(n)` expected steps (`main.tex:540`).
-/

public section

namespace Papers.arxiv_2205_01716

open Cslib.Algorithms.Lean
open Cslib.Probability

/-- Phase 1 hash-table step of Algorithm 8 (`FastCover++`) metered in `TimeM ℕ` on `DynHashTable`:
up to `5` `dynQuery` calls (`(i, j)` and cardinal neighbors `E, W, N, S`) plus at most `1`
`dynInsertNew`. -/
noncomputable def fastCoverPPDynPhase1Step {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (st : DynHashTable w₀ × FastCoverPPPhase1State) (p : Point2) :
    TimeM ℕ (DynHashTable w₀ × FastCoverPPPhase1State) :=
  let c := gridCell p
  let q0 := dynQuery b st.1 (enc c)
  let qE := dynQuery b st.1 (enc (c.1 + 1, c.2))
  let qW := dynQuery b st.1 (enc (c.1 - 1, c.2))
  let qN := dynQuery b st.1 (enc (c.1, c.2 + 1))
  let qS := dynQuery b st.1 (enc (c.1, c.2 - 1))
  let qTime := q0.time + qE.time + qW.time + qN.time + qS.time
  let res := heuristic1Assign st.2.cells p
  let st' := fastCoverPPPhase1Step st.2 p
  if res.2 then
    let ins := dynInsertNew b st.1 (enc res.1)
    ⟨(ins.ret, st'), qTime + ins.time⟩
  else
    ⟨(st.1, st'), qTime⟩

/-- Phase 2 coalescing step of Algorithm 8 (`FastCover++`) metered in `TimeM ℕ` on `DynHashTable`:
`1` `dynQuery` for `c`, `8` `dynQuery` probes of `adjacentCells c`, and `2` `dynDelete` operations
whenever `c` coalesces with an active adjacent cell `d` (`main.tex:540, 586-591`). -/
noncomputable def fastCoverPPDynPhase2Step {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (boxOf : ℤ × ℤ → Option BoundingBox) (b : Fin (2 ^ (w₀ - 1)))
    (st : DynHashTable w₀ × (Finset (ℤ × ℤ) × Finset Point2)) (c : ℤ × ℤ) :
    TimeM ℕ (DynHashTable w₀ × (Finset (ℤ × ℤ) × Finset Point2)) := by
  classical
  let qc := dynQuery b st.1 (enc c)
  let qAdjTime := ((adjacentCells c).map (fun d ↦ (dynQuery b st.1 (enc d)).time)).sum
  exact if hc : c ∈ st.2.1 then
    match boxOf c with
    | none => ⟨st, qc.time + qAdjTime⟩
    | some Bc =>
      match (adjacentCells c).find? (canCoalesceWith boxOf st.2.1 Bc) with
      | none => ⟨st, qc.time + qAdjTime⟩
      | some d =>
        match boxOf d with
        | none => ⟨st, qc.time + qAdjTime⟩
        | some Bd =>
          let del1 := dynDelete b st.1 (enc c)
          let del2 := dynDelete b del1.ret (enc d)
          ⟨(del2.ret, ((st.2.1.erase c).erase d, insert (Bc.union Bd).center st.2.2)),
            qc.time + qAdjTime + del1.time + del2.time⟩
  else
    ⟨st, qc.time + qAdjTime⟩

/-- Full hash-table-backed execution of Algorithm 8 (`FastCover++`, Phase 1 + Phase 2) metered in
`TimeM ℕ`. -/
noncomputable def fastCoverPPDynRun {w₀ : ℕ} (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (b : Fin (2 ^ (w₀ - 1))) (P : List Point2) (order : List (ℤ × ℤ)) :
    TimeM ℕ (DynHashTable w₀ × Finset Point2) := by
  classical
  let p1 := P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
    (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))
  let p2 := order.foldl
    (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc p1.ret.2.boxOf b st c)
    (pure (p1.ret.1, (p1.ret.2.cells, ∅)))
  exact ⟨(p2.ret.1, p2.ret.2.2 ∪ p2.ret.2.1.image gridDiskCenter), p1.time + p2.time⟩

private lemma foldl_timeM_split {α β : Type*} (step : α → β → TimeM ℕ α) (L : List β)
    (m : TimeM ℕ α) :
    L.foldl (fun acc x ↦ acc >>= fun st ↦ step st x) m =
    let rest := L.foldl (fun acc x ↦ acc >>= fun st ↦ step st x) (pure m.ret)
    ⟨rest.ret, m.time + rest.time⟩ := by
  induction L generalizing m with
  | nil =>
    cases m
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (m >>= fun st ↦ step st x), ih ((pure m.ret : TimeM ℕ α) >>= fun st ↦ step st x)]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, zero_add]
    ext <;> simp [Nat.add_assoc]

private lemma fastCoverPPDynPhase1_inv {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (P : List Point2) (hinj : Set.InjOn enc (fastCoverCells P.toFinset)) :
    ∀ (st0 : FastCoverPPPhase1State) (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀),
      (∀ c ∈ fastCoverCells P.toFinset, ∀ c' ∈ st0.cells, enc c = enc c' → c = c') →
      Set.InjOn enc st0.cells →
      (∀ b, DynHashInv b (st0.cells.image enc) st0.cells.card (tblOf b)) →
      let runOf := fun b ↦
        P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p) (pure (tblOf b, st0))
      let stf := P.foldl fastCoverPPPhase1Step st0
      (∀ b, (runOf b).ret.2 = stf ∧
        DynHashInv b (stf.cells.image enc) stf.cells.card (runOf b).ret.1) ∧
      (∑ b : Fin (2 ^ (w₀ - 1)), (runOf b).time) +
          2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak st0.cells.card) ≤
        2 ^ (w₀ - 1) *
          (20 * P.length + (stf.cells.card - st0.cells.card) +
            rehashPotential (logCapOfPeak stf.cells.card)) := by
  induction P with
  | nil =>
    intro st0 tblOf _ _ hinv
    refine ⟨fun b ↦ ⟨rfl, hinv b⟩, ?_⟩
    simp
  | cons p ps ih =>
    intro st0 tblOf hcross hinj0 hinv
    have hps_sub : fastCoverCells ps.toFinset ⊆ fastCoverCells (p :: ps).toFinset := by
      intro c hc
      rw [List.toFinset_cons, fastCoverCells_insert]
      exact Finset.mem_insert_of_mem hc
    have hp_mem : gridCell p ∈ fastCoverCells (p :: ps).toFinset := by
      rw [List.toFinset_cons, fastCoverCells_insert]
      exact Finset.mem_insert_self _ _
    have hfold : ∀ b,
        (p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
          (pure (tblOf b, st0)) =
        let st1 := fastCoverPPDynPhase1Step enc b (tblOf b, st0) p
        let rest := ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
          (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := fun b ↦ by
      simp only [List.foldl_cons, pure_bind]
      exact foldl_timeM_split (fastCoverPPDynPhase1Step enc b) ps _
    have hq_sum :
        ∑ b : Fin (2 ^ (w₀ - 1)),
          ((dynQuery b (tblOf b) (enc (gridCell p))).time +
           (dynQuery b (tblOf b) (enc ((gridCell p).1 + 1, (gridCell p).2))).time +
           (dynQuery b (tblOf b) (enc ((gridCell p).1 - 1, (gridCell p).2))).time +
           (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 + 1))).time +
           (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 - 1))).time) ≤
        20 * 2 ^ (w₀ - 1) := by
      simp only [Finset.sum_add_distrib]
      have h1 := sum_dynQuery_time_le hw₀ tblOf hinv (enc (gridCell p))
      have h2 := sum_dynQuery_time_le hw₀ tblOf hinv (enc ((gridCell p).1 + 1, (gridCell p).2))
      have h3 := sum_dynQuery_time_le hw₀ tblOf hinv (enc ((gridCell p).1 - 1, (gridCell p).2))
      have h4 := sum_dynQuery_time_le hw₀ tblOf hinv (enc ((gridCell p).1, (gridCell p).2 + 1))
      have h5 := sum_dynQuery_time_le hw₀ tblOf hinv (enc ((gridCell p).1, (gridCell p).2 - 1))
      linarith
    let st1 := fastCoverPPPhase1Step st0 p
    let res := heuristic1Assign st0.cells p
    have hsp := heuristic1Assign_spec st0.cells p
    cases hnew : res.2
    · have hcells1 : st1.cells = st0.cells := by
        dsimp only [st1]
        rw [fastCoverPPPhase1Step_cells]
        simp [res, hnew]
      have hstep : ∀ b, fastCoverPPDynPhase1Step enc b (tblOf b, st0) p =
          ⟨(tblOf b, st1),
            (dynQuery b (tblOf b) (enc (gridCell p))).time +
            (dynQuery b (tblOf b) (enc ((gridCell p).1 + 1, (gridCell p).2))).time +
            (dynQuery b (tblOf b) (enc ((gridCell p).1 - 1, (gridCell p).2))).time +
            (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 + 1))).time +
            (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 - 1))).time⟩ := fun b ↦ by
        simp [fastCoverPPDynPhase1Step, st1, res, hnew]
      have hrec := ih (hinj.mono hps_sub) st1 tblOf
        (fun c hc c' hc' heq ↦ hcross c (hps_sub hc) c' (hcells1 ▸ hc') heq)
        (hcells1 ▸ hinj0) (fun b ↦ hcells1 ▸ hinv b)
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold b, hstep b, List.foldl_cons]
        exact hrec.1 b
      · dsimp only
        have hsum :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
                (pure (tblOf b, st0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((dynQuery b (tblOf b) (enc (gridCell p))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1 + 1, (gridCell p).2))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1 - 1, (gridCell p).2))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 + 1))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 - 1))).time)) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
                (pure (tblOf b, st1))).time) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold b, hstep b]
        rw [hsum, List.foldl_cons, List.length_cons]
        have hrec2 := hrec.2
        rw [hcells1] at hrec2
        linarith
    · have hres_eq : res.1 = gridCell p := (hsp.2.1 hnew).1
      have hres_notmem : gridCell p ∉ st0.cells := hres_eq ▸ (hsp.2.1 hnew).2
      have hcells1 : st1.cells = insert (gridCell p) st0.cells := by
        dsimp only [st1]
        rw [fastCoverPPPhase1Step_cells]
        simp [res, hnew, hres_eq]
      have hnotmem_img : enc (gridCell p) ∉ st0.cells.image enc := by
        intro h
        rcases Finset.mem_image.mp h with ⟨c', hc', heq⟩
        exact hres_notmem (hcross (gridCell p) hp_mem c' hc' heq.symm ▸ hc')
      let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀ :=
        fun b ↦ (dynInsertNew b (tblOf b) (enc (gridCell p))).ret
      have hinj1 : Set.InjOn enc st1.cells := by
        rw [hcells1]
        intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc₁ hc₂
        rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
        · rfl
        · exact hcross (gridCell p) hp_mem c₂ hc₂ heq
        · exact (hcross (gridCell p) hp_mem c₁ hc₁ heq.symm).symm
        · exact hinj0 hc₁ hc₂ heq
      have hcross1 : ∀ c ∈ fastCoverCells ps.toFinset, ∀ c' ∈ st1.cells,
          enc c = enc c' → c = c' := by
        intro c hc c' hc' heq
        rw [hcells1] at hc'
        rcases Finset.mem_insert.mp hc' with rfl | hc'
        · exact hinj (hps_sub hc) hp_mem heq
        · exact hcross c (hps_sub hc) c' hc' heq
      have hcard1 : st1.cells.card = st0.cells.card + 1 := by
        rw [hcells1, Finset.card_insert_of_notMem hres_notmem]
      have hcard_img : (st0.cells.image enc).card = st0.cells.card :=
        Finset.card_image_of_injOn hinj0
      have hinv1 : ∀ b, DynHashInv b (st1.cells.image enc) st1.cells.card (tbl1 b) := by
        intro b
        have hins := (dynInsertNew_spec (hinv b) hnotmem_img).1
        rw [hcard_img] at hins
        have hmax : max st0.cells.card (st0.cells.card + 1) = st0.cells.card + 1 := by omega
        rw [hmax, ← hcard1] at hins
        simpa only [hcells1, Finset.image_insert] using hins
      have hins_time : ∀ b,
          (dynInsertNew b (tblOf b) (enc (gridCell p))).time +
            rehashPotential (logCapOfPeak st0.cells.card) =
          1 + rehashPotential (logCapOfPeak st1.cells.card) := by
        intro b
        have ht := (dynInsertNew_spec (hinv b) hnotmem_img).2
        rw [(hinv b).logCap_eq, (hinv1 b).logCap_eq] at ht
        exact ht
      have hstep : ∀ b, fastCoverPPDynPhase1Step enc b (tblOf b, st0) p =
          ⟨(tbl1 b, st1),
            ((dynQuery b (tblOf b) (enc (gridCell p))).time +
             (dynQuery b (tblOf b) (enc ((gridCell p).1 + 1, (gridCell p).2))).time +
             (dynQuery b (tblOf b) (enc ((gridCell p).1 - 1, (gridCell p).2))).time +
             (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 + 1))).time +
             (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 - 1))).time) +
            (dynInsertNew b (tblOf b) (enc (gridCell p))).time⟩ := fun b ↦ by
        simp [fastCoverPPDynPhase1Step, st1, tbl1, res, hnew, hres_eq]
      have hrec := ih (hinj.mono hps_sub) st1 tbl1 hcross1 hinj1 hinv1
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold b, hstep b, List.foldl_cons]
        exact hrec.1 b
      · dsimp only
        have hsum :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((p :: ps).foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
                (pure (tblOf b, st0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((dynQuery b (tblOf b) (enc (gridCell p))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1 + 1, (gridCell p).2))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1 - 1, (gridCell p).2))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 + 1))).time +
               (dynQuery b (tblOf b) (enc ((gridCell p).1, (gridCell p).2 - 1))).time)) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (dynInsertNew b (tblOf b) (enc (gridCell p))).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (ps.foldl (fun m q ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st q)
                (pure (tbl1 b, st1))).time) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold b, hstep b]
        have hsum_ins :
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynInsertNew b (tblOf b) (enc (gridCell p))).time) +
              2 ^ (w₀ - 1) * rehashPotential (logCapOfPeak st0.cells.card) =
            2 ^ (w₀ - 1) * (1 + rehashPotential (logCapOfPeak st1.cells.card)) := by
          have h1 :
              ∑ b : Fin (2 ^ (w₀ - 1)),
                ((dynInsertNew b (tblOf b) (enc (gridCell p))).time +
                  rehashPotential (logCapOfPeak st0.cells.card)) =
              ∑ _b : Fin (2 ^ (w₀ - 1)), (1 + rehashPotential (logCapOfPeak st1.cells.card)) :=
            Finset.sum_congr rfl (fun b _ ↦ hins_time b)
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at h1
          rw [← mul_add] at h1
          exact h1
        have hcard_le_final : st1.cells.card ≤ (ps.foldl fastCoverPPPhase1Step st1).cells.card :=
          Finset.card_le_card (fastCoverPPPhase1_foldl_cells_subset ps st1)
        have hsub_eq : 1 + ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st1.cells.card) =
            (ps.foldl fastCoverPPPhase1Step st1).cells.card - st0.cells.card := by omega
        rw [hsum, List.foldl_cons, List.length_cons]
        have hrec2 := hrec.2
        have hmul_sub : 2 ^ (w₀ - 1) *
            (1 + ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st1.cells.card)) =
            2 ^ (w₀ - 1) * ((ps.foldl fastCoverPPPhase1Step st1).cells.card - st0.cells.card) := by
          rw [hsub_eq]
        linarith

private lemma fastCoverPPDynPhase2_inv {w₀ : ℕ} (hw₀ : 0 < w₀) (enc : ℤ × ℤ → Fin (2 ^ w₀))
    (boxOf : ℤ × ℤ → Option BoundingBox) (peak : ℕ) (order : List (ℤ × ℤ)) :
    ∀ (st0 : Finset (ℤ × ℤ) × Finset Point2) (tblOf : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀),
      Set.InjOn enc st0.1 →
      (∀ b, DynHashInv b (st0.1.image enc) peak (tblOf b)) →
      let runOf := fun b ↦
        order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st c)
          (pure (tblOf b, st0))
      let stf := order.foldl (fastCoverPPCoalesceStep boxOf) st0
      (∀ b, (runOf b).ret.2 = stf ∧
        DynHashInv b (stf.1.image enc) peak (runOf b).ret.1) ∧
      ∑ b : Fin (2 ^ (w₀ - 1)), (runOf b).time ≤ 2 ^ (w₀ - 1) * (44 * order.length) := by
  classical
  induction order with
  | nil =>
    intro st0 tblOf _ hinv
    refine ⟨fun b ↦ ⟨rfl, hinv b⟩, ?_⟩
    simp
  | cons c cs ih =>
    intro st0 tblOf hinj0 hinv
    have hfold : ∀ b,
        (c :: cs).foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
          (pure (tblOf b, st0)) =
        let st1 := fastCoverPPDynPhase2Step enc boxOf b (tblOf b, st0) c
        let rest := cs.foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
          (pure st1.ret)
        ⟨rest.ret, st1.time + rest.time⟩ := fun b ↦ by
      simp only [List.foldl_cons, pure_bind]
      exact foldl_timeM_split (fastCoverPPDynPhase2Step enc boxOf b) cs _
    have hq_adj : ∀ (L : List (ℤ × ℤ)),
        ∑ b : Fin (2 ^ (w₀ - 1)), (L.map (fun d ↦ (dynQuery b (tblOf b) (enc d)).time)).sum ≤
          4 * L.length * 2 ^ (w₀ - 1) := by
      intro L
      induction L with
      | nil => simp
      | cons d ds ihL =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
        have hd := sum_dynQuery_time_le hw₀ tblOf hinv (enc d)
        linarith
    have hq_c := sum_dynQuery_time_le hw₀ tblOf hinv (enc c)
    have hq_8 :
        ∑ b : Fin (2 ^ (w₀ - 1)),
          ((adjacentCells c).map (fun d ↦ (dynQuery b (tblOf b) (enc d)).time)).sum ≤
        32 * 2 ^ (w₀ - 1) := by
      have h := hq_adj (adjacentCells c)
      rw [adjacentCells_length] at h
      linarith
    let st1 := fastCoverPPCoalesceStep boxOf st0 c
    by_cases hcoal : ∃ (Bc Bd : BoundingBox) (d : ℤ × ℤ),
        c ∈ st0.1 ∧
        boxOf c = some Bc ∧
        (adjacentCells c).find? (canCoalesceWith boxOf st0.1 Bc) = some d ∧
        boxOf d = some Bd
    · rcases hcoal with ⟨Bc, Bd, d, hc0, hBc, hfind, hBd⟩
      have hd_prop := (canCoalesceWith_eq_true_iff _ _ _ _).mp (List.find?_some hfind)
      have hd_mem_adj : d ∈ adjacentCells c := List.mem_of_find?_eq_some hfind
      have hdc : d ≠ c := ((mem_adjacentCells_iff c d).mp hd_mem_adj).1
      have hd0 : d ∈ st0.1 := hd_prop.1
      have hst1_eq : st1 = ((st0.1.erase c).erase d, insert (Bc.union Bd).center st0.2) :=
        fastCoverPPCoalesceStep_eq_coalesce boxOf st0 c d Bc Bd hc0 hBc hfind hBd
      let tbl1 : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀ :=
        fun b ↦ (dynDelete b (tblOf b) (enc c)).ret
      let tbl2 : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀ :=
        fun b ↦ (dynDelete b (tbl1 b) (enc d)).ret
      have hstep : ∀ b, fastCoverPPDynPhase2Step enc boxOf b (tblOf b, st0) c =
          ⟨(tbl2 b, st1),
            (dynQuery b (tblOf b) (enc c)).time +
            ((adjacentCells c).map (fun d' ↦ (dynQuery b (tblOf b) (enc d')).time)).sum +
            (dynDelete b (tblOf b) (enc c)).time +
            (dynDelete b (tbl1 b) (enc d)).time⟩ := fun b ↦ by
        simp only [fastCoverPPDynPhase2Step, hc0, ↓reduceDIte, hBc, hfind, hBd, hst1_eq, tbl1,
          tbl2]
      have himg_erase1 : (st0.1.erase c).image enc = (st0.1.image enc).erase (enc c) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxc, hx0⟩, rfl⟩
          exact ⟨fun heq ↦ hxc (hinj0 hx0 hc0 heq), x, hx0, rfl⟩
        · rintro ⟨hkc, x, hx0, rfl⟩
          exact ⟨x, ⟨fun hxc ↦ hkc (by rw [hxc]), hx0⟩, rfl⟩
      have hinj1 : Set.InjOn enc (st0.1.erase c) := hinj0.mono (Finset.erase_subset c st0.1)
      have hinv1 : ∀ b, DynHashInv b ((st0.1.erase c).image enc) peak (tbl1 b) := fun b ↦ by
        rw [himg_erase1]
        exact (dynDelete_spec (hinv b) (enc c)).1
      have hd1 : d ∈ st0.1.erase c := Finset.mem_erase.mpr ⟨hdc, hd0⟩
      have himg_erase2 : ((st0.1.erase c).erase d).image enc =
          ((st0.1.erase c).image enc).erase (enc d) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, ⟨hxd, hx1⟩, rfl⟩
          exact ⟨fun heq ↦ hxd (hinj1 (Finset.mem_erase.mpr hx1) hd1 heq), x, hx1, rfl⟩
        · rintro ⟨hkd, x, hx1, rfl⟩
          exact ⟨x, ⟨fun hxd ↦ hkd (by rw [hxd]), hx1⟩, rfl⟩
      have hinj2 : Set.InjOn enc st1.1 := by
        rw [hst1_eq]
        exact hinj1.mono (Finset.erase_subset d _)
      have hinv2 : ∀ b, DynHashInv b (st1.1.image enc) peak (tbl2 b) := fun b ↦ by
        rw [hst1_eq, himg_erase2]
        exact (dynDelete_spec (hinv1 b) (enc d)).1
      have hdel1_sum : ∑ b : Fin (2 ^ (w₀ - 1)), (dynDelete b (tblOf b) (enc c)).time ≤
          4 * 2 ^ (w₀ - 1) := by
        have hEq : ∀ b, (dynDelete b (tblOf b) (enc c)).time =
            (dynQuery b (tblOf b) (enc c)).time := fun b ↦ (dynDelete_spec (hinv b) (enc c)).2
        simp_rw [hEq]
        exact hq_c
      have hdel2_sum : ∑ b : Fin (2 ^ (w₀ - 1)), (dynDelete b (tbl1 b) (enc d)).time ≤
          4 * 2 ^ (w₀ - 1) := by
        have hEq : ∀ b, (dynDelete b (tbl1 b) (enc d)).time =
            (dynQuery b (tbl1 b) (enc d)).time := fun b ↦ (dynDelete_spec (hinv1 b) (enc d)).2
        simp_rw [hEq]
        exact sum_dynQuery_time_le hw₀ tbl1 hinv1 (enc d)
      have hrec := ih st1 tbl2 hinj2 hinv2
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold b, hstep b, List.foldl_cons]
        exact hrec.1 b
      · dsimp only
        have hsum :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((c :: cs).foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
                (pure (tblOf b, st0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) (enc c)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((adjacentCells c).map (fun d' ↦ (dynQuery b (tblOf b) (enc d')).time)).sum) +
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynDelete b (tblOf b) (enc c)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynDelete b (tbl1 b) (enc d)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (cs.foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
                (pure (tbl2 b, st1))).time) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold b, hstep b]
        rw [hsum, List.length_cons]
        have hrec2 := hrec.2
        linarith
    · have hstep : ∀ b, fastCoverPPDynPhase2Step enc boxOf b (tblOf b, st0) c =
          ⟨(tblOf b, st0),
            (dynQuery b (tblOf b) (enc c)).time +
            ((adjacentCells c).map (fun d' ↦ (dynQuery b (tblOf b) (enc d')).time)).sum⟩ := by
        intro b
        dsimp only [fastCoverPPDynPhase2Step]
        split_ifs with hc0
        · cases hBc : boxOf c with
          | none => rfl
          | some Bc =>
            dsimp only
            cases hfind : (adjacentCells c).find? (canCoalesceWith boxOf st0.1 Bc) with
            | none => rfl
            | some d =>
              dsimp only
              cases hBd : boxOf d with
              | none => rfl
              | some Bd => exact absurd ⟨Bc, Bd, d, hc0, hBc, hfind, hBd⟩ hcoal
        · rfl
      have hrec := ih st0 tblOf hinj0 hinv
      refine ⟨fun b ↦ ?_, ?_⟩
      · dsimp only
        rw [hfold b, hstep b, List.foldl_cons, fastCoverPPCoalesceStep_eq_self boxOf st0 c hcoal]
        exact hrec.1 b
      · dsimp only
        have hsum :
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((c :: cs).foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
                (pure (tblOf b, st0))).time) =
            (∑ b : Fin (2 ^ (w₀ - 1)), (dynQuery b (tblOf b) (enc c)).time) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              ((adjacentCells c).map (fun d' ↦ (dynQuery b (tblOf b) (enc d')).time)).sum) +
            (∑ b : Fin (2 ^ (w₀ - 1)),
              (cs.foldl (fun m a ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc boxOf b st a)
                (pure (tblOf b, st0))).time) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun b _ ↦ ?_)
          rw [hfold b, hstep b]
        rw [hsum, List.length_cons]
        have hrec2 := hrec.2
        dsimp only at hrec2
        have hrhs : 2 ^ (w₀ - 1) * (44 * (cs.length + 1)) =
            2 ^ (w₀ - 1) * (44 * cs.length) + 44 * 2 ^ (w₀ - 1) := by
          rw [mul_add, mul_one, mul_add, mul_comm (2 ^ (w₀ - 1)) 44]
        linarith [Nat.zero_le (2 ^ (w₀ - 1))]

/-- **Expected `O(n)` Time & `O(s)` Space for `FastCover++` (`main.tex:540`)**: executing
Algorithm 8 on `DynHashTable` over any cell traversal order `order` of length
`s₁ = (fastCoverPlus P).card` computes the exact `fastCoverPlusPlusWithOrder P order` cover in
`≤ 3 * s₁ + 1 ≤ 3 * (fastCover P.toFinset).card + 1 = O(s)` extra space and
`≤ 20 * n + 51 * s₁ ≤ 71 * n = O(n)` expected time. -/
theorem fastCoverPPDynRun_expected_time_le {w₀ : ℕ} (hw₀ : 0 < w₀)
    (enc : ℤ × ℤ → Fin (2 ^ w₀)) (P : List Point2) (order : List (ℤ × ℤ))
    (hinj : Set.InjOn enc (fastCoverCells P.toFinset))
    (hord : order.length = (fastCoverPlus P).card) :
    (∀ b : Fin (2 ^ (w₀ - 1)),
      (fastCoverPPDynRun enc b P order).ret.2 = fastCoverPlusPlusWithOrder P order ∧
      dynSpace (fastCoverPPDynRun enc b P order).ret.1 ≤ 3 * (fastCover P.toFinset).card + 1) ∧
    (∑ b : Fin (2 ^ (w₀ - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
        ((fastCoverPPDynRun enc b P order).time : ℝ)) ≤ 71 * (P.length : ℝ) := by
  classical
  have hp1 := fastCoverPPDynPhase1_inv hw₀ enc P hinj { cells := ∅, boxOf := fun _ ↦ none }
    (fun _ ↦ dynEmpty w₀)
    (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) (by simp)
    (fun b ↦ by simpa using dynHashInv_empty b)
  let st1 := fastCoverPPPhase1 P
  let tbl1Of : Fin (2 ^ (w₀ - 1)) → DynHashTable w₀ := fun b ↦
    (P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
      (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))).ret.1
  have hst1_eq : P.foldl fastCoverPPPhase1Step { cells := ∅, boxOf := fun _ ↦ none } = st1 :=
    (fastCoverPPPhase1_eq_foldl P).symm
  have hst1_sub : st1.cells ⊆ fastCoverCells P.toFinset := by
    rw [fastCoverPPPhase1_cells_eq]
    exact fastCoverPlusCells_subset_fastCoverCells P
  have hinj1 : Set.InjOn enc st1.cells := hinj.mono hst1_sub
  have hinv1 : ∀ b, DynHashInv b (st1.cells.image enc) st1.cells.card (tbl1Of b) := fun b ↦ by
    simpa [hst1_eq] using (hp1.1 b).2
  have hp2 := fastCoverPPDynPhase2_inv hw₀ enc st1.boxOf st1.cells.card order
    (st1.cells, ∅) tbl1Of hinj1 hinv1
  have hs1_eq : st1.cells.card = (fastCoverPlus P).card := by
    rw [fastCoverPPPhase1_cells_eq, fastCoverPlus_card_eq_cells_card]
  have hs1_le_s : st1.cells.card ≤ (fastCover P.toFinset).card := by
    rw [hs1_eq]
    exact fastCoverPlus_card_le_fastCover P
  have hs_le_n : (fastCover P.toFinset).card ≤ P.length :=
    (fastCover_card_le_card P.toFinset).trans (List.toFinset_card_le P)
  constructor
  · intro b
    have hret1 : (P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
        (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))).ret.2 = st1 := by
      simpa [hst1_eq] using (hp1.1 b).1
    have hret2 := hp2.1 b
    have hrun_eq : (fastCoverPPDynRun enc b P order).ret =
        ((order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc st1.boxOf b st c)
          (pure (tbl1Of b, (st1.cells, ∅)))).ret.1,
         (order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc st1.boxOf b st c)
          (pure (tbl1Of b, (st1.cells, ∅)))).ret.2.2 ∪
         (order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc st1.boxOf b st c)
          (pure (tbl1Of b, (st1.cells, ∅)))).ret.2.1.image gridDiskCenter) := by
      simp only [fastCoverPPDynRun, hret1, tbl1Of]
    refine ⟨?_, ?_⟩
    · rw [hrun_eq, fastCoverPlusPlusWithOrder_eq]
      dsimp only
      rw [hret2.1]
    · rw [hrun_eq]
      dsimp only
      have hsp := dynSpace_le_of_inv hret2.2
      dsimp only at hsp
      omega
  · have htime1 := hp1.2
    rw [hst1_eq] at htime1
    simp only [Finset.card_empty, rehashPotential_logCapOfPeak_zero, mul_zero, add_zero,
      Nat.sub_zero] at htime1
    have hreh : rehashPotential (logCapOfPeak st1.cells.card) ≤ 6 * st1.cells.card :=
      rehashPotential_logCapOfPeak_le st1.cells.card
    have htime_eq : ∀ b,
        (fastCoverPPDynRun enc b P order).time =
        (P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
          (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))).time +
        (order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc st1.boxOf b st c)
          (pure (tbl1Of b, (st1.cells, ∅)))).time := fun b ↦ by
      have hret1 : (P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
          (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))).ret.2 = st1 := by
        simpa [hst1_eq] using (hp1.1 b).1
      simp only [fastCoverPPDynRun, hret1, tbl1Of]
    have hnat : ∑ b : Fin (2 ^ (w₀ - 1)), (fastCoverPPDynRun enc b P order).time ≤
        2 ^ (w₀ - 1) * (71 * P.length) := by
      simp_rw [htime_eq, Finset.sum_add_distrib]
      have htime2 := hp2.2
      have h1 : ∑ b : Fin (2 ^ (w₀ - 1)),
            (P.foldl (fun m p ↦ m >>= fun st ↦ fastCoverPPDynPhase1Step enc b st p)
              (pure (dynEmpty w₀, { cells := ∅, boxOf := fun _ ↦ none }))).time ≤
            2 ^ (w₀ - 1) * (20 * P.length + 7 * st1.cells.card) :=
        htime1.trans (Nat.mul_le_mul_left _ (by omega))
      have h2 : ∑ b : Fin (2 ^ (w₀ - 1)),
            (order.foldl (fun m c ↦ m >>= fun st ↦ fastCoverPPDynPhase2Step enc st1.boxOf b st c)
              (pure (tbl1Of b, (st1.cells, ∅)))).time ≤
            2 ^ (w₀ - 1) * (44 * st1.cells.card) := by
        rw [hord, ← hs1_eq] at htime2
        exact htime2
      have hcomb : 20 * P.length + 7 * st1.cells.card + 44 * st1.cells.card ≤ 71 * P.length := by
        omega
      calc _ ≤ 2 ^ (w₀ - 1) * (20 * P.length + 7 * st1.cells.card) +
              2 ^ (w₀ - 1) * (44 * st1.cells.card) := Nat.add_le_add h1 h2
        _ = 2 ^ (w₀ - 1) * (20 * P.length + 7 * st1.cells.card + 44 * st1.cells.card) := by
              rw [← mul_add]
        _ ≤ 2 ^ (w₀ - 1) * (71 * P.length) := Nat.mul_le_mul_left _ hcomb
    have hpos : (0 : ℝ) < (2 ^ (w₀ - 1) : ℕ) := by positivity
    have hpmf : ∀ b : Fin (2 ^ (w₀ - 1)),
        (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal = ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ := by
      intro b
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    simp_rw [hpmf, ← Finset.mul_sum]
    have hreal : (∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverPPDynRun enc b P order).time : ℝ)) ≤
        ((2 ^ (w₀ - 1) : ℕ) : ℝ) * (71 * (P.length : ℝ)) := by
      exact_mod_cast hnat
    calc ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ *
          ∑ b : Fin (2 ^ (w₀ - 1)), ((fastCoverPPDynRun enc b P order).time : ℝ)
        ≤ ((2 ^ (w₀ - 1) : ℕ) : ℝ)⁻¹ * (((2 ^ (w₀ - 1) : ℕ) : ℝ) * (71 * (P.length : ℝ))) := by
          gcongr
      _ = 71 * (P.length : ℝ) := by field_simp [ne_of_gt hpos]

end Papers.arxiv_2205_01716
