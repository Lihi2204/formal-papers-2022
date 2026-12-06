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
public import Papers.arxiv_2205_01716.HeuristicsComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Theorems and Non-Vacuity Witnesses (`arXiv:2205.01716`)

Capstone module uniting all formal results of Friederich, Graham, Ghosh, Hicks, and Shevchenko,
*Experiments with Unit Disk Cover Algorithms for Covering Massive Pointsets* (`arXiv:2205.01716`),
together with unconditional non-degenerate joint-hypothesis witnesses confirming non-vacuity of
every custom predicate and structure.

## Main results

- `theorem_1_fastCover`: Complete formal statement of Theorem 1 (`main.tex:386-388`):
  `FastCover` is a valid `7`-approximation algorithm for UDC, runs in `O(n)`
  expected time (`≤ 11 * n`) using `O(s)` extra space (`≤ 3 * s + 1`) without prior knowledge of
  `s`, and admits a tight `7n`-point family for every `n : ℕ` where `OPT = n` and `FastCover`
  places `7n` disks.
- `heuristics_summary`: Combined guarantees for Algorithm 7 (`FastCover+`) and Algorithm 8
  (`FastCover++`, `main.tex:449-599`): validity, monotonicity
  `|FastCover++| ≤ |FastCover+| ≤ |FastCover|`, `7`-approximation, and `O(n)` expected time
  (`≤ 109 * n` for `P ≠ []`, `≤ 2` for `P = []`) + `O(s)` extra space (`≤ 3 * s + 1`) on
  `DynHashMap` for `FastCover++`.
- `nonvacuity_remark_matrix_fastCover`, `nonvacuity_wordRAM_fastCover`,
  `nonvacuity_fastCoverPP_expected_time`, `nonvacuity_blms2017_far_points`: Unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2205_01716

open Cslib.Algorithms.Lean
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.Probability
open Cslib.WordRAM

/-- **Theorem 1 (`main.tex:386-388`)**:
1. For every finite pointset `P`, `FastCover` outputs a valid unit disk cover of size at most
   `7 * optUnitDiskCover P`.
2. For every input list `P` of `n = P.length` points, `FastCover` executes on a dynamic doubling
   multiply-shift hash table (`DynHashTable`) without knowing `s = (fastCover P.toFinset).card`
   in advance, computing the exact duplicate-free cover in `≤ 3 * s + 1 = O(s)` extra space for
   every seed and `≤ 11 * n = O(n)` expected time.
3. For every `n : ℕ`, there exists a `7n`-point set `P` with `optUnitDiskCover P = n` on which
   `FastCover` places `7 * optUnitDiskCover P = 7n` disks. -/
theorem theorem_1_fastCover :
    (∀ P : Finset Point2,
      IsUnitDiskCover P (fastCover P) ∧
      (fastCover P).card ≤ 7 * optUnitDiskCover P) ∧
    (∀ P : List Point2,
      ∃ (w₀ : ℕ) (enc : ℤ × ℤ → Fin (2 ^ w₀)),
        0 < w₀ ∧
        Set.InjOn enc (fastCoverCells P.toFinset) ∧
        (∀ b : Fin (2 ^ (w₀ - 1)),
          (fastCoverDynRun enc b P).ret.2.Nodup ∧
          (fastCoverDynRun enc b P).ret.2.toFinset = fastCover P.toFinset ∧
          dynSpace (fastCoverDynRun enc b P).ret.1 ≤ 3 * (fastCover P.toFinset).card + 1) ∧
        (∑ b : Fin (2 ^ (w₀ - 1)),
          ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
            ((fastCoverDynRun enc b P).time : ℝ)) ≤ 11 * (P.length : ℝ)) ∧
    (∀ n : ℕ,
      ∃ P : Finset Point2,
        P.card = 7 * n ∧
        optUnitDiskCover P = n ∧
        (fastCover P).card = 7 * optUnitDiskCover P) := by
  refine ⟨fastCover_seven_approx, ?_, fastCover_tight⟩
  intro P
  obtain ⟨w₀, enc, hw₀, hinj⟩ := exists_cellEncoding P
  refine ⟨w₀, enc, hw₀, hinj, fun b ↦ ?_, (fastCoverDynRun_expected_time_le hw₀ enc P hinj).2⟩
  have hcor := fastCoverDynRun_correct hw₀ enc P hinj b
  exact ⟨hcor.1, hcor.2.1, fastCoverDynRun_space_le hw₀ enc P hinj b⟩

/-- **Combined Guarantees for Heuristics 1 and 2 (`FastCover+` and `FastCover++`,
`main.tex:449-599`)**: for every input list `P`, both `FastCover+` and `FastCover++` produce
valid `7`-approximate unit disk covers satisfying
`|FastCover++(P)| ≤ |FastCover+(P)| ≤ |FastCover(P)|`, and `FastCover++` executes directly on
`DynHashMap` (driving control flow from lookups, traversing hash buckets for Phase 2 order, and
charging Phase 3 output bucket scans) in `≤ 3 * s + 1 = O(s)` extra space and `O(n)` expected
time (`≤ 109 * n` when `P ≠ []`, `≤ 2` when `P = []`). -/
theorem heuristics_summary (P : List Point2) :
    IsUnitDiskCover P.toFinset (fastCoverPlus P) ∧
    IsUnitDiskCover P.toFinset (fastCoverPlusPlus P) ∧
    (fastCoverPlusPlus P).card ≤ (fastCoverPlus P).card ∧
    (fastCoverPlus P).card ≤ (fastCover P.toFinset).card ∧
    (fastCoverPlus P).card ≤ 7 * optUnitDiskCover P.toFinset ∧
    (fastCoverPlusPlus P).card ≤ 7 * optUnitDiskCover P.toFinset ∧
    ∃ (w₀ : ℕ) (enc : ℤ × ℤ → Fin (2 ^ w₀)),
      0 < w₀ ∧
      Set.InjOn enc (cellSetNeighborhood (fastCoverCells P.toFinset)) ∧
      (∀ b : Fin (2 ^ (w₀ - 1)),
        let order := fastCoverPPDynBucketOrder enc b P
        order.Nodup ∧
        order.toFinset = (fastCoverPPPhase1 P).cells ∧
        (fastCoverPPDynRun enc b P).ret.2.toFinset = fastCoverPlusPlusWithOrder P order ∧
        IsUnitDiskCover P.toFinset (fastCoverPPDynRun enc b P).ret.2.toFinset ∧
        (fastCoverPPDynRun enc b P).ret.2.toFinset.card ≤ (fastCoverPlus P).card ∧
        dynMapSpace (fastCoverPPDynRun enc b P).ret.1 ≤
          3 * (fastCover P.toFinset).card + 1) ∧
      (∑ b : Fin (2 ^ (w₀ - 1)),
        ((PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1))) b).toReal) *
          ((fastCoverPPDynRun enc b P).time : ℝ)) ≤
        (if P.isEmpty then 2 else 109 * (P.length : ℝ)) := by
  have hmono := fastCoverPlusPlus_card_le_fastCoverPlus P
  refine ⟨isUnitDiskCover_fastCoverPlus P, isUnitDiskCover_fastCoverPlusPlus P,
    hmono.1, hmono.2, (fastCoverPlus_seven_approx P).2, (fastCoverPlusPlus_seven_approx P).2, ?_⟩
  obtain ⟨w₀, enc, hw₀, hinj⟩ := exists_cellEncoding_neighborhood P
  have hdyn := fastCoverPPDynRun_expected_time_le hw₀ enc P hinj
  exact ⟨w₀, enc, hw₀, hinj, hdyn.1, hdyn.2⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Non-vacuity witness for Remark (`main.tex:441`, `CellBox` and `fastCoverMatrixRun`):
a concrete `4`-point list occupying `3` cells `(0, 0), (1, 0), (0, 1)` (exercising both hit
and miss branches of `fastCoverMatrixStep`) inside a `2 × 2` bounding box runs deterministically
from arbitrary uninitialized `initStamp` and `initBack` arrays in time `≤ 1 + 2*4 + 2*3 = 15`. -/
theorem nonvacuity_remark_matrix_fastCover :
    let P : List Point2 :=
      [mkPoint (1 / 2) (1 / 2), mkPoint (Real.sqrt 2) (1 / 2),
       mkPoint (1 / 2) (Real.sqrt 2), mkPoint (1 / 3) (1 / 3)]
    ∃ box : CellBox P,
      (fastCover P.toFinset).card = 3 ∧
      ∀ (initStamp : Fin box.width × Fin box.height → ℕ)
        (initBack : ℕ → Fin box.width × Fin box.height),
        let res := fastCoverMatrixRun box initStamp initBack
        res.ret.centers.Nodup ∧
        res.ret.centers.toFinset = fastCover P.toFinset ∧
        res.ret.count = 3 ∧
        res.time ≤ 15 := by
  classical
  intro P
  have hs := sqrt_two_bounds
  have hc1 : gridCell (mkPoint (1 / 2) (1 / 2)) = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  have hc2 : gridCell (mkPoint (Real.sqrt 2) (1 / 2)) = (1, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨le_rfl, by linarith, by norm_num, by linarith⟩
  have hc3 : gridCell (mkPoint (1 / 2) (Real.sqrt 2)) = (0, 1) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith, le_rfl, by linarith⟩
  have hc4 : gridCell (mkPoint (1 / 3) (1 / 3)) = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  let box : CellBox P :=
    { iMin := 0
      jMin := 0
      width := 2
      height := 2
      hx := by
        intro p hp
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hc1]; decide
        · rw [hc2]; decide
        · rw [hc3]; decide
        · rw [hc4]; decide
      hy := by
        intro p hp
        simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hc1]; decide
        · rw [hc2]; decide
        · rw [hc3]; decide
        · rw [hc4]; decide }
  have hcells : fastCoverCells P.toFinset = {(0, 0), (1, 0), (0, 1)} := by
    simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      fastCoverCells_insert, fastCoverCells_singleton, hc1, hc2, hc3, hc4]
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcard : (fastCover P.toFinset).card = 3 := by
    rw [fastCover_card_eq_cells_card, hcells]
    decide
  refine ⟨box, hcard, fun initStamp initBack ↦ ?_⟩
  have hrun := fastCoverMatrixRun_correct_and_time box initStamp initBack
  refine ⟨hrun.1, hrun.2.1, hcard ▸ hrun.2.2.1, ?_⟩
  have hlen : P.length = 4 := rfl
  have htime := hrun.2.2.2.1
  omega

/-- Non-vacuity witness for `fastCover_wordRAM_expected_time_space`: exhibits concrete
non-degenerate `P` (`2` distinct cells), `U = 4`, `enc`, `w`, `base = 0`, and initial WordRAM
state `Data.init []` simultaneously satisfying every hypothesis of
`fastCover_wordRAM_expected_time_space`. -/
theorem nonvacuity_wordRAM_fastCover :
    let P : List Point2 := [mkPoint (1 / 2) (1 / 2), mkPoint (Real.sqrt 2) (1 / 2)]
    let enc : ℤ × ℤ → Fin 4 := fun c ↦ if c = (0, 0) then ⟨0, by omega⟩ else ⟨1, by omega⟩
    let s := (fastCover P.toFinset).card
    let w := max (2 * ChainedHash.hashBits 4 s) 8
    ∃ (hw : 2 * ChainedHash.hashBits 4 s ≤ w)
      (hS : Fits w (0 + ChainedHash.space s))
      (hV : Fits w 1),
      s = 2 ∧
      ChainedHash.space s ≤ 18 ∧
      let C := ChainedHash.impl 4 1 s w 0 hw hS hV
      ∃ (ν₀ ν_final : PMF (C.Seed × Data ChainedHash.rHash)) (T_ops : ENNReal),
        ExecCodeDist w (ChainedHash.subroutineCode 4 s).initFresh
          (Data.init []) (ν₀.map Prod.snd) C.initTime ∧
        C.ExecStepsOfFn (Dictionary.empty 4) (fastCoverDictOps enc P) ν₀ ν_final T_ops ∧
        C.initTime + T_ops ≤ 16 + ((146 * P.length : ℕ) : ENNReal) := by
  classical
  intro P enc s w
  have hs := sqrt_two_bounds
  have hc1 : gridCell (mkPoint (1 / 2) (1 / 2)) = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  have hc2 : gridCell (mkPoint (Real.sqrt 2) (1 / 2)) = (1, 0) := by
    rw [gridCell_eq_iff]
    simp only [mkPoint_zero, mkPoint_one, Int.cast_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨le_rfl, by linarith, by norm_num, by linarith⟩
  have hcells : fastCoverCells P.toFinset = {(0, 0), (1, 0)} := by
    simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      fastCoverCells_insert, fastCoverCells_singleton, hc1, hc2]
  have hs2 : s = 2 := by
    dsimp only [s]
    rw [fastCover_card_eq_cells_card, hcells]
    decide
  have hinj : Set.InjOn enc (fastCoverCells P.toFinset) := by
    rw [hcells]
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · exfalso; simp [enc] at heq
    · exfalso; simp [enc] at heq
    · rfl
  have hw : 2 * ChainedHash.hashBits 4 s ≤ w := le_max_left _ _
  have hw8 : 8 ≤ w := le_max_right _ _
  have hspace : ChainedHash.space s ≤ 18 := by
    have hsp := ChainedHash.space_le s
    omega
  have hS : Fits w (0 + ChainedHash.space s) := by
    have h8 : Fits 8 (0 + ChainedHash.space s) := by
      rw [fits_iff]
      omega
    exact h8.mono hw8
  have hV : Fits w 1 := fits_one (by omega)
  have hx : (Data.init [] : Data ChainedHash.rHash).Bounded w :=
    Data.Bounded.init ⟨fits_zero w, fun _ h ↦ absurd h List.not_mem_nil⟩
  have hfr : (Data.init [] : Data ChainedHash.rHash).regs ChainedHash.Reg.frontierReg = 0 := rfl
  have hz : ∀ a ∈ (Block.mk 0 (ChainedHash.space s)).footprint,
      (Data.init [] : Data ChainedHash.rHash).mem a = 0 := by
    intro a _
    rcases a with _ | a <;> rfl
  have hwr := fastCover_wordRAM_expected_time_space enc P hinj hw hS hV hx hfr hz
  rcases hwr with ⟨_, _, ν₀, ν_final, T_ops, hinit, hsteps, _, _, _, hbound⟩
  exact ⟨hw, hS, hV, hs2, hspace, ν₀, ν_final, T_ops, hinit, hsteps, hbound⟩

/-- Non-vacuity witness for `fastCoverPPDynRun_expected_time_le` (`main.tex:540`): on the
concrete `2`-point input where `FastCover++` strictly improves over `FastCover+` and `FastCover`,
explicit `w₀ = 4` and arithmetic grid-encoding `enc` injective on the 1-neighborhood of
`{(0, 0), (1, 1)}` satisfy all hypotheses and achieve expected time `≤ 218` and extra space `≤ 7`
while producing the coalesced cover for `fastCoverPPDynBucketOrder enc b P`. -/
theorem nonvacuity_fastCoverPP_expected_time :
    let p1 : Point2 := mkPoint (Real.sqrt 2 - 1 / 10) (Real.sqrt 2 - 1 / 10)
    let p2 : Point2 := mkPoint (Real.sqrt 2 + 1 / 10) (Real.sqrt 2 + 1 / 10)
    let P : List Point2 := [p1, p2]
    let enc : ℤ × ℤ → Fin (2 ^ 4) :=
      fun c ↦ ⟨((c.1 + 1) + 4 * (c.2 + 1)).toNat % 16, Nat.mod_lt _ (by omega)⟩
    (∀ b : Fin (2 ^ (4 - 1)),
      let order := fastCoverPPDynBucketOrder enc b P
      (fastCoverPPDynRun enc b P).ret.2.toFinset = fastCoverPlusPlusWithOrder P order ∧
      (fastCoverPPDynRun enc b P).ret.2.toFinset.card ≤ 2 ∧
      dynMapSpace (fastCoverPPDynRun enc b P).ret.1 ≤ 7) ∧
    (∑ b : Fin (2 ^ (4 - 1)),
      ((PMF.uniformOfFintype (Fin (2 ^ (4 - 1))) b).toReal) *
        ((fastCoverPPDynRun enc b P).time : ℝ)) ≤ 218 := by
  classical
  intro p1 p2 P enc
  have hs := sqrt_two_bounds
  have hc1 : gridCell p1 = (0, 0) := by
    rw [gridCell_eq_iff]
    simp only [p1, mkPoint_zero, mkPoint_one, Int.cast_zero, mul_zero, zero_add, mul_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hc2 : gridCell p2 = (1, 1) := by
    rw [gridCell_eq_iff]
    simp only [p2, mkPoint_zero, mkPoint_one, Int.cast_one, mul_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcells : fastCoverCells P.toFinset = {(0, 0), (1, 1)} := by
    simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      fastCoverCells_insert, fastCoverCells_singleton, hc1, hc2]
  have hinj : Set.InjOn enc (cellSetNeighborhood (fastCoverCells P.toFinset)) := by
    rw [hcells]
    have hbox : ∀ c ∈ cellSetNeighborhood ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)),
        -1 ≤ c.1 ∧ c.1 ≤ 2 ∧ -1 ≤ c.2 ∧ c.2 ≤ 2 := by
      intro c hc
      rcases mem_cellSetNeighborhood_iff.mp hc with ⟨c₀, hc₀, hnbr⟩
      rw [mem_cellNeighborhood_iff] at hnbr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₀
      rcases hc₀ with rfl | rfl <;> (simp only [abs_le] at hnbr; omega)
    intro c₁ hc₁ c₂ hc₂ heq
    have hb1 := hbox c₁ hc₁
    have hb2 := hbox c₂ hc₂
    simp only [enc, Fin.ext_iff] at heq
    have hm1 : ((c₁.1 + 1) + 4 * (c₁.2 + 1)).toNat < 16 := by omega
    have hm2 : ((c₂.1 + 1) + 4 * (c₂.2 + 1)).toNat < 16 := by omega
    rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at heq
    exact Prod.ext (by omega) (by omega)
  have hwit := fastCoverPlusPlus_strictly_improves_witness
  have hrun := fastCoverPPDynRun_expected_time_le (w₀ := 4) (by omega) enc P hinj
  refine ⟨fun b ↦ ⟨(hrun.1 b).2.2.1, ?_, ?_⟩, ?_⟩
  · have hle := (hrun.1 b).2.2.2.2.1
    have hfp : (fastCoverPlus P).card = 2 := hwit.2.1
    omega
  · have hsp := (hrun.1 b).2.2.2.2.2
    have hfc : (fastCover P.toFinset).card = 2 := hwit.2.2
    omega
  · have ht := hrun.2
    have hne : P.isEmpty = false := rfl
    have hlen : (P.length : ℝ) = 2 := by norm_num [P]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen] at ht
    linarith

/-- Non-vacuity witness for `blms2017_far_points_four_opt` (`main.tex:309`): a `3`-point set
`{(0, 0), (3, 0), (6, 0)}` with pairwise distances `≥ 3 > 2` has `OPT = 3` and causes
Algorithm 4 (`BLMS-2017`) to place `12 = 4 * OPT` disks. -/
theorem nonvacuity_blms2017_far_points :
    let P : List Point2 := [mkPoint 0 0, mkPoint 3 0, mkPoint 6 0]
    optUnitDiskCover P.toFinset = 3 ∧ (blms2017 P).length = 12 := by
  intro P
  have h03 : mkPoint 0 0 ≠ mkPoint 3 0 := by
    intro h
    have h0 := congrArg (fun p : Point2 ↦ p 0) h
    simp only [mkPoint_zero] at h0
    norm_num at h0
  have h06 : mkPoint 0 0 ≠ mkPoint 6 0 := by
    intro h
    have h0 := congrArg (fun p : Point2 ↦ p 0) h
    simp only [mkPoint_zero] at h0
    norm_num at h0
  have h36 : mkPoint 3 0 ≠ mkPoint 6 0 := by
    intro h
    have h0 := congrArg (fun p : Point2 ↦ p 0) h
    simp only [mkPoint_zero] at h0
    norm_num at h0
  have hnd : P.Nodup := by
    simp [P, h03, h06, h36]
  have hfar : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 < dist p q := by
    intro p hp q hq hpq
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    have hsq : 4 < dist p q ^ 2 := by
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · exact absurd rfl hpq
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · rw [dist_sq_eq_coords]; simp only [mkPoint_zero, mkPoint_one]; norm_num
      · exact absurd rfl hpq
    nlinarith [dist_nonneg (x := p) (y := q)]
  have h := blms2017_far_points_four_opt P hnd hfar
  exact ⟨h.1, by rw [h.2, h.1]; rfl⟩

end Papers.arxiv_2205_01716
