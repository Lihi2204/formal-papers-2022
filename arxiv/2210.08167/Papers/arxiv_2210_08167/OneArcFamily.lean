module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.WellBasedRecurrences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# One-Arc Inner-Cycle Family and Theorem 4.7 (`arXiv:2210.08167`)

Formalizes Lemma 4.6 (`L:1arc`, repaired with $q > 2r + 1$), the bitwise-OR shift equivalence,
Theorem 4.7 (`T:min1arc`, repaired with shift $p_i$ in place of $p_i - 1$) via common-node
recurrences (`CommonNodeBridge`), the four explicit classes `(i)–(iv)`, the concrete $q \le 9$
examples and exhaustiveness check, and the $a = 1$ coincidence with Theorem 4.4 (`T:wb`).

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 689–725 (Lemma 4.6, `L:1arc`): `oneToothState`,
  `reachableFromZero_oneToothState`, `lemma_1arc_iff_cells`, `lemma_1arc`.
- Section 4, lines 728–767 (Theorem 4.7, `T:min1arc`, Equation `(5)`): `setBitString`,
  `bitwise_or_shift_eq_all_ones_iff`, `minOneArc_tilingKCount_eq`, `minOneArc_tilingCount_eq`.
- Section 4, lines 769–788 (Classes `(i)–(iv)`, $q \le 9$ examples and exhaustion, and $a = 1$
  coincidence with Theorem 4.4): `IsOneArcClassI`, `IsOneArcClassII`, `IsOneArcClassIII`,
  `IsOneArcClassIV`, `oneArc_classes_exhaustive_le_nine`,
  `minOneArc_a_eq_one_coincides_with_wellBased`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### The $01^r$ Node and Reachability -/

section OneArcNode

private lemma head?_false_replicate_true (r : ℕ) :
    (false :: List.replicate r true).head? = some false := rfl

private lemma getLast?_false_replicate_true (r : ℕ) (hr : 0 < r) :
    (false :: List.replicate r true).getLast? = some true := by
  cases r with | zero => omega | succ _ => rw [List.getLast?_eq_getElem?]; simp

/-- The metatile digraph node $01^r$ (`false :: replicate r true`) for `r > 0`. -/
def oneToothState (r : ℕ) (hr : 0 < r) : MetatileState :=
  .nonempty (false :: List.replicate r true) (head?_false_replicate_true r)
    (getLast?_false_replicate_true r hr)

@[simp] theorem length_oneToothState (r : ℕ) (hr : 0 < r) :
    (oneToothState r hr).length = r + 1 := by
  rw [oneToothState, MetatileState.length_nonempty, List.length_cons, List.length_replicate]

@[simp] theorem oneToothState_ne_zero (r : ℕ) (hr : 0 < r) : oneToothState r hr ≠ .zero := by
  rw [oneToothState]; simp

@[simp] theorem stepLength_oneToothState_square (C : Comb) (r : ℕ) (hr : 0 < r) :
    stepLength C (oneToothState r hr) .square = 0 := by
  rw [oneToothState, stepLength_nonempty_square]

@[simp] theorem stepLength_oneToothState_comb (C : Comb) (r : ℕ) (hr : 0 < r) :
    stepLength C (oneToothState r hr) .comb = C.length - (r + 1) := by
  rw [oneToothState, stepLength_nonempty_comb, List.length_cons, List.length_replicate]

theorem stateBit_oneToothState (r : ℕ) (hr : 0 < r) (i : ℕ) :
    stateBit (oneToothState r hr) i = decide (1 ≤ i ∧ i ≤ r) := by
  rw [oneToothState, stateBit_nonempty]
  cases i with
  | zero => simp
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_replicate]
    split_ifs with hk
    · simp [show 1 ≤ k + 1 by omega, show k + 1 ≤ r by omega]
    · simp [show ¬ k + 1 ≤ r by omega]

theorem mem_stateCovered_oneToothState {r : ℕ} (hr : 0 < r) {M z : ℕ} (hM : r + 1 ≤ M) :
    z ∈ stateCovered M (oneToothState r hr) ↔ z ∈ (Finset.Icc 1 M).erase (M - r) := by
  rw [mem_stateCovered_iff, Finset.mem_erase, Finset.mem_Icc, length_oneToothState,
    stateBit_oneToothState]
  refine ⟨fun ⟨hz1, hzM, hor⟩ ↦ ⟨fun h ↦ by
      rcases hor with _ | hb
      · omega
      · simp at hb; omega,
    hz1, hzM⟩, fun ⟨hne, hz1, hzM⟩ ↦ ⟨hz1, hzM, ?_⟩⟩
  by_cases hlt : z < M - r
  · exact Or.inl (by omega)
  · exact Or.inr (decide_eq_true (by omega))

theorem stateCovered_oneToothState_self {r : ℕ} (hr : 0 < r) :
    stateCovered (r + 1) (oneToothState r hr) = Finset.Icc 2 (r + 1) := by
  ext z; rw [mem_stateCovered_oneToothState hr le_rfl, Finset.mem_erase, Finset.mem_Icc,
    Finset.mem_Icc]; omega

private lemma walkState_sigmaState_square :
    ∀ {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
      (j : ℕ) (hj : j < (allowedDiffList Q).length),
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hj⟩)
        (List.replicate j .square) = sigmaState Q hQ hpos ⟨j, hj⟩ ∧
      walkLengthFrom (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hj⟩)
        (List.replicate j .square) = 0
  | _, _, _, 0, _ => by simp
  | Q, hQ, hpos, j + 1, hj => by
    have ih := walkState_sigmaState_square hQ hpos j (by omega)
    rw [List.replicate_succ', walkState_append, walkLengthFrom_append, ih.1, ih.2, zero_add,
      walkState_cons, walkState_nil, walkLengthFrom_cons, walkLengthFrom_nil, add_zero,
      stepLength_sigmaState_square, nextState_sigmaState_square_succ hQ hpos (by dsimp; omega)]
    exact ⟨rfl, rfl⟩

/-- When `Q` is nonempty positive and `allowedDiffList Q ≠ []`, `oneToothState r hr` equals the
last suffix state `sigmaState Q hQ hpos ⟨a - 1, ...⟩`. -/
theorem oneToothState_eq_sigmaState_last {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) :
    let r := (combOfSet Q hQ hpos).lastTooth
    oneToothState r (combOfSet Q hQ hpos).lastTooth_pos =
      sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1,
        Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩ := by
  have ha : 0 < (allowedDiffList Q).length := List.length_pos_of_ne_nil hne
  let i : Fin (allowedDiffList Q).length := ⟨(allowedDiffList Q).length - 1, by omega⟩
  have hpi := mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem i.2))
  have hr_eq : (combOfSet Q hQ hpos).lastTooth = maxSep Q - (allowedDiffList Q)[i.1] := by
    rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne,
      List.getLast_eq_getElem hne]
  have hr_pos := (combOfSet Q hQ hpos).lastTooth_pos
  have hlen_sig : (sigmaState Q hQ hpos i).length = (combOfSet Q hQ hpos).lastTooth + 1 := by
    rw [length_sigmaState, hr_eq]; omega
  refine metatileState_inj_stateCovered (M := (combOfSet Q hQ hpos).lastTooth + 1)
    (by rw [length_oneToothState]) (by rw [hlen_sig]) ?_
  rw [stateCovered_oneToothState_self hr_pos]; ext z
  have hcov := mem_stateCovered_sigmaState_self hQ hpos i (z := z)
  rw [show maxSep Q + 1 - (allowedDiffList Q)[i.1] = (combOfSet Q hQ hpos).lastTooth + 1 by
    omega] at hcov
  rw [hcov, Finset.mem_Icc]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨by omega, hz2, ?_⟩, fun ⟨hz1, hz2, hc⟩ ↦ ⟨?_, hz2⟩⟩
  · rw [cells_combOfSet, mem_combCells]; right; by_contra hzQ
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
      ⟨by omega, by omega, hzQ⟩)) with ⟨k, hk, hkeq⟩
    rcases lt_trichotomy k i.1 with hlt' | rfl | hgt'
    · exact absurd ((List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q)) k i.1 hk i.2 hlt')
        (by omega)
    · omega
    · dsimp [i] at hgt'; omega
  · by_cases hz : z = 1
    · subst hz; simp only [Nat.sub_self, add_zero, cells_combOfSet, mem_combCells] at hc
      exact absurd hc (not_or.mpr ⟨by omega, hpi.2.2⟩)
    · omega

/-- For any comb `C` with `C.gaps ≠ []`, the `01^r` node `oneToothState C.lastTooth _` is
reachable from `.zero` via `C` followed by `a - 1` squares. -/
theorem reachableFromZero_oneToothState {C : Comb} (hg : C.gaps ≠ []) :
    ReachableFromZero C (oneToothState C.lastTooth C.lastTooth_pos) := by
  have hlen : 2 ≤ C.length := by
    have := lastTooth_add_two_le_length_of_gaps_ne_nil hg; have := C.lastTooth_pos; omega
  obtain ⟨hQ, hpos⟩ := setOfComb_nonempty_and_pos hlen
  have hC : combOfSet (setOfComb C) hQ hpos = C := combOfSet_setOfComb hlen
  have hA := (gaps_nonempty_iff_allowedDiffs_nonempty hQ hpos).mp (by rwa [hC])
  have hne : allowedDiffList (setOfComb C) ≠ [] := fun h0 ↦ by
    rcases hA with ⟨d, hd⟩; have := mem_allowedDiffList.mpr hd; simp [h0] at this
  have ha : 0 < (allowedDiffList (setOfComb C)).length := List.length_pos_of_ne_nil hne
  rw [← hC]; refine reachableFromZero_iff.mpr
    ⟨.comb :: List.replicate ((allowedDiffList (setOfComb C)).length - 1) .square, ?_⟩
  rw [walkState_cons, nextState_zero_comb_eq_sigmaState hQ hpos ha,
    (walkState_sigmaState_square hQ hpos ((allowedDiffList (setOfComb C)).length - 1)
      (Nat.sub_lt ha Nat.one_pos)).1, ← oneToothState_eq_sigmaState_last hQ hpos hne]

end OneArcNode

/-! ### Lemma 4.6 (`L:1arc`) -/

section Lemma4_6

private lemma getLast_gap_and_penultimate_tooth_cells :
    ∀ (C : Comb) (hg : C.gaps ≠ []),
      (C.gaps.getLast hg = 1 ↔ C.length - 1 - C.lastTooth - 1 ∈ C.cells) ∧
        (C.gaps.getLast hg = 1 →
          let wPen := C.teeth[C.teeth.length - 2]'(by
            have := List.length_pos_of_ne_nil hg; have := C.gaps_length; omega)
          wPen ≤ C.length - 1 - C.lastTooth ∧
            (∀ i ∈ Finset.Ico (C.length - 1 - C.lastTooth - wPen)
              (C.length - 1 - C.lastTooth), i ∈ C.cells) ∧
            (0 < C.length - 1 - C.lastTooth - wPen →
              C.length - 1 - C.lastTooth - wPen - 1 ∉ C.cells)) := by
  intro C hg; induction C using Comb.inductionOn with
  | omino _ _ => simp at hg
  | cons w g hw hg' C' ih =>
    by_cases hC' : C'.gaps = []
    · have hlen1 : C'.teeth.length = 1 := by
        have := C'.gaps_length; rw [hC'] at this; exact this.symm
      rcases List.length_eq_one_iff.mp hlen1 with ⟨r, hr⟩
      have hrpos : 0 < r := C'.teeth_pos r (by simp [hr])
      have hCr : C'.length = r := by rw [Comb.length_def, hr, hC']; simp
      have hClr : C'.lastTooth = r := by simp [Comb.lastTooth_def, hr]
      have hg_eq : (Comb.cons w g hw hg' C').gaps.getLast hg = g := by simp [Comb.cons_gaps, hC']
      have hwpen : (Comb.cons w g hw hg' C').teeth[(Comb.cons w g hw hg' C').teeth.length - 2]'(by
          have := List.length_pos_of_ne_nil hg; have := (Comb.cons w g hw hg' C').gaps_length
          omega) = w := by simp [Comb.cons_teeth, hr]
      have hpos_eq : (Comb.cons w g hw hg' C').length - 1 -
          (Comb.cons w g hw hg' C').lastTooth = w + g - 1 := by
        simp only [Comb.cons_length, Comb.cons_lastTooth, hCr, hClr]; omega
      constructor
      · rw [hg_eq, hpos_eq, Comb.cells_cons, Finset.mem_union, Finset.mem_range, Finset.mem_image]
        exact ⟨fun hg1 ↦ Or.inl (by omega), fun h ↦ h.elim (by omega) fun ⟨c, _, _⟩ ↦ by omega⟩
      · intro hg1; dsimp only; rw [hwpen, hg_eq] at *; rw [hpos_eq, show w + g - 1 = w by omega]
        exact ⟨le_rfl, fun i hi ↦ by
          rw [Finset.mem_Ico] at hi; rw [Comb.cells_cons, Finset.mem_union, Finset.mem_range]
          exact Or.inl (by omega), fun _ ↦ by omega⟩
    · have hC'_pos := lastTooth_add_two_le_length_of_gaps_ne_nil hC'
      have hC'_teeth : 2 ≤ C'.teeth.length := by
        have := List.length_pos_of_ne_nil hC'; have := C'.gaps_length; omega
      have hg_eq : (Comb.cons w g hw hg' C').gaps.getLast hg = C'.gaps.getLast hC' := by
        simp [Comb.cons_gaps, List.getLast_cons hC']
      have hwpen : (Comb.cons w g hw hg' C').teeth[(Comb.cons w g hw hg' C').teeth.length - 2]'(by
          have := List.length_pos_of_ne_nil hg; have := (Comb.cons w g hw hg' C').gaps_length
          omega) = C'.teeth[C'.teeth.length - 2]'(by omega) := by
        have hidx : (Comb.cons w g hw hg' C').teeth.length - 2 = (C'.teeth.length - 2) + 1 := by
          simp only [Comb.cons_teeth, List.length_cons]; omega
        simp_rw [hidx, Comb.cons_teeth, List.getElem_cons_succ]
      have hpos_eq : (Comb.cons w g hw hg' C').length - 1 -
          (Comb.cons w g hw hg' C').lastTooth = (w + g) + (C'.length - 1 - C'.lastTooth) := by
        simp only [Comb.cons_length, Comb.cons_lastTooth]; omega
      rcases ih hC' with ⟨ih1, ih2⟩; constructor
      · rw [hg_eq, ih1, hpos_eq, Comb.cells_cons, Finset.mem_union, Finset.mem_range,
          Finset.mem_image, show w + g + (C'.length - 1 - C'.lastTooth) - 1 =
            (C'.length - 1 - C'.lastTooth - 1) + (w + g) by omega]
        exact ⟨fun h ↦ Or.inr ⟨_, h, rfl⟩, fun h ↦ h.elim (by omega) fun ⟨c, hc, _⟩ ↦
          (show c = C'.length - 1 - C'.lastTooth - 1 by omega) ▸ hc⟩
      · intro hg1; dsimp only; rw [hwpen, hg_eq] at *; rcases ih2 hg1 with ⟨hwle, hico, hbefore⟩
        rw [hpos_eq]; refine ⟨by omega, fun i hi ↦ ?_, fun hgt ↦ ?_⟩
        · rw [Finset.mem_Ico] at hi; rw [Comb.cells_cons, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨i - (w + g), hico _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by omega⟩
        · rw [Comb.cells_cons, Finset.mem_union, Finset.mem_range, Finset.mem_image]; push Not
          by_cases hzero : C'.length - 1 - C'.lastTooth - C'.teeth[C'.teeth.length - 2] = 0
          · exact ⟨by omega, fun _ _ _ ↦ by omega⟩
          · refine ⟨by omega, fun c hc _ ↦ hbefore (by omega) ?_⟩
            rwa [← show c = C'.length - 1 - C'.lastTooth - C'.teeth[C'.teeth.length - 2] - 1 by
              omega]

/-- Cell-level form of Lemma 4.6 (`L:1arc`): for any comb `C` with `C.gaps ≠ []`, `[.comb]` is
an inner cycle at `oneToothState C.lastTooth _` (with length `C.length - 1 - C.lastTooth`) iff
`q = 2r + 1` or `2r + 1 < q` and all cells strictly between `r` and `q - r` are occupied. -/
theorem lemma_1arc_iff_cells {C : Comb} (hg : C.gaps ≠ []) :
    let r := C.lastTooth
    let q := C.length - 1
    let v := oneToothState r C.lastTooth_pos
    (IsInnerCycle C v [.comb] ∧ walkLengthFrom C v [.comb] = q - r) ↔
      q = 2 * r + 1 ∨ (2 * r + 1 < q ∧ ∀ i ∈ Finset.Ioo r (q - r), i ∈ C.cells) := by
  intro r q v; have hrpos := C.lastTooth_pos
  have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  have hv_len : v.length ≤ C.length - 1 := by rw [length_oneToothState]; omega
  have hv_len_eq : v.length = r + 1 := length_oneToothState r hrpos
  have hwalk_len : walkLengthFrom C v [.comb] = q - r := by
    rw [walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_oneToothState_comb]; omega
  have hcyc_iff : IsInnerCycle C v [.comb] ↔ nextState C v .comb = v := by
    rw [isInnerCycle_iff, isCycleWalk_iff]
    refine ⟨fun ⟨_, ⟨_, hws, _⟩, _⟩ ↦ by simpa using hws, fun hn ↦ ⟨
      reachableFromZero_oneToothState hg, ⟨List.cons_ne_nil _ _, by simpa using hn,
        by simp [walkTrace_cons, hn]⟩, fun hm ↦ ?_⟩⟩
    simp only [walkTrace_cons, walkTrace_nil, hn, List.mem_cons, List.not_mem_nil,
      or_false, or_self] at hm
    exact oneToothState_ne_zero r hrpos hm.symm
  rw [and_iff_left hwalk_len, hcyc_iff]
  have hstep_len : v.length + stepLength C v .comb = C.length := by
    rw [hv_len_eq, stepLength_oneToothState_comb]; omega
  rcases stateCovered_nextState C hv_len (M := v.length) le_rfl .comb with ⟨hs_le, _, hcov⟩
  rw [hstep_len, show v.length + 1 - v.length = 1 by omega] at hcov
  have hcov_iff : nextState C v .comb = v ↔
      stateCovered C.length (nextState C v .comb) = stateCovered C.length v :=
    ⟨fun h ↦ by rw [h], fun h ↦ metatileState_inj_stateCovered (hs_le.trans hstep_len.le)
      (by omega) h⟩
  have hv_cov : stateCovered C.length v = (Finset.Icc 1 C.length).erase (C.length - r) :=
    Finset.ext fun z ↦ mem_stateCovered_oneToothState hrpos (by omega)
  rw [hcov_iff, hcov, hv_len_eq, stateCovered_oneToothState_self hrpos, hv_cov]
  simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_Icc, tileCells_comb, Finset.mem_image,
    Finset.mem_erase, Finset.mem_Ioo]
  constructor
  · intro hall
    have hnot : C.length - r ∉ Finset.Icc 2 (r + 1) ∪ C.cells.image (· + 1) := fun hmem ↦
      ((hall (C.length - r)).mp (by simpa [Finset.mem_Icc, Finset.mem_image] using hmem)).1 rfl
    have hqr_ge : r + 2 ≤ C.length - r := by
      by_contra hlt
      exact hnot (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    by_cases heq : q = 2 * r + 1
    · exact Or.inl heq
    · refine Or.inr ⟨by omega, fun i ⟨hi1, hi2⟩ ↦ ?_⟩
      rcases (hall (i + 1)).mpr ⟨by omega, by omega, by omega⟩ with ⟨_, _⟩ | ⟨c, hc, _⟩
      · omega
      · exact (show i = c by omega) ▸ hc
  · intro h z; have hqr_ge : r + 2 ≤ C.length - r := by rcases h with heq | ⟨hlt, _⟩ <;> omega
    refine ⟨fun h1 ↦ h1.elim (fun ⟨_, _⟩ ↦ ⟨by omega, by omega, by omega⟩)
      fun ⟨c, hc, _⟩ ↦ ⟨fun _ ↦ length_sub_one_sub_lastTooth_notMem_cells hg
          (by rwa [show C.length - 1 - r = c by omega]), by omega,
        by have := C.lt_length_of_mem_cells hc; omega⟩,
      fun ⟨hne, hz1, hzC⟩ ↦ ?_⟩
    by_cases hz_eq1 : z = 1
    · subst hz_eq1; exact Or.inr ⟨0, C.zero_mem_cells, rfl⟩
    · by_cases hzr : z ≤ r + 1
      · exact Or.inl ⟨by omega, hzr⟩
      · by_cases hztail : C.length - r < z
        · exact Or.inr ⟨z - 1, mem_cells_of_mem_Ico_lastTooth (by omega) (by omega), by omega⟩
        · rcases h with _ | ⟨_, hIoo⟩
          · omega
          · exact Or.inr ⟨z - 1, hIoo (z - 1) ⟨by omega, by omega⟩, by omega⟩

/-- Lemma 4.6 (`L:1arc`, repaired with `2 * r + 1 < q`): when `C` has at least one gap and
rightmost tooth `r = C.lastTooth`, there is a 1-arc inner cycle `[.comb]` at `01^r` iff
`q = 2r + 1` or `2r + 1 < q`, the final gap has unit width, and the penultimate tooth has width
at least `q - 2r - 1`. -/
theorem lemma_1arc {C : Comb} (hg : C.gaps ≠ []) :
    let r := C.lastTooth
    let q := C.length - 1
    let v01r := oneToothState r C.lastTooth_pos
    IsInnerCycle C v01r [.comb] ↔
      q = 2 * r + 1 ∨
        (2 * r + 1 < q ∧ C.gaps.getLast hg = 1 ∧
          q - 2 * r - 1 ≤ C.teeth[C.teeth.length - 2]'(by
            have := List.length_pos_of_ne_nil hg; have := C.gaps_length; omega)) := by
  intro r q v01r; have hcells := lemma_1arc_iff_cells hg
  have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  have hwalk_len : walkLengthFrom C v01r [.comb] = q - r := by
    rw [walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_oneToothState_comb]; omega
  dsimp only at hcells; rw [and_iff_left hwalk_len] at hcells; rw [hcells]
  rcases getLast_gap_and_penultimate_tooth_cells C hg with ⟨hlast_iff, hpen_cells⟩
  refine or_congr_right (and_congr_right fun hlt ↦ ⟨fun hall ↦ ?_, fun ⟨hg1, _⟩ i hi ↦ ?_⟩)
  · have hgap1 := hlast_iff.mpr (hall (q - r - 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
    refine ⟨hgap1, ?_⟩; rcases hpen_cells hgap1 with ⟨_, _, hbefore⟩
    have : 2 ≤ C.teeth.length := by
      have := List.length_pos_of_ne_nil hg; have := C.gaps_length; omega
    by_contra hpen_lt
    exact hbefore (by omega) (hall _ (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
  · rw [Finset.mem_Ioo] at hi; rcases hpen_cells hg1 with ⟨_, hico, _⟩
    exact hico i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

end Lemma4_6

/-! ### Bit String Representation and Shift Equivalence -/

section BitwiseShift

/-- Bit-string integer $\theta(\mathcal{Q}) = \sum_{j \in \mathcal{Q}} 2^{j - 1}$ whose
$(j - 1)$-th bit (i.e. $j$-th bit from the right, 1-indexed) is `1` iff `j ∈ Q`. -/
def setBitString (Q : Finset ℕ) : ℕ := ∑ j ∈ Q, 2 ^ (j - 1)

/-- Definitional unfolding of `setBitString`. -/
theorem setBitString_def (Q : Finset ℕ) : setBitString Q = ∑ j ∈ Q, 2 ^ (j - 1) := by rfl

private lemma sum_pow_two_range_lt_aux (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.range m, if P k then 2 ^ k else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ']
    have : (if P k then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
    omega

private lemma testBit_sum_pow_two_range (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0).testBit k = decide (k < m ∧ P k) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; have hlt := sum_pow_two_range_lt_aux m P
    by_cases hk : k = m
    · subst hk; split_ifs with hPm
      · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt]; simp [hPm]
      · rw [add_zero, ih]; simp [hPm]
    · split_ifs with hPm
      · by_cases hkm : k < m
        · rw [add_comm _ (2 ^ m), Nat.testBit_two_pow_add_gt hkm, ih]
          simp [hkm, show k < m + 1 by omega]
        · have : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ'] at this
          rw [Nat.testBit_eq_false_of_lt (by omega)]; simp [show ¬ k < m + 1 by omega]
      · rw [add_zero, ih]; simp [show k < m + 1 ↔ k < m by omega]

private lemma setBitString_eq_sum_range {Q : Finset ℕ} (hpos : ∀ x ∈ Q, 1 ≤ x) :
    setBitString Q = ∑ i ∈ Finset.range (maxSep Q), if i + 1 ∈ Q then 2 ^ i else 0 := by
  rw [setBitString_def, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ ↦ j - 1) (fun i _ ↦ i + 1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := hpos j hj; have := le_maxSep_of_mem hj; omega),
      by rwa [Nat.sub_add_cancel (hpos j hj)]⟩)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun j hj ↦ Nat.sub_add_cancel (hpos j hj))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem setBitString_lt_two_pow {Q : Finset ℕ} (hpos : ∀ x ∈ Q, 1 ≤ x) :
    setBitString Q < 2 ^ (maxSep Q) :=
  (setBitString_eq_sum_range hpos).symm ▸ sum_pow_two_range_lt_aux _ _

theorem testBit_setBitString {Q : Finset ℕ} (hpos : ∀ x ∈ Q, 1 ≤ x) (k : ℕ) :
    (setBitString Q).testBit k = decide (k + 1 ∈ Q) := by
  rw [setBitString_eq_sum_range hpos, testBit_sum_pow_two_range]
  by_cases hk : k < maxSep Q
  · simp [hk]
  · have : k + 1 ∉ Q := fun hm ↦ hk (by have := le_maxSep_of_mem hm; omega)
    simp [hk, this]

/-- Bitwise-OR shift characterization: `θ ||| (θ / 2^b) = 2^q - 1` iff every `d ∈ {1, …, q}`
belongs to `Q` or `b + d ∈ Q`. -/
theorem bitwise_or_shift_eq_all_ones_iff {Q : Finset ℕ} (_hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (b : ℕ) :
    setBitString Q ||| (setBitString Q / 2 ^ b) = 2 ^ (maxSep Q) - 1 ↔
      ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ b + d ∈ Q := by
  refine ⟨fun h d hd ↦ ?_, fun h ↦ Nat.eq_of_testBit_eq fun k ↦ ?_⟩
  · rw [Finset.mem_Icc] at hd; have hbit := congrArg (fun n ↦ n.testBit (d - 1)) h
    rw [Nat.testBit_lor, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      testBit_setBitString hpos, testBit_setBitString hpos, Nat.testBit_two_pow_sub_one] at hbit
    simp only [show d - 1 < maxSep Q by omega, decide_true, Bool.or_eq_true,
      decide_eq_true_eq] at hbit
    rwa [show d - 1 + 1 = d by omega, show b + (d - 1) + 1 = b + d by omega] at hbit
  · rw [Nat.testBit_lor, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      testBit_setBitString hpos, testBit_setBitString hpos, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < maxSep Q
    · simp only [hk, decide_true, Bool.or_eq_true, decide_eq_true_eq]
      have := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rwa [show b + k + 1 = b + (k + 1) by omega]
    · have hk1 : ¬ k + 1 ∈ Q := fun hm ↦ hk (by have := le_maxSep_of_mem hm; omega)
      have hk2 : ¬ b + k + 1 ∈ Q := fun hm ↦ hk (by have := le_maxSep_of_mem hm; omega)
      simp [hk, hk1, hk2]

end BitwiseShift

/-! ### Theorem 4.7 (`T:min1arc`, Repaired Shift `p_i`) -/

section Theorem4_7

private lemma allowedDiff_mem_of_idx {Q : Finset ℕ} {i : ℕ}
    (hi : i < (allowedDiffList Q).length) :
    1 ≤ (allowedDiffList Q)[i] ∧ (allowedDiffList Q)[i] ≤ maxSep Q ∧
      (allowedDiffList Q)[i] ∉ Q :=
  mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem hi))

private lemma allowedDiffList_strictMono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i < j) :
    (allowedDiffList Q)[i] < (allowedDiffList Q)[j] :=
  List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q) i j hi hj hij

private lemma allowedDiffList_ne_nil_of_pos {Q : Finset ℕ} (ha : 0 < (allowedDiffList Q).length) :
    allowedDiffList Q ≠ [] := List.ne_nil_of_length_pos ha

/-- Automatic relation $p_a = q - r$ for `combOfSet Q hQ hpos` whenever `allowedDiffList Q` is
nonempty. -/
theorem getLast_allowedDiffList_eq_maxSep_sub_lastTooth {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) :
    (allowedDiffList Q).getLast hne = maxSep Q - (combOfSet Q hQ hpos).lastTooth := by
  have ha := List.length_pos_of_ne_nil hne
  have hle := (allowedDiff_mem_of_idx (Nat.sub_lt ha Nat.one_pos)).2.1
  rw [← List.getLast_eq_getElem hne] at hle
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne]; omega

private lemma lastTooth_le_maxSep {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 0 < (allowedDiffList Q).length) : (combOfSet Q hQ hpos).lastTooth ≤ maxSep Q := by
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos
    (allowedDiffList_ne_nil_of_pos ha)]; omega

private lemma gaps_ne_nil_of_allowedDiffList_pos {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 0 < (allowedDiffList Q).length) :
    (combOfSet Q hQ hpos).gaps ≠ [] :=
  (gaps_nonempty_iff_allowedDiffs_nonempty hQ hpos).mpr
    ⟨(allowedDiffList Q)[0], mem_allowedDiffList.mp (List.getElem_mem ha)⟩

private abbrev oneTooth (Q : Finset ℕ) (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    MetatileState :=
  oneToothState (combOfSet Q hQ hpos).lastTooth (combOfSet Q hQ hpos).lastTooth_pos

private lemma oneTooth_eq_sigmaState_last {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) :
    oneTooth Q hQ hpos = sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1,
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩ :=
  oneToothState_eq_sigmaState_last hQ hpos hne

private abbrev oneArcShift (Q : Finset ℕ) : Prop :=
  ∀ i : Fin ((allowedDiffList Q).length - 1),
    ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q

private abbrev oneArcInnerCond (Q : Finset ℕ) (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) : Prop :=
  maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
    (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
      (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
        (combOfSet Q hQ hpos).lastTooth)

private lemma nextState_sigmaState_comb_eq_zero_of_shift {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (i : Fin (allowedDiffList Q).length)
    (hshift : ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q) :
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb = .zero := by
  have hpi := allowedDiff_mem_of_idx i.2
  have hstep : (sigmaState Q hQ hpos i).length +
      stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb = maxSep Q + 1 := by
    rw [length_sigmaState, stepLength_sigmaState_comb]; omega
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos i) .comb (by simp) ?_
  rw [hstep, stateCovered_zero, length_sigmaState]; ext z
  rw [Finset.mem_Icc, Finset.mem_union, mem_stateCovered_sigmaState_self hQ hpos i,
    tileCells_comb, Finset.mem_image]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hz1, _, _⟩ ↦ ⟨hz1, by omega⟩)
      fun ⟨c, hc, _⟩ ↦ by
    have := (combOfSet Q hQ hpos).lt_length_of_mem_cells hc; rw [length_combOfSet] at this; omega⟩
  by_cases hz_eq : z = 1
  · subst hz_eq; exact Or.inr ⟨0, (combOfSet Q hQ hpos).zero_mem_cells, rfl⟩
  · rcases hshift (z - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with hdQ | hpdQ
    · exact Or.inr ⟨z - 1, by rw [cells_combOfSet, mem_combCells]; exact Or.inr hdQ, by omega⟩
    · have := le_maxSep_of_mem hpdQ
      exact Or.inl ⟨hz1, by omega, by rw [cells_combOfSet, mem_combCells]; exact Or.inr hpdQ⟩

private lemma isInnerCycle_oneToothState_of_cond {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hcond : oneArcInnerCond Q hQ hpos ha) :
    IsInnerCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) [.comb] := by
  have hg := gaps_ne_nil_of_allowedDiffList_pos hQ hpos (by omega)
  have h1 := lemma_1arc_iff_cells hg; dsimp only at h1
  have hwalk : walkLengthFrom (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) [.comb] =
      (combOfSet Q hQ hpos).length - 1 - (combOfSet Q hQ hpos).lastTooth := by
    have := lastTooth_add_two_le_length_of_gaps_ne_nil hg
    rw [walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_oneToothState_comb]; omega
  rw [and_iff_left hwalk] at h1; rw [h1, length_combOfSet, Nat.add_sub_cancel]
  rcases hcond with heq | ⟨hlt, hpen⟩
  · exact Or.inl heq
  · refine Or.inr ⟨hlt, fun i hi ↦ ?_⟩; rw [Finset.mem_Ioo] at hi
    have hne := allowedDiffList_ne_nil_of_pos (Q := Q) (by omega)
    have hlast : (allowedDiffList Q)[(allowedDiffList Q).length - 1] =
        maxSep Q - (combOfSet Q hQ hpos).lastTooth := by
      rw [← List.getLast_eq_getElem hne]
      exact getLast_allowedDiffList_eq_maxSep_sub_lastTooth hQ hpos hne
    rw [cells_combOfSet, mem_combCells]; right; by_contra hiQ
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
      ⟨by have := (combOfSet Q hQ hpos).lastTooth_pos; omega, by omega, hiQ⟩)) with ⟨k, hk, hkeq⟩
    rcases eq_or_lt_of_le (by omega : k ≤ (allowedDiffList Q).length - 1) with rfl | hk1
    · omega
    · rcases eq_or_lt_of_le (by omega : k ≤ (allowedDiffList Q).length - 2) with rfl | hk2
      · omega
      · have := allowedDiffList_strictMono hk (by omega) hk2; omega

private lemma nextState_oneTooth_comb {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hcond : oneArcInnerCond Q hQ hpos ha) :
    nextState (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) .comb = oneTooth Q hQ hpos := by
  simpa [walkState_cons, walkState_nil] using
    (isInnerCycle_oneToothState_of_cond hQ hpos ha hcond).isCycleWalk.walkState_eq

private lemma nextState_oneToothState_square {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 0 < (allowedDiffList Q).length) :
    nextState (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) .square = .zero := by
  rw [oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos ha)]
  exact nextState_sigmaState_square_last hQ hpos (by dsimp; omega)

private lemma isCommonNode_oneToothState {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (hcond : oneArcInnerCond Q hQ hpos ha) :
    IsCommonNode (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) := by
  have hg := gaps_ne_nil_of_allowedDiffList_pos hQ hpos (by omega)
  have hv_eq := oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos (by omega))
  have hv_comb := nextState_oneTooth_comb hQ hpos ha hcond
  let S : Finset MetatileState := insert .zero (Finset.univ.image (sigmaState Q hQ hpos))
  have hmem : ∀ i, sigmaState Q hQ hpos i ∈ S :=
    fun i ↦ mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  refine isCommonNode_of_finset_measure S (mem_insert_self _ _)
    (reachableFromZero_oneToothState hg) (oneToothState_ne_zero _ _) ?_ MetatileState.length ?_
  · rintro s hs step; rcases mem_insert.mp hs with rfl | hs_img
    · cases step <;> [rw [nextState_square, MetatileState.stepSquare_zero]; rw [h0c]]
      exacts [mem_insert_self _ _, hmem _]
    · rcases mem_image.mp hs_img with ⟨i, _, rfl⟩; cases step
      · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
        · rw [nextState_sigmaState_square_succ hQ hpos hi]; exact hmem _
        · rw [nextState_sigmaState_square_last hQ hpos (by omega)]; exact mem_insert_self _ _
      · by_cases hi : i.1 < (allowedDiffList Q).length - 1
        · rw [nextState_sigmaState_comb_eq_zero_of_shift hQ hpos i (hshift ⟨i.1, hi⟩)]
          exact mem_insert_self _ _
        · rw [show i = ⟨(allowedDiffList Q).length - 1, by omega⟩ from
            Fin.ext (by have := i.2; dsimp; omega), ← hv_eq, hv_comb]; exact hv_eq ▸ hmem _
  · rintro s hs hs0 hsv step; rcases mem_insert.mp hs with rfl | hs_img; · exact (hs0 rfl).elim
    rcases mem_image.mp hs_img with ⟨i, _, rfl⟩
    have hi_lt : i.1 < (allowedDiffList Q).length - 1 := by
      by_contra hge
      exact hsv (by rw [hv_eq]; congr 1; exact Fin.ext (by have := i.2; dsimp; omega))
    cases step
    · have hi' : i.1 + 1 < (allowedDiffList Q).length := by omega
      have := allowedDiffList_strictMono i.2 hi' (Nat.lt_succ_self i.1)
      have := (allowedDiff_mem_of_idx hi').2.1
      exact .inr (.inr (by
        rw [nextState_sigmaState_square_succ hQ hpos hi', length_sigmaState, length_sigmaState]
        dsimp only; omega))
    · exact .inl (nextState_sigmaState_comb_eq_zero_of_shift hQ hpos i (hshift ⟨i.1, hi_lt⟩))

private lemma walkState_take_ne_of_nodup {C : Comb} {s : MetatileState} {p : List TileStep}
    (hnd : (walkTrace C s p).Nodup) (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hne : i ≠ j) : walkState C s (p.take i) ≠ walkState C s (p.take j) := fun heq ↦ by
  have := length_walkTrace C s p
  exact absurd ((List.Nodup.getElem_inj_iff hnd).mp (by
    rw [getElem_walkTrace, getElem_walkTrace]; exact heq :
    (walkTrace C s p)[i]'(by omega) = (walkTrace C s p)[j]'(by omega))) hne

private lemma nodup_walkTrace_sigmaState_square {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {n : ℕ} (hn : n < (allowedDiffList Q).length) :
    (walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hn⟩)
      (List.replicate n .square)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro a b hab hbb _ heq; rw [length_walkTrace, List.length_replicate] at hab hbb
  rw [getElem_walkTrace, getElem_walkTrace, List.take_replicate, List.take_replicate,
    Nat.min_eq_left (by omega : a ≤ n), Nat.min_eq_left (by omega : b ≤ n),
    (walkState_sigmaState_square hQ hpos a (by omega)).1,
    (walkState_sigmaState_square hQ hpos b (by omega)).1, sigmaState_inj] at heq
  exact absurd (Fin.mk.inj heq) (by omega)

private lemma oneArc_from_sigma_classify {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (steps : List TileStep) (k : Fin (allowedDiffList Q).length)
    (hk : k.1 < (allowedDiffList Q).length - 1) (hne : steps ≠ [])
    (hm : ∀ m, 1 ≤ m → m < steps.length →
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) (steps.take m) ≠ .zero ∧
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) (steps.take m) ≠
        sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1, by omega⟩) :
    (walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) steps =
      sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1, by omega⟩ →
        steps = List.replicate ((allowedDiffList Q).length - 1 - k.1) .square) ∧
    (walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) steps = .zero →
      ∃ j, k.1 + j < (allowedDiffList Q).length - 1 ∧
        steps = List.replicate j .square ++ [.comb]) := by
  induction steps generalizing k with
  | nil => exact (hne rfl).elim
  | cons a rest ih => cases a with
    | comb =>
      have hc := nextState_sigmaState_comb_eq_zero_of_shift hQ hpos k (hshift ⟨k.1, hk⟩)
      cases rest with
      | nil => exact ⟨fun hv ↦ by
          have hv' : sigmaState Q hQ hpos
              ⟨(allowedDiffList Q).length - 1, by omega⟩ = .zero := by
            simpa [hc] using hv.symm
          exact absurd hv' (sigmaState_ne_zero Q hQ hpos _), fun _ ↦ ⟨0, hk, rfl⟩⟩
      | cons _ _ => exact absurd (by simpa using hc) (hm 1 le_rfl (by simp)).1
    | square =>
      have hk1 : k.1 + 1 < (allowedDiffList Q).length := by omega
      have hn := nextState_sigmaState_square_succ hQ hpos hk1
      by_cases hlast : k.1 + 1 = (allowedDiffList Q).length - 1
      · have hnv : nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) .square =
            sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1, by omega⟩ := by
          rw [hn]; congr 1; exact Fin.ext hlast
        cases rest with
        | nil => exact ⟨fun _ ↦ by
              rw [show (allowedDiffList Q).length - 1 - k.1 = 1 by omega]; rfl,
            fun h0 ↦ by simp [hnv] at h0⟩
        | cons _ _ => exact absurd (by simpa using hnv) (hm 1 le_rfl (by simp)).2
      · have hk1_lt : k.1 + 1 < (allowedDiffList Q).length - 1 := by omega
        cases rest with
        | nil => exact ⟨fun hv ↦ by
              rw [walkState_cons, walkState_nil, hn, sigmaState_inj, Fin.ext_iff] at hv
              dsimp only at hv; omega, fun h0 ↦ by simp [hn] at h0⟩
        | cons _ _ =>
          have ih' := ih ⟨k.1 + 1, hk1⟩ hk1_lt (List.cons_ne_nil _ _) fun m _ hm2 ↦ by
            rw [← hn, ← walkState_cons]; exact hm (m + 1) (by omega) (by simp at hm2 ⊢; omega)
          refine ⟨fun hv ↦ ?_, fun h0 ↦ ?_⟩
          · rw [walkState_cons, hn] at hv
            rw [show (allowedDiffList Q).length - 1 - k.1 =
              (allowedDiffList Q).length - 1 - (k.1 + 1) + 1 by omega,
              List.replicate_succ, ih'.1 hv]
          · rw [walkState_cons, hn] at h0; rcases ih'.2 h0 with ⟨j', hjk', hj'⟩
            exact ⟨j' + 1, by dsimp at hjk' ⊢; omega, by simp [List.replicate_succ, ← hj']⟩

private def minOneArcInnerEquivFin {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hcond : oneArcInnerCond Q hQ hpos ha) :
    {c : List TileStep // IsInnerCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) c} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[.comb], isInnerCycle_oneToothState_of_cond hQ hpos ha hcond⟩
  left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    have hv_comb := nextState_oneTooth_comb hQ hpos ha hcond
    have hv_sq := nextState_oneToothState_square hQ hpos (by omega)
    rcases isInnerCycle_iff.mp hc with ⟨_, hc_cyc, hnz⟩
    rcases c with _ | ⟨_ | _, rest⟩
    · exact (hc_cyc.ne_nil rfl).elim
    · exact absurd (mem_walkTrace_iff.mpr ⟨1, by simp, by simp [hv_sq]⟩) hnz
    · cases rest with | nil => rfl | cons _ _ =>
        simpa [walkTrace_cons, hv_comb,
          List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc_cyc.dropLast_nodup
  right_inv _ := Subsingleton.elim _ _

private lemma isCommonCircuit_oneArc {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) :
    IsCommonCircuit (combOfSet Q hQ hpos) (oneTooth Q hQ hpos)
      (.comb :: List.replicate ((allowedDiffList Q).length - 1) .square, [.square]) := by
  have hv_eq := oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos (by omega))
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  have hp₁_end : walkState (combOfSet Q hQ hpos) .zero
      (.comb :: List.replicate ((allowedDiffList Q).length - 1) .square) =
      oneTooth Q hQ hpos := by
    rw [walkState_cons, h0c,
      (walkState_sigmaState_square hQ hpos ((allowedDiffList Q).length - 1) (by omega)).1,
      ← hv_eq]
  have hp₁_simp : IsSimpleWalk (combOfSet Q hQ hpos) .zero
      (.comb :: List.replicate ((allowedDiffList Q).length - 1) .square) := by
    rw [isSimpleWalk_iff, walkTrace_cons, h0c, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, nodup_walkTrace_sigmaState_square hQ hpos (by omega)⟩
    rcases mem_walkTrace_iff.mp hmem with ⟨m, hm, hm0⟩; rw [List.length_replicate] at hm
    rw [List.take_replicate, Nat.min_eq_left hm,
      (walkState_sigmaState_square hQ hpos m (by omega)).1] at hm0
    exact sigmaState_ne_zero Q hQ hpos _ hm0
  have hv_sq := nextState_oneToothState_square hQ hpos (by omega)
  refine isCommonCircuit_iff.mpr ⟨List.cons_ne_nil _ _, hp₁_end, hp₁_simp,
    List.cons_ne_nil _ _, by simp [hv_sq], ?_⟩
  rw [isSimpleWalk_iff, walkTrace_cons, walkTrace_nil, hv_sq]; simp

private def minOneArcCommonEquivFin {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (hcond : oneArcInnerCond Q hQ hpos ha) :
    {p : List TileStep × List TileStep //
      IsCommonCircuit (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) p} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨(.comb :: List.replicate ((allowedDiffList Q).length - 1) .square, [.square]),
    isCommonCircuit_oneArc hQ hpos ha⟩
  left_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ Subtype.ext <| by
    have hv_eq := oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos (by omega))
    have hv_comb := nextState_oneTooth_comb hQ hpos ha hcond
    have hv_sq := nextState_oneToothState_square hQ hpos (by omega)
    rcases isCommonCircuit_iff.mp hp with ⟨hp₁_ne, hp₁_end, hp₁_s, hp₂_ne, hp₂_end, hp₂_s⟩
    have hp₂_eq : p₂ = [.square] := by
      rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨_ | _, rest, rfl⟩
      · cases rest with | nil => rfl | cons _ _ =>
          simpa [hp₂_end, hv_sq] using walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₂_s) 1
            (TileStep.square :: _ :: _).length (by simp) le_rfl (by simp)
      · exact absurd (walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₂_s) 1 0
          (by simp) (Nat.zero_le _) (by omega)) (by simp [hv_comb])
    have hp₁_eq : p₁ = .comb :: List.replicate ((allowedDiffList Q).length - 1) .square := by
      rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨_ | _, rest, rfl⟩
      · exact absurd (walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1 0
          (by simp) (Nat.zero_le _) (by omega)) (by simp)
      · have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
        have hrest_ne : rest ≠ [] := by
          rintro rfl; simp only [walkState_cons, walkState_nil, h0c, hv_eq, sigmaState_inj,
            Fin.ext_iff] at hp₁_end; omega
        have hns := walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s)
        have hcls := (oneArc_from_sigma_classify hQ hpos ha hshift rest ⟨0, by omega⟩
          (show (0 : ℕ) < (allowedDiffList Q).length - 1 by omega) hrest_ne fun m _ _ ↦ by
            have h0m := hns (m + 1) 0 (by simp; omega) (Nat.zero_le _) (by omega)
            have hlm := hns (m + 1) (TileStep.comb :: rest).length (by simp; omega) le_rfl
              (by simp; omega)
            simp only [List.take_succ_cons, List.take_zero, List.take_length, walkState_cons,
              walkState_nil, h0c, hp₁_end, hv_eq] at h0m hlm
            exact ⟨h0m, hlm⟩).1
          (by simp only [walkState_cons, h0c] at hp₁_end; exact hp₁_end.trans hv_eq)
        simp only [Nat.sub_zero] at hcls; rw [hcls]
    simp [hp₁_eq, hp₂_eq]
  right_inv _ := Subsingleton.elim _ _

private lemma isOuterCycle_oneArc_square {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) :
    IsOuterCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) [.square] :=
  isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨List.cons_ne_nil _ _, by simp [walkState_cons],
    by simp⟩, by simp [walkTrace_cons, nextState_square]⟩

private lemma walkTrace_snoc (C : Comb) (v : MetatileState) : ∀ xs a,
    walkTrace C v (xs ++ [a]) = walkTrace C v xs ++ [walkState C v (xs ++ [a])]
  | [], _ => by simp
  | _ :: _, _ => by simp only [List.cons_append, walkTrace_cons, walkState_cons, walkTrace_snoc]

private lemma isOuterCycle_oneArc_comb {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (i : Fin ((allowedDiffList Q).length - 1)) :
    IsOuterCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos)
      (.comb :: List.replicate i.1 .square ++ [.comb]) := by
  have hv_eq := oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos (by omega))
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  have hsq := walkState_sigmaState_square hQ hpos i.1 (by omega)
  have hc := nextState_sigmaState_comb_eq_zero_of_shift hQ hpos ⟨i.1, by omega⟩ (hshift i)
  have hend : walkState (combOfSet Q hQ hpos) .zero
      (.comb :: List.replicate i.1 .square ++ [.comb]) = .zero := by
    rw [List.cons_append, walkState_cons, walkState_append, h0c, hsq.1, walkState_cons,
      walkState_nil, hc]
  have htr : walkTrace (combOfSet Q hQ hpos) .zero
      (.comb :: List.replicate i.1 .square ++ [.comb]) =
      .zero :: (walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, by omega⟩)
        (List.replicate i.1 .square) ++ [.zero]) := by
    rw [List.cons_append, walkTrace_cons, h0c, walkTrace_snoc, walkState_append, hsq.1,
      walkState_cons, walkState_nil, hc]
  have hmem_sig : ∀ s ∈ walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, by omega⟩)
      (List.replicate i.1 .square), s ≠ .zero ∧ s ≠ oneTooth Q hQ hpos := by
    intro s hs; rcases mem_walkTrace_iff.mp hs with ⟨m, hm, rfl⟩; rw [List.length_replicate] at hm
    rw [List.take_replicate, Nat.min_eq_left hm,
      (walkState_sigmaState_square hQ hpos m (by omega)).1]
    refine ⟨sigmaState_ne_zero Q hQ hpos _, fun heq ↦ ?_⟩
    rw [hv_eq, sigmaState_inj, Fin.ext_iff] at heq; dsimp only at heq; omega
  refine isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨by simp, hend, ?_⟩, ?_⟩
  · rw [htr, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat, List.nodup_cons]
    exact ⟨fun h0 ↦ (hmem_sig _ h0).1 rfl, nodup_walkTrace_sigmaState_square hQ hpos (by omega)⟩
  · rw [htr]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨oneToothState_ne_zero _ _, fun hv ↦ (hmem_sig _ hv).2 rfl, oneToothState_ne_zero _ _⟩

private lemma outerCycle_classify {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q) {w : List TileStep}
    (hw : IsOuterCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) w) :
    w = [.square] ∨ ∃ j < (allowedDiffList Q).length - 1,
      w = .comb :: List.replicate j .square ++ [.comb] := by
  have hv_eq := oneTooth_eq_sigmaState_last hQ hpos (allowedDiffList_ne_nil_of_pos (by omega))
  rcases isOuterCycle_iff.mp hw with ⟨hc, hnv⟩
  rcases w with _ | ⟨_ | _, rest⟩
  · exact (hc.ne_nil rfl).elim
  · cases rest with | nil => exact Or.inl rfl | cons _ _ =>
      simpa [walkTrace_cons, nextState_square,
        List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc.dropLast_nodup
  · have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
    have hrest_ne : rest ≠ [] := by
      rintro rfl; have := hc.walkState_eq; simp [walkState_cons, h0c] at this
    have hcls := (oneArc_from_sigma_classify hQ hpos ha hshift rest ⟨0, by omega⟩
      (by dsimp; omega) hrest_ne fun m _ hm2 ↦ by
        have hnd : walkState (combOfSet Q hQ hpos) .zero ((TileStep.comb :: rest).take (m + 1)) ≠
            .zero := fun h0 ↦ by
          have h0eq : (walkTrace (combOfSet Q hQ hpos) .zero
              (TileStep.comb :: rest)).dropLast[0]'(by simp) =
              (walkTrace (combOfSet Q hQ hpos) .zero
              (TileStep.comb :: rest)).dropLast[m + 1]'(by simp; omega) := by
            rw [List.getElem_dropLast, List.getElem_dropLast, getElem_walkTrace,
              getElem_walkTrace, List.take_zero, walkState_nil, h0]
          exact absurd ((List.Nodup.getElem_inj_iff hc.dropLast_nodup).mp h0eq) (by omega)
        have hnv' : walkState (combOfSet Q hQ hpos) .zero
            ((TileStep.comb :: rest).take (m + 1)) ≠
            sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1, by omega⟩ := fun hvv ↦
          hnv (mem_walkTrace_iff.mpr ⟨m + 1, by simp; omega, hvv.trans hv_eq.symm⟩)
        rw [List.take_succ_cons, walkState_cons, h0c] at hnd hnv'
        exact ⟨hnd, hnv'⟩).2 (by simpa [walkState_cons, h0c] using hc.walkState_eq)
    rcases hcls with ⟨j, hj, rfl⟩; exact Or.inr ⟨j, by omega, rfl⟩

private def minOneArcOuterEquivFin {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q) :
    {w : List TileStep // IsOuterCycle (combOfSet Q hQ hpos) (oneTooth Q hQ hpos) w} ≃
      Fin (((allowedDiffList Q).length - 1) + 1) where
  toFun w := ⟨w.1.length - 1, by
    rcases outerCycle_classify hQ hpos ha hshift w.2 with hsq | ⟨j, hj, hcomb⟩
    · rw [hsq]; simp
    · rw [hcomb]; simp only [List.length_cons, List.length_append, List.length_replicate,
        List.length_nil]; omega⟩
  invFun := Fin.cases ⟨[TileStep.square], isOuterCycle_oneArc_square hQ hpos⟩ fun j ↦
    ⟨TileStep.comb :: List.replicate j.1 TileStep.square ++ [TileStep.comb],
      isOuterCycle_oneArc_comb hQ hpos ha hshift j⟩
  left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    rcases outerCycle_classify hQ hpos ha hshift hw with rfl | ⟨j, hj, rfl⟩
    · simp
    · have hidx : (⟨(TileStep.comb :: List.replicate j TileStep.square ++ [TileStep.comb]).length
          - 1, by simp only [List.length_cons, List.length_append, List.length_replicate,
            List.length_nil]; omega⟩ : Fin (((allowedDiffList Q).length - 1) + 1)) =
          Fin.succ ⟨j, hj⟩ := by ext; simp
      dsimp only; rw [hidx, Fin.cases_succ]
  right_inv := Fin.cases (Fin.ext (by simp)) fun j ↦ Fin.ext (by simp)

private lemma minOneArc_inner_len {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hcond' : oneArcInnerCond Q hQ hpos ha) (j : Fin 1) :
    maxSep Q - (combOfSet Q hQ hpos).lastTooth = walkLengthFrom (combOfSet Q hQ hpos)
      (oneTooth Q hQ hpos) (minOneArcInnerEquivFin hQ hpos ha hcond' |>.symm j).1 := by
  have := lastTooth_le_maxSep hQ hpos (by omega); dsimp [minOneArcInnerEquivFin]
  rw [walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_oneToothState_comb,
    length_combOfSet]; omega

private lemma minOneArc_outer_len {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (j : Fin (((allowedDiffList Q).length - 1) + 1)) :
    Fin.cases 1 (fun i ↦ maxSep Q + 1 + (allowedDiffList Q)[i.1]) j =
      walkLength (combOfSet Q hQ hpos)
        (minOneArcOuterEquivFin hQ hpos ha hshift |>.symm j).1 := by
  refine Fin.cases (by simp [minOneArcOuterEquivFin]) (fun i ↦ ?_) j
  dsimp only [minOneArcOuterEquivFin, Equiv.coe_fn_symm_mk, Fin.cases_succ]
  rw [walkLength_def, List.cons_append, walkLengthFrom_cons, stepLength_zero_comb,
    length_combOfSet, nextState_zero_comb_eq_sigmaState hQ hpos (by omega), walkLengthFrom_append,
    (walkState_sigmaState_square hQ hpos i.1 (by omega)).2, zero_add,
    (walkState_sigmaState_square hQ hpos i.1 (by omega)).1, walkLengthFrom_cons,
    walkLengthFrom_nil, add_zero, stepLength_sigmaState_comb]

private lemma minOneArc_common_len {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length) (hshift : oneArcShift Q)
    (hcond' : oneArcInnerCond Q hQ hpos ha) (j : Fin 1) :
    maxSep Q + 1 = walkLength (combOfSet Q hQ hpos)
      ((minOneArcCommonEquivFin hQ hpos ha hshift hcond' |>.symm j).1.1 ++
        (minOneArcCommonEquivFin hQ hpos ha hshift hcond' |>.symm j).1.2) := by
  dsimp only [minOneArcCommonEquivFin, Equiv.coe_fn_symm_mk]
  rw [walkLength_def, List.cons_append, walkLengthFrom_cons, stepLength_zero_comb,
    length_combOfSet, nextState_zero_comb_eq_sigmaState hQ hpos (by omega), walkLengthFrom_append,
    (walkState_sigmaState_square hQ hpos ((allowedDiffList Q).length - 1) (by omega)).2, zero_add,
    (walkState_sigmaState_square hQ hpos ((allowedDiffList Q).length - 1) (by omega)).1,
    walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_sigmaState_square, add_zero]

/-- Theorem 4.7 (`T:min1arc`, Equation `(5)` for `tilingKCount`, set-shift form). -/
theorem minOneArc_tilingKCount_eq_of_shift {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hshift : ∀ i : Fin ((allowedDiffList Q).length - 1),
      ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q)
    (hcond : maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
      (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
        1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          (combOfSet Q hQ hpos).lastTooth))
    (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q + r) (k - 1) - tilingKCount C (n - q + r - 1) (k - 1) +
      tilingKCount C (n - q - 1) (k - 1) + ∑ i : Fin (ps.length - 1),
        ((tilingKCount C (n - q - 1 - ps[i.1]) (k - 2) : ℤ) -
          tilingKCount C (n - 2 * q + r - 1 - ps[i.1]) (k - 3)) := by
  intro q C r ps
  have hcond' : oneArcInnerCond Q hQ hpos ha :=
    hcond.elim Or.inl fun ⟨h1, _, h3⟩ ↦ Or.inr ⟨h1, h3⟩
  have hr_le : r ≤ q := lastTooth_le_maxSep hQ hpos (by omega)
  have hrec := tilingKCount_commonNode_of_equiv
    (isCommonNode_oneToothState hQ hpos ha hshift hcond')
    (minOneArcInnerEquivFin hQ hpos ha hcond') (minOneArcOuterEquivFin hQ hpos ha hshift)
    (minOneArcCommonEquivFin hQ hpos ha hshift hcond')
    (fun _ ↦ q - r) (fun _ ↦ 1) (Fin.cases 1 (fun i ↦ q + 1 + ps[i.1])) (Fin.cases 0 (fun _ ↦ 2))
    (fun _ ↦ q + 1) (fun _ ↦ 1) (minOneArc_inner_len hQ hpos ha hcond')
    (fun _ ↦ by simp [minOneArcInnerEquivFin, walkCombs_def])
    (minOneArc_outer_len hQ hpos ha hshift)
    (Fin.cases (by simp [minOneArcOuterEquivFin, walkCombs_def])
      (fun _ ↦ by simp [minOneArcOuterEquivFin, walkCombs_def, List.count_replicate]))
    (minOneArc_common_len hQ hpos ha hshift hcond')
    (fun _ ↦ by simp [minOneArcCommonEquivFin, walkCombs_def, List.count_replicate]) n k
  have hqr : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by omega
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, hqr, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_add] at hrec
  rw [hrec, show n - (1 : ℤ) - ((q : ℤ) - r) = n - q + r - 1 by ring,
    show n - ((q : ℤ) - r) = n - q + r by ring, show n - ((q : ℤ) + 1) = n - q - 1 by ring,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show n - ((q : ℤ) + 1 + ps[i.1]) - ((q : ℤ) - r) = n - 2 * q + r - 1 - ps[i.1] by ring,
        show n - ((q : ℤ) + 1 + ps[i.1]) = n - q - 1 - ps[i.1] by ring,
        show k - (2 : ℤ) - 1 = k - 3 by ring]]
  ring

/-- Theorem 4.7 (`T:min1arc`, Equation `(5)` for `tilingKCount`, bitwise-OR form). -/
theorem minOneArc_tilingKCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hbit : ∀ i : Fin ((allowedDiffList Q).length - 1),
      setBitString Q ||| (setBitString Q / 2 ^ ((allowedDiffList Q)[i.1])) = 2 ^ (maxSep Q) - 1)
    (hcond : maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
      (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
        1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          (combOfSet Q hQ hpos).lastTooth))
    (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q + r) (k - 1) - tilingKCount C (n - q + r - 1) (k - 1) +
      tilingKCount C (n - q - 1) (k - 1) + ∑ i : Fin (ps.length - 1),
        ((tilingKCount C (n - q - 1 - ps[i.1]) (k - 2) : ℤ) -
          tilingKCount C (n - 2 * q + r - 1 - ps[i.1]) (k - 3)) :=
  minOneArc_tilingKCount_eq_of_shift hQ hpos ha
    (fun i ↦ (bitwise_or_shift_eq_all_ones_iff hQ hpos _).mp (hbit i)) hcond n k

/-- Theorem 4.7 (`T:min1arc`, total-count `tilingCount` recurrence, set-shift form). -/
theorem minOneArc_tilingCount_eq_of_shift {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hshift : ∀ i : Fin ((allowedDiffList Q).length - 1),
      ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q)
    (hcond : maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
      (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
        1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          (combOfSet Q hQ hpos).lastTooth))
    (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q + r) -
      tilingCount C (n - q + r - 1) + tilingCount C (n - q - 1) +
      ∑ i : Fin (ps.length - 1), ((tilingCount C (n - q - 1 - ps[i.1]) : ℤ) -
        tilingCount C (n - 2 * q + r - 1 - ps[i.1])) := by
  intro q C r ps
  have hcond' : oneArcInnerCond Q hQ hpos ha :=
    hcond.elim Or.inl fun ⟨h1, _, h3⟩ ↦ Or.inr ⟨h1, h3⟩
  have hr_le : r ≤ q := lastTooth_le_maxSep hQ hpos (by omega)
  have hrec := tilingCount_commonNode_of_equiv
    (isCommonNode_oneToothState hQ hpos ha hshift hcond')
    (minOneArcInnerEquivFin hQ hpos ha hcond') (minOneArcOuterEquivFin hQ hpos ha hshift)
    (minOneArcCommonEquivFin hQ hpos ha hshift hcond')
    (fun _ ↦ q - r) (Fin.cases 1 (fun i ↦ q + 1 + ps[i.1])) (fun _ ↦ q + 1)
    (minOneArc_inner_len hQ hpos ha hcond') (minOneArc_outer_len hQ hpos ha hshift)
    (minOneArc_common_len hQ hpos ha hshift hcond') n
  have hqr : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by omega
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, hqr, Nat.cast_one, Nat.cast_add] at hrec
  rw [hrec, show n - (1 : ℤ) - ((q : ℤ) - r) = n - q + r - 1 by ring,
    show n - ((q : ℤ) - r) = n - q + r by ring, show n - ((q : ℤ) + 1) = n - q - 1 by ring,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show n - ((q : ℤ) + 1 + ps[i.1]) - ((q : ℤ) - r) = n - 2 * q + r - 1 - ps[i.1] by ring,
        show n - ((q : ℤ) + 1 + ps[i.1]) = n - q - 1 - ps[i.1] by ring]]
  ring

/-- Theorem 4.7 (`T:min1arc`, total-count `tilingCount` recurrence, bitwise-OR form). -/
theorem minOneArc_tilingCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 2 ≤ (allowedDiffList Q).length)
    (hbit : ∀ i : Fin ((allowedDiffList Q).length - 1),
      setBitString Q ||| (setBitString Q / 2 ^ ((allowedDiffList Q)[i.1])) = 2 ^ (maxSep Q) - 1)
    (hcond : maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
      (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
        1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          (combOfSet Q hQ hpos).lastTooth))
    (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q + r) -
      tilingCount C (n - q + r - 1) + tilingCount C (n - q - 1) +
      ∑ i : Fin (ps.length - 1), ((tilingCount C (n - q - 1 - ps[i.1]) : ℤ) -
        tilingCount C (n - 2 * q + r - 1 - ps[i.1])) :=
  minOneArc_tilingCount_eq_of_shift hQ hpos ha
    (fun i ↦ (bitwise_or_shift_eq_all_ones_iff hQ hpos _).mp (hbit i)) hcond n

end Theorem4_7

/-! ### Explicit One-Arc Classes `(i)–(iv)`, Small Examples, and `a = 1` Case -/

section ClassesAndExamples

private lemma allowedDiffList_eq_of_toFinset_of_sorted {Q : Finset ℕ} {l : List ℕ}
    (hs : l.Pairwise (· < ·)) (hset : l.toFinset = allowedDiffs Q) :
    allowedDiffList Q = l := by
  have hl : l.Nodup := hs.imp fun h ↦ ne_of_lt h
  have ha : (allowedDiffList Q).Nodup := (allowedDiffList_sorted Q).imp fun h ↦ ne_of_lt h
  have hperm := (List.perm_ext_iff_of_nodup ha hl).mpr fun d ↦ by
    rw [mem_allowedDiffList, ← hset, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (lt_irrefl _ (lt_trans h1 h2)).elim)
    (allowedDiffList_sorted Q) hs

/-- Predicate characterizing sets `Q` satisfying all hypotheses of Theorem 4.7 (`T:min1arc`),
using the repaired shift `p_i` in place of `p_i - 1`. -/
def IsOneArcFamily (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∃ ha : 2 ≤ (allowedDiffList Q).length,
    (∀ i : Fin ((allowedDiffList Q).length - 1),
      setBitString Q ||| (setBitString Q / 2 ^ ((allowedDiffList Q)[i.1])) = 2 ^ (maxSep Q) - 1) ∧
    (maxSep Q = 2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega))
        + 1 ∨
      (2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega)) + 1 <
          maxSep Q ∧ 1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega)))

/-- Definitional unfolding of `IsOneArcFamily`. -/
theorem isOneArcFamily_def (Q : Finset ℕ) : IsOneArcFamily Q =
    (Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∃ ha : 2 ≤ (allowedDiffList Q).length,
      (∀ i : Fin ((allowedDiffList Q).length - 1),
        setBitString Q ||| (setBitString Q / 2 ^ ((allowedDiffList Q)[i.1])) =
          2 ^ (maxSep Q) - 1) ∧
      (maxSep Q = 2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega))
          + 1 ∨
        (2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega)) + 1 <
            maxSep Q ∧ 1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
          (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
            maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega)))) := by
  rfl

theorem IsOneArcFamily.nonempty {Q : Finset ℕ} (h : IsOneArcFamily Q) : Q.Nonempty := h.1
theorem IsOneArcFamily.pos {Q : Finset ℕ} (h : IsOneArcFamily Q) : ∀ x ∈ Q, 1 ≤ x := h.2.1
theorem IsOneArcFamily.length_ge_two {Q : Finset ℕ} (h : IsOneArcFamily Q) :
    2 ≤ (allowedDiffList Q).length := h.2.2.1

private lemma lastTooth_eq_maxSep_sub_getElem_last {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 0 < (allowedDiffList Q).length) :
    (combOfSet Q hQ hpos).lastTooth =
      maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega) := by
  have hne := allowedDiffList_ne_nil_of_pos ha
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne,
    List.getLast_eq_getElem hne]

/-- Characterization of `IsOneArcFamily` via the set-shift condition and `lastTooth`. -/
theorem isOneArcFamily_iff_shift {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    IsOneArcFamily Q ↔ ∃ ha : 2 ≤ (allowedDiffList Q).length,
      (∀ i : Fin ((allowedDiffList Q).length - 1),
        ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q) ∧
      (maxSep Q = 2 * (combOfSet Q hQ hpos).lastTooth + 1 ∨
        (2 * (combOfSet Q hQ hpos).lastTooth + 1 < maxSep Q ∧
          1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
          (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
            (combOfSet Q hQ hpos).lastTooth)) := by
  refine ⟨fun ⟨_, _, ha, hbit, hcond⟩ ↦ ⟨ha, fun i ↦
    (bitwise_or_shift_eq_all_ones_iff hQ hpos _).mp (hbit i), ?_⟩, fun ⟨ha, hshift, hcond⟩ ↦
      ⟨hQ, hpos, ha, fun i ↦ (bitwise_or_shift_eq_all_ones_iff hQ hpos _).mpr (hshift i), ?_⟩⟩
  · rwa [lastTooth_eq_maxSep_sub_getElem_last hQ hpos (by omega)]
  · rwa [← lastTooth_eq_maxSep_sub_getElem_last hQ hpos (by omega)]

private lemma list_sum_dropLast_eq_fin (l : List ℕ) (f : ℕ → ℤ) :
    (l.dropLast.map f).sum = ∑ i : Fin (l.length - 1), f l[i.1] := by
  induction l with
  | nil => simp
  | cons _ xs ih => cases xs with
    | nil => simp
    | cons _ _ =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.map_cons,
        List.sum_cons, List.length_cons, Nat.add_one_sub_one, Fin.sum_univ_succ]
      exact congrArg _ ih

/-- Theorem 4.7 (`T:min1arc`) for any `Q` satisfying `IsOneArcFamily Q` (`tilingKCount`). -/
theorem IsOneArcFamily.tilingKCount_eq {Q : Finset ℕ} (h : IsOneArcFamily Q) (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q + r) (k - 1) - tilingKCount C (n - q + r - 1) (k - 1) +
      tilingKCount C (n - q - 1) (k - 1) + (ps.dropLast.map fun p : ℕ ↦
        (tilingKCount C (n - q - 1 - p) (k - 2) : ℤ) -
          tilingKCount C (n - 2 * q + r - 1 - p) (k - 3)).sum := by
  rcases (isOneArcFamily_iff_shift h.nonempty h.pos).mp h with ⟨ha, hshift, hcond⟩
  dsimp only; rw [minOneArc_tilingKCount_eq_of_shift h.nonempty h.pos ha hshift hcond n k,
    list_sum_dropLast_eq_fin]

/-- Theorem 4.7 (`T:min1arc`) for any `Q` satisfying `IsOneArcFamily Q` (`tilingCount`). -/
theorem IsOneArcFamily.tilingCount_eq {Q : Finset ℕ} (h : IsOneArcFamily Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let r := C.lastTooth
    let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = (q : ℤ) - r then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q + r) -
      tilingCount C (n - q + r - 1) + tilingCount C (n - q - 1) + (ps.dropLast.map fun p : ℕ ↦
        (tilingCount C (n - q - 1 - p) : ℤ) - tilingCount C (n - 2 * q + r - 1 - p)).sum := by
  rcases (isOneArcFamily_iff_shift h.nonempty h.pos).mp h with ⟨ha, hshift, hcond⟩
  dsimp only; rw [minOneArc_tilingCount_eq_of_shift h.nonempty h.pos ha hshift hcond n,
    list_sum_dropLast_eq_fin]

/-- Class `(i)`: $\mathcal{Q} = \{2, \dots, q - r - 1, q - r + 1, \dots, q\}$ with $r \ge 1$
and $q \ge \max(2r + 1, 4)$. -/
def IsOneArcClassI (Q : Finset ℕ) : Prop :=
  ∃ r q : ℕ, 1 ≤ r ∧ max (2 * r + 1) 4 ≤ q ∧ Q = (Finset.Icc 2 q).erase (q - r)

/-- Class `(ii)`:
$\mathcal{Q} = \{1, \dots, l - 1, l + 1, \dots, q - r - 1, q - r + 1, \dots, q\}$ with
$r \ge l \ge 2$, $q \ge 2r + 1$, and $2l \ne q - r$. -/
def IsOneArcClassII (Q : Finset ℕ) : Prop :=
  ∃ r l q : ℕ, 2 ≤ l ∧ l ≤ r ∧ 2 * r + 1 ≤ q ∧ 2 * l ≠ q - r ∧
    Q = ((Finset.Icc 1 q).erase l).erase (q - r)

/-- Class `(iii)`: $q = 2r + 1$, $p_1 = l$, $p_a = r + 1$, and $l \le r \le 2l - 2$. -/
def IsOneArcClassIII (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∃ r l : ℕ,
    maxSep Q = 2 * r + 1 ∧ l ≤ r ∧ r + 2 ≤ 2 * l ∧
    l ∈ allowedDiffs Q ∧ r + 1 ∈ allowedDiffs Q ∧ allowedDiffs Q ⊆ Finset.Icc l (r + 1)

/-- Class `(iv)`: $\mathcal{Q} = \{2, 4, \dots, 2a, 2a + 1, \dots, q\}$ with $a \ge 3$ and
$q \in \{4a - 4, 4a - 3\}$. -/
def IsOneArcClassIV (Q : Finset ℕ) : Prop :=
  ∃ a q : ℕ, 3 ≤ a ∧ (q = 4 * a - 4 ∨ q = 4 * a - 3) ∧
    Q = (Finset.Icc 1 a).image (2 * ·) ∪ Finset.Icc (2 * a) q

private lemma isOneArcFamily_of_parts {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 2 ≤ (allowedDiffList Q).length)
    (hshift : ∀ i : Fin ((allowedDiffList Q).length - 1),
      ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q)
    (hcond : maxSep Q = 2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by
        omega)) + 1 ∨
      (2 * (maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega)) + 1 <
          maxSep Q ∧ 1 ≤ (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ∧
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
          maxSep Q - (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega))) :
    IsOneArcFamily Q :=
  ⟨hQ, hpos, ha, fun i ↦ (bitwise_or_shift_eq_all_ones_iff hQ hpos _).mpr (hshift i), hcond⟩

private lemma isOneArcFamily_of_erase_two {r l q : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r)
    (hq : 2 * r + 1 ≤ q) (hne2 : 2 * l ≠ q - r) :
    IsOneArcFamily (((Finset.Icc 1 q).erase l).erase (q - r)) := by
  set Q₀ := ((Finset.Icc 1 q).erase l).erase (q - r)
  have hq_mem : q ∈ Q₀ :=
    mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩⟩
  have hpos : ∀ x ∈ Q₀, 1 ≤ x := fun x hx ↦ (mem_Icc.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
  have hmax : maxSep Q₀ = q := le_antisymm
    (Finset.sup_le fun x hx ↦ (mem_Icc.mp (mem_erase.mp (mem_erase.mp hx).2).2).2)
    (le_maxSep_of_mem hq_mem)
  have had : allowedDiffs Q₀ = {l, q - r} := by
    ext d; simp only [Q₀, mem_allowedDiffs, hmax, mem_erase, mem_Icc, mem_insert, mem_singleton]
    omega
  have hlist : allowedDiffList Q₀ = [l, q - r] :=
    allowedDiffList_eq_of_toFinset_of_sorted (by simp; omega) (by rw [had]; ext x; simp)
  have hlen : (allowedDiffList Q₀).length = 2 := by rw [hlist]; rfl
  refine isOneArcFamily_of_parts ⟨q, hq_mem⟩ hpos (by omega) (fun i d hd ↦ ?_) ?_
  · rw [mem_Icc, hmax] at hd; have hi0 : i.1 = 0 := by have := i.2; omega
    rw [show (allowedDiffList Q₀)[i.1] = l by simp [hi0, hlist]]
    by_cases hdQ : d ∈ Q₀; · exact Or.inl hdQ
    right; simp only [Q₀, mem_erase, mem_Icc] at hdQ ⊢; omega
  · simp only [hlist, hmax, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.add_one_sub_one, Nat.sub_self, List.getElem_cons_succ, List.getElem_cons_zero]; omega

/-- Every set in Class `(i)` satisfies Theorem 4.7 (`IsOneArcFamily`). -/
theorem isOneArcFamily_of_classI {Q : Finset ℕ} (h : IsOneArcClassI Q) : IsOneArcFamily Q := by
  rcases h with ⟨r, q, hr, hq, rfl⟩
  convert isOneArcFamily_of_erase_two (r := r) (l := 1) (q := q) le_rfl hr (by omega)
    (by omega) using 1
  ext x; simp only [mem_erase, mem_Icc]; omega

/-- Every set in Class `(ii)` satisfies Theorem 4.7 (`IsOneArcFamily`). -/
theorem isOneArcFamily_of_classII {Q : Finset ℕ} (h : IsOneArcClassII Q) : IsOneArcFamily Q := by
  rcases h with ⟨r, l, q, hl, hlr, hq, hne2, rfl⟩
  exact isOneArcFamily_of_erase_two (by omega) hlr hq hne2

/-- Every set in Class `(iii)` satisfies Theorem 4.7 (`IsOneArcFamily`). -/
theorem isOneArcFamily_of_classIII {Q : Finset ℕ} (h : IsOneArcClassIII Q) :
    IsOneArcFamily Q := by
  rcases h with ⟨hQ, hpos, r, l, hq, hlr, hrl, hl_mem, hr1_mem, hsub⟩
  have hcard2 : 2 ≤ (allowedDiffList Q).length := by
    rw [length_allowedDiffList]
    have := card_le_card (show ({l, r + 1} : Finset ℕ) ⊆ allowedDiffs Q from fun x hx ↦
      (mem_insert.mp hx).elim (fun h1 ↦ h1 ▸ hl_mem) (fun h2 ↦ (mem_singleton.mp h2) ▸ hr1_mem))
    rwa [card_pair (by omega)] at this
  have hlast : (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega) = r + 1 := by
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr hr1_mem) with ⟨k, hk, hkeq⟩
    have hle : (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega) ≤ r + 1 :=
      (mem_Icc.mp (hsub (mem_allowedDiffList.mp (List.getElem_mem (by omega))))).2
    by_cases hk_eq : k = (allowedDiffList Q).length - 1
    · subst hk_eq; exact hkeq
    · have := allowedDiffList_strictMono hk (by omega : (allowedDiffList Q).length - 1 <
        (allowedDiffList Q).length) (by omega); omega
  refine isOneArcFamily_of_parts hQ hpos hcard2 (fun i d hd ↦ ?_) (Or.inl (by rw [hlast]; omega))
  by_cases hdQ : d ∈ Q; · exact Or.inl hdQ
  right; rw [mem_Icc, hq] at hd
  have hi_lt : i.1 < (allowedDiffList Q).length := by have := i.2; omega
  have := mem_Icc.mp (hsub (mem_allowedDiffs.mpr ⟨hd.1, by omega, hdQ⟩))
  have hpi_lt : (allowedDiffList Q)[i.1] < r + 1 :=
    hlast ▸ allowedDiffList_strictMono hi_lt (by omega) (by have := i.2; omega)
  have := (mem_Icc.mp (hsub (mem_allowedDiffList.mp (List.getElem_mem hi_lt)))).1
  by_contra hnot
  have := mem_Icc.mp (hsub (mem_allowedDiffs.mpr ⟨by omega, by omega, hnot⟩)); omega

/-- Every set in Class `(iv)` satisfies Theorem 4.7 (`IsOneArcFamily`). -/
theorem isOneArcFamily_of_classIV {Q : Finset ℕ} (h : IsOneArcClassIV Q) : IsOneArcFamily Q := by
  rcases h with ⟨a, q, ha3, hq_cases, rfl⟩
  set Q₀ := (Finset.Icc 1 a).image (2 * ·) ∪ Finset.Icc (2 * a) q
  have hq_mem : q ∈ Q₀ := mem_union.mpr (Or.inr (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hpos : ∀ x ∈ Q₀, 1 ≤ x := fun x hx ↦ (mem_union.mp hx).elim
    (fun h1 ↦ by rcases mem_image.mp h1 with ⟨m, hm, rfl⟩; have := (mem_Icc.mp hm).1; omega)
    fun h2 ↦ le_trans (by omega) (mem_Icc.mp h2).1
  have hmax : maxSep Q₀ = q := le_antisymm (Finset.sup_le fun x hx ↦ (mem_union.mp hx).elim
    (fun h1 ↦ by
      rcases mem_image.mp h1 with ⟨m, hm, rfl⟩; have := (mem_Icc.mp hm).2; rw [id_eq]; omega)
    fun h2 ↦ (mem_Icc.mp h2).2) (le_maxSep_of_mem hq_mem)
  have had : allowedDiffs Q₀ = (Finset.range a).image (fun j ↦ 2 * j + 1) := by
    ext d; simp only [Q₀, mem_allowedDiffs, hmax, mem_union, mem_image, mem_Icc, mem_range]
    constructor
    · rintro ⟨hd1, hdq, hnot⟩; push Not at hnot
      have : d < 2 * a := by by_contra hge; exact absurd (hnot.2 (by omega)) (by omega)
      have : d % 2 = 1 := by by_contra hev; exact hnot.1 (d / 2) ⟨by omega, by omega⟩ (by omega)
      exact ⟨d / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega, fun hor ↦ by
        rcases hor with ⟨m, _, hm⟩ | ⟨hm1, _⟩ <;> omega⟩
  have hlist : allowedDiffList Q₀ = (List.range a).map (fun j ↦ 2 * j + 1) :=
    allowedDiffList_eq_of_toFinset_of_sorted
      (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ by omega))
      (by rw [had]; ext x; simp)
  have hlen : (allowedDiffList Q₀).length = a := by rw [hlist, List.length_map, List.length_range]
  have hget : ∀ i (hi : i < (allowedDiffList Q₀).length),
      (allowedDiffList Q₀)[i]'hi = 2 * i + 1 := fun i hi ↦ by
    have : i < a := by omega
    simp [hlist]
  refine isOneArcFamily_of_parts ⟨q, hq_mem⟩ hpos (by omega) (fun i d hd ↦ ?_) ?_
  · rw [mem_Icc, hmax] at hd; rw [hget i.1 (by have := i.2; omega)]
    by_cases hdQ : d ∈ Q₀; · exact Or.inl hdQ
    right; have hd_ad := mem_allowedDiffs.mpr ⟨hd.1, by rw [hmax]; exact hd.2, hdQ⟩
    rw [had, mem_image] at hd_ad; rcases hd_ad with ⟨j, hj, rfl⟩
    rw [mem_range] at hj; have : i.1 ≤ a - 2 := by have := i.2; omega
    dsimp only [Q₀]; simp only [mem_union, mem_image, mem_Icc]
    by_cases hsum : i.1 + j + 1 ≤ a
    · exact Or.inl ⟨i.1 + j + 1, ⟨by omega, hsum⟩, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rw [hmax, hget _ (by omega), hget _ (by omega), hlen]; rcases hq_cases with h1 | h2 <;> omega

/-- Every concrete `q ≤ 7` example for Class `(i)` in `Comb_01.tex:772-774`. -/
theorem oneArc_classI_examples_le_seven :
    ∀ Q ∈ ({ {2, 4}, {2, 3, 5}, {2, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6},
      {2, 3, 4, 5, 7}, {2, 3, 4, 6, 7}, {2, 3, 5, 6, 7} } : Finset (Finset ℕ)),
      IsOneArcClassI Q ∧ IsOneArcFamily Q := fun Q hQ ↦
  (fun h1 ↦ ⟨h1, isOneArcFamily_of_classI h1⟩) <| by
    simp only [mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨1, 4, by decide⟩ | exact ⟨1, 5, by decide⟩ | exact ⟨2, 5, by decide⟩
      | exact ⟨1, 6, by decide⟩ | exact ⟨2, 6, by decide⟩ | exact ⟨1, 7, by decide⟩
      | exact ⟨2, 7, by decide⟩ | exact ⟨3, 7, by decide⟩

/-- Every concrete `q ≤ 8` example for Class `(ii)` in `Comb_01.tex:776-778`. -/
theorem oneArc_classII_examples_le_eight :
    ∀ Q ∈ ({ {1, 3, 4, 6, 7}, {1, 2, 4, 6, 7, 8}, {1, 3, 4, 5, 7, 8},
      {1, 3, 4, 6, 7, 8} } : Finset (Finset ℕ)), IsOneArcClassII Q ∧ IsOneArcFamily Q :=
  fun Q hQ ↦ (fun h2 ↦ ⟨h2, isOneArcFamily_of_classII h2⟩) <| by
    simp only [mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl <;> first
      | exact ⟨2, 2, 7, by decide⟩ | exact ⟨3, 3, 8, by decide⟩
      | exact ⟨2, 2, 8, by decide⟩ | exact ⟨3, 2, 8, by decide⟩

/-- Every concrete `q ≤ 9` example for Class `(iii)` in `Comb_01.tex:779-781`. -/
theorem oneArc_classIII_examples_le_nine :
    ∀ Q ∈ ({ {1, 4, 5}, {1, 2, 5, 6, 7}, {1, 2, 6, 7, 8, 9},
      {1, 2, 3, 6, 7, 8, 9}, {1, 2, 4, 6, 7, 8, 9} } : Finset (Finset ℕ)),
      IsOneArcClassIII Q ∧ IsOneArcFamily Q := fun Q hQ ↦
  (fun h3 ↦ ⟨h3, isOneArcFamily_of_classIII h3⟩) <| by
    simp only [mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide, 2, 2, by decide⟩
      | exact ⟨by decide, by decide, 3, 3, by decide⟩
      | exact ⟨by decide, by decide, 4, 3, by decide⟩
      | exact ⟨by decide, by decide, 4, 4, by decide⟩

/-- Every concrete `q ≤ 9` example for Class `(iv)` in `Comb_01.tex:782-783`. -/
theorem oneArc_classIV_examples_le_nine :
    ∀ Q ∈ ({ {2, 4, 6, 7, 8}, {2, 4, 6, 7, 8, 9} } : Finset (Finset ℕ)),
      IsOneArcClassIV Q ∧ IsOneArcFamily Q := fun Q hQ ↦
  (fun h4 ↦ ⟨h4, isOneArcFamily_of_classIV h4⟩) <| by
    simp only [mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl <;> [exact ⟨3, 8, by decide, .inl rfl, by decide⟩;
      exact ⟨3, 9, by decide, .inr rfl, by decide⟩]

private abbrev smallClassPred (q r : ℕ) (B : Finset ℕ) : Prop :=
  (B = {1} ∧ max (2 * r + 1) 4 ≤ q) ∨
    (∃ l ∈ Finset.Icc 2 r, B = {l} ∧ 2 * l ≠ q - r) ∨
    (q = 2 * r + 1 ∧ ∃ l ∈ Finset.Icc 2 r, r + 2 ≤ 2 * l ∧ l ∈ B ∧ B ⊆ Finset.Icc l r) ∨
    (3 ≤ r ∧ ((q = 2 * r + 2 ∧ r % 2 = 1 ∧
        B = (Finset.range ((r + 1) / 2)).image (fun j ↦ 2 * j + 1)) ∨
      (q = 2 * r + 1 ∧ r % 2 = 0 ∧ 4 ≤ r ∧
        B = (Finset.range (r / 2)).image (fun j ↦ 2 * j + 1))))

private abbrev smallOneArcCond (r lo : ℕ) : Prop :=
  ∀ q ∈ Finset.Icc lo 9, ∀ B ∈ (Finset.Icc 1 r).powerset, B.Nonempty →
    (∀ b ∈ B, ∀ d ∈ Finset.Icc 1 q, d ∈ ((Finset.Icc 1 q).erase (q - r) \ B) ∨
      b + d ∈ ((Finset.Icc 1 q).erase (q - r) \ B)) → smallClassPred q r B

private lemma smallOneArc_r1 : smallOneArcCond 1 3 := by decide
private lemma smallOneArc_r2 : smallOneArcCond 2 5 := by decide
private lemma smallOneArc_r3 : smallOneArcCond 3 7 := by decide
private lemma smallOneArc_r4 : smallOneArcCond 4 9 := by decide

private lemma classIV_of_small {Q : Finset ℕ} {q r a : ℕ} (ha3 : 3 ≤ a)
    (hq_case : q = 4 * a - 4 ∨ q = 4 * a - 3) (hr_eq : r + (2 * a - 1) = q)
    (hQ_eq : Q = (Finset.Icc 1 q).erase (q - r) \
      (Finset.range (a - 1)).image (fun j ↦ 2 * j + 1)) : IsOneArcClassIV Q := by
  refine ⟨a, q, ha3, hq_case, ?_⟩; rw [hQ_eq]; ext x
  simp only [mem_sdiff, mem_erase, mem_Icc, mem_image, mem_range, mem_union]
  refine ⟨fun ⟨⟨_, hx1, hx2⟩, hnot⟩ ↦ ?_, fun hx ↦ hx.elim
    (fun ⟨m, hm, hmx⟩ ↦ ⟨⟨by omega, by omega, by omega⟩, fun ⟨j, _, hj⟩ ↦ by omega⟩)
    fun ⟨hx1, hx2⟩ ↦ ⟨⟨by omega, by omega, hx2⟩, fun ⟨j, hj, hjeq⟩ ↦ by omega⟩⟩
  push Not at hnot
  have hx_ne1 : x ≠ 1 := fun h1 ↦ by subst h1; exact hnot 0 (by omega) (by omega)
  by_cases hx_lt : x < 2 * a
  · left; exact ⟨x / 2, ⟨by omega, by omega⟩, by
      by_contra hodd; exact hnot (x / 2) (by omega) (by omega)⟩
  · exact Or.inr ⟨by omega, hx2⟩

private lemma class_of_smallClassPred {Q B : Finset ℕ} {q r : ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hr1 : 1 ≤ r) (hq_ge : 2 * r + 1 ≤ q) (hq_eq : maxSep Q = q)
    (hB_sub : B ⊆ Finset.Icc 1 r) (hQ_eq : Q = (Finset.Icc 1 q).erase (q - r) \ B)
    (hpred : smallClassPred q r B) :
    IsOneArcClassI Q ∨ IsOneArcClassII Q ∨ IsOneArcClassIII Q ∨ IsOneArcClassIV Q := by
  rcases hpred with ⟨rfl, hmax⟩ | ⟨l, hl, rfl, hne⟩ | ⟨rfl, l, hl, hrl, hlB, hBlr⟩ |
      ⟨hr3, ⟨rfl, _, rfl⟩ | ⟨rfl, _, hr4, rfl⟩⟩
  · refine Or.inl ⟨r, q, hr1, hmax, ?_⟩; rw [hQ_eq]; ext x; simp; omega
  · have hl_icc := mem_Icc.mp hl
    refine .inr (.inl ⟨r, l, q, hl_icc.1, hl_icc.2, hq_ge, hne, ?_⟩)
    rw [hQ_eq]; ext x; simp; omega
  · have hl_icc := mem_Icc.mp hl
    have had : allowedDiffs Q = insert (r + 1) B := by
      rw [allowedDiffs_def, hq_eq, hQ_eq]; ext x
      have hxB : ∀ {y}, y ∈ B → 1 ≤ y ∧ y ≤ r := fun hy ↦ mem_Icc.mp (hB_sub hy)
      simp only [mem_sdiff, mem_Icc, mem_erase, mem_insert]
      refine ⟨fun ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_, fun hx ↦ hx.elim
        (fun h ↦ h ▸ ⟨⟨by omega, by omega⟩, fun h' ↦ h'.1.1 (by omega)⟩)
        fun hxB' ↦ have := hxB hxB'; ⟨⟨by omega, by omega⟩, fun ⟨_, h⟩ ↦ h hxB'⟩⟩
      by_cases hx_eq : x = r + 1; · exact Or.inl hx_eq
      right; by_contra hxB'; exact hnot ⟨⟨by omega, hx1, hx2⟩, hxB'⟩
    refine .inr (.inr (.inl ⟨hQ, hpos, r, l, hq_eq, hl_icc.2, hrl,
      had ▸ mem_insert_of_mem hlB, had ▸ mem_insert_self _ _, fun x hx ↦ ?_⟩))
    rw [had] at hx; rcases mem_insert.mp hx with rfl | hxB'
    · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have := mem_Icc.mp (hBlr hxB'); exact mem_Icc.mpr ⟨this.1, by omega⟩
  · exact .inr (.inr (.inr (classIV_of_small (q := 2 * r + 2) (r := r) (a := (r + 3) / 2)
      (by omega) (.inl (by omega)) (by omega)
      (by rw [hQ_eq, show (r + 3) / 2 - 1 = (r + 1) / 2 by omega]))))
  · exact .inr (.inr (.inr (classIV_of_small (q := 2 * r + 1) (r := r) (a := r / 2 + 1)
      (by omega) (.inr (by omega)) (by omega)
      (by rw [hQ_eq, show r / 2 + 1 - 1 = r / 2 by omega]))))

/-- Exhaustiveness for `q ≤ 9` (`Comb_01.tex:784`): every `Q` satisfying `IsOneArcFamily Q` with
`maxSep Q ≤ 9` belongs to one of Classes `(i)–(iv)`. -/
theorem oneArc_classes_exhaustive_le_nine {Q : Finset ℕ} (h : IsOneArcFamily Q)
    (hq9 : maxSep Q ≤ 9) :
    IsOneArcClassI Q ∨ IsOneArcClassII Q ∨ IsOneArcClassIII Q ∨ IsOneArcClassIV Q := by
  have hQ := h.nonempty; have hpos := h.pos
  rcases (isOneArcFamily_iff_shift hQ hpos).mp h with ⟨ha, hshift, hcond⟩
  obtain ⟨q, hq_def⟩ : ∃ q, maxSep Q = q := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, (combOfSet Q hQ hpos).lastTooth = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr_def ▸ (combOfSet Q hQ hpos).lastTooth_pos
  have hqr : 2 * r + 1 ≤ q := by rw [← hq_def, ← hr_def]; rcases hcond with h1 | ⟨h1, _⟩ <;> omega
  have hr4 : r ≤ 4 := by omega
  have hlast : (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by omega) = q - r := by
    have h1 := lastTooth_eq_maxSep_sub_getElem_last hQ hpos (by omega)
    have h2 := (allowedDiff_mem_of_idx (Q := Q) (i := (allowedDiffList Q).length - 1)
      (by omega)).2.1
    rw [hq_def] at h2; rw [hq_def, hr_def] at h1; omega
  let B := (allowedDiffs Q).erase (q - r)
  have hB_idx : ∀ {b}, b ∈ B → ∃ k, ∃ (_ : k < (allowedDiffList Q).length - 1),
      (allowedDiffList Q)[k]'(by omega) = b := fun {b} hb ↦ by
    rcases mem_erase.mp hb with ⟨hbne, hbad⟩
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr hbad) with ⟨k, hk, rfl⟩
    exact ⟨k, by by_contra hge; exact hbne (by rw [← hlast]; congr 1; omega), rfl⟩
  have hB_ne : B.Nonempty := ⟨(allowedDiffList Q)[0], mem_erase.mpr ⟨by
    rw [← hlast]; exact (allowedDiffList_strictMono (by omega) (by omega) (by omega)).ne,
    mem_allowedDiffList.mp (List.getElem_mem (by omega))⟩⟩
  have hB_sub : B ⊆ Finset.Icc 1 r := fun b hb ↦ by
    rcases hB_idx hb with ⟨k, hk_lt, rfl⟩
    have hb1 := (allowedDiff_mem_of_idx (by omega : k < (allowedDiffList Q).length)).1
    have hle_pen : (allowedDiffList Q)[k] ≤
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) :=
      (eq_or_lt_of_le (by omega : k ≤ (allowedDiffList Q).length - 2)).elim
        (fun he ↦ by subst he; rfl) fun hl ↦
          (allowedDiffList_strictMono (by omega) (by omega) hl).le
    rcases hcond with _ | ⟨_, _, hpen⟩
    · have := allowedDiffList_strictMono (by omega)
        (by omega : (allowedDiffList Q).length - 1 < (allowedDiffList Q).length) hk_lt
      rw [hlast] at this; exact mem_Icc.mpr ⟨hb1, by omega⟩
    · exact mem_Icc.mpr ⟨hb1, hle_pen.trans (hr_def ▸ hpen)⟩
  have hQ_eq : Q = (Finset.Icc 1 q).erase (q - r) \ B := by
    have hmem : q - r ∉ Q := hlast ▸ (allowedDiff_mem_of_idx (Q := Q)
      (i := (allowedDiffList Q).length - 1) (by omega)).2.2
    ext x; simp only [B, mem_sdiff, mem_erase, mem_Icc, mem_allowedDiffs]
    refine ⟨fun hx ↦ ⟨⟨fun h0 ↦ hmem (h0 ▸ hx), hpos x hx, hq_def ▸ le_maxSep_of_mem hx⟩,
        fun ⟨_, _, _, hn⟩ ↦ hn hx⟩,
      fun ⟨⟨hne, hx1, hx2⟩, hnot⟩ ↦ by by_contra hxQ; exact hnot ⟨hne, hx1, hq_def ▸ hx2, hxQ⟩⟩
  have hshift_B : ∀ b ∈ B, ∀ d ∈ Finset.Icc 1 q, d ∈ ((Finset.Icc 1 q).erase (q - r) \ B) ∨
      b + d ∈ ((Finset.Icc 1 q).erase (q - r) \ B) := fun b hb d hd ↦ by
    rcases hB_idx hb with ⟨k, hk_lt, rfl⟩; rw [← hQ_eq]; exact hshift ⟨k, hk_lt⟩ d (hq_def ▸ hd)
  have hm : q ∈ Finset.Icc (2 * r + 1) 9 := mem_Icc.mpr ⟨by omega, hq_def ▸ hq9⟩
  have hp : B ∈ (Finset.Icc 1 r).powerset := mem_powerset.mpr hB_sub
  have hpred : smallClassPred q r B := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl <;>
      first | exact smallOneArc_r1 q hm B hp hB_ne hshift_B
            | exact smallOneArc_r2 q hm B hp hB_ne hshift_B
            | exact smallOneArc_r3 q hm B hp hB_ne hshift_B
            | exact smallOneArc_r4 q hm B hp hB_ne hshift_B
  exact class_of_smallClassPred hQ hpos hr1 hqr hq_def hB_sub hQ_eq hpred

/-- Remark (`Comb_01.tex:786-788`): when `a = 1` (`allowedDiffList Q = [q - r]`) and
`2 * r + 1 ≤ q`, `Q` is well-based (`IsWellBased Q`), and the sum-omitted Theorem 4.7 recurrences
for both `tilingKCount` and `tilingCount` hold and coincide term-by-term with Theorem 4.4
(`T:wb`). -/
theorem minOneArc_a_eq_one_coincides_with_wellBased {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : (allowedDiffList Q).length = 1)
    (hqr : 2 * (combOfSet Q hQ hpos).lastTooth + 1 ≤ maxSep Q) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let r := C.lastTooth
    allowedDiffList Q = [q - r] ∧ IsWellBased Q ∧
      (∀ n k : ℤ, ((if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
          (if n = (q : ℤ) - r ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
          tilingKCount C (n - q + r) (k - 1) - tilingKCount C (n - q + r - 1) (k - 1) +
          tilingKCount C (n - q - 1) (k - 1)) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
          tilingKCount C (n - 1) k + tilingKCount C (n - q - 1) (k - 1) +
          ((allowedDiffList Q).map fun p : ℕ ↦ (tilingKCount C (n - p) (k - 1) : ℤ) -
            tilingKCount C (n - p - 1) (k - 1) - if n = p ∧ k = 1 then 1 else 0).sum ∧
        (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
          (if n = (q : ℤ) - r ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
          tilingKCount C (n - q + r) (k - 1) - tilingKCount C (n - q + r - 1) (k - 1) +
          tilingKCount C (n - q - 1) (k - 1)) ∧
      (∀ n : ℤ, ((if n = 0 then (1 : ℤ) else 0) - (if n = (q : ℤ) - r then 1 else 0) +
          tilingCount C (n - 1) + tilingCount C (n - q + r) - tilingCount C (n - q + r - 1) +
          tilingCount C (n - q - 1)) = (if n = 0 then (1 : ℤ) else 0) +
          tilingCount C (n - 1) + tilingCount C (n - q - 1) +
          ((allowedDiffList Q).map fun p : ℕ ↦ (tilingCount C (n - p) : ℤ) -
            tilingCount C (n - p - 1) - if n = p then 1 else 0).sum ∧
        (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
          (if n = (q : ℤ) - r then 1 else 0) + tilingCount C (n - 1) +
          tilingCount C (n - q + r) - tilingCount C (n - q + r - 1) +
          tilingCount C (n - q - 1)) := by
  intro q C r; have hr_def : r = (combOfSet Q hQ hpos).lastTooth := rfl
  have hne := allowedDiffList_ne_nil_of_pos (Q := Q) (by omega)
  rcases List.length_eq_one_iff.mp ha with ⟨p₁, hp₁⟩
  have hp₁_eq : p₁ = q - r := by
    simpa [hp₁] using getLast_allowedDiffList_eq_maxSep_sub_lastTooth hQ hpos hne
  have hlist : allowedDiffList Q = [q - r] := hp₁_eq ▸ hp₁
  have hwb : IsWellBased Q := isWellBased_iff.mpr ⟨hQ, hpos, fun x hx y hy hxy ↦ by
    have hx1 : x = q - r := by simpa [hlist] using mem_allowedDiffList.mpr hx
    have hy1 : y = q - r := by simpa [hlist] using mem_allowedDiffList.mpr hy
    have := le_maxSep_of_mem hxy; rw [← hr_def] at hqr; omega⟩
  have hqr_z : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by
    have := hr_def ▸ lastTooth_le_maxSep hQ hpos (by omega); omega
  refine ⟨hlist, hwb, fun n k ↦ ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩ <;>
    (try rw [wellBased_tilingKCount_eq hwb n k]) <;> (try rw [wellBased_tilingCount_eq hwb n]) <;>
    rw [hlist] <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hqr_z, show n - ((q : ℤ) - r) = n - q + r by ring] <;> ring

end ClassesAndExamples

end Papers.arxiv_2210_08167
