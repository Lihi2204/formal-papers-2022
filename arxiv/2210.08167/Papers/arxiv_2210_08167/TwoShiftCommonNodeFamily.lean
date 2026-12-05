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

public import Papers.arxiv_2210_08167.OneArcFamily

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two-Shift Common-Node Family and Theorem 4.9 (`arXiv:2210.08167`)

Formalizes the common-node digraph structure at $\sigma_1$ (`sigmaState Q hQ hpos ⟨0, _⟩`),
explicit bijections for outer cycles, common circuits, and inner cycles, the repaired Theorem 4.9
(`T:p2`, with $q + 1$ and $q + l + 1$ in place of $2l + 1$ and $3l + 1$) for both `tilingKCount`
and `tilingCount`, the case `(i)` specialization $q = 2l$, and all 16 concrete $q \le 8$ instances.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 825–852 (Theorem 4.9 `T:p2`, proof, and $q \le 8$ examples):
  `IsP2Family`, `isCommonNode_sigmaState_zero_of_p2`, `p2OuterEquiv`, `p2CommonEquiv`,
  `p2InnerEquiv`, `theorem_p2_tilingKCount_eq`, `theorem_p2_tilingCount_eq`,
  `IsP2Family.tilingKCount_eq`, `IsP2Family.tilingCount_eq`, `theorem_p2_case_i_tilingKCount_eq`,
  `theorem_p2_case_i_tilingCount_eq`, `theorem_p2_examples_le_eight`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### The `IsP2Family` Predicate and Parameter Extraction -/

section P2Predicate

private lemma allowedDiff_mem_of_idx {Q : Finset ℕ} {i : ℕ}
    (hi : i < (allowedDiffList Q).length) :
    1 ≤ (allowedDiffList Q)[i] ∧ (allowedDiffList Q)[i] ≤ maxSep Q ∧
      (allowedDiffList Q)[i] ∉ Q :=
  mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem hi))

private lemma allowedDiffList_strictMono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i < j) :
    (allowedDiffList Q)[i] < (allowedDiffList Q)[j] :=
  List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q) i j hi hj hij

/-- Predicate characterizing sets `Q` satisfying the hypotheses of Theorem 4.9 (`T:p2`): `Q` is
nonempty and positive, `allowedDiffList Q` is nonempty with first element `l` and last element
`maxSep Q - r` for some `r < l`, and either `(i)` `maxSep Q = 2 * l`, or `(ii)`
`(allowedDiffList Q).length = 2`, `2 * l ≤ maxSep Q`, and `maxSep Q ≠ 2 * l + r`. -/
def IsP2Family (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
    ∃ hne : allowedDiffList Q ≠ [], ∃ l r : ℕ,
      (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = maxSep Q - r ∧
      r < l ∧ (maxSep Q = 2 * l ∨
        ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r))

/-- Definitional unfolding of `IsP2Family`. -/
theorem isP2Family_def (Q : Finset ℕ) : IsP2Family Q =
    (Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∃ hne : allowedDiffList Q ≠ [], ∃ l r : ℕ,
      (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = maxSep Q - r ∧ r < l ∧
      (maxSep Q = 2 * l ∨ ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧
        maxSep Q ≠ 2 * l + r))) := by rfl

/-- Equivalence characterization of `IsP2Family`. -/
theorem isP2Family_iff {Q : Finset ℕ} : IsP2Family Q ↔
    Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ∃ hne : allowedDiffList Q ≠ [], ∃ l r : ℕ,
      (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = maxSep Q - r ∧ r < l ∧
      (maxSep Q = 2 * l ∨ ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧
        maxSep Q ≠ 2 * l + r)) := by rfl

/-- Nonemptiness extracted from `IsP2Family Q`. -/
theorem IsP2Family.nonempty {Q : Finset ℕ} (h : IsP2Family Q) : Q.Nonempty := h.1
/-- Positivity of elements extracted from `IsP2Family Q`. -/
theorem IsP2Family.pos {Q : Finset ℕ} (h : IsP2Family Q) : ∀ x ∈ Q, 1 ≤ x := h.2.1
/-- Nonemptiness of `allowedDiffList Q` extracted from `IsP2Family Q`. -/
theorem IsP2Family.allowedDiffList_ne_nil {Q : Finset ℕ} (h : IsP2Family Q) :
    allowedDiffList Q ≠ [] := h.2.2.1

/-- Automatic bound `2 ≤ (allowedDiffList Q).length` under the hypotheses of Theorem 4.9. -/
theorem two_le_length_allowedDiffList_of_p2 {Q : Finset ℕ} (hne : allowedDiffList Q ≠ [])
    {l r : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
    (hcond : maxSep Q = 2 * l ∨
      ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r)) :
    2 ≤ (allowedDiffList Q).length := by
  have ha := List.length_pos_of_ne_nil hne
  rcases hcond with hq | ⟨ha2, -⟩
  · by_contra hlt
    rcases List.length_eq_one_iff.mp (show (allowedDiffList Q).length = 1 by omega) with ⟨x, hx⟩
    have hx1 : x = l := by simpa [hx] using hp1
    have hx2 : x = maxSep Q - r := by simpa [hx] using hpa
    omega
  · omega

/-- Under `IsP2Family Q`, there are at least two allowed differences. -/
theorem IsP2Family.two_le_length_allowedDiffList {Q : Finset ℕ} (h : IsP2Family Q) :
    2 ≤ (allowedDiffList Q).length :=
  have ⟨_, _, hne, _, _, hp1, hpa, hlr, hcond⟩ := h
  two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond

/-- Automatic identification `r = (combOfSet Q hQ hpos).lastTooth` under Theorem 4.9. -/
theorem lastTooth_combOfSet_of_p2 {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hne : allowedDiffList Q ≠ []) {r : ℕ} (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) :
    (combOfSet Q hQ hpos).lastTooth = r := by
  have h1 := (allowedDiff_mem_of_idx (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).1
  rw [← List.getLast_eq_getElem hne, hpa] at h1
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne, hpa]; omega

/-- The leftmost tooth width of `combOfSet Q hQ hpos` equals `(allowedDiffList Q).head _`. -/
theorem IsP2Family.firstTooth_eq_head {Q : Finset ℕ} (h : IsP2Family Q) :
    (combOfSet Q h.nonempty h.pos).firstTooth =
      (allowedDiffList Q).head h.allowedDiffList_ne_nil :=
  firstTooth_combOfSet_eq_head_allowedDiffList h.nonempty h.pos h.allowedDiffList_ne_nil

/-- Under `IsP2Family Q`, the rightmost tooth is strictly narrower than the leftmost tooth. -/
theorem IsP2Family.lastTooth_lt_firstTooth {Q : Finset ℕ} (h : IsP2Family Q) :
    (combOfSet Q h.nonempty h.pos).lastTooth < (combOfSet Q h.nonempty h.pos).firstTooth := by
  have ⟨hne, _, _, hp1, hpa, hlr, _⟩ := h.2.2
  rw [firstTooth_combOfSet_eq_head_allowedDiffList h.nonempty h.pos hne, hp1,
    lastTooth_combOfSet_of_p2 h.nonempty h.pos hne hpa]
  exact hlr

end P2Predicate

/-! ### Digraph Transitions and Common Node $\sigma_1$ -/

section P2Digraph

private lemma mem_combOfSet_cells_iff {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    {x : ℕ} : x ∈ (combOfSet Q hQ hpos).cells ↔
      x = 0 ∨ (1 ≤ x ∧ x ≤ maxSep Q ∧ x ∉ allowedDiffs Q) := by
  rw [cells_combOfSet, mem_combCells, mem_allowedDiffs]
  exact or_congr_right ⟨fun h ↦ ⟨hpos x h, le_maxSep_of_mem h, fun hm ↦ hm.2.2 h⟩,
    fun ⟨h1, h2, hn⟩ ↦ by by_contra hq; exact hn ⟨h1, h2, hq⟩⟩

private lemma mem_tileCells_comb_one {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    {z : ℕ} : z ∈ tileCells (combOfSet Q hQ hpos) (1, .comb) ↔
      1 ≤ z ∧ z - 1 ∈ (combOfSet Q hQ hpos).cells := by
  rw [tileCells_comb, mem_image]
  exact ⟨fun ⟨c, hc, hcz⟩ ↦ ⟨by omega, by rwa [show z - 1 = c by omega]⟩,
    fun ⟨_, hz⟩ ↦ ⟨z - 1, hz, by omega⟩⟩

private lemma Icc_one_head_subset_tileCells {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 0 < (allowedDiffList Q).length) :
    Finset.Icc 1 (allowedDiffList Q)[0] ⊆ tileCells (combOfSet Q hQ hpos) (1, .comb) := by
  intro z hz; rw [Finset.mem_Icc] at hz
  have hp0 := (allowedDiff_mem_of_idx ha).2.1
  rw [mem_tileCells_comb_one hQ hpos, mem_combOfSet_cells_iff hQ hpos]
  refine ⟨hz.1, if hz1 : z = 1 then .inl (by omega) else .inr ⟨by omega, by omega, fun hm ↦ ?_⟩⟩
  rcases List.getElem_of_mem (mem_allowedDiffList.mpr hm) with ⟨k, hk, _⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · omega
  · exact absurd (allowedDiffList_strictMono ha hk hk0) (by omega)

private lemma stateCovered_sigmaState_zero {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : 0 < (allowedDiffList Q).length) :
    stateCovered (maxSep Q + 1) (sigmaState Q hQ hpos ⟨0, ha⟩) =
      tileCells (combOfSet Q hQ hpos) (1, .comb) := by
  have hcov := (stateCovered_nextState (combOfSet Q hQ hpos) (M := 0) (s := .zero)
    (by simp) (by simp) .comb).2.2
  rwa [MetatileState.length_zero, Nat.sub_zero, zero_add, stepLength_zero_comb, length_combOfSet,
    nextState_zero_comb_eq_sigmaState hQ hpos ha, stateCovered_zero, Icc_eq_empty_of_lt one_pos,
    empty_union] at hcov

private lemma p2_two_mul_first_mem_cells {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l r : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r)
    (hcond : maxSep Q = 2 * l ∨
      ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r)) :
    2 * l ∈ (combOfSet Q hQ hpos).cells := by
  have ha := List.length_pos_of_ne_nil hne
  have hp0 : (allowedDiffList Q)[0] = l := by rwa [← List.head_eq_getElem_zero hne]
  have hl1 := (allowedDiff_mem_of_idx ha).1
  rw [cells_combOfSet, mem_combCells]; right
  rcases hcond with hq | ⟨ha2, h2l_le, hne2⟩
  · rw [← hq]; exact maxSep_mem hQ
  · by_contra hnot
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
      ⟨by omega, h2l_le, hnot⟩)) with ⟨k, hk, hkeq⟩
    have hlast : (allowedDiffList Q)[1]'(by omega) = maxSep Q - r := by
      rw [← hpa, List.getLast_eq_getElem hne]; congr 1; omega
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> omega

private lemma p2_head_lt_sum {Q : Finset ℕ} (hne : allowedDiffList Q ≠ []) {l r : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
    (hcond : maxSep Q = 2 * l ∨
      ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r)) :
    maxSep Q + 1 - l ≤ (allowedDiffList Q)[1]'(by
      have := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond; omega) ∧
      ∀ i : Fin (allowedDiffList Q).length, 1 ≤ i.1 →
        maxSep Q < l + (allowedDiffList Q)[i.1] := by
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  have hp0 : (allowedDiffList Q)[0] = l := by rwa [← List.head_eq_getElem_zero hne]
  rcases hcond with hq | ⟨hlen2, -, -⟩
  · have := allowedDiffList_strictMono (Q := Q) (i := 0) (j := 1) (by omega) (by omega)
      Nat.zero_lt_one
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have := allowedDiffList_strictMono (Q := Q) (i := 0) (j := i.1) (by omega) i.2 (by omega)
    omega
  · have hp1' : (allowedDiffList Q)[1]'(by omega) = maxSep Q - r := by
      rw [← hpa, List.getLast_eq_getElem hne]; congr 1; omega
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have hieq : i.1 = 1 := by omega
    simp only [hieq, hp1']; omega

section P2DigraphParams

variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ [])
  {l r : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
  (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
  (hcond : maxSep Q = 2 * l ∨
    ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r))

include hQ hpos hne l r hp1 hpa hlr hcond

/-- Under the hypotheses of Theorem 4.9, stepping by `.comb` from `σ_0` (`sigmaState 0`) transitions
to `σ_1` (`sigmaState 1`). -/
theorem nextState_sigmaState_zero_comb_of_p2 :
    have ha2 : 2 ≤ (allowedDiffList Q).length :=
      two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, by omega⟩) .comb =
      sigmaState Q hQ hpos ⟨1, ha2⟩ := by
  intro ha2
  have hp0 : (allowedDiffList Q)[0] = l := by rwa [← List.head_eq_getElem_zero hne]
  have hp1_mem := allowedDiff_mem_of_idx (by omega : 1 < (allowedDiffList Q).length)
  have h2l_cells := p2_two_mul_first_mem_cells hQ hpos hne hp1 hpa hcond
  have h2l_le : 2 * l ≤ maxSep Q := by rcases hcond with hq | ⟨-, hle, -⟩ <;> omega
  have hsub_le := (p2_head_lt_sum hne hp1 hpa hlr hcond).1
  have hl_le : l ≤ maxSep Q := by rw [← hp0]; exact (allowedDiff_mem_of_idx (by omega)).2.1
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos _) .comb
    (by have := hp1_mem.2.1; simp [hp0]; omega) ?_
  rw [length_sigmaState, stepLength_sigmaState_comb,
    show maxSep Q + 1 - (allowedDiffList Q)[0] + (allowedDiffList Q)[0] = maxSep Q + 1 by omega]
  ext z
  rw [mem_stateCovered_sigmaState hQ hpos ⟨1, ha2⟩, mem_union,
    mem_stateCovered_sigmaState_self hQ hpos ⟨0, by omega⟩, mem_tileCells_comb_one hQ hpos]
  dsimp only; rw [hp0]; set p₁ := (allowedDiffList Q)[1]
  rw [show maxSep Q + 1 - (maxSep Q + 1 - p₁) = p₁ by omega,
    show maxSep Q + 1 + 1 - (maxSep Q + 1 - p₁) = p₁ + 1 by omega]
  by_cases hzc : z - 1 ∈ (combOfSet Q hQ hpos).cells
  · have hlt := (combOfSet Q hQ hpos).lt_length_of_mem_cells hzc; rw [length_combOfSet] at hlt
    refine ⟨fun ⟨hz1, _⟩ ↦ .inr ⟨hz1, hzc⟩, fun h ↦ ⟨h.elim (·.1) (·.1), by omega, ?_⟩⟩
    by_cases hzp : z ≤ p₁; · exact .inl hzp
    · rw [show p₁ + (z - (p₁ + 1)) = z - 1 by omega]; exact .inr hzc
  · have hzl : 1 ≤ z → z ≤ p₁ → z - 1 = l := fun hz1 hzp ↦ by
      have hz_ne1 : z ≠ 1 := fun h1 ↦ hzc (by simp [h1])
      have hzd : z - 1 ∈ allowedDiffs Q := mem_allowedDiffs.mpr ⟨by omega, by omega, fun hzQ ↦
        hzc (by rw [cells_combOfSet, mem_combCells]; exact .inr hzQ)⟩
      rcases List.getElem_of_mem (mem_allowedDiffList.mpr hzd) with ⟨k, hk, hkeq⟩
      have hk0 : k = 0 := by
        by_contra hk_ne
        rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hk_ne) with hk1 | hk1
        · have : (allowedDiffList Q)[k]'hk = p₁ := by congr 1; exact hk1.symm
          omega
        · have := allowedDiffList_strictMono (Q := Q) (i := 1) (j := k) (by omega) hk hk1
          have : (allowedDiffList Q)[1]'(by omega) = p₁ := rfl; omega
      subst hk0; rw [← hkeq, hp0]
    refine ⟨fun ⟨hz1, _, hor⟩ ↦ .inl ⟨hz1, ?_⟩, fun h ↦ ?_⟩
    · rcases hor with hzp | hzc'
      · have := hzl hz1 hzp; exact ⟨by omega, by rwa [show l + (z - 1) = 2 * l by omega]⟩
      · by_cases hzp : z ≤ p₁
        · have := hzl hz1 hzp; exact ⟨by omega, by rwa [show l + (z - 1) = 2 * l by omega]⟩
        · exact absurd (by rwa [show p₁ + (z - (p₁ + 1)) = z - 1 by omega] at hzc') hzc
    · rcases h with ⟨hz1, hzM, -⟩ | ⟨-, hzc'⟩
      · exact ⟨hz1, by omega, .inl (by omega)⟩
      · exact absurd hzc' hzc

/-- Under the hypotheses of Theorem 4.9, stepping by `.comb` from `σ_i` (`1 ≤ i < a`) returns
to `σ_0` (`sigmaState 0`). -/
theorem nextState_sigmaState_comb_of_p2_pos (i : Fin (allowedDiffList Q).length) (hi : 1 ≤ i.1) :
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb =
      sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩ := by
  have ha := List.length_pos_of_ne_nil hne; have hpi := (allowedDiff_mem_of_idx i.2).2.1
  have hp0 : (allowedDiffList Q)[0] = l := by rwa [← List.head_eq_getElem_zero hne]
  have hp₀ := (allowedDiff_mem_of_idx ha).2.1
  have hlt := (p2_head_lt_sum hne hp1 hpa hlr hcond).2 i hi
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos i) .comb (by simp; omega) ?_
  rw [length_sigmaState, stepLength_sigmaState_comb,
    show maxSep Q + 1 - (allowedDiffList Q)[i.1] + (allowedDiffList Q)[i.1] = maxSep Q + 1 by omega,
    stateCovered_sigmaState_zero hQ hpos ha]
  refine (union_eq_right.mpr fun z hz ↦ ?_).symm
  have hz_le := (mem_stateCovered_sigmaState_self hQ hpos i).mp hz
  exact Icc_one_head_subset_tileCells hQ hpos ha (Finset.mem_Icc.mpr ⟨hz_le.1, by rw [hp0]; omega⟩)

/-- Under the hypotheses of Theorem 4.9, `σ_0` (`sigmaState 0`) is a common node of
`combOfSet Q hQ hpos`. -/
theorem isCommonNode_sigmaState_zero_of_p2 :
    IsCommonNode (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩) := by
  have ha := List.length_pos_of_ne_nil hne
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  set σ := sigmaState Q hQ hpos; set S : Finset MetatileState := insert .zero (univ.image σ)
  have hmem : ∀ i, σ i ∈ S := fun i ↦ mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos ha
  have hσ0c := nextState_sigmaState_zero_comb_of_p2 hQ hpos hne hp1 hpa hlr hcond
  refine isCommonNode_of_finset_measure S (mem_insert_self _ _) (reachableFromZero_iff.mpr
    ⟨[.comb], by rw [walkState_cons, walkState_nil, h0c]⟩) (sigmaState_ne_zero _ _ _ _) ?_
    MetatileState.length ?_
  · rintro s hs step; rcases mem_insert.mp hs with rfl | hs_img
    · cases step <;> [rw [nextState_square, MetatileState.stepSquare_zero]; rw [h0c]]
      exacts [mem_insert_self _ _, hmem _]
    · rcases mem_image.mp hs_img with ⟨i, _, rfl⟩; cases step
      · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
        · rw [nextState_sigmaState_square_succ hQ hpos hi]; exact hmem _
        · rw [nextState_sigmaState_square_last hQ hpos (by omega)]; exact mem_insert_self _ _
      · by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, ha⟩ from Fin.ext hi0, hσ0c]; exact hmem _
        · rw [nextState_sigmaState_comb_of_p2_pos hQ hpos hne hp1 hpa hlr hcond i (by omega)]
          exact hmem _
  · rintro s hs hs0 hsv step; rcases mem_insert.mp hs with rfl | hs_img; · exact (hs0 rfl).elim
    rcases mem_image.mp hs_img with ⟨i, _, rfl⟩
    have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ hsv (congrArg σ (Fin.ext h0))
    cases step
    · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
      · have := allowedDiffList_strictMono i.2 hi (Nat.lt_succ_self i.1)
        have := (allowedDiff_mem_of_idx hi).2.1
        exact .inr (.inr (by rw [nextState_sigmaState_square_succ hQ hpos hi,
          length_sigmaState, length_sigmaState]; dsimp; omega))
      · exact .inl (nextState_sigmaState_square_last hQ hpos (by omega))
    · exact .inr (.inl (nextState_sigmaState_comb_of_p2_pos hQ hpos hne hp1 hpa hlr hcond i hi1))

end P2DigraphParams

end P2Digraph

/-! ### Explicit Outer-Cycle, Common-Circuit, and Inner-Cycle Bijections -/

section P2Bijections

private lemma walkTrace_snoc (C : Comb) (v : MetatileState) : ∀ xs a,
    walkTrace C v (xs ++ [a]) = walkTrace C v xs ++ [walkState C v (xs ++ [a])]
  | [], _ => by simp
  | _ :: _, _ => by simp only [List.cons_append, walkTrace_cons, walkState_cons, walkTrace_snoc]

private lemma walkState_take_ne_of_nodup {C : Comb} {s : MetatileState} {p : List TileStep}
    (hnd : (walkTrace C s p).Nodup) (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hne : i ≠ j) : walkState C s (p.take i) ≠ walkState C s (p.take j) := fun heq ↦ by
  have := length_walkTrace C s p
  exact absurd ((List.Nodup.getElem_inj_iff hnd).mp (by
    rw [getElem_walkTrace, getElem_walkTrace]; exact heq :
    (walkTrace C s p)[i]'(by omega) = (walkTrace C s p)[j]'(by omega))) hne

private lemma walk_replicate_square_from {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) :
    ∀ (j k : ℕ) (hkj : k + j < (allowedDiffList Q).length),
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨k, by omega⟩)
        (List.replicate j .square) = sigmaState Q hQ hpos ⟨k + j, hkj⟩ ∧
      walkLengthFrom (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨k, by omega⟩)
        (List.replicate j .square) = 0
  | 0, k, hkj => by simp
  | j + 1, k, hkj => by
    have hk1 : k + 1 < (allowedDiffList Q).length := by omega
    have ih := walk_replicate_square_from hQ hpos j (k + 1) (by omega)
    rw [List.replicate_succ, walkState_cons, walkLengthFrom_cons,
      stepLength_sigmaState_square, zero_add, nextState_sigmaState_square_succ hQ hpos hk1]
    exact ⟨ih.1.trans (congrArg (sigmaState Q hQ hpos) (Fin.ext (by dsimp; omega))), ih.2⟩

private lemma walkTrace_replicate_square_from_props {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {k j : ℕ} (hkj : k + j < (allowedDiffList Q).length) :
    let C := combOfSet Q hQ hpos; let σk := sigmaState Q hQ hpos ⟨k, by omega⟩
    (walkTrace C σk (List.replicate j .square)).Nodup ∧
      ∀ s ∈ walkTrace C σk (List.replicate j .square),
        ∃ m, k ≤ m ∧ m ≤ k + j ∧ ∃ hm : m < (allowedDiffList Q).length,
          s = sigmaState Q hQ hpos ⟨m, hm⟩ := by
  refine ⟨List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun a b ha hb _ heq ↦ ?_),
    fun s hs ↦ ?_⟩
  · rw [length_walkTrace, List.length_replicate] at ha hb
    simp only [getElem_walkTrace, List.take_replicate, Nat.min_eq_left (by omega : a ≤ j),
      Nat.min_eq_left (by omega : b ≤ j), (walk_replicate_square_from hQ hpos a k (by omega)).1,
      (walk_replicate_square_from hQ hpos b k (by omega)).1, sigmaState_inj] at heq
    exact absurd (Fin.mk.inj heq) (by omega)
  · rcases mem_walkTrace_iff.mp hs with ⟨m, hm, rfl⟩; rw [List.length_replicate] at hm
    rw [List.take_replicate, Nat.min_eq_left hm,
      (walk_replicate_square_from hQ hpos m k (by omega)).1]
    exact ⟨k + m, by omega, by omega, by omega, rfl⟩

/-- Explicit bijection identifying the unique outer cycle `[.square]` at `σ_0`. -/
def p2OuterEquiv {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 0 < (allowedDiffList Q).length) :
    {w : List TileStep // IsOuterCycle (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, ha⟩) w} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[.square], isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨List.cons_ne_nil _ _,
    by simp [walkState_cons], by simp⟩, by simp [walkTrace_cons, nextState_square]⟩⟩
  left_inv := fun ⟨steps, hw⟩ ↦ Subtype.ext <| by
    rcases isOuterCycle_iff.mp hw with ⟨hc, hnz⟩
    rcases steps with _ | ⟨_ | _, rest⟩
    · exact (hc.ne_nil rfl).elim
    · rcases rest with _ | ⟨_, _⟩; · rfl
      · simpa [walkTrace_cons, nextState_square,
          List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc.dropLast_nodup
    · exact absurd (mem_walkTrace_iff.mpr
        ⟨1, by simp, by simp [nextState_zero_comb_eq_sigmaState hQ hpos ha]⟩) hnz
  right_inv _ := Subsingleton.elim _ _

/-- Value of `(p2OuterEquiv _).symm i`. -/
@[simp] theorem p2OuterEquiv_symm_apply {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (ha : 0 < (allowedDiffList Q).length) (i : Fin 1) :
    ((p2OuterEquiv hQ hpos ha).symm i).1 = [.square] := by rfl

section P2BijParams

variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ [])
  {l r : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
  (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
  (hcond : maxSep Q = 2 * l ∨
    ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r))

include l r hp1 hpa hlr hcond

private lemma nextState_sigmaState_zero_step (b : TileStep) :
    nextState (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩) b =
      sigmaState Q hQ hpos ⟨1, two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond⟩ := by
  have ha := List.length_pos_of_ne_nil hne
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  cases b with
  | square => exact nextState_sigmaState_square_succ hQ hpos (i := ⟨0, ha⟩) (by dsimp; omega)
  | comb => exact nextState_sigmaState_zero_comb_of_p2 hQ hpos hne hp1 hpa hlr hcond

private lemma walk_sigma0_step_replicate (b : TileStep) {j : ℕ}
    (hj : 1 + j < (allowedDiffList Q).length) :
    let ha := List.length_pos_of_ne_nil hne
    walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (b :: List.replicate j .square) = sigmaState Q hQ hpos ⟨1 + j, hj⟩ ∧
    walkLengthFrom (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (b :: List.replicate j .square) = (if b = .comb then l else 0) ∧
    (walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (b :: List.replicate j .square)).Nodup ∧
    ∀ s ∈ walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (b :: List.replicate j .square), s ≠ .zero := by
  intro ha; have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  have hp0 : (allowedDiffList Q)[0] = l := by rwa [← List.head_eq_getElem_zero hne]
  have hσ0b := nextState_sigmaState_zero_step hQ hpos hne hp1 hpa hlr hcond b
  have hsq := walk_replicate_square_from hQ hpos j 1 hj
  have htr := walkTrace_replicate_square_from_props hQ hpos hj
  refine ⟨by rw [walkState_cons, hσ0b, hsq.1],
    by cases b <;> simp [walkLengthFrom_cons, hσ0b, hsq.2, hp0], ?_, fun s hs ↦ ?_⟩
  · rw [walkTrace_cons, hσ0b, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, htr.1⟩
    rcases htr.2 _ hm with ⟨m, hm1, -, _, heq⟩
    rw [sigmaState_inj, Fin.ext_iff] at heq; dsimp at heq; omega
  · rw [walkTrace_cons, hσ0b, List.mem_cons] at hs; rcases hs with rfl | hm
    · exact sigmaState_ne_zero Q hQ hpos _
    · rcases htr.2 _ hm with ⟨m, -, -, _, rfl⟩; exact sigmaState_ne_zero Q hQ hpos _

private lemma p2_from_sigma_classify (steps : List TileStep)
    (k : Fin (allowedDiffList Q).length) (hk1 : 1 ≤ k.1) (hsne : steps ≠ [])
    (hm : let C := combOfSet Q hQ hpos; let σ := sigmaState Q hQ hpos
      ∀ m, 1 ≤ m → m < steps.length → walkState C (σ k) (steps.take m) ≠ .zero ∧
        walkState C (σ k) (steps.take m) ≠ σ ⟨0, List.length_pos_of_ne_nil hne⟩) :
    let C := combOfSet Q hQ hpos; let σ := sigmaState Q hQ hpos
    (walkState C (σ k) steps = σ ⟨0, List.length_pos_of_ne_nil hne⟩ →
      ∃ j, k.1 + j < (allowedDiffList Q).length ∧ steps = List.replicate j .square ++ [.comb]) ∧
    (walkState C (σ k) steps = .zero →
      steps = List.replicate ((allowedDiffList Q).length - k.1) .square) := by
  have ha := List.length_pos_of_ne_nil hne
  induction steps generalizing k with
  | nil => exact (hsne rfl).elim
  | cons a rest ih => cases a with
    | comb =>
      have hc := nextState_sigmaState_comb_of_p2_pos hQ hpos hne hp1 hpa hlr hcond k hk1
      cases rest <;> [exact ⟨fun _ ↦ ⟨0, k.2, rfl⟩, by simp [hc]⟩;
        exact absurd (by simpa using hc) (hm 1 le_rfl (by simp)).2]
    | square =>
      by_cases hk : k.1 + 1 < (allowedDiffList Q).length
      · have hn := nextState_sigmaState_square_succ hQ hpos hk; cases rest with
        | nil => exact ⟨fun hv ↦ by simp [hn, Fin.ext_iff] at hv, by simp [hn]⟩
        | cons _ _ =>
          have ih' := ih ⟨k.1 + 1, hk⟩ (by dsimp; omega) (List.cons_ne_nil _ _) fun m _ hm2 ↦ by
            rw [← hn, ← walkState_cons]; exact hm (m + 1) (by omega) (by simp at hm2 ⊢; omega)
          exact ⟨fun hv ↦ by
              rw [walkState_cons, hn] at hv; rcases ih'.1 hv with ⟨j', hjk', hj'⟩
              exact ⟨j' + 1, by dsimp at hjk' ⊢; omega, by simp [List.replicate_succ, ← hj']⟩,
            fun h0 ↦ by
              rw [walkState_cons, hn] at h0; rw [show (allowedDiffList Q).length - k.1 =
                (allowedDiffList Q).length - (k.1 + 1) + 1 by omega, List.replicate_succ, ih'.2 h0]⟩
      · have hn := nextState_sigmaState_square_last hQ hpos (i := k) (by omega)
        cases rest <;> [exact ⟨fun hv ↦ absurd (by simpa [hn] using hv.symm)
          (sigmaState_ne_zero Q hQ hpos ⟨0, ha⟩), fun _ ↦ by
            rw [show (allowedDiffList Q).length - k.1 = 1 by omega]; rfl⟩;
          exact absurd (by simpa using hn) (hm 1 le_rfl (by simp)).1]

private lemma p2_isCommonCircuit (b : TileStep) :
    IsCommonCircuit (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩)
      ([.comb], b :: List.replicate ((allowedDiffList Q).length - 1) .square) := by
  have ha := List.length_pos_of_ne_nil hne
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos ha
  have hw := walk_sigma0_step_replicate hQ hpos hne hp1 hpa hlr hcond b
    (j := (allowedDiffList Q).length - 2) (by omega)
  have hrep : b :: List.replicate ((allowedDiffList Q).length - 1) .square =
      (b :: List.replicate ((allowedDiffList Q).length - 2) .square) ++ [.square] := by
    rw [List.cons_append, ← List.replicate_succ', show (allowedDiffList Q).length - 2 + 1 =
      (allowedDiffList Q).length - 1 by omega]
  have hend : walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (b :: List.replicate ((allowedDiffList Q).length - 1) .square) = .zero := by
    rw [hrep, walkState_append, hw.1, walkState_cons, walkState_nil]
    exact nextState_sigmaState_square_last hQ hpos (by dsimp; omega)
  refine isCommonCircuit_iff.mpr ⟨List.cons_ne_nil _ _, by simp [h0c],
    isSimpleWalk_iff.mpr (by simp [walkTrace_cons, h0c, (sigmaState_ne_zero Q hQ hpos _).symm]),
    List.cons_ne_nil _ _, hend, isSimpleWalk_iff.mpr ?_⟩
  rw [hrep, walkTrace_snoc, ← hrep, hend, List.nodup_append]
  exact ⟨hw.2.2.1, List.nodup_singleton _, fun _ h₁ _ h₂ ↦ List.mem_singleton.mp h₂ ▸ hw.2.2.2 _ h₁⟩

private lemma p2_isInnerCycle (i : Fin ((allowedDiffList Q).length - 1)) (b : TileStep) :
    IsInnerCycle (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩)
      (b :: List.replicate i.1 .square ++ [.comb]) := by
  have ha := List.length_pos_of_ne_nil hne
  have hi1 : 1 + i.1 < (allowedDiffList Q).length := by have := i.2; omega
  have hw := walk_sigma0_step_replicate hQ hpos hne hp1 hpa hlr hcond b hi1
  have hend : walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      ((b :: List.replicate i.1 .square) ++ [.comb]) = sigmaState Q hQ hpos ⟨0, ha⟩ := by
    rw [walkState_append, hw.1, walkState_cons, walkState_nil]
    exact nextState_sigmaState_comb_of_p2_pos hQ hpos hne hp1 hpa hlr hcond ⟨1 + i.1, hi1⟩
      (by dsimp; omega)
  refine isInnerCycle_iff.mpr ⟨(isCommonNode_sigmaState_zero_of_p2 hQ hpos hne hp1 hpa hlr
    hcond).reachableFromZero, isCycleWalk_iff.mpr ⟨by simp, hend, ?_⟩, ?_⟩
  · rw [walkTrace_snoc, hend, List.dropLast_concat]; exact hw.2.2.1
  · rw [walkTrace_snoc, hend, List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun hm ↦ hw.2.2.2 _ hm rfl, (sigmaState_ne_zero Q hQ hpos _).symm⟩

private lemma p2_inner_classify {c : List TileStep} (hc : IsInnerCycle (combOfSet Q hQ hpos)
    (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩) c) :
    ∃ (b : TileStep) (j : ℕ), j < (allowedDiffList Q).length - 1 ∧
      c = b :: List.replicate j .square ++ [.comb] := by
  have ha := List.length_pos_of_ne_nil hne
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  rcases List.exists_cons_of_ne_nil hc.isCycleWalk.ne_nil with ⟨b, rest, rfl⟩
  have hσ0b := nextState_sigmaState_zero_step hQ hpos hne hp1 hpa hlr hcond b
  have hrest_ne : rest ≠ [] := by
    rintro rfl; have heq := hc.isCycleWalk.walkState_eq
    simp only [walkState_cons, walkState_nil, hσ0b, sigmaState_inj, Fin.ext_iff] at heq; omega
  have hcls := (p2_from_sigma_classify hQ hpos hne hp1 hpa hlr hcond rest ⟨1, ha2⟩ le_rfl hrest_ne
    fun m hm1 hm2 ↦ ⟨fun h0 ↦ hc.zero_notMem (mem_walkTrace_iff.mpr ⟨m + 1, by simp; omega, by
        simpa [List.take_succ_cons, walkState_cons, hσ0b] using h0⟩),
      fun heq ↦ by
        have := length_walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩) (b :: rest)
        exact absurd ((List.Nodup.getElem_inj_iff hc.isCycleWalk.dropLast_nodup).mp (by
          rw [List.getElem_dropLast, List.getElem_dropLast, getElem_walkTrace, getElem_walkTrace]
          simpa [List.take_succ_cons, walkState_cons, hσ0b] using heq.symm :
            (walkTrace _ _ (b :: rest)).dropLast[0]'(by simp) =
            (walkTrace _ _ (b :: rest)).dropLast[m + 1]'(by simp; omega))) (by omega)⟩).1
    (by simpa [walkState_cons, hσ0b] using hc.isCycleWalk.walkState_eq)
  rcases hcls with ⟨j, hj, rfl⟩; exact ⟨b, j, by dsimp at hj; omega, rfl⟩

/-- Explicit bijection between the common circuits at `σ_0` and `Bool` (`false` for
`([.comb], replicate a .square)` of length `q + 1`, `true` for
`([.comb], .comb :: replicate (a - 1) .square)` of length `q + l + 1`). -/
def p2CommonEquiv :
    {p : List TileStep × List TileStep // IsCommonCircuit (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩) p} ≃ Bool where
  toFun p := decide (p.1.2.head? = some .comb)
  invFun b :=
    if b then ⟨([.comb], .comb :: List.replicate ((allowedDiffList Q).length - 1) .square),
      p2_isCommonCircuit hQ hpos hne hp1 hpa hlr hcond .comb⟩
    else ⟨([.comb], List.replicate (allowedDiffList Q).length .square), by
      rw [show List.replicate (allowedDiffList Q).length TileStep.square =
        .square :: List.replicate ((allowedDiffList Q).length - 1) .square by
        rw [← List.replicate_succ, Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)]]
      exact p2_isCommonCircuit hQ hpos hne hp1 hpa hlr hcond .square⟩
  left_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ Subtype.ext <| by
    have ha := List.length_pos_of_ne_nil hne
    have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
    rcases isCommonCircuit_iff.mp hp with ⟨hp₁_ne, hp₁_end, hp₁_s, hp₂_ne, hp₂_end, hp₂_s⟩
    have h0c := nextState_zero_comb_eq_sigmaState hQ hpos ha
    have hp₁_eq : p₁ = [.comb] := by
      rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨_ | _, rest, rfl⟩
      · exact absurd (walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1 0
          (by simp) (Nat.zero_le _) (by omega)) (by simp)
      · cases rest with | nil => rfl | cons b rest' =>
          simpa [hp₁_end, h0c] using walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1
            (TileStep.comb :: b :: rest').length (by simp) le_rfl (by simp)
    rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨b, rest, rfl⟩
    have hσ0b := nextState_sigmaState_zero_step hQ hpos hne hp1 hpa hlr hcond b
    have hrest_ne : rest ≠ [] := by
      rintro rfl; simp only [walkState_cons, walkState_nil, hσ0b] at hp₂_end
      exact sigmaState_ne_zero Q hQ hpos _ hp₂_end
    have hns := walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₂_s)
    have hrest_eq := (p2_from_sigma_classify hQ hpos hne hp1 hpa hlr hcond rest ⟨1, ha2⟩ le_rfl
      hrest_ne fun m hm1 hm2 ↦ by
        have h0m := hns (m + 1) 0 (by simp; omega) (Nat.zero_le _) (by omega)
        have hlm := hns (m + 1) (b :: rest).length (by simp; omega) le_rfl (by simp; omega)
        simp only [List.take_succ_cons, List.take_zero, List.take_length, walkState_cons,
          walkState_nil, hσ0b, hp₂_end] at hlm h0m
        exact ⟨hlm, h0m⟩).2 (by simpa [walkState_cons, hσ0b] using hp₂_end)
    dsimp only; cases b <;> refine Prod.ext (by simp [hp₁_eq]) ?_
    · rw [show decide ((TileStep.square :: rest).head? = some TileStep.comb) = false by simp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hrest_eq, ← List.replicate_succ, Nat.sub_add_cancel ha]
    · simp [hrest_eq]
  right_inv b := by
    have ha := List.length_pos_of_ne_nil hne; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      rw [show List.replicate (allowedDiffList Q).length TileStep.square =
        .square :: List.replicate ((allowedDiffList Q).length - 1) .square by
        rw [← List.replicate_succ, Nat.sub_add_cancel ha]]; simp
    · simp

/-- Image of `false` under `(p2CommonEquiv _).symm`. -/
@[simp] theorem p2CommonEquiv_symm_false :
    ((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).symm false).1 =
      ([.comb], List.replicate (allowedDiffList Q).length .square) := by rfl

/-- Image of `true` under `(p2CommonEquiv _).symm`. -/
@[simp] theorem p2CommonEquiv_symm_true :
    ((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).symm true).1 =
      ([.comb], .comb :: List.replicate ((allowedDiffList Q).length - 1) .square) := by rfl

/-- Explicit bijection between the `2 * (a - 1)` inner cycles at `σ_0` and
`Fin ((allowedDiffList Q).length - 1) × Bool`:
- `(i, false)` maps to `replicate (i + 1) .square ++ [.comb]` (length `p_{i+2}`, `1` comb)
- `(i, true)` maps to `.comb :: replicate i .square ++ [.comb]`
  (length `l + p_{i+2}`, `2` combs). -/
def p2InnerEquiv :
    {c : List TileStep // IsInnerCycle (combOfSet Q hQ hpos)
      (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩) c} ≃
      Fin ((allowedDiffList Q).length - 1) × Bool where
  toFun c :=
    (⟨c.1.length - 2, by
        rcases p2_inner_classify hQ hpos hne hp1 hpa hlr hcond c.2 with ⟨_, j, hj, hceq⟩
        rw [hceq]; simp only [List.cons_append, List.length_cons, List.length_append,
          List.length_replicate, List.length_nil]; omega⟩, decide (c.1.head? = some .comb))
  invFun p :=
    ⟨(if p.2 then TileStep.comb else .square) :: List.replicate p.1.1 .square ++ [TileStep.comb],
      p2_isInnerCycle hQ hpos hne hp1 hpa hlr hcond p.1 (if p.2 then .comb else .square)⟩
  left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    rcases p2_inner_classify hQ hpos hne hp1 hpa hlr hcond hc with ⟨b, j, hj, rfl⟩
    cases b <;> simp
  right_inv p := by rcases p with ⟨i, _ | _⟩ <;> ext <;> simp

/-- Image of `(i, false)` under `(p2InnerEquiv _).symm`. -/
@[simp] theorem p2InnerEquiv_symm_false (i : Fin ((allowedDiffList Q).length - 1)) :
    ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).symm (i, false)).1 =
      List.replicate (i.1 + 1) .square ++ [.comb] := by rfl

/-- Image of `(i, true)` under `(p2InnerEquiv _).symm`. -/
@[simp] theorem p2InnerEquiv_symm_true (i : Fin ((allowedDiffList Q).length - 1)) :
    ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).symm (i, true)).1 =
      .comb :: List.replicate i.1 .square ++ [.comb] := by rfl

end P2BijParams

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun j := decide (j = 1)
  left_inv b := by cases b <;> simp
  right_inv j := by rcases j with ⟨_ | _ | _, hj⟩ <;> [rfl; rfl; omega]

private def prodBoolEquivFin (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  invFun j := (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
  left_inv p := by
    rcases p with ⟨i, _ | _⟩ <;> refine Prod.ext (Fin.ext (by dsimp; omega)) (by simp)
  right_inv j := by
    ext; dsimp; rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> simp [h] <;> omega

end P2Bijections

/-! ### Theorem 4.9 (`T:p2`, Repaired), Case `(i)`, and $q \le 8$ Examples -/

section Theorem4_9

private def p2InnerLen (ps : List ℕ) (l : ℕ) (p : Fin (ps.length - 1) × Bool) : ℕ :=
  if p.2 then l + ps[p.1.1 + 1]'(by have := p.1.2; omega)
  else ps[p.1.1 + 1]'(by have := p.1.2; omega)

private lemma sum_p2_inner (ps : List ℕ) (l : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ r' : Fin (2 * (ps.length - 1)),
      let p := (prodBoolEquivFin (ps.length - 1)).symm r'
      f (p2InnerLen ps l p) (if p.2 then 2 else 1)) =
    ∑ i : Fin (ps.length - 1),
      (f (l + ps[i.1 + 1]'(by have := i.2; omega)) 2 +
        f (ps[i.1 + 1]'(by have := i.2; omega)) 1) := by
  rw [Fintype.sum_equiv (prodBoolEquivFin (ps.length - 1)).symm _
    (fun p ↦ f (p2InnerLen ps l p) (if p.2 then 2 else 1)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [p2InnerLen]

section P2TheoremParams

variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ [])
  {l r : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
  (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
  (hcond : maxSep Q = 2 * l ∨
    ((allowedDiffList Q).length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r))

private lemma p2_inner_props (j : Fin (2 * ((allowedDiffList Q).length - 1))) :
    p2InnerLen (allowedDiffList Q) l
      ((prodBoolEquivFin ((allowedDiffList Q).length - 1)).symm j) =
      walkLengthFrom (combOfSet Q hQ hpos)
        (sigmaState Q hQ hpos ⟨0, List.length_pos_of_ne_nil hne⟩)
        (((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).trans
          (prodBoolEquivFin ((allowedDiffList Q).length - 1))).symm j).1 ∧
    (if ((prodBoolEquivFin ((allowedDiffList Q).length - 1)).symm j).2 then 2 else 1) =
      walkCombs (((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).trans
        (prodBoolEquivFin ((allowedDiffList Q).length - 1))).symm j).1 := by
  have ha := List.length_pos_of_ne_nil hne
  have hpair : ∀ (i : Fin ((allowedDiffList Q).length - 1)) (b : Bool),
      p2InnerLen (allowedDiffList Q) l (i, b) = walkLengthFrom (combOfSet Q hQ hpos)
        (sigmaState Q hQ hpos ⟨0, ha⟩)
        ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).symm (i, b)).1 ∧
      (if b then 2 else 1) =
        walkCombs ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).symm (i, b)).1 := fun i b ↦ by
    have hi1 : 1 + i.1 < (allowedDiffList Q).length := by have := i.2; omega
    have hw := walk_sigma0_step_replicate hQ hpos hne hp1 hpa hlr hcond
      (if b then .comb else .square) hi1
    have hstep : ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).symm (i, b)).1 =
        ((if b then TileStep.comb else .square) :: List.replicate i.1 .square) ++ [.comb] := by
      cases b <;> simp [List.replicate_succ]
    refine ⟨?_, by cases b <;> simp [walkCombs_def, List.count_append, List.count_replicate]⟩
    rw [hstep, walkLengthFrom_append, hw.1, hw.2.1, walkLengthFrom_cons, walkLengthFrom_nil,
      add_zero, stepLength_sigmaState_comb]
    cases b <;> [simp [p2InnerLen]; (simp only [p2InnerLen, ↓reduceIte]; congr 1)] <;>
      congr 1 <;> omega
  rw [Equiv.symm_trans_apply]; exact hpair _ _

private lemma p2_common_props (j : Fin 2) :
    (if j.1 = 0 then maxSep Q + 1 else maxSep Q + l + 1) = walkLength (combOfSet Q hQ hpos)
      ((((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo).symm j).1.1 ++
       (((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo).symm j).1.2) ∧
    (if j.1 = 0 then 1 else 2) = walkCombs
      ((((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo).symm j).1.1 ++
       (((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo).symm j).1.2) := by
  have ha := List.length_pos_of_ne_nil hne
  have ha2 := two_le_length_allowedDiffList_of_p2 hne hp1 hpa hlr hcond
  have hw := fun b ↦ walk_sigma0_step_replicate hQ hpos hne hp1 hpa hlr hcond b
    (j := (allowedDiffList Q).length - 2) (by omega)
  have hrep : ∀ b : TileStep, b :: List.replicate ((allowedDiffList Q).length - 1) .square =
      (b :: List.replicate ((allowedDiffList Q).length - 2) .square) ++ [.square] := fun b ↦ by
    rw [List.cons_append, ← List.replicate_succ', show (allowedDiffList Q).length - 2 + 1 =
      (allowedDiffList Q).length - 1 by omega]
  rw [Equiv.symm_trans_apply]; rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · have hb : boolEquivFinTwo.symm 0 = false := rfl
    refine ⟨?_, by simp [hb, walkCombs_def, List.count_replicate]⟩
    rw [hb, p2CommonEquiv_symm_false, List.singleton_append, walkLength_cons,
      stepLength_zero_comb, length_combOfSet, nextState_zero_comb_eq_sigmaState hQ hpos ha,
      show List.replicate (allowedDiffList Q).length TileStep.square =
        .square :: List.replicate ((allowedDiffList Q).length - 1) .square by
        rw [← List.replicate_succ, Nat.sub_add_cancel ha],
      hrep .square, walkLengthFrom_append, (hw .square).1, (hw .square).2.1,
      walkLengthFrom_cons, walkLengthFrom_nil, stepLength_sigmaState_square]; simp
  · have hb : boolEquivFinTwo.symm 1 = true := rfl
    refine ⟨?_, by simp [hb, walkCombs_def, List.count_replicate]⟩
    rw [hb, p2CommonEquiv_symm_true, List.singleton_append, walkLength_cons,
      stepLength_zero_comb, length_combOfSet, nextState_zero_comb_eq_sigmaState hQ hpos ha,
      hrep .comb, walkLengthFrom_append, (hw .comb).1, (hw .comb).2.1,
      walkLengthFrom_cons, walkLengthFrom_nil, stepLength_sigmaState_square]; simp; ring

include hQ hpos hne l r hp1 hpa hlr hcond

/-- Theorem 4.9 (`T:p2`, repaired with `q + 1` and `q + l + 1` in place of `2l + 1` and `3l + 1`),
`Fin`-indexed form for `tilingKCount`. -/
theorem theorem_p2_tilingKCount_eq (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
        tilingKCount C (n - q - 1) (k - 1) + tilingKCount C (n - q - l - 1) (k - 2) +
        ∑ i : Fin (ps.length - 1),
          ((tilingKCount C (n - ps[i.1 + 1]'(by have := i.2; omega)) (k - 1) : ℤ) -
            tilingKCount C (n - ps[i.1 + 1]'(by have := i.2; omega) - 1) (k - 1) +
            tilingKCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega)) (k - 2) -
            tilingKCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega) - 1) (k - 2) -
            (if n = ps[i.1 + 1]'(by have := i.2; omega) ∧ k = 1 then 1 else 0) -
            (if n = l + ps[i.1 + 1]'(by have := i.2; omega) ∧ k = 2 then 1 else 0)) := by
  intro q C ps
  have hrec := tilingKCount_commonNode_of_equiv
    (isCommonNode_sigmaState_zero_of_p2 hQ hpos hne hp1 hpa hlr hcond)
    ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).trans (prodBoolEquivFin (ps.length - 1)))
    (p2OuterEquiv hQ hpos (List.length_pos_of_ne_nil hne))
    ((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo)
    (fun r' ↦ p2InnerLen ps l ((prodBoolEquivFin (ps.length - 1)).symm r'))
    (fun r' ↦ if ((prodBoolEquivFin (ps.length - 1)).symm r').2 then 2 else 1)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun j ↦ if j.1 = 0 then q + 1 else q + l + 1)
    (fun j ↦ if j.1 = 0 then 1 else 2)
    (fun j ↦ (p2_inner_props hQ hpos hne hp1 hpa hlr hcond j).1)
    (fun j ↦ (p2_inner_props hQ hpos hne hp1 hpa hlr hcond j).2)
    (fun _ ↦ by simp [walkLength_cons]) (fun _ ↦ by simp [walkCombs_def])
    (fun j ↦ (p2_common_props hQ hpos hne hp1 hpa hlr hcond j).1)
    (fun j ↦ (p2_common_props hQ hpos hne hp1 hpa hlr hcond j).2) n k
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_zero, Nat.cast_add,
    sub_zero] at hrec
  rw [hrec, sum_p2_inner ps l fun len k' ↦ (tilingKCount C (n - len) (k - k') : ℤ) -
      (if n = len ∧ k = k' then 1 else 0),
    sum_p2_inner ps l fun len k' ↦ (tilingKCount C (n - 1 - len) (k - k') : ℤ)]
  simp only [Nat.cast_add, Nat.cast_ofNat, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sub_add_eq_sub_sub, show ∀ a b : ℤ, n - 1 - (a + b) = n - a - b - 1 by intros; ring,
    show ∀ a : ℤ, n - 1 - a = n - a - 1 by intros; ring,
    show n - ((q : ℤ) + 1) = n - q - 1 by ring,
    show n - ((q : ℤ) + l + 1) = n - q - l - 1 by ring]
  dsimp only [C, q]; ring

/-- Theorem 4.9 (`T:p2`, repaired with `q + 1` and `q + l + 1`), `Fin`-indexed total-count
recurrence for `tilingCount`. -/
theorem theorem_p2_tilingCount_eq (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
        tilingCount C (n - q - 1) + tilingCount C (n - q - l - 1) +
        ∑ i : Fin (ps.length - 1),
          ((tilingCount C (n - ps[i.1 + 1]'(by have := i.2; omega)) : ℤ) -
            tilingCount C (n - ps[i.1 + 1]'(by have := i.2; omega) - 1) +
            tilingCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega)) -
            tilingCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega) - 1) -
            (if n = ps[i.1 + 1]'(by have := i.2; omega) then 1 else 0) -
            (if n = l + ps[i.1 + 1]'(by have := i.2; omega) then 1 else 0)) := by
  intro q C ps
  have hrec := tilingCount_commonNode_of_equiv
    (isCommonNode_sigmaState_zero_of_p2 hQ hpos hne hp1 hpa hlr hcond)
    ((p2InnerEquiv hQ hpos hne hp1 hpa hlr hcond).trans (prodBoolEquivFin (ps.length - 1)))
    (p2OuterEquiv hQ hpos (List.length_pos_of_ne_nil hne))
    ((p2CommonEquiv hQ hpos hne hp1 hpa hlr hcond).trans boolEquivFinTwo)
    (fun r' ↦ p2InnerLen ps l ((prodBoolEquivFin (ps.length - 1)).symm r'))
    (fun _ ↦ 1) (fun j ↦ if j.1 = 0 then q + 1 else q + l + 1)
    (fun j ↦ (p2_inner_props hQ hpos hne hp1 hpa hlr hcond j).1)
    (fun _ ↦ by simp [walkLength_cons])
    (fun j ↦ (p2_common_props hQ hpos hne hp1 hpa hlr hcond j).1) n
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_add] at hrec
  rw [hrec, sum_p2_inner ps l fun len _ ↦ (tilingCount C (n - len) : ℤ) -
      (if n = len then 1 else 0),
    sum_p2_inner ps l fun len _ ↦ (tilingCount C (n - 1 - len) : ℤ)]
  simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_add_eq_sub_sub,
    show ∀ a b : ℤ, n - 1 - (a + b) = n - a - b - 1 by intros; ring,
    show ∀ a : ℤ, n - 1 - a = n - a - 1 by intros; ring,
    show n - ((q : ℤ) + 1) = n - q - 1 by ring,
    show n - ((q : ℤ) + l + 1) = n - q - l - 1 by ring]
  dsimp only [C, q]; ring

end P2TheoremParams

private lemma list_sum_eq_fin :
    ∀ (l : List ℕ) (f : ℕ → ℤ), (l.map f).sum = ∑ i : Fin l.length, f l[i.1]
  | [], _ => by simp
  | _ :: tl, f => by
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    congr 1; exact list_sum_eq_fin tl f

private lemma list_sum_tail_eq_fin :
    ∀ (l : List ℕ) (f : ℕ → ℤ),
      (l.tail.map f).sum = ∑ i : Fin (l.length - 1), f (l[i.1 + 1]'(by have := i.2; omega))
  | [], _ => by simp
  | _ :: tl, f => by
    dsimp only [List.tail_cons, List.length_cons, Nat.add_one_sub_one]; exact list_sum_eq_fin tl f

/-- Theorem 4.9 (`T:p2`, repaired) for any `Q` satisfying `IsP2Family Q` (`tilingKCount`, `List`
form over `ps.tail`). -/
theorem IsP2Family.tilingKCount_eq {Q : Finset ℕ} (h : IsP2Family Q) (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let l := C.firstTooth
    let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
        tilingKCount C (n - q - 1) (k - 1) + tilingKCount C (n - q - l - 1) (k - 2) +
        (ps.tail.map fun p : ℕ ↦
          (tilingKCount C (n - p) (k - 1) : ℤ) - tilingKCount C (n - p - 1) (k - 1) +
            tilingKCount C (n - l - p) (k - 2) - tilingKCount C (n - l - p - 1) (k - 2) -
            (if n = p ∧ k = 1 then 1 else 0) -
            (if n = l + p ∧ k = 2 then 1 else 0)).sum := by
  rcases h with ⟨hQ, hpos, hne, l, r, hp1, hpa, hlr, hcond⟩; dsimp only
  have hl_eq : (combOfSet Q hQ hpos).firstTooth = l := by
    rw [firstTooth_combOfSet_eq_head_allowedDiffList hQ hpos hne, hp1]
  rw [hl_eq, theorem_p2_tilingKCount_eq hQ hpos hne hp1 hpa hlr hcond n k, list_sum_tail_eq_fin]

/-- Theorem 4.9 (`T:p2`, repaired) for any `Q` satisfying `IsP2Family Q` (`tilingCount`, `List`
form over `ps.tail`). -/
theorem IsP2Family.tilingCount_eq {Q : Finset ℕ} (h : IsP2Family Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let l := C.firstTooth
    let ps := allowedDiffList Q
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
        tilingCount C (n - q - 1) + tilingCount C (n - q - l - 1) +
        (ps.tail.map fun p : ℕ ↦
          (tilingCount C (n - p) : ℤ) - tilingCount C (n - p - 1) +
            tilingCount C (n - l - p) - tilingCount C (n - l - p - 1) -
            (if n = p then 1 else 0) -
            (if n = l + p then 1 else 0)).sum := by
  rcases h with ⟨hQ, hpos, hne, l, r, hp1, hpa, hlr, hcond⟩; dsimp only
  have hl_eq : (combOfSet Q hQ hpos).firstTooth = l := by
    rw [firstTooth_combOfSet_eq_head_allowedDiffList hQ hpos hne, hp1]
  rw [hl_eq, theorem_p2_tilingCount_eq hQ hpos hne hp1 hpa hlr hcond n, list_sum_tail_eq_fin]

/-- Case `(i)` (`q = 2 * l`) specialization of Theorem 4.9 (`T:p2`) for `tilingKCount`, matching
the printed `2l + 1` and `3l + 1` terms of `Comb_01.tex:830`. -/
theorem theorem_p2_case_i_tilingKCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l r : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
    (hq : maxSep Q = 2 * l) (n k : ℤ) :
    let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
        tilingKCount C (n - 2 * l - 1) (k - 1) + tilingKCount C (n - 3 * l - 1) (k - 2) +
        ∑ i : Fin (ps.length - 1),
          ((tilingKCount C (n - ps[i.1 + 1]'(by have := i.2; omega)) (k - 1) : ℤ) -
            tilingKCount C (n - ps[i.1 + 1]'(by have := i.2; omega) - 1) (k - 1) +
            tilingKCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega)) (k - 2) -
            tilingKCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega) - 1) (k - 2) -
            (if n = ps[i.1 + 1]'(by have := i.2; omega) ∧ k = 1 then 1 else 0) -
            (if n = l + ps[i.1 + 1]'(by have := i.2; omega) ∧ k = 2 then 1 else 0)) := by
  have h := theorem_p2_tilingKCount_eq hQ hpos hne hp1 hpa hlr (.inl hq) n k
  dsimp only at h ⊢; rw [hq] at h; push_cast at h
  rwa [show n - 2 * (l : ℤ) - (l : ℤ) - 1 = n - 3 * (l : ℤ) - 1 by ring] at h

/-- Case `(i)` (`q = 2 * l`) specialization of Theorem 4.9 (`T:p2`) for `tilingCount`, matching
the printed `2l + 1` and `3l + 1` terms. -/
theorem theorem_p2_case_i_tilingCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l r : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = maxSep Q - r) (hlr : r < l)
    (hq : maxSep Q = 2 * l) (n : ℤ) :
    let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
        tilingCount C (n - 2 * l - 1) + tilingCount C (n - 3 * l - 1) +
        ∑ i : Fin (ps.length - 1),
          ((tilingCount C (n - ps[i.1 + 1]'(by have := i.2; omega)) : ℤ) -
            tilingCount C (n - ps[i.1 + 1]'(by have := i.2; omega) - 1) +
            tilingCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega)) -
            tilingCount C (n - l - ps[i.1 + 1]'(by have := i.2; omega) - 1) -
            (if n = ps[i.1 + 1]'(by have := i.2; omega) then 1 else 0) -
            (if n = l + ps[i.1 + 1]'(by have := i.2; omega) then 1 else 0)) := by
  have h := theorem_p2_tilingCount_eq hQ hpos hne hp1 hpa hlr (.inl hq) n
  dsimp only at h ⊢; rw [hq] at h; push_cast at h
  rwa [show n - 2 * (l : ℤ) - (l : ℤ) - 1 = n - 3 * (l : ℤ) - 1 by ring] at h

private lemma isP2Family_of_list {Q : Finset ℕ} (l r : ℕ) (ps : List ℕ)
    (h : Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ps.Pairwise (· < ·) ∧ ps.toFinset = allowedDiffs Q ∧
      ps ≠ [] ∧ ps.head? = some l ∧ ps.getLast? = some (maxSep Q - r) ∧ r < l ∧
      (maxSep Q = 2 * l ∨ (ps.length = 2 ∧ 2 * l ≤ maxSep Q ∧ maxSep Q ≠ 2 * l + r))) :
    IsP2Family Q := by
  rcases h with ⟨hQ, hpos, hs, hset, hne, hhead, hlast, hlr, hcond⟩
  have hlist : allowedDiffList Q = ps :=
    ((List.perm_ext_iff_of_nodup ((allowedDiffList_sorted Q).imp fun h ↦ ne_of_lt h)
        (hs.imp fun h ↦ ne_of_lt h)).mpr fun d ↦ by
      rw [mem_allowedDiffList, ← hset, List.mem_toFinset]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ (lt_irrefl _ (lt_trans h1 h2)).elim) (allowedDiffList_sorted Q) hs
  refine ⟨hQ, hpos, hlist ▸ hne, l, r, ?_, ?_, hlr, ?_⟩
  · simpa [hlist, List.head?_eq_some_head hne] using hhead
  · simpa [hlist, List.getLast?_eq_some_getLast hne] using hlast
  · simpa [hlist] using hcond

/-- All 16 concrete `q ≤ 8` instances listed in `Comb_01.tex:845–851` satisfy `IsP2Family`. -/
theorem theorem_p2_examples_le_eight :
    ∀ Q ∈ ({ {1, 4}, {1, 2, 6}, {1, 2, 4, 6}, {1, 2, 5, 6}, {1, 3, 4, 6}, {1, 2, 4, 6, 7},
      {1, 3, 4, 5, 7}, {1, 2, 3, 8}, {1, 2, 3, 5, 8}, {1, 2, 3, 6, 8}, {1, 2, 3, 5, 6, 8},
      {1, 2, 3, 7, 8}, {1, 2, 3, 5, 7, 8}, {1, 2, 3, 6, 7, 8}, {1, 2, 4, 5, 6, 8},
      {1, 3, 4, 5, 6, 8} } : Finset (Finset ℕ)), IsP2Family Q := by
  intro Q hQ; simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact isP2Family_of_list 2 1 [2, 3] (by decide)
      | exact isP2Family_of_list 3 1 [3, 4, 5] (by decide)
      | exact isP2Family_of_list 3 1 [3, 5] (by decide)
      | exact isP2Family_of_list 3 2 [3, 4] (by decide)
      | exact isP2Family_of_list 2 1 [2, 5] (by decide)
      | exact isP2Family_of_list 3 2 [3, 5] (by decide)
      | exact isP2Family_of_list 2 1 [2, 6] (by decide)
      | exact isP2Family_of_list 4 1 [4, 5, 6, 7] (by decide)
      | exact isP2Family_of_list 4 1 [4, 6, 7] (by decide)
      | exact isP2Family_of_list 4 1 [4, 5, 7] (by decide)
      | exact isP2Family_of_list 4 1 [4, 7] (by decide)
      | exact isP2Family_of_list 4 2 [4, 5, 6] (by decide)
      | exact isP2Family_of_list 4 2 [4, 6] (by decide)
      | exact isP2Family_of_list 4 3 [4, 5] (by decide)
      | exact isP2Family_of_list 3 1 [3, 7] (by decide)
      | exact isP2Family_of_list 2 1 [2, 7] (by decide)

end Theorem4_9

end Papers.arxiv_2210_08167
