module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167 (v3), https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.OneArcFamily

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The $4l - 1$ Common-Node Family and Theorem 7 (`arXiv:2210.08167v3`)

Formalizes the family $\mathcal{Q}$ with $p_1 = l$, $p_a = 2l$, and either $q = 4l - 1$ or
$q < 4l - 1$ with $p_{a-1} \le q - 2l$, proves the common-node digraph structure at
$01^{q-2l}$ (`oneToothState C.lastTooth _`), establishes Theorem 7 (`T:4l-1`) for `tilingKCount`
and `tilingCount`, derives the $q = 4l - 1$ specialization matching $4l, 5l, 6l, 7l, 8l$, and
verifies all $q \le 9$ instances.

## Source correspondence

Source file: `Comb_R1.tex` (`arXiv:2210.08167v3`):
- Section 4, lines 840–866 (Theorem 7, `T:4l-1`, Figure `f:4l-1`, and $q \le 9$ instances):
  `IsFourLSubOneFamily`, `theorem_4l_sub_one_tilingKCount_eq`,
  `theorem_4l_sub_one_tilingCount_eq`,
  `IsFourLSubOneFamily.tilingKCount_eq`, `IsFourLSubOneFamily.tilingCount_eq`,
  `theorem_4l_sub_one_case_a_tilingKCount_eq`, `theorem_4l_sub_one_case_a_tilingCount_eq`,
  `theorem_4l_sub_one_examples_le_nine`, `isFourLSubOneFamily_iff_le_nine`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### The `IsFourLSubOneFamily` Predicate and Structural Properties -/

section PredicateAndBounds

/-- Predicate characterizing disallowed-separation sets `Q` satisfying the hypotheses of
Theorem 7 (`T:4l-1`): `Q` is nonempty and positive, `p_1 = l`, `p_a = 2 * l`, and either
`q = 4 * l - 1` or (`q < 4 * l - 1` with `a ≥ 2` and `p_{a-1} ≤ q - 2 * l`). -/
def IsFourLSubOneFamily (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
    ∃ hne : allowedDiffList Q ≠ [], ∃ l : ℕ,
      (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = 2 * l ∧
      (maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ maxSep Q - 2 * l))

/-- Definitional unfolding of `IsFourLSubOneFamily`. -/
theorem isFourLSubOneFamily_def (Q : Finset ℕ) : IsFourLSubOneFamily Q =
    (Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
      ∃ hne : allowedDiffList Q ≠ [], ∃ l : ℕ,
        (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = 2 * l ∧
        (maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
          (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
            maxSep Q - 2 * l))) := by rfl

/-- Characterization of `IsFourLSubOneFamily`. -/
theorem isFourLSubOneFamily_iff {Q : Finset ℕ} : IsFourLSubOneFamily Q ↔
    Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
      ∃ hne : allowedDiffList Q ≠ [], ∃ l : ℕ,
        (allowedDiffList Q).head hne = l ∧ (allowedDiffList Q).getLast hne = 2 * l ∧
        (maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
          (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤
            maxSep Q - 2 * l)) := by rfl

private abbrev fourLCond (Q : Finset ℕ) (l : ℕ) : Prop :=
  maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
    (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ maxSep Q - 2 * l)

private lemma allowedDiff_mem_of_idx {Q : Finset ℕ} {i : ℕ}
    (hi : i < (allowedDiffList Q).length) :
    1 ≤ (allowedDiffList Q)[i] ∧ (allowedDiffList Q)[i] ≤ maxSep Q ∧ (allowedDiffList Q)[i] ∉ Q :=
  mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem hi))

private lemma allowedDiffList_strictMono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i < j) :
    (allowedDiffList Q)[i] < (allowedDiffList Q)[j] :=
  List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q) i j hi hj hij

private lemma allowedDiffList_mono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i ≤ j) :
    (allowedDiffList Q)[i] ≤ (allowedDiffList Q)[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (allowedDiffList_strictMono hi hj h).le

/-- From `(allowedDiffList Q).head hne = l`, it follows that `1 ≤ l`. -/
theorem one_le_of_head_allowedDiffList {Q : Finset ℕ} {hne : allowedDiffList Q ≠ []} {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) : 1 ≤ l :=
  (mem_allowedDiffs.mp (mem_allowedDiffList.mp (hp1 ▸ List.head_mem hne))).1

/-- From `p_1 = l` and `p_a = 2 * l` in `allowedDiffList Q`, there are at least two allowed
differences (`2 ≤ (allowedDiffList Q).length`). -/
theorem two_le_length_allowedDiffList_of_head_getLast {Q : Finset ℕ}
    {hne : allowedDiffList Q ≠ []} {l : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = 2 * l) : 2 ≤ (allowedDiffList Q).length := by
  have := one_le_of_head_allowedDiffList hp1; have := List.length_pos_of_ne_nil hne
  by_contra hlt; have heq : (allowedDiffList Q)[0] =
      (allowedDiffList Q)[(allowedDiffList Q).length - 1] := by congr 1; omega
  rw [← List.head_eq_getElem hne, ← List.getLast_eq_getElem hne, hp1, hpa] at heq; omega

/-- Under the Theorem 7 (`T:4l-1`) hypotheses, `3 * l ≤ maxSep Q`. -/
theorem three_mul_le_maxSep_of_fourLSubOne {Q : Finset ℕ} {hne : allowedDiffList Q ≠ []}
    {l : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hcond : maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
      (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ maxSep Q - 2 * l)) :
    3 * l ≤ maxSep Q := by
  have := one_le_of_head_allowedDiffList hp1
  have := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
  rcases hcond with hq | ⟨_, _, hpen⟩; · omega
  have h0 : (allowedDiffList Q)[0]'(by omega) = l := by rwa [← List.head_eq_getElem hne]
  have := h0 ▸ allowedDiffList_mono (by omega) (by omega)
    (Nat.zero_le ((allowedDiffList Q).length - 2)); omega

private lemma fourL_bounds {Q : Finset ℕ} {hne : allowedDiffList Q ≠ []} {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hcond : fourLCond Q l) :
    1 ≤ l ∧ 2 ≤ (allowedDiffList Q).length ∧ 3 * l ≤ maxSep Q ∧ 0 < maxSep Q - l ∧
      (allowedDiffList Q)[0]'(List.length_pos_of_ne_nil hne) = l ∧
      (allowedDiffList Q)[(allowedDiffList Q).length - 1]'(by
        have := List.length_pos_of_ne_nil hne; omega) = 2 * l :=
  have hl := one_le_of_head_allowedDiffList hp1
  have h3l := three_mul_le_maxSep_of_fourLSubOne hp1 hpa hcond
  ⟨hl, two_le_length_allowedDiffList_of_head_getLast hp1 hpa, h3l, by omega,
    by rwa [← List.head_eq_getElem hne], by rwa [← List.getLast_eq_getElem hne]⟩

/-- Nonemptiness of `Q` extracted from `IsFourLSubOneFamily Q`. -/
theorem IsFourLSubOneFamily.nonempty {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    Q.Nonempty := h.1
/-- Positivity of elements of `Q` extracted from `IsFourLSubOneFamily Q`. -/
theorem IsFourLSubOneFamily.pos {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    ∀ x ∈ Q, 1 ≤ x := h.2.1
/-- Nonemptiness of `allowedDiffList Q` extracted from `IsFourLSubOneFamily Q`. -/
theorem IsFourLSubOneFamily.ne_nil {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    allowedDiffList Q ≠ [] := h.2.2.choose
/-- Lower bound `2 ≤ (allowedDiffList Q).length` from `IsFourLSubOneFamily Q`. -/
theorem IsFourLSubOneFamily.length_ge_two {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    2 ≤ (allowedDiffList Q).length :=
  let ⟨_, _, hp1, hpa, _⟩ := h.2.2; two_le_length_allowedDiffList_of_head_getLast hp1 hpa
/-- Leftmost tooth width of `combOfSet Q` equals `(allowedDiffList Q).head`. -/
theorem IsFourLSubOneFamily.firstTooth_eq_head {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    (combOfSet Q h.nonempty h.pos).firstTooth = (allowedDiffList Q).head h.ne_nil :=
  firstTooth_combOfSet_eq_head_allowedDiffList h.nonempty h.pos h.ne_nil
/-- Last allowed difference equals twice the leftmost tooth width. -/
theorem IsFourLSubOneFamily.getLast_eq_two_mul_firstTooth {Q : Finset ℕ}
    (h : IsFourLSubOneFamily Q) :
    (allowedDiffList Q).getLast h.ne_nil = 2 * (combOfSet Q h.nonempty h.pos).firstTooth := by
  rcases h.2.2 with ⟨hne, _, hp1, hpa, _⟩
  rw [h.firstTooth_eq_head, show h.ne_nil = hne from rfl, hp1, hpa]
/-- Rightmost tooth width equals `maxSep Q - 2 * firstTooth`. -/
theorem IsFourLSubOneFamily.lastTooth_eq {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) :
    (combOfSet Q h.nonempty h.pos).lastTooth =
      maxSep Q - 2 * (combOfSet Q h.nonempty h.pos).firstTooth := by
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList h.nonempty h.pos h.ne_nil,
    h.getLast_eq_two_mul_firstTooth]
/-- Three times the leftmost tooth width does not exceed `maxSep Q`. -/
theorem IsFourLSubOneFamily.three_mul_firstTooth_le_maxSep {Q : Finset ℕ}
    (h : IsFourLSubOneFamily Q) :
    3 * (combOfSet Q h.nonempty h.pos).firstTooth ≤ maxSep Q := by
  rcases h.2.2 with ⟨hne, _, hp1, hpa, hcond⟩
  rw [h.firstTooth_eq_head, show h.ne_nil = hne from rfl, hp1]
  exact three_mul_le_maxSep_of_fourLSubOne hp1 hpa hcond

end PredicateAndBounds

/-! ### Digraph Transitions, Auxiliary Node `τ`, Common Node, and Cycle Bijections -/

section DigraphAndBijections

private abbrev fourLLastIdx {Q : Finset ℕ} (hne : allowedDiffList Q ≠ []) :
    Fin (allowedDiffList Q).length :=
  ⟨(allowedDiffList Q).length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩
private abbrev fourLNode {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    MetatileState :=
  oneToothState (combOfSet Q hQ hpos).lastTooth (combOfSet Q hQ hpos).lastTooth_pos

private def fourLOuterToFin (a : ℕ) : List TileStep → Fin (3 + (a - 2))
  | [.square] => ⟨0, by omega⟩ | [.comb, .comb, .square] => ⟨1, by omega⟩
  | [.comb, .comb, .comb] => ⟨2, by omega⟩
  | xs => if h : xs.length < 3 + (a - 2) then ⟨xs.length, h⟩ else ⟨0, by omega⟩
private def fourLOuterList (a : ℕ) (k : Fin (3 + (a - 2))) : List TileStep :=
  match k.1 with
  | 0 => [.square] | 1 => [.comb, .comb, .square] | 2 => [.comb, .comb, .comb]
  | i + 3 => .comb :: List.replicate (i + 1) .square ++ [.comb]
private def fourLOuterLen (ps : List ℕ) (q l : ℕ) (j : Fin (3 + (ps.length - 2))) : ℕ :=
  match hj : j.1 with
  | 0 => 1 | 1 => q + 1 + l | 2 => q + 1 + 2 * l
  | i + 3 => q + 1 + ps[i + 1]'(by have := j.2; omega)
private def fourLOuterCombs (a : ℕ) (j : Fin (3 + (a - 2))) : ℕ :=
  match j.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ + 3 => 2

private lemma fourLOuterToFin_mid (a k : ℕ) (hk : k + 3 < 3 + (a - 2)) :
    fourLOuterToFin a (.comb :: List.replicate (k + 1) .square ++ [.comb]) = ⟨k + 3, hk⟩ := by
  rw [List.replicate_succ]; simp only [fourLOuterToFin, List.cons_append, List.length_cons,
    List.length_append, List.length_replicate, List.length_nil]
  split_ifs <;> [exact Fin.ext (by dsimp); omega]

private lemma mem_cells_combOfSet_of_mem {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {d : ℕ} (hd : d ∈ Q) : d ∈ (combOfSet Q hQ hpos).cells := by
  rw [cells_combOfSet, mem_combCells]; exact .inr hd
private lemma lt_maxSep_add_one_of_mem_cells {Q : Finset ℕ} {hQ : Q.Nonempty}
    {hpos : ∀ x ∈ Q, 1 ≤ x} {c : ℕ} (hc : c ∈ (combOfSet Q hQ hpos).cells) :
    c < maxSep Q + 1 :=
  length_combOfSet hQ hpos ▸ (combOfSet Q hQ hpos).lt_length_of_mem_cells hc
private lemma fourL_mem_Q_of_gt_two_mul {Q : Finset ℕ} {hne : allowedDiffList Q ≠ []} {l : ℕ}
    (hpa : (allowedDiffList Q).getLast hne = 2 * l) {d : ℕ} (hgt : 2 * l < d)
    (hdq : d ≤ maxSep Q) : d ∈ Q := by
  by_contra hnot; rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
    ⟨by omega, hdq, hnot⟩)) with ⟨k, hk, rfl⟩
  have := List.length_pos_of_ne_nil hne; have := (List.getLast_eq_getElem hne).symm.trans hpa
  by_cases heq : k = (allowedDiffList Q).length - 1; · subst heq; omega
  · have := allowedDiffList_strictMono hk (by omega)
      (by omega : k < (allowedDiffList Q).length - 1); omega
private lemma fourL_notMem_cells {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    {hne : allowedDiffList Q ≠ []} {l : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = 2 * l) :
    l ∉ (combOfSet Q hQ hpos).cells ∧ 2 * l ∉ (combOfSet Q hQ hpos).cells := by
  have := one_le_of_head_allowedDiffList hp1
  have h1 := mem_allowedDiffs.mp (mem_allowedDiffList.mp (hp1 ▸ List.head_mem hne))
  have h2 := mem_allowedDiffs.mp (mem_allowedDiffList.mp (hpa ▸ List.getLast_mem hne))
  simp only [cells_combOfSet, mem_combCells]
  exact ⟨fun h ↦ h.elim (by omega) h1.2.2, fun h ↦ h.elim (by omega) h2.2.2⟩
private lemma fourL_mid_shift {Q : Finset ℕ} {hne : allowedDiffList Q ≠ []} {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hcond : fourLCond Q l) {i : Fin (allowedDiffList Q).length} (hi1 : 1 ≤ i.1)
    (hi2 : i.1 < (allowedDiffList Q).length - 1) :
    ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ (allowedDiffList Q)[i.1] + d ∈ Q := by
  intro d hd; by_cases hdQ : d ∈ Q; · exact .inl hdQ
  right; rw [Finset.mem_Icc] at hd
  obtain ⟨_, _, hq3l, _, h0, hlast⟩ := fourL_bounds hp1 hpa hcond
  have := h0 ▸ allowedDiffList_strictMono (by omega) i.2 (by omega)
  rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
    ⟨hd.1, hd.2, hdQ⟩)) with ⟨k, hk, rfl⟩
  have := h0 ▸ allowedDiffList_mono (by omega) hk (Nat.zero_le k)
  have := hlast ▸ allowedDiffList_mono hk (by omega)
    (by omega : k ≤ (allowedDiffList Q).length - 1)
  refine fourL_mem_Q_of_gt_two_mul hpa (by omega) ?_
  rcases hcond with hq | ⟨_, _, hpen⟩
  · have := hlast ▸ allowedDiffList_strictMono i.2 (by omega) hi2; omega
  · have := allowedDiffList_mono i.2 (by omega) (by omega : i.1 ≤ (allowedDiffList Q).length - 2)
    omega
private lemma nextState_fourL_square {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hne : allowedDiffList Q ≠ []) :
    nextState (combOfSet Q hQ hpos) (fourLNode hQ hpos) .square = .zero := by
  rw [fourLNode, oneToothState_eq_sigmaState_last hQ hpos hne]
  exact nextState_sigmaState_square_last hQ hpos (by
    have := List.length_pos_of_ne_nil hne; dsimp; omega)
private lemma isOuterCycle_fourL_square {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    IsOuterCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) [.square] :=
  isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨List.cons_ne_nil _ _, by simp [walkState_cons],
    by simp⟩, by simp [walkTrace_cons, nextState_square]⟩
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
private lemma walkTrace_snoc (C : Comb) (v : MetatileState) : ∀ xs a,
    walkTrace C v (xs ++ [a]) = walkTrace C v xs ++ [walkState C v (xs ++ [a])]
  | [], _ => by simp | _ :: _, _ => by simp [walkTrace_snoc]
private lemma walkState_take_ne_of_nodup {C : Comb} {s : MetatileState} {p : List TileStep}
    (hnd : (walkTrace C s p).Nodup) (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hne : i ≠ j) : walkState C s (p.take i) ≠ walkState C s (p.take j) := fun heq ↦ by
  have := length_walkTrace C s p
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp (by simpa [getElem_walkTrace] using heq :
    (walkTrace C s p)[i]'(by omega) = (walkTrace C s p)[j]'(by omega)))
private lemma mem_walkTrace_sigmaState_square {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {n : ℕ} (hn : n < (allowedDiffList Q).length) {s : MetatileState}
    (hs : s ∈ walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hn⟩)
      (List.replicate n .square)) :
    ∃ m ≤ n, ∃ hm : m < (allowedDiffList Q).length, s = sigmaState Q hQ hpos ⟨m, hm⟩ := by
  rcases mem_walkTrace_iff.mp hs with ⟨m, hm, rfl⟩; rw [List.length_replicate] at hm
  exact ⟨m, hm, by omega, by
    rw [List.take_replicate, Nat.min_eq_left hm]
    exact (walkState_sigmaState_square hQ hpos m (by omega)).1⟩
private lemma nodup_walkTrace_sigmaState_square {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {n : ℕ} (hn : n < (allowedDiffList Q).length) :
    (walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hn⟩)
      (List.replicate n .square)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro a b hab hbb _ heq; rw [length_walkTrace, List.length_replicate] at hab hbb
  simp only [getElem_walkTrace, List.take_replicate, Nat.min_eq_left (by omega : a ≤ n),
    Nat.min_eq_left (by omega : b ≤ n), (walkState_sigmaState_square hQ hpos a (by omega)).1,
    (walkState_sigmaState_square hQ hpos b (by omega)).1, sigmaState_inj, Fin.ext_iff] at heq
  omega
private lemma isCommonCircuit_fourL {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    {hne : allowedDiffList Q ≠ []} {l : ℕ} (hp1 : (allowedDiffList Q).head hne = l)
    (hpa : (allowedDiffList Q).getLast hne = 2 * l) :
    IsCommonCircuit (combOfSet Q hQ hpos) (fourLNode hQ hpos)
      (.comb :: List.replicate ((allowedDiffList Q).length - 1) .square, [.square]) := by
  have ha2 := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  have hsq := walkState_sigmaState_square hQ hpos ((allowedDiffList Q).length - 1) (by omega)
  have hv_sq := nextState_fourL_square hQ hpos hne
  refine isCommonCircuit_iff.mpr ⟨List.cons_ne_nil _ _,
    by rw [walkState_cons, h0c, hsq.1, ← oneToothState_eq_sigmaState_last hQ hpos hne], by
      rw [isSimpleWalk_iff, walkTrace_cons, h0c, List.nodup_cons]
      exact ⟨fun hm ↦ by rcases mem_walkTrace_sigmaState_square hQ hpos (by omega) hm with
        ⟨m, _, hm', h0⟩; exact sigmaState_ne_zero Q hQ hpos ⟨m, hm'⟩ h0.symm,
        nodup_walkTrace_sigmaState_square hQ hpos (by omega)⟩,
    List.cons_ne_nil _ _, by simp [walkState_cons, hv_sq],
    by simp [isSimpleWalk_iff, walkTrace_cons, hv_sq]⟩
private lemma walkLength_comb_rep_square_snoc {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {m : ℕ} (hm : m < (allowedDiffList Q).length) (b : TileStep) :
    walkLength (combOfSet Q hQ hpos) (.comb :: List.replicate m .square ++ [b]) =
      maxSep Q + 1 + stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨m, hm⟩) b := by
  have hsq := walkState_sigmaState_square hQ hpos m hm
  rw [walkLength_def, List.cons_append, walkLengthFrom_cons, stepLength_zero_comb,
    length_combOfSet, nextState_zero_comb_eq_sigmaState hQ hpos (by omega), walkLengthFrom_append,
    hsq.2, zero_add, hsq.1, walkLengthFrom_cons, walkLengthFrom_nil, add_zero]

section FourLSection

variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
  {hne : allowedDiffList Q ≠ []} {l : ℕ}
  (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
include hQ hpos hne hp1 hpa

private lemma tau_ne_sigmaState (hcond : fourLCond Q l) (hql : 0 < maxSep Q - l)
    (i : Fin (allowedDiffList Q).length) :
    oneToothState (maxSep Q - l) hql ≠ sigmaState Q hQ hpos i := by
  intro heq; obtain ⟨hl1, _, _, _, h0, _⟩ := fourL_bounds hp1 hpa hcond
  rcases i with ⟨_ | k, hk⟩
  · have hbit := congrArg (fun s ↦ stateBit s l) heq
    have hnot2 := (fourL_notMem_cells hQ hpos hp1 hpa).2
    rw [stateBit_oneToothState, stateBit_sigmaState] at hbit; dsimp only at hbit
    rw [h0, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, decide_eq_true ⟨hl1, by omega⟩,
      decide_eq_false (by rwa [show l + l = 2 * l by omega])] at hbit
    exact Bool.false_ne_true hbit.symm
  · have hlen := congrArg MetatileState.length heq
    rw [length_oneToothState, length_sigmaState] at hlen; dsimp only at hlen
    have := allowedDiffList_strictMono (List.length_pos_of_ne_nil hne) hk (Nat.succ_pos k)
    have := (allowedDiff_mem_of_idx hk).2.1; omega
private lemma nextState_sigmaZero_comb (hcond : fourLCond Q l) (hql : 0 < maxSep Q - l) :
    let ha : 0 < (allowedDiffList Q).length := List.length_pos_of_ne_nil hne
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩) .comb =
      oneToothState (maxSep Q - l) hql := by
  intro ha; obtain ⟨_, _, hq3l, _, h0, hlast⟩ := fourL_bounds hp1 hpa hcond
  have hstep : (sigmaState Q hQ hpos ⟨0, ha⟩).length +
      stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩) .comb = maxSep Q + 1 := by
    rw [length_sigmaState, stepLength_sigmaState_comb]; dsimp only; rw [h0]; omega
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos ⟨0, ha⟩) .comb
    (by rw [hstep, length_oneToothState]; omega) ?_
  rw [hstep, length_sigmaState]; ext z
  rw [mem_stateCovered_oneToothState hql (by omega), Finset.mem_erase, Finset.mem_Icc,
    Finset.mem_union, mem_stateCovered_sigmaState_self hQ hpos ⟨0, ha⟩, tileCells_comb,
    Finset.mem_image]
  dsimp only; rw [h0]; have hnot := fourL_notMem_cells hQ hpos hp1 hpa
  refine ⟨fun ⟨_, hz1, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hzc : z - 1 ∈ (combOfSet Q hQ hpos).cells; · exact .inr ⟨z - 1, hzc, by omega⟩
    have : 2 ≤ z := by
      by_contra hlt; exact hzc ((by omega : z - 1 = 0) ▸ (combOfSet Q hQ hpos).zero_mem_cells)
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
      ⟨by omega, by omega, fun hq ↦ hzc (mem_cells_combOfSet_of_mem hQ hpos hq)⟩))
      with ⟨k, hk, hkeq⟩
    have := hlast ▸ allowedDiffList_mono hk (Nat.sub_lt ha Nat.one_pos) (by omega)
    have : l < z - 1 := by rcases Nat.eq_zero_or_pos k with rfl | hlt <;>
      [rw [h0] at hkeq; have := allowedDiffList_strictMono ha hk hlt] <;> omega
    exact .inl ⟨hz1, by omega,
      mem_cells_combOfSet_of_mem hQ hpos (fourL_mem_Q_of_gt_two_mul hpa (by omega) (by omega))⟩
  · rcases h with ⟨hz1, _, hc⟩ | ⟨c, hc, _⟩
    · exact ⟨fun _ ↦ hnot.2 (by rwa [show l + (z - 1) = 2 * l by omega] at hc), hz1, by omega⟩
    · have := lt_maxSep_add_one_of_mem_cells hc
      exact ⟨fun _ ↦ hnot.1 (by rwa [show c = l by omega] at hc), by omega, by omega⟩
private lemma nextState_tau (hcond : fourLCond Q l) (hql : 0 < maxSep Q - l) (b : TileStep) :
    nextState (combOfSet Q hQ hpos) (oneToothState (maxSep Q - l) hql) b = .zero := by
  obtain ⟨_, -, hq3l, -, -, _⟩ := fourL_bounds hp1 hpa hcond
  refine nextState_eq_of_stateCovered (by rw [length_oneToothState, length_combOfSet]; omega)
    b (by simp) ?_
  cases b
  · simp only [stepLength_oneToothState_square, add_zero, length_oneToothState, stateCovered_zero,
      stateCovered_oneToothState_self hql, tileCells_square]
    ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  · have hstep : (oneToothState (maxSep Q - l) hql).length + stepLength (combOfSet Q hQ hpos)
        (oneToothState (maxSep Q - l) hql) .comb = maxSep Q + 1 := by
      rw [length_oneToothState, stepLength_oneToothState_comb, length_combOfSet]; omega
    rw [hstep, length_oneToothState, stateCovered_zero, stateCovered_oneToothState_self hql,
      tileCells_comb]; ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hz1, _⟩ ↦ ?_, fun h ↦ h.elim (fun _ ↦ ⟨by omega, by omega⟩)
      fun ⟨c, hc, _⟩ ↦ by have := lt_maxSep_add_one_of_mem_cells hc; omega⟩
    by_cases hz1' : z = 1; · subst hz1'; exact .inr ⟨0, (combOfSet Q hQ hpos).zero_mem_cells, rfl⟩
    by_cases hzle : z ≤ maxSep Q - l + 1; · exact .inl ⟨by omega, hzle⟩
    exact .inr ⟨z - 1, mem_cells_combOfSet_of_mem hQ hpos
      (fourL_mem_Q_of_gt_two_mul hpa (by omega) (by omega)), by omega⟩
private lemma nextState_sigmaMid_comb (hcond : fourLCond Q l)
    {i : Fin (allowedDiffList Q).length} (hi1 : 1 ≤ i.1)
    (hi2 : i.1 < (allowedDiffList Q).length - 1) :
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb = .zero := by
  have hshift := fourL_mid_shift hp1 hpa hcond hi1 hi2; have hpi := allowedDiff_mem_of_idx i.2
  have hstep : (sigmaState Q hQ hpos i).length +
      stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb = maxSep Q + 1 := by
    rw [length_sigmaState, stepLength_sigmaState_comb]; omega
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos i) .comb (by simp) ?_
  rw [hstep, stateCovered_zero, length_sigmaState]; ext z
  rw [Finset.mem_Icc, Finset.mem_union, mem_stateCovered_sigmaState_self hQ hpos i,
    tileCells_comb, Finset.mem_image]
  refine ⟨fun ⟨hz1, _⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hz1, _, _⟩ ↦ ⟨hz1, by omega⟩)
    fun ⟨c, hc, _⟩ ↦ by have := lt_maxSep_add_one_of_mem_cells hc; omega⟩
  by_cases hz_eq : z = 1; · subst hz_eq; exact .inr ⟨0, (combOfSet Q hQ hpos).zero_mem_cells, rfl⟩
  rcases hshift (z - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with hdQ | hpdQ
  · exact .inr ⟨z - 1, mem_cells_combOfSet_of_mem hQ hpos hdQ, by omega⟩
  · have := le_maxSep_of_mem hpdQ
    exact .inl ⟨hz1, by omega, mem_cells_combOfSet_of_mem hQ hpos hpdQ⟩
private lemma isInnerCycle_fourL_comb (hcond : fourLCond Q l) :
    IsInnerCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) [.comb] ∧
    walkLengthFrom (combOfSet Q hQ hpos) (fourLNode hQ hpos) [.comb] = 2 * l := by
  set C := combOfSet Q hQ hpos; obtain ⟨_, ha2, hq3l, _, _, hlast⟩ := fourL_bounds hp1 hpa hcond
  have hg : C.gaps ≠ [] := (gaps_nonempty_iff_allowedDiffs_nonempty hQ hpos).mpr
    ⟨(allowedDiffList Q).head hne, mem_allowedDiffList.mp (List.head_mem hne)⟩
  have hr_eq : C.lastTooth = maxSep Q - 2 * l := by
    rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne, hpa]
  refine ⟨((lemma_1arc_iff_cells hg).mpr ?_).1, by
    rw [walkLengthFrom_cons, walkLengthFrom_nil, add_zero, stepLength_oneToothState_comb,
      length_combOfSet, hr_eq]; omega⟩
  rw [length_combOfSet, Nat.add_sub_cancel, hr_eq,
    show maxSep Q - (maxSep Q - 2 * l) = 2 * l by omega]
  rcases hcond with hq | ⟨_, _, hpen⟩; · left; omega
  right; refine ⟨by omega, fun j hj ↦ ?_⟩
  rw [Finset.mem_Ioo] at hj; rw [cells_combOfSet, mem_combCells]; right; by_contra hjQ
  rcases List.getElem_of_mem (mem_allowedDiffList.mpr (mem_allowedDiffs.mpr
    ⟨by omega, by omega, hjQ⟩)) with ⟨k, hk, rfl⟩
  by_cases heq : k = (allowedDiffList Q).length - 1; · subst heq; rw [hlast] at hj; omega
  · have := allowedDiffList_mono hk (by omega) (by omega : k ≤ (allowedDiffList Q).length - 2)
    omega
private lemma nextState_fourL_comb (hcond : fourLCond Q l) :
    nextState (combOfSet Q hQ hpos) (fourLNode hQ hpos) .comb = fourLNode hQ hpos := by
  simpa [walkState_cons, walkState_nil] using
    (isInnerCycle_fourL_comb hQ hpos hp1 hpa hcond).1.isCycleWalk.walkState_eq
private lemma isCommonNode_fourL (hcond : fourLCond Q l) :
    IsCommonNode (combOfSet Q hQ hpos) (fourLNode hQ hpos) := by
  set v := fourLNode hQ hpos; obtain ⟨_, ha2, _, hql, h0, _⟩ := fourL_bounds hp1 hpa hcond
  let τ := oneToothState (maxSep Q - l) hql
  have hv_eq : v = sigmaState Q hQ hpos ⟨(allowedDiffList Q).length - 1, by omega⟩ :=
    oneToothState_eq_sigmaState_last hQ hpos hne
  have hsc0 := nextState_sigmaZero_comb hQ hpos hp1 hpa hcond hql
  have hτ := nextState_tau hQ hpos hp1 hpa hcond hql
  let S : Finset MetatileState := insert .zero (insert τ (univ.image (sigmaState Q hQ hpos)))
  have hmem_sig : ∀ i, sigmaState Q hQ hpos i ∈ S := fun i ↦
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  let μ : MetatileState → ℕ := fun s ↦ if s = τ then 1 else s.length + 1
  refine isCommonNode_of_finset_measure S (mem_insert_self _ _)
    (reachableFromZero_oneToothState ((gaps_nonempty_iff_allowedDiffs_nonempty hQ hpos).mpr
      ⟨(allowedDiffList Q).head hne, mem_allowedDiffList.mp (List.head_mem hne)⟩))
    (oneToothState_ne_zero _ _) ?_ μ ?_
  · rintro s hs step; rcases mem_insert.mp hs with rfl | hs'
    · cases step
      · rw [nextState_square, MetatileState.stepSquare_zero]; exact mem_insert_self _ _
      · rw [nextState_zero_comb_eq_sigmaState hQ hpos (by omega)]; exact hmem_sig _
    · rcases mem_insert.mp hs' with rfl | hs_img; · rw [hτ step]; exact mem_insert_self _ _
      rcases mem_image.mp hs_img with ⟨i, _, rfl⟩; cases step
      · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
        · rw [nextState_sigmaState_square_succ hQ hpos hi]; exact hmem_sig _
        · rw [nextState_sigmaState_square_last hQ hpos (by omega)]; exact mem_insert_self _ _
      · by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hsc0]
          exact mem_insert_of_mem (mem_insert_self _ _)
        · by_cases hil : i.1 = (allowedDiffList Q).length - 1
          · rw [show i = ⟨(allowedDiffList Q).length - 1, by omega⟩ from Fin.ext hil,
              ← hv_eq, nextState_fourL_comb hQ hpos hp1 hpa hcond]
            exact (hv_eq ▸ hmem_sig _ : v ∈ S)
          · rw [nextState_sigmaMid_comb hQ hpos hp1 hpa hcond (by omega) (by omega)]
            exact mem_insert_self _ _
  · rintro s hs hs0 hsv step; rcases mem_insert.mp hs with rfl | hs'; · exact (hs0 rfl).elim
    rcases mem_insert.mp hs' with rfl | hs_img; · exact .inl (hτ step)
    rcases mem_image.mp hs_img with ⟨i, _, rfl⟩
    have hi_lt : i.1 < (allowedDiffList Q).length - 1 := by
      by_contra hge; exact hsv (hv_eq ▸ congrArg _ (Fin.ext (by have := i.2; dsimp; omega)))
    have hμ_sig : ∀ j, μ (sigmaState Q hQ hpos j) = (sigmaState Q hQ hpos j).length + 1 :=
      fun j ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h.symm (tau_ne_sigmaState hQ hpos hp1 hpa hcond hql j)
    cases step
    · have hi' : i.1 + 1 < (allowedDiffList Q).length := by omega
      have := allowedDiffList_strictMono i.2 hi' (Nat.lt_succ_self i.1)
      have := (allowedDiff_mem_of_idx hi').2.1
      refine .inr (.inr ?_); rw [nextState_sigmaState_square_succ hQ hpos hi', hμ_sig, hμ_sig,
        length_sigmaState, length_sigmaState]; dsimp only; omega
    · by_cases hi0 : i.1 = 0
      · refine .inr (.inr ?_); rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hsc0, hμ_sig,
          show μ τ = 1 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h, length_sigmaState]
        dsimp only; rw [h0]; omega
      · exact .inl (nextState_sigmaMid_comb hQ hpos hp1 hpa hcond (by omega) hi_lt)
private lemma fourL_from_sigma_classify (hcond : fourLCond Q l) (steps : List TileStep)
    (k : Fin (allowedDiffList Q).length) (hk2 : k.1 < (allowedDiffList Q).length - 1)
    (hsteps : steps ≠ [])
    (hm : ∀ m, 1 ≤ m → m < steps.length →
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) (steps.take m) ≠ .zero ∧
      walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) (steps.take m) ≠
        sigmaState Q hQ hpos (fourLLastIdx hne)) :
    (walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) steps =
      sigmaState Q hQ hpos (fourLLastIdx hne) →
        steps = List.replicate ((allowedDiffList Q).length - 1 - k.1) .square) ∧
    (walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos k) steps = .zero →
      (k.1 = 0 ∧ (steps = [.comb, .square] ∨ steps = [.comb, .comb])) ∨
        ∃ j, 1 ≤ k.1 + j ∧ k.1 + j < (allowedDiffList Q).length - 1 ∧
          steps = List.replicate j .square ++ [.comb]) := by
  obtain ⟨_, ha2, _, hql, _, _⟩ := fourL_bounds hp1 hpa hcond
  induction steps generalizing k with
  | nil => exact (hsteps rfl).elim
  | cons a rest ih => cases a with
    | comb =>
      rcases k with ⟨_ | k', hk'⟩
      · have hc0 := nextState_sigmaZero_comb hQ hpos hp1 hpa hcond hql
        rcases rest with _ | ⟨b, _ | _⟩
        · exact ⟨fun hv ↦ absurd (by simpa [hc0] using hv)
            (tau_ne_sigmaState hQ hpos hp1 hpa hcond hql _), fun h0 ↦ by simp [hc0] at h0⟩
        · have hτb := nextState_tau hQ hpos hp1 hpa hcond hql b
          exact ⟨fun hv ↦ absurd (by simpa [hc0, hτb] using hv.symm)
              (sigmaState_ne_zero Q hQ hpos (fourLLastIdx hne)),
            fun _ ↦ .inl ⟨rfl, by cases b <;> simp⟩⟩
        · exact ((hm 2 (by omega) (by simp)).1
            (by simp [walkState_cons, hc0, nextState_tau hQ hpos hp1 hpa hcond hql b])).elim
      · have hc := nextState_sigmaMid_comb hQ hpos hp1 hpa hcond (i := ⟨k' + 1, hk'⟩)
          (Nat.succ_pos k') hk2
        rcases rest with _ | ⟨_, _⟩
        · exact ⟨fun hv ↦ absurd (by simpa [hc] using hv) (sigmaState_ne_zero Q hQ hpos _).symm,
            fun _ ↦ .inr ⟨0, by dsimp; omega, by dsimp at hk2; omega, rfl⟩⟩
        · exact absurd (by simpa using hc) (hm 1 le_rfl (by simp)).1
    | square =>
      have hk1 : k.1 + 1 < (allowedDiffList Q).length := by omega
      have hn := nextState_sigmaState_square_succ hQ hpos hk1
      rcases rest with _ | ⟨_, _⟩
      · exact ⟨fun hv ↦ by simp only [walkState_cons, walkState_nil, hn, sigmaState_inj,
          Fin.ext_iff] at hv; rw [show (allowedDiffList Q).length - 1 - k.1 = 1 by omega]; rfl,
          fun h0 ↦ by simp [hn] at h0⟩
      · by_cases hlast : k.1 + 1 = (allowedDiffList Q).length - 1
        · exact ((hm 1 le_rfl (by simp)).2 (by simp only [List.take_succ_cons, List.take_zero,
            walkState_cons, walkState_nil, hn,
            show (⟨k.1 + 1, hk1⟩ : Fin _) = fourLLastIdx hne from Fin.ext hlast])).elim
        · have ih' := ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega) (List.cons_ne_nil _ _) fun m _ hm2 ↦
            by rw [← hn, ← walkState_cons]; exact hm (m + 1) (by omega) (by simp at hm2 ⊢; omega)
          exact ⟨fun hv ↦ by
            rw [walkState_cons, hn] at hv; rw [show (allowedDiffList Q).length - 1 - k.1 =
              (allowedDiffList Q).length - 1 - (k.1 + 1) + 1 by omega, List.replicate_succ,
              ih'.1 hv],
            fun h0 ↦ (ih'.2 (by simpa [walkState_cons, hn] using h0)).elim
              (fun ⟨h0', _⟩ ↦ by dsimp at h0'; omega)
              fun ⟨j', hj1, hj2, hj'⟩ ↦ .inr ⟨j' + 1, by dsimp at *; omega,
                by dsimp at *; omega, by simp [List.replicate_succ, ← hj']⟩⟩
private def fourLInnerEquivFin (hcond : fourLCond Q l) :
    {c : List TileStep // IsInnerCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) c} ≃
      Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[.comb], (isInnerCycle_fourL_comb hQ hpos hp1 hpa hcond).1⟩
  left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
    rcases isInnerCycle_iff.mp hc with ⟨_, hc_cyc, hnz⟩
    rcases c with _ | ⟨_ | _, rest⟩
    · exact (hc_cyc.ne_nil rfl).elim
    · exact absurd (mem_walkTrace_iff.mpr ⟨1, by simp,
        by simp [nextState_fourL_square hQ hpos hne]⟩) hnz
    · cases rest; · rfl
      · simpa [walkTrace_cons, nextState_fourL_comb hQ hpos hp1 hpa hcond,
          List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc_cyc.dropLast_nodup
  right_inv _ := Subsingleton.elim _ _
private def fourLCommonEquivFin (hcond : fourLCond Q l) :
    {p : List TileStep × List TileStep //
      IsCommonCircuit (combOfSet Q hQ hpos) (fourLNode hQ hpos) p} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨(.comb :: List.replicate ((allowedDiffList Q).length - 1) .square, [.square]),
    isCommonCircuit_fourL hQ hpos hp1 hpa⟩
  left_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ Subtype.ext <| by
    have ha2 := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
    have hv_eq := oneToothState_eq_sigmaState_last hQ hpos hne
    rcases isCommonCircuit_iff.mp hp with ⟨hp₁_ne, hp₁_end, hp₁_s, hp₂_ne, hp₂_end, hp₂_s⟩
    have hnd₂ := walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₂_s)
    have hp₂_eq : p₂ = [.square] := by
      rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨_ | _, rest, rfl⟩
      · cases rest; · rfl
        · simpa [hp₂_end, nextState_fourL_square hQ hpos hne] using
            hnd₂ 1 (_ :: _ :: _).length (by simp) le_rfl (by simp)
      · exact absurd (hnd₂ 1 0 (by simp) (Nat.zero_le _) (by omega))
          (by simp [nextState_fourL_comb hQ hpos hp1 hpa hcond])
    have hp₁_eq : p₁ = .comb :: List.replicate ((allowedDiffList Q).length - 1) .square := by
      rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨_ | _, rest, rfl⟩
      · exact absurd (walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1 0
          (by simp) (Nat.zero_le _) (by omega)) (by simp)
      · have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
        have hns := walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s)
        have hne_r : rest ≠ [] := fun h ↦ by subst h; simp only [walkState_cons, walkState_nil,
          h0c, fourLNode, hv_eq, sigmaState_inj, Fin.ext_iff] at hp₁_end; omega
        simp [(fourL_from_sigma_classify hQ hpos hp1 hpa hcond rest ⟨0, by omega⟩
          (by dsimp; omega) hne_r fun m _ _ ↦
            ⟨by simpa [h0c] using hns (m + 1) 0 (by simp; omega) (Nat.zero_le _) (by omega),
              fun heq ↦ hns (m + 1) (TileStep.comb :: rest).length (by simp; omega) le_rfl
                (by simp; omega) (by simp only [List.take_succ_cons, walkState_cons, h0c,
                  List.take_length, hp₁_end, fourLNode, hv_eq]; exact heq)⟩).1
          (by simp only [walkState_cons, h0c] at hp₁_end; exact hp₁_end.trans hv_eq)]
    simp [hp₁_eq, hp₂_eq]
  right_inv _ := Subsingleton.elim _ _
private lemma isOuterCycle_fourL_tau (hcond : fourLCond Q l) (b : TileStep) :
    IsOuterCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) [.comb, .comb, b] := by
  obtain ⟨_, ha2, _, hql, _, _⟩ := fourL_bounds hp1 hpa hcond
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  have hsc0 := nextState_sigmaZero_comb hQ hpos hp1 hpa hcond hql
  have hτb := nextState_tau hQ hpos hp1 hpa hcond hql b
  have hv_eq := oneToothState_eq_sigmaState_last hQ hpos hne
  have hσ0_ne : sigmaState Q hQ hpos ⟨0, by omega⟩ ≠ fourLNode hQ hpos := by
    rw [fourLNode, hv_eq]; intro h; rw [sigmaState_inj, Fin.ext_iff] at h; dsimp at h; omega
  have hτ_ne : oneToothState (maxSep Q - l) hql ≠ fourLNode hQ hpos := by
    rw [fourLNode, hv_eq]; exact tau_ne_sigmaState hQ hpos hp1 hpa hcond hql _
  refine isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨by simp,
    by simp only [walkState_cons, walkState_nil, h0c, hsc0, hτb], by simp [walkTrace_cons, h0c,
      hsc0, hτb, (sigmaState_ne_zero Q hQ hpos _).symm, (oneToothState_ne_zero _ _).symm,
      (tau_ne_sigmaState hQ hpos hp1 hpa hcond hql ⟨0, by omega⟩).symm]⟩, by simp [walkTrace_cons,
        h0c, hsc0, hτb, oneToothState_ne_zero, hσ0_ne.symm, hτ_ne.symm]⟩
private lemma isOuterCycle_fourL_mid (hcond : fourLCond Q l)
    (i : Fin ((allowedDiffList Q).length - 2)) :
    IsOuterCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos)
      (.comb :: List.replicate (i.1 + 1) .square ++ [.comb]) := by
  have ha2 := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
  have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
  have hsq := walkState_sigmaState_square hQ hpos (i.1 + 1) (by omega)
  have hc := nextState_sigmaMid_comb hQ hpos hp1 hpa hcond (i := ⟨i.1 + 1, by omega⟩)
    (by dsimp; omega) (by dsimp; omega)
  have htr : walkTrace (combOfSet Q hQ hpos) .zero (.comb :: List.replicate (i.1 + 1) .square ++
      [.comb]) = .zero :: (walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, by omega⟩)
      (List.replicate (i.1 + 1) .square) ++ [.zero]) := by
    rw [List.cons_append, walkTrace_cons, h0c, walkTrace_snoc, walkState_append, hsq.1,
      walkState_cons, walkState_nil, hc]
  have hmem : ∀ s ∈ walkTrace (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, by omega⟩)
      (List.replicate (i.1 + 1) .square), s ≠ .zero ∧ s ≠ fourLNode hQ hpos := fun s hs ↦ by
    rcases mem_walkTrace_sigmaState_square hQ hpos (by omega) hs with ⟨m, hm, _, rfl⟩
    exact ⟨sigmaState_ne_zero Q hQ hpos _, fun heq ↦ by
      rw [fourLNode, oneToothState_eq_sigmaState_last hQ hpos hne, sigmaState_inj,
        Fin.ext_iff] at heq; dsimp at heq; omega⟩
  refine isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨by simp, by rw [List.cons_append,
    walkState_cons, walkState_append, h0c, hsq.1, walkState_cons, walkState_nil, hc], by
    rw [htr, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat, List.nodup_cons]
    exact ⟨fun h0 ↦ (hmem _ h0).1 rfl, nodup_walkTrace_sigmaState_square hQ hpos (by omega)⟩⟩,
    by rw [htr]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
       exact ⟨oneToothState_ne_zero _ _, fun hv ↦ (hmem _ hv).2 rfl, oneToothState_ne_zero _ _⟩⟩
private lemma fourL_outerCycle_classify (hcond : fourLCond Q l) {w : List TileStep}
    (hw : IsOuterCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) w) :
    w = [.square] ∨ w = [.comb, .comb, .square] ∨ w = [.comb, .comb, .comb] ∨
      ∃ j < (allowedDiffList Q).length - 2,
        w = .comb :: List.replicate (j + 1) .square ++ [.comb] := by
  have ha2 := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
  have hv_eq := oneToothState_eq_sigmaState_last hQ hpos hne
  let C := combOfSet Q hQ hpos; rcases isOuterCycle_iff.mp hw with ⟨hc, hnv⟩
  rcases w with _ | ⟨_ | _, rest⟩
  · exact (hc.ne_nil rfl).elim
  · cases rest; · exact .inl rfl
    · simpa [walkTrace_cons, nextState_square,
        List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc.dropLast_nodup
  · have h0c := nextState_zero_comb_eq_sigmaState hQ hpos (by omega)
    have hne_r : rest ≠ [] := fun h ↦ by
      subst h; have := hc.walkState_eq; simp [walkState_cons, h0c] at this
    have hcls := (fourL_from_sigma_classify hQ hpos hp1 hpa hcond rest ⟨0, by omega⟩
      (by dsimp; omega) hne_r fun m _ hm2 ↦ ⟨fun h0 ↦ absurd ((List.Nodup.getElem_inj_iff
        hc.dropLast_nodup).mp (by rw [List.getElem_dropLast, List.getElem_dropLast,
          getElem_walkTrace, getElem_walkTrace, List.take_zero, walkState_nil,
          List.take_succ_cons, walkState_cons, h0c, h0] :
          (walkTrace C .zero (.comb :: rest)).dropLast[0]'(by simp) =
            (walkTrace C .zero (.comb :: rest)).dropLast[m + 1]'(by simp; omega))) (by omega),
        fun hvv ↦ hnv (mem_walkTrace_iff.mpr ⟨m + 1, by simp; omega, by
          rw [List.take_succ_cons, walkState_cons, h0c, hvv, ← hv_eq]⟩)⟩).2
      (by simpa [walkState_cons, h0c] using hc.walkState_eq)
    rcases hcls with ⟨_, rfl | rfl⟩ | ⟨_ | j, hj1, _, rfl⟩
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), by simp at hj1,
      .inr (.inr (.inr ⟨j, by omega, rfl⟩))]
private def fourLOuterEquivFin (hcond : fourLCond Q l) :
    {w : List TileStep // IsOuterCycle (combOfSet Q hQ hpos) (fourLNode hQ hpos) w} ≃
      Fin (3 + ((allowedDiffList Q).length - 2)) where
  toFun w := fourLOuterToFin (allowedDiffList Q).length w.1
  invFun k := ⟨fourLOuterList (allowedDiffList Q).length k, by
    rcases k with ⟨_ | _ | _ | i, hk⟩
    exacts [isOuterCycle_fourL_square hQ hpos,
      isOuterCycle_fourL_tau hQ hpos hp1 hpa hcond .square,
      isOuterCycle_fourL_tau hQ hpos hp1 hpa hcond .comb,
      isOuterCycle_fourL_mid hQ hpos hp1 hpa hcond ⟨i, by omega⟩]⟩
  left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    rcases fourL_outerCycle_classify hQ hpos hp1 hpa hcond hw with
      rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;> [rfl; rfl; rfl;
      exact congrArg (fourLOuterList (allowedDiffList Q).length)
        (fourLOuterToFin_mid _ j (by omega))]
  right_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | _ | i <;> [rfl; rfl; rfl; exact fourLOuterToFin_mid _ i hk]
private lemma fourL_common_len (hcond : fourLCond Q l) (j : Fin 1) :
    maxSep Q + 1 = walkLength (combOfSet Q hQ hpos) ((fourLCommonEquivFin hQ hpos hp1 hpa hcond
      |>.symm j).1.1 ++ (fourLCommonEquivFin hQ hpos hp1 hpa hcond |>.symm j).1.2) := by
  have ha2 := two_le_length_allowedDiffList_of_head_getLast hp1 hpa
  dsimp only [fourLCommonEquivFin, Equiv.coe_fn_symm_mk]
  rw [walkLength_comb_rep_square_snoc hQ hpos (by omega) .square, stepLength_sigmaState_square,
    add_zero]
private lemma fourL_outer_len (hcond : fourLCond Q l)
    (j : Fin (3 + ((allowedDiffList Q).length - 2))) :
    fourLOuterLen (allowedDiffList Q) (maxSep Q) l j = walkLength (combOfSet Q hQ hpos)
      (fourLOuterEquivFin hQ hpos hp1 hpa hcond |>.symm j).1 := by
  obtain ⟨_, ha2, _, hql, h0, _⟩ := fourL_bounds hp1 hpa hcond
  have hτ_len : ∀ b, walkLength (combOfSet Q hQ hpos) [.comb, .comb, b] = maxSep Q + 1 + l +
      stepLength (combOfSet Q hQ hpos) (oneToothState (maxSep Q - l) hql) b := fun b ↦ by
    rw [walkLength_def, walkLengthFrom_cons, stepLength_zero_comb, length_combOfSet,
      nextState_zero_comb_eq_sigmaState hQ hpos (by omega), walkLengthFrom_cons,
      stepLength_sigmaState_comb, h0, nextState_sigmaZero_comb hQ hpos hp1 hpa hcond hql,
      walkLengthFrom_cons, walkLengthFrom_nil]; omega
  dsimp only [fourLOuterEquivFin, Equiv.coe_fn_symm_mk]; rcases j with ⟨_ | _ | _ | i, hk⟩ <;>
    dsimp only [fourLOuterLen, fourLOuterList]
  · simp
  · rw [hτ_len, stepLength_oneToothState_square]; omega
  · rw [hτ_len, stepLength_oneToothState_comb, length_combOfSet]; omega
  · rw [walkLength_comb_rep_square_snoc hQ hpos (by omega) .comb, stepLength_sigmaState_comb]

end FourLSection

end DigraphAndBijections

/-! ### Theorem 7 (`T:4l-1`), Case `(a)`, and $q \le 9$ Instances -/

section Theorem7

private lemma sum_fin_three_add (m : ℕ) (f : Fin (3 + m) → ℤ) :
    (∑ i : Fin (3 + m), f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      ∑ i : Fin m, f ⟨i.1 + 3, by omega⟩ := by
  have hfin : (∑ i : Fin (3 + m), f i) = ∑ i : Fin (((m + 1) + 1) + 1), f ⟨i.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega : 3 + m = ((m + 1) + 1) + 1)) _ _ fun _ ↦ rfl
  rw [hfin, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_eq_of_lt (by omega : 2 < m + 3),
    add_assoc]
private lemma list_sum_dropLast_eq_fin_aux (m : List ℕ) (f : ℕ → ℤ) :
    (m.dropLast.map f).sum = ∑ i : Fin (m.length - 1), f m[i.1] := by
  induction m with
  | nil => simp
  | cons _ ys ih => cases ys with | nil => simp | cons _ _ =>
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.map_cons,
      List.sum_cons, List.length_cons, Nat.add_one_sub_one] at ih ⊢
    rw [Fin.sum_univ_succ]; congr 1
private lemma list_sum_drop_dropLast_eq_fin (l : List ℕ) (f : ℕ → ℤ) :
    ((l.drop 1).dropLast.map f).sum =
      ∑ i : Fin (l.length - 2), f (l[i.1 + 1]'(by have := i.2; omega)) := by
  cases l with | nil => simp | cons a xs =>
    rw [List.drop_succ_cons, List.drop_zero, list_sum_dropLast_eq_fin_aux xs f]
    exact Fintype.sum_equiv (finCongr (by simp : xs.length - 1 = (a :: xs).length - 2))
      _ _ fun _ ↦ rfl
private lemma fourL_z_shifts (n q l k : ℤ) :
    (∀ x : ℤ, n - (q + 1 + x) = n - q - 1 - x) ∧
    (∀ x : ℤ, n - q - 1 - x - 2 * l = n - q - 2 * l - 1 - x) ∧ n - (q + 1) = n - q - 1 ∧
    n - 1 - 2 * l = n - 2 * l - 1 ∧ n - q - 1 - l = n - q - l - 1 ∧
    n - q - 2 * l - 1 - l = n - q - 3 * l - 1 ∧ n - q - 1 - 2 * l = n - q - 2 * l - 1 ∧
    n - q - 2 * l - 1 - 2 * l = n - q - 4 * l - 1 ∧ k - 2 - 1 = k - 3 ∧ k - 3 - 1 = k - 4 :=
  ⟨fun _ ↦ by ring, fun _ ↦ by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring⟩
private lemma fourL_case_a_shifts (n l : ℤ) :
    (∀ p : ℤ, n - (4 * l - 1) - 1 - p = n - 4 * l - p) ∧
    (∀ p : ℤ, n - (4 * l - 1) - 2 * l - 1 - p = n - 6 * l - p) ∧
    n - (4 * l - 1) - 1 = n - 4 * l ∧ n - (4 * l - 1) - l - 1 = n - 5 * l ∧
    n - (4 * l - 1) - 2 * l - 1 = n - 6 * l ∧ n - (4 * l - 1) - 3 * l - 1 = n - 7 * l ∧
    n - (4 * l - 1) - 4 * l - 1 = n - 8 * l :=
  ⟨fun _ ↦ by ring, fun _ ↦ by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Theorem 7 (`T:4l-1`, `tilingKCount` form). -/
theorem theorem_4l_sub_one_tilingKCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hcond : maxSep Q = 4 * l - 1 ∨
      (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ maxSep Q - 2 * l))
    (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - 2 * l) (k - 1) - tilingKCount C (n - 2 * l - 1) (k - 1) +
      tilingKCount C (n - q - 1) (k - 1) + tilingKCount C (n - q - l - 1) (k - 2) +
      tilingKCount C (n - q - 2 * l - 1) (k - 3) -
      tilingKCount C (n - q - 3 * l - 1) (k - 3) -
      tilingKCount C (n - q - 4 * l - 1) (k - 4) +
      ∑ i : Fin (ps.length - 2),
        ((tilingKCount C (n - q - 1 - ps[i.1 + 1]'(by omega)) (k - 2) : ℤ) -
          tilingKCount C (n - q - 2 * l - 1 - ps[i.1 + 1]'(by omega)) (k - 3)) := by
  intro q C ps
  have hrec := tilingKCount_commonNode_of_equiv (isCommonNode_fourL hQ hpos hp1 hpa hcond)
    (fourLInnerEquivFin hQ hpos hp1 hpa hcond) (fourLOuterEquivFin hQ hpos hp1 hpa hcond)
    (fourLCommonEquivFin hQ hpos hp1 hpa hcond) (fun _ ↦ 2 * l) (fun _ ↦ 1) (fourLOuterLen ps q l)
    (fourLOuterCombs ps.length) (fun _ ↦ q + 1) (fun _ ↦ 1)
    (fun _ ↦ (isInnerCycle_fourL_comb hQ hpos hp1 hpa hcond).2.symm)
    (fun _ ↦ by simp [fourLInnerEquivFin, walkCombs_def])
    (fourL_outer_len hQ hpos hp1 hpa hcond)
    (fun j ↦ by
      dsimp only [fourLOuterEquivFin, Equiv.coe_fn_symm_mk]
      rcases j with ⟨_ | _ | _ | _, _⟩ <;>
        simp [fourLOuterCombs, fourLOuterList, walkCombs_def, List.count_replicate])
    (fourL_common_len hQ hpos hp1 hpa hcond)
    (fun _ ↦ by simp [fourLCommonEquivFin, walkCombs_def, List.count_replicate]) n k
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrec
  rw [hrec, sum_fin_three_add (ps.length - 2)]
  dsimp only [fourLOuterLen, fourLOuterCombs]; push_cast
  obtain ⟨hs1, hs2, h1, h2, h3, h4, h5, h6, h8, h9⟩ := fourL_z_shifts n q l k
  simp_rw [hs1, hs2, h8]; rw [h1, h2, h3, h4, h5, h6, sub_zero, h9]; ring

/-- Theorem 7 (`T:4l-1`, `tilingCount` form). -/
theorem theorem_4l_sub_one_tilingCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hcond : maxSep Q = 4 * l - 1 ∨
      (maxSep Q < 4 * l - 1 ∧ ∃ h2 : 2 ≤ (allowedDiffList Q).length,
        (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ maxSep Q - 2 * l))
    (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l then 1 else 0) + tilingCount C (n - 1) +
      tilingCount C (n - 2 * l) - tilingCount C (n - 2 * l - 1) +
      tilingCount C (n - q - 1) + tilingCount C (n - q - l - 1) +
      tilingCount C (n - q - 2 * l - 1) - tilingCount C (n - q - 3 * l - 1) -
      tilingCount C (n - q - 4 * l - 1) +
      ∑ i : Fin (ps.length - 2),
        ((tilingCount C (n - q - 1 - ps[i.1 + 1]'(by omega)) : ℤ) -
          tilingCount C (n - q - 2 * l - 1 - ps[i.1 + 1]'(by omega))) := by
  intro q C ps
  have hrec := tilingCount_commonNode_of_equiv (isCommonNode_fourL hQ hpos hp1 hpa hcond)
    (fourLInnerEquivFin hQ hpos hp1 hpa hcond) (fourLOuterEquivFin hQ hpos hp1 hpa hcond)
    (fourLCommonEquivFin hQ hpos hp1 hpa hcond) (fun _ ↦ 2 * l) (fourLOuterLen ps q l)
    (fun _ ↦ q + 1) (fun _ ↦ (isInnerCycle_fourL_comb hQ hpos hp1 hpa hcond).2.symm)
    (fourL_outer_len hQ hpos hp1 hpa hcond) (fourL_common_len hQ hpos hp1 hpa hcond) n
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrec
  rw [hrec, sum_fin_three_add (ps.length - 2)]
  dsimp only [fourLOuterLen]; push_cast
  obtain ⟨hs1, hs2, h1, h2, h3, h4, h5, h6, _, _⟩ := fourL_z_shifts n q l 0
  simp_rw [hs1, hs2]; rw [h1, h2, h3, h4, h5, h6]; ring

/-- Theorem 7 (`T:4l-1`, `tilingKCount` recurrence) for any `Q` satisfying `IsFourLSubOneFamily Q`,
in `List`-sum form over `(allowedDiffList Q).drop 1 |>.dropLast`. -/
theorem IsFourLSubOneFamily.tilingKCount_eq {Q : Finset ℕ} (h : IsFourLSubOneFamily Q)
    (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let l := C.firstTooth
    let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - 2 * l) (k - 1) - tilingKCount C (n - 2 * l - 1) (k - 1) +
      tilingKCount C (n - q - 1) (k - 1) + tilingKCount C (n - q - l - 1) (k - 2) +
      tilingKCount C (n - q - 2 * l - 1) (k - 3) -
      tilingKCount C (n - q - 3 * l - 1) (k - 3) -
      tilingKCount C (n - q - 4 * l - 1) (k - 4) +
      ((ps.drop 1).dropLast.map fun p : ℕ ↦
        (tilingKCount C (n - q - 1 - p) (k - 2) : ℤ) -
          tilingKCount C (n - q - 2 * l - 1 - p) (k - 3)).sum := by
  rcases h.2.2 with ⟨hne, l₀, hp1, hpa, hcond⟩
  dsimp only; rw [show (combOfSet Q h.nonempty h.pos).firstTooth = l₀ from by
    rw [firstTooth_combOfSet_eq_head_allowedDiffList h.nonempty h.pos hne, hp1],
    theorem_4l_sub_one_tilingKCount_eq h.nonempty h.pos hne hp1 hpa hcond n k,
    list_sum_drop_dropLast_eq_fin]

/-- Theorem 7 (`T:4l-1`, `tilingCount` recurrence) for any `Q` satisfying `IsFourLSubOneFamily Q`,
in `List`-sum form over `(allowedDiffList Q).drop 1 |>.dropLast`. -/
theorem IsFourLSubOneFamily.tilingCount_eq {Q : Finset ℕ} (h : IsFourLSubOneFamily Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q h.nonempty h.pos; let l := C.firstTooth
    let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l then 1 else 0) + tilingCount C (n - 1) +
      tilingCount C (n - 2 * l) - tilingCount C (n - 2 * l - 1) +
      tilingCount C (n - q - 1) + tilingCount C (n - q - l - 1) +
      tilingCount C (n - q - 2 * l - 1) - tilingCount C (n - q - 3 * l - 1) -
      tilingCount C (n - q - 4 * l - 1) +
      ((ps.drop 1).dropLast.map fun p : ℕ ↦
        (tilingCount C (n - q - 1 - p) : ℤ) -
          tilingCount C (n - q - 2 * l - 1 - p)).sum := by
  rcases h.2.2 with ⟨hne, l₀, hp1, hpa, hcond⟩
  dsimp only; rw [show (combOfSet Q h.nonempty h.pos).firstTooth = l₀ from by
    rw [firstTooth_combOfSet_eq_head_allowedDiffList h.nonempty h.pos hne, hp1],
    theorem_4l_sub_one_tilingCount_eq h.nonempty h.pos hne hp1 hpa hcond n,
    list_sum_drop_dropLast_eq_fin]

/-- Theorem 7 (`T:4l-1`), case `(a)` specialization (`q = 4 * l - 1`) for `tilingKCount`,
matching the printed shifts `4l, 5l, 6l, 7l, 8l`. -/
theorem theorem_4l_sub_one_case_a_tilingKCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hq : maxSep Q = 4 * l - 1) (n k : ℤ) :
    let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l ∧ k = 1 then 1 else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - 2 * l) (k - 1) - tilingKCount C (n - 2 * l - 1) (k - 1) +
      tilingKCount C (n - 4 * l) (k - 1) + tilingKCount C (n - 5 * l) (k - 2) +
      tilingKCount C (n - 6 * l) (k - 3) - tilingKCount C (n - 7 * l) (k - 3) -
      tilingKCount C (n - 8 * l) (k - 4) +
      ∑ i : Fin (ps.length - 2),
        ((tilingKCount C (n - 4 * l - ps[i.1 + 1]'(by omega)) (k - 2) : ℤ) -
          tilingKCount C (n - 6 * l - ps[i.1 + 1]'(by omega)) (k - 3)) := by
  intro C ps; have hl1 := one_le_of_head_allowedDiffList hp1
  rw [theorem_4l_sub_one_tilingKCount_eq hQ hpos hne hp1 hpa (.inl hq) n k,
    show (maxSep Q : ℤ) = 4 * (l : ℤ) - 1 by omega]
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := fourL_case_a_shifts n l
  simp_rw [ha1, ha2]; rw [ha3, ha4, ha5, ha6, ha7]

/-- Theorem 7 (`T:4l-1`), case `(a)` specialization (`q = 4 * l - 1`) for `tilingCount`,
matching the printed shifts `4l, 5l, 6l, 7l, 8l`. -/
theorem theorem_4l_sub_one_case_a_tilingCount_eq {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) {l : ℕ}
    (hp1 : (allowedDiffList Q).head hne = l) (hpa : (allowedDiffList Q).getLast hne = 2 * l)
    (hq : maxSep Q = 4 * l - 1) (n : ℤ) :
    let C := combOfSet Q hQ hpos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) -
      (if n = 2 * l then 1 else 0) + tilingCount C (n - 1) +
      tilingCount C (n - 2 * l) - tilingCount C (n - 2 * l - 1) +
      tilingCount C (n - 4 * l) + tilingCount C (n - 5 * l) +
      tilingCount C (n - 6 * l) - tilingCount C (n - 7 * l) -
      tilingCount C (n - 8 * l) +
      ∑ i : Fin (ps.length - 2),
        ((tilingCount C (n - 4 * l - ps[i.1 + 1]'(by omega)) : ℤ) -
          tilingCount C (n - 6 * l - ps[i.1 + 1]'(by omega))) := by
  intro C ps; have hl1 := one_le_of_head_allowedDiffList hp1
  rw [theorem_4l_sub_one_tilingCount_eq hQ hpos hne hp1 hpa (.inl hq) n,
    show (maxSep Q : ℤ) = 4 * (l : ℤ) - 1 by omega]
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := fourL_case_a_shifts n l
  simp_rw [ha1, ha2]; rw [ha3, ha4, ha5, ha6, ha7]

private lemma fourL_ex {Q : Finset ℕ} (ps : List ℕ) (hne : ps ≠ []) (l : ℕ)
    (h : Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧ ps.Pairwise (· < ·) ∧
      ps.toFinset = allowedDiffs Q ∧ ps.head hne = l ∧ ps.getLast hne = 2 * l ∧
      (maxSep Q = 4 * l - 1 ∨ (maxSep Q < 4 * l - 1 ∧ 2 ≤ ps.length ∧
        ps[ps.length - 2]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)) ≤
          maxSep Q - 2 * l))) : IsFourLSubOneFamily Q := by
  rcases h with ⟨hQ, hpos, hs, hset, hp1, hpa, hcond⟩
  have had : allowedDiffList Q = ps := ((List.perm_ext_iff_of_nodup
    ((allowedDiffList_sorted Q).imp fun h ↦ ne_of_lt h) (hs.imp fun h ↦ ne_of_lt h)).mpr
      fun _ ↦ by rw [mem_allowedDiffList, ← hset, List.mem_toFinset]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ (lt_irrefl _ (lt_trans h1 h2)).elim) (allowedDiffList_sorted Q) hs
  subst had; exact ⟨hQ, hpos, hne, l, hp1, hpa, hcond.elim .inl fun ⟨a, b, c⟩ ↦ .inr ⟨a, b, c⟩⟩

/-- Every concrete `q ≤ 9` example listed for Theorem 7 (`Comb_R1.tex:864–866`) satisfies
`IsFourLSubOneFamily` (and hence the `tilingKCount` and `tilingCount` recurrences). -/
theorem theorem_4l_sub_one_examples_le_nine :
    ∀ Q ∈ ({ {3}, {1, 3, 5, 6}, {1, 5, 6, 7}, {1, 3, 5, 6, 7},
      {1, 2, 4, 5, 7, 8, 9} } : Finset (Finset ℕ)), IsFourLSubOneFamily Q := by
  intro Q hQ; simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  exacts [fourL_ex [1, 2] (by decide) 1 (by decide), fourL_ex [2, 4] (by decide) 2 (by decide),
    fourL_ex [2, 3, 4] (by decide) 2 (by decide), fourL_ex [2, 4] (by decide) 2 (by decide),
    fourL_ex [3, 6] (by decide) 3 (by decide)]

/-- Exhaustive classification for `q ≤ 9`: a set `Q` with `maxSep Q ≤ 9` satisfies
`IsFourLSubOneFamily Q` iff it is one of `{3}`, `{1, 3, 5, 6}`, `{1, 5, 6, 7}`, `{1, 3, 5, 6, 7}`,
or `{1, 2, 4, 5, 7, 8, 9}`. -/
theorem isFourLSubOneFamily_iff_le_nine {Q : Finset ℕ} (hq9 : maxSep Q ≤ 9) :
    IsFourLSubOneFamily Q ↔ Q ∈ ({ {3}, {1, 3, 5, 6}, {1, 5, 6, 7}, {1, 3, 5, 6, 7},
      {1, 2, 4, 5, 7, 8, 9} } : Finset (Finset ℕ)) := by
  refine ⟨fun h ↦ ?_, theorem_4l_sub_one_examples_le_nine Q⟩
  rcases h with ⟨hQ, hpos, hne, l, hp1, hpa, hcond⟩
  obtain ⟨hl1, ha2, hq3l, _, h0, hlast⟩ := fourL_bounds hp1 hpa hcond
  have hsub_ad : ∀ d ∈ allowedDiffs Q, l ≤ d ∧ d ≤ 2 * l := fun d hd ↦ by
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr hd) with ⟨k, hk, rfl⟩
    exact ⟨h0 ▸ allowedDiffList_mono (by omega) hk (Nat.zero_le k),
      hlast ▸ allowedDiffList_mono hk (by omega) (by omega)⟩
  have hmem_l := mem_allowedDiffList.mp (hp1 ▸ List.head_mem hne)
  have hmem_2l := mem_allowedDiffList.mp (hpa ▸ List.getLast_mem hne)
  have hQ_sdiff : ∀ q0 S, maxSep Q = q0 → S ⊆ allowedDiffs Q → allowedDiffs Q ⊆ S →
      Q = Finset.Icc 1 q0 \ S := fun q0 S hq0 h1 h2 ↦ by
    rw [← Finset.Subset.antisymm h2 h1]; ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, mem_allowedDiffs]
    exact ⟨fun hx ↦ ⟨⟨hpos x hx, hq0 ▸ le_maxSep_of_mem hx⟩, fun h' ↦ h'.2.2 hx⟩,
      fun ⟨⟨h1', h2'⟩, hn⟩ ↦ by by_contra hxQ; exact hn ⟨h1', hq0 ▸ h2', hxQ⟩⟩
  have hpair : ∀ q0, maxSep Q = q0 →
      (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≤ l →
      Q = Finset.Icc 1 q0 \ {l, 2 * l} := fun q0 hq0 _ ↦
    hQ_sdiff q0 {l, 2 * l} hq0 (by simp [Finset.insert_subset_iff, hmem_l, hmem_2l]) fun d hd ↦ by
      rcases List.getElem_of_mem (mem_allowedDiffList.mpr hd) with ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (by omega : k ≤ (allowedDiffList Q).length - 1) with rfl | _
      · exact mem_insert_of_mem (mem_singleton.mpr hlast)
      · have := allowedDiffList_mono hk (by omega) (by omega : k ≤ (allowedDiffList Q).length - 2)
        have := hsub_ad _ hd; simp; omega
  have hpen_lt : (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) < 2 * l :=
    hlast ▸ allowedDiffList_strictMono (by omega) (by omega) (by omega)
  rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl
  · simp [show Q = {3} by
      rw [hpair 3 (by rcases hcond with h1 | ⟨h1, _⟩ <;> omega) (by omega)]; decide]
  · rcases hcond with hq7 | ⟨_, _, _⟩
    · by_cases h3 : 3 ∈ allowedDiffs Q
      · simp [show Q = {1, 5, 6, 7} by rw [hQ_sdiff 7 {2, 3, 4} hq7 (by
          simp [Finset.insert_subset_iff, hmem_l, hmem_2l, h3]) (fun d hd ↦ by
            have := hsub_ad d hd; simp; omega)]; decide]
      · have : (allowedDiffList Q)[(allowedDiffList Q).length - 2]'(by omega) ≠ 3 :=
          fun h ↦ h3 (h ▸ mem_allowedDiffList.mp (List.getElem_mem _))
        simp [show Q = {1, 3, 5, 6, 7} by rw [hpair 7 hq7 (by omega)]; decide]
    · simp [show Q = {1, 3, 5, 6} by rw [hpair 6 (by omega) (by omega)]; decide]
  · rcases hcond with _ | ⟨_, _, _⟩; · omega
    simp [show Q = {1, 2, 4, 5, 7, 8, 9} by rw [hpair 9 (by omega) (by omega)]; decide]

end Theorem7

end Papers.arxiv_2210_08167
