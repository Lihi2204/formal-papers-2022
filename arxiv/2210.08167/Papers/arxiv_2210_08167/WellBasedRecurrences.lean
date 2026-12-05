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

public import Papers.arxiv_2210_08167.CommonNodeBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Well-Based Sequence Recurrences and Generating Function (`arXiv:2210.08167`)

Formalizes state-cover injectivity in the metatile digraph, the $\sigma_i$ suffix states for
any disallowed-separation set $\mathcal{Q}$, Theorem 4.4 (`T:wb`, equations `e:wbn` and `e:wbnk`),
and Corollary 4.5 (`e:wbgf`) for the rational generating function of $S_n$.

Source (`Comb_01.tex`): Section 4, lines 605–687.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### State-Cover Injectivity and Transition Characterization -/

section StateCoverInj

private lemma eq_zero_of_stateCovered_eq_zero {M : ℕ} {s : MetatileState} (hs : s.length ≤ M)
    (h : stateCovered M s = stateCovered M .zero) : s = .zero := by
  cases s with | zero => rfl | nonempty bs hh _ =>
    have : 0 < bs.length := List.length_pos_of_ne_nil fun h0 ↦ by subst h0; cases hh
    exact (stateCovered_eq_Icc_iff hs (by simp_all; omega) (h.trans (stateCovered_zero M))).2
private lemma length_le_of_stateCovered_eq {M : ℕ} {b₁ b₂ : List Bool} {hh₁ hl₁ hh₂ hl₂}
    (h₂ : (MetatileState.nonempty b₂ hh₂ hl₂).length ≤ M)
    (hcov : stateCovered M (.nonempty b₁ hh₁ hl₁) = stateCovered M (.nonempty b₂ hh₂ hl₂)) :
    b₂.length ≤ b₁.length := by
  by_contra hlt; push Not at hlt; have : b₂.length ≤ M := by simpa using h₂
  exact pos_notMem_stateCovered h₂ <| by
    simpa [hcov] using Icc_lt_pos_subset_stateCovered M (.nonempty b₁ hh₁ hl₁)
      (mem_Icc.mpr ⟨by omega, by simp; omega⟩)

/-- Two digraph states of length at most `M` with identical `stateCovered M` sets are equal. -/
theorem metatileState_inj_stateCovered {M : ℕ} {s₁ s₂ : MetatileState} (h₁ : s₁.length ≤ M)
    (h₂ : s₂.length ≤ M) (hcov : stateCovered M s₁ = stateCovered M s₂) : s₁ = s₂ := by
  cases s₁ with
  | zero => exact (eq_zero_of_stateCovered_eq_zero h₂ hcov.symm).symm
  | nonempty b₁ hh₁ hl₁ => cases s₂ with
    | zero => exact eq_zero_of_stateCovered_eq_zero h₁ hcov
    | nonempty b₂ hh₂ hl₂ =>
      have hlen := le_antisymm
        (length_le_of_stateCovered_eq h₁ hcov.symm) (length_le_of_stateCovered_eq h₂ hcov)
      simp only [MetatileState.length_nonempty] at h₁ h₂
      suffices b₁ = b₂ by subst this; rfl
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ Bool.eq_iff_iff.mpr ?_
      let z := M + 1 - b₁.length + i
      simpa [mem_stateCovered_iff, show 1 ≤ z by omega, show z ≤ M by omega,
        show ¬ z ≤ M - b₁.length by omega, show ¬ z ≤ M - b₂.length by omega,
        show z - (M + 1 - b₁.length) = i by omega, show z - (M + 1 - b₂.length) = i by omega,
        List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using Finset.ext_iff.mp hcov z

/-- Any target state `t` matching `stateCovered s.length s ∪ tileCells C (1, a)` at length
`s.length + stepLength C s a` equals `nextState C s a`. -/
theorem nextState_eq_of_stateCovered {C : Comb} {s t : MetatileState}
    (hs : s.length ≤ C.length - 1) (a : TileStep) (ht : t.length ≤ s.length + stepLength C s a)
    (hcov : stateCovered (s.length + stepLength C s a) t =
      stateCovered s.length s ∪ tileCells C (1, a)) : nextState C s a = t := by
  rcases stateCovered_nextState C hs le_rfl a with ⟨hl, -, hc⟩
  rw [show s.length + 1 - s.length = 1 by omega] at hc
  exact metatileState_inj_stateCovered hl ht (hc.trans hcov.symm)

end StateCoverInj

/-! ### Suffix States and $\sigma_i$ Digraph Nodes -/

section SigmaStates

/-- Nonemptiness extracted from `IsWellBased Q`. -/
theorem IsWellBased.nonempty {Q : Finset ℕ} (h : IsWellBased Q) : Q.Nonempty := h.1
/-- Positivity of elements extracted from `IsWellBased Q`. -/
theorem IsWellBased.pos {Q : Finset ℕ} (h : IsWellBased Q) : ∀ x ∈ Q, 1 ≤ x := h.2.1

private lemma head?_drop_combMask {C : Comb} {p : ℕ} (hp : p < C.length) (hn : p ∉ C.cells) :
    ((combMask C).drop p).head? = some false := by
  rw [List.head?_eq_getElem?, List.getElem?_drop, add_zero, getElem?_combMask,
    ite_eq_left_iff.mpr fun h ↦ (h hp).elim]; simp [hn]
private lemma getLast?_drop_combMask {C : Comb} {p : ℕ} (hp : p < C.length) :
    ((combMask C).drop p).getLast? = some true := by
  rw [List.getLast?_eq_getElem?, List.length_drop, length_combMask, List.getElem?_drop,
    show p + (C.length - p - 1) = C.length - 1 by omega, getElem?_combMask,
    ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]; simp [C.length_sub_one_mem_cells]

/-- Digraph state from `combMask C` after dropping `p` cells (`p < C.length`, `p ∉ C.cells`). -/
def suffixState (C : Comb) (p : ℕ) (hp_lt : p < C.length) (hp_not : p ∉ C.cells) :
    MetatileState :=
  .nonempty ((combMask C).drop p) (head?_drop_combMask hp_lt hp_not) (getLast?_drop_combMask hp_lt)

@[simp] theorem length_suffixState (C : Comb) (p : ℕ) (hp_lt : p < C.length) (hp_not) :
    (suffixState C p hp_lt hp_not).length = C.length - p := by simp [suffixState]
@[simp] theorem suffixState_ne_zero (C : Comb) (p : ℕ) (hp_lt : p < C.length) (hp_not) :
    suffixState C p hp_lt hp_not ≠ .zero := by simp [suffixState]
theorem length_suffixState_le (C : Comb) (p : ℕ) (hp_lt : p < C.length) (hp_not : p ∉ C.cells) :
    (suffixState C p hp_lt hp_not).length ≤ C.length - 1 := by
  have : p ≠ 0 := fun h ↦ hp_not (h.symm ▸ C.zero_mem_cells); simp; omega
theorem stateBit_suffixState (C : Comb) (p : ℕ) (hp_lt : p < C.length) (hp_not) (i : ℕ) :
    stateBit (suffixState C p hp_lt hp_not) i =
      if p + i < C.length then decide (p + i ∈ C.cells) else false := by
  simp only [suffixState, stateBit_nonempty, List.getElem?_drop, getElem?_combMask]
  split_ifs <;> rfl
theorem mem_stateCovered_suffixState {C : Comb} {p : ℕ} (hp_lt : p < C.length)
    (hp_not : p ∉ C.cells) {M z : ℕ} : z ∈ stateCovered M (suffixState C p hp_lt hp_not) ↔
      1 ≤ z ∧ z ≤ M ∧ (z ≤ M - (C.length - p) ∨ p + (z - (M + 1 - (C.length - p))) ∈ C.cells) := by
  rw [mem_stateCovered_iff, length_suffixState, stateBit_suffixState]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr_right ?_
  split_ifs <;> [simp; exact ⟨by simp, fun m ↦ absurd (C.lt_length_of_mem_cells m) (by omega)⟩]
theorem mem_stateCovered_suffixState_self {C : Comb} {p : ℕ} (hp_lt : p < C.length)
    (hp_not : p ∉ C.cells) {z : ℕ} :
    z ∈ stateCovered (C.length - p) (suffixState C p hp_lt hp_not) ↔
      1 ≤ z ∧ z ≤ C.length - p ∧ p + (z - 1) ∈ C.cells := by
  rw [mem_stateCovered_suffixState hp_lt hp_not, Nat.sub_self,
    show C.length - p + 1 - (C.length - p) = 1 by omega]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.elim (by omega) id⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, .inr h3⟩⟩

private lemma allowedDiff_mem_of_idx {Q : Finset ℕ} {i : ℕ} (hi : i < (allowedDiffList Q).length) :
    1 ≤ (allowedDiffList Q)[i] ∧ (allowedDiffList Q)[i] ≤ maxSep Q ∧ (allowedDiffList Q)[i] ∉ Q :=
  mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem hi))
private lemma allowedDiffList_strictMono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i < j) :
    (allowedDiffList Q)[i] < (allowedDiffList Q)[j] :=
  List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q) i j hi hj hij
private lemma notMem_allowedDiffs_of_between {Q : Finset ℕ} {i : Fin (allowedDiffList Q).length}
    {d : ℕ} (hgt : (allowedDiffList Q)[i.1] < d)
    (hlt : ∀ hi : i.1 + 1 < (allowedDiffList Q).length, d < (allowedDiffList Q)[i.1 + 1]) :
    d ∉ allowedDiffs Q := fun hm ↦ by
  rcases List.getElem_of_mem (mem_allowedDiffList.mpr hm) with ⟨k, hk, rfl⟩
  rcases lt_or_gt_of_ne (show k ≠ i.1 from fun h ↦ by subst h; omega) with h1 | h1
  · exact absurd (allowedDiffList_strictMono hk i.2 h1) (by omega)
  · have hi : i.1 + 1 < (allowedDiffList Q).length := by omega
    have := hlt hi; have : k ≠ i.1 + 1 := fun h ↦ by subst h; omega
    exact absurd (allowedDiffList_strictMono hi hk (by omega)) (by omega)

section
variable (Q : Finset ℕ) (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)

private lemma combOfSet_lt_idx (i : Fin (allowedDiffList Q).length) :
    (allowedDiffList Q)[i.1] < (combOfSet Q hQ hpos).length := by
  rw [length_combOfSet]; exact Nat.lt_succ_of_le (allowedDiff_mem_of_idx i.2).2.1
private lemma combOfSet_notMem_idx (i : Fin (allowedDiffList Q).length) :
    (allowedDiffList Q)[i.1] ∉ (combOfSet Q hQ hpos).cells := by
  rw [cells_combOfSet, mem_combCells]; push Not
  exact ⟨by have := (allowedDiff_mem_of_idx i.2).1; omega, (allowedDiff_mem_of_idx i.2).2.2⟩

/-- The `0`-indexed digraph state $\sigma_{i+1}$ (`i : Fin (allowedDiffList Q).length`). -/
def sigmaState (i : Fin (allowedDiffList Q).length) : MetatileState :=
  suffixState (combOfSet Q hQ hpos) (allowedDiffList Q)[i.1]
    (combOfSet_lt_idx Q hQ hpos i) (combOfSet_notMem_idx Q hQ hpos i)

@[simp] theorem length_sigmaState (i : Fin (allowedDiffList Q).length) :
    (sigmaState Q hQ hpos i).length = maxSep Q + 1 - (allowedDiffList Q)[i.1] := by
  rw [sigmaState, length_suffixState, length_combOfSet]
@[simp] theorem sigmaState_ne_zero (i : Fin (allowedDiffList Q).length) :
    sigmaState Q hQ hpos i ≠ .zero := by simp [sigmaState]
theorem length_sigmaState_le (i : Fin (allowedDiffList Q).length) :
    (sigmaState Q hQ hpos i).length ≤ (combOfSet Q hQ hpos).length - 1 :=
  length_suffixState_le _ _ _ _
theorem sigmaState_injective : Function.Injective (sigmaState Q hQ hpos) := fun i j hij ↦ by
  have hlen := congrArg MetatileState.length hij; simp only [length_sigmaState] at hlen
  have := (allowedDiff_mem_of_idx i.2).2.1; have := (allowedDiff_mem_of_idx j.2).2.1
  exact Fin.ext ((List.Nodup.getElem_inj_iff (allowedDiffList_sorted Q).nodup).mp (by omega))
@[simp] theorem sigmaState_inj {i j : Fin (allowedDiffList Q).length} :
    sigmaState Q hQ hpos i = sigmaState Q hQ hpos j ↔ i = j :=
  (sigmaState_injective Q hQ hpos).eq_iff
@[simp] theorem stepLength_sigmaState_square (i : Fin (allowedDiffList Q).length) :
    stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .square = 0 := by
  rw [sigmaState, suffixState, stepLength_nonempty_square]
@[simp] theorem stepLength_sigmaState_comb (i : Fin (allowedDiffList Q).length) :
    stepLength (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .comb = (allowedDiffList Q)[i.1] := by
  rw [sigmaState, suffixState, stepLength_nonempty_comb, List.length_drop, length_combMask,
    length_combOfSet]; have := (allowedDiff_mem_of_idx i.2).2.1; omega
theorem stateBit_sigmaState (i : Fin (allowedDiffList Q).length) (k : ℕ) :
    stateBit (sigmaState Q hQ hpos i) k = if (allowedDiffList Q)[i.1] + k < maxSep Q + 1 then
      decide ((allowedDiffList Q)[i.1] + k ∈ (combOfSet Q hQ hpos).cells) else false := by
  rw [sigmaState, stateBit_suffixState, length_combOfSet]
end

section
variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)

theorem mem_stateCovered_sigmaState (i : Fin (allowedDiffList Q).length) {M z : ℕ} :
    z ∈ stateCovered M (sigmaState Q hQ hpos i) ↔ 1 ≤ z ∧ z ≤ M ∧
      (z ≤ M - (maxSep Q + 1 - (allowedDiffList Q)[i.1]) ∨ (allowedDiffList Q)[i.1] +
        (z - (M + 1 - (maxSep Q + 1 - (allowedDiffList Q)[i.1]))) ∈
          (combOfSet Q hQ hpos).cells) := by
  rw [sigmaState]; simpa [length_combOfSet] using mem_stateCovered_suffixState
    (combOfSet_lt_idx Q hQ hpos i) (combOfSet_notMem_idx Q hQ hpos i)
theorem mem_stateCovered_sigmaState_self (i : Fin (allowedDiffList Q).length) {z : ℕ} :
    z ∈ stateCovered (maxSep Q + 1 - (allowedDiffList Q)[i.1]) (sigmaState Q hQ hpos i) ↔
      1 ≤ z ∧ z ≤ maxSep Q + 1 - (allowedDiffList Q)[i.1] ∧
        (allowedDiffList Q)[i.1] + (z - 1) ∈ (combOfSet Q hQ hpos).cells := by
  rw [sigmaState]; simpa [length_combOfSet] using mem_stateCovered_suffixState_self
    (combOfSet_lt_idx Q hQ hpos i) (combOfSet_notMem_idx Q hQ hpos i)
private lemma mem_combOfSet_cells_iff {x : ℕ} : x ∈ (combOfSet Q hQ hpos).cells ↔
    x = 0 ∨ (1 ≤ x ∧ x ≤ maxSep Q ∧ x ∉ allowedDiffs Q) := by
  rw [cells_combOfSet, mem_combCells, mem_allowedDiffs]
  exact or_congr_right ⟨fun h ↦ ⟨hpos x h, le_maxSep_of_mem h, fun hm ↦ hm.2.2 h⟩,
    fun ⟨h1, h2, hn⟩ ↦ by by_contra hq; exact hn ⟨h1, h2, hq⟩⟩
private lemma mem_combOfSet_of_between (i : Fin (allowedDiffList Q).length) {x : ℕ}
    (h1 : (allowedDiffList Q)[i.1] < x) (h2 : ∀ hi : i.1 + 1 < (allowedDiffList Q).length,
      x < (allowedDiffList Q)[i.1 + 1]) (hx : x ≤ maxSep Q) : x ∈ (combOfSet Q hQ hpos).cells :=
  (mem_combOfSet_cells_iff hQ hpos).mpr <| .inr ⟨by have := (allowedDiff_mem_of_idx i.2).1; omega,
    hx, notMem_allowedDiffs_of_between h1 h2⟩
private lemma mem_tileCells_comb_one_iff {z : ℕ} : z ∈ tileCells (combOfSet Q hQ hpos) (1, .comb) ↔
    1 ≤ z ∧ z ≤ maxSep Q + 1 ∧ (z = 1 ∨ z - 1 ∉ allowedDiffs Q) := by
  rw [tileCells_comb, mem_image]; refine ⟨fun ⟨c, hc, hcz⟩ ↦ ?_, fun ⟨_, _, hor⟩ ↦ ⟨z - 1,
    (mem_combOfSet_cells_iff hQ hpos).mpr (if hz : z = 1 then .inl (by omega) else
      .inr ⟨by omega, by omega, hor.resolve_left hz⟩), by omega⟩⟩
  rcases (mem_combOfSet_cells_iff hQ hpos).mp hc with rfl | ⟨_, _, hn⟩ <;>
    [exact ⟨by omega, by omega, .inl (by omega)⟩;
     exact ⟨by omega, by omega, .inr (by simpa [← hcz] using hn)⟩]
private lemma stateCovered_sigmaState_zero (ha : 0 < (allowedDiffList Q).length) :
    stateCovered (maxSep Q + 1) (sigmaState Q hQ hpos ⟨0, ha⟩) =
      tileCells (combOfSet Q hQ hpos) (1, .comb) := by
  have ⟨_, _, _⟩ := allowedDiff_mem_of_idx ha; set p₀ := (allowedDiffList Q)[0]; ext z
  rw [mem_stateCovered_sigmaState hQ hpos ⟨0, ha⟩, mem_tileCells_comb_one_iff hQ hpos]; dsimp only
  rw [show maxSep Q + 1 - (maxSep Q + 1 - p₀) = p₀ by omega,
    show maxSep Q + 1 + 1 - (maxSep Q + 1 - p₀) = p₀ + 1 by omega]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; by_cases hzp : z ≤ p₀
  · simp only [hzp, true_or, true_iff]; refine if hz : z = 1 then .inl hz else .inr fun hm ↦ ?_
    rcases List.getElem_of_mem (mem_allowedDiffList.mpr hm) with ⟨k, hk, _⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0 <;>
      [omega; exact absurd (allowedDiffList_strictMono ha hk hk0) (by omega)]
  · rw [show p₀ + (z - (p₀ + 1)) = z - 1 by omega, mem_combOfSet_cells_iff hQ hpos]
    simp only [hzp, false_or]; exact ⟨fun h ↦ h.elim (by omega) fun h' ↦ .inr h'.2.2,
      fun h ↦ .inr ⟨by omega, by omega, h.resolve_left (by omega)⟩⟩

/-- From `.zero`, stepping by `.comb` reaches `sigmaState 0` when `allowedDiffList Q ≠ []`. -/
theorem nextState_zero_comb_eq_sigmaState (ha : 0 < (allowedDiffList Q).length) :
    nextState (combOfSet Q hQ hpos) .zero .comb = sigmaState Q hQ hpos ⟨0, ha⟩ := by
  refine nextState_eq_of_stateCovered (by simp) .comb (by simp) ?_
  simpa [stateCovered_zero] using stateCovered_sigmaState_zero hQ hpos ha

/-- When `allowedDiffs Q = ∅`, stepping from `.zero` by `.comb` returns to `.zero`. -/
theorem nextState_zero_comb_of_allowedDiffs_empty (hdiff : allowedDiffs Q = ∅) :
    nextState (combOfSet Q hQ hpos) .zero .comb = .zero := by
  refine nextState_eq_of_stateCovered (by simp) .comb (by simp) ?_
  rw [MetatileState.length_zero, zero_add, stepLength_zero_comb, stateCovered_zero,
    stateCovered_zero, Icc_eq_empty_of_lt Nat.zero_lt_one, empty_union, length_combOfSet]
  ext z; rw [mem_Icc, mem_tileCells_comb_one_iff hQ hpos, hdiff]; simp

/-- For `i + 1 < a`, stepping from `sigmaState i` by `.square` advances to `sigmaState (i + 1)`. -/
theorem nextState_sigmaState_square_succ {i : Fin (allowedDiffList Q).length}
    (hi : i.1 + 1 < (allowedDiffList Q).length) :
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .square =
      sigmaState Q hQ hpos ⟨i.1 + 1, hi⟩ := by
  have hpp' := allowedDiffList_strictMono i.2 hi (Nat.lt_succ_self i.1)
  have hp'q := (allowedDiff_mem_of_idx hi).2.1; have hp1 := (allowedDiff_mem_of_idx i.2).1
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos i) .square (by simp; omega) ?_
  rw [length_sigmaState, stepLength_sigmaState_square, add_zero, tileCells_square]; ext z
  rw [mem_stateCovered_sigmaState hQ hpos ⟨i.1 + 1, hi⟩, mem_union,
    mem_stateCovered_sigmaState_self hQ hpos i, mem_singleton]; dsimp only
  set p := (allowedDiffList Q)[i.1]; set p' := (allowedDiffList Q)[i.1 + 1]
  rw [show maxSep Q + 1 - p - (maxSep Q + 1 - p') = p' - p by omega,
    show maxSep Q + 1 - p + 1 - (maxSep Q + 1 - p') = p' - p + 1 by omega]
  by_cases hz : z = 1
  · subst hz; simp only [le_rfl, true_and, or_true, iff_true]; exact ⟨by omega, .inl (by omega)⟩
  · simp only [eq_false hz, or_false]; refine and_congr_right fun hz1 ↦ and_congr_right fun _ ↦ ?_
    by_cases hle : z ≤ p' - p
    · simp only [hle, true_or, true_iff]
      exact mem_combOfSet_of_between hQ hpos i (by omega) (fun _ ↦ by omega) (by omega)
    · simp only [hle, false_or, show p' + (z - (p' - p + 1)) = p + (z - 1) by omega]

/-- At `i + 1 = a`, stepping from `sigmaState i` by `.square` returns to `.zero`. -/
theorem nextState_sigmaState_square_last {i : Fin (allowedDiffList Q).length}
    (hi : i.1 + 1 = (allowedDiffList Q).length) :
    nextState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos i) .square = .zero := by
  have ⟨hp1, hpq, _⟩ := allowedDiff_mem_of_idx i.2
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hQ hpos i) .square (by simp) ?_
  rw [length_sigmaState, stepLength_sigmaState_square, add_zero, stateCovered_zero]; ext z
  rw [mem_Icc, mem_union, mem_stateCovered_sigmaState_self hQ hpos i, tileCells_square,
    mem_singleton]; by_cases hz : z = 1
  · subst hz; simp [show 1 ≤ maxSep Q + 1 - (allowedDiffList Q)[i.1] by omega]
  · simp only [eq_false hz, or_false]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, mem_combOfSet_of_between hQ
      hpos i (by omega) (fun _ ↦ by omega) (by omega)⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
end

/-- For a well-based set `Q`, stepping from any `sigmaState i` by `.comb` returns to
`sigmaState 0`. -/
theorem nextState_sigmaState_comb_of_isWellBased {Q : Finset ℕ} (hwb : IsWellBased Q)
    (ha : 0 < (allowedDiffList Q).length) (i : Fin (allowedDiffList Q).length) :
    nextState (combOfSet Q hwb.nonempty hwb.pos) (sigmaState Q hwb.nonempty hwb.pos i) .comb =
      sigmaState Q hwb.nonempty hwb.pos ⟨0, ha⟩ := by
  have hpd := mem_allowedDiffList.mp (List.getElem_mem i.2)
  have hpq := (allowedDiff_mem_of_idx i.2).2.1; have hp₀q := (allowedDiff_mem_of_idx ha).2.1
  refine nextState_eq_of_stateCovered (length_sigmaState_le Q hwb.1 hwb.2.1 i) .comb
    (by simp; omega) ?_
  rw [length_sigmaState, stepLength_sigmaState_comb, show maxSep Q + 1 - (allowedDiffList Q)[i.1] +
    (allowedDiffList Q)[i.1] = maxSep Q + 1 by omega, stateCovered_sigmaState_zero hwb.1 hwb.2.1 ha]
  refine (union_eq_right.mpr fun z hz ↦ ?_).symm
  rcases (mem_stateCovered_sigmaState_self hwb.1 hwb.2.1 i).mp hz with ⟨hz1, _, hm⟩
  refine (mem_tileCells_comb_one_iff hwb.1 hwb.2.1).mpr ⟨hz1, by omega, if hz : z = 1 then .inl hz
    else .inr fun hd ↦ ?_⟩; rw [cells_combOfSet, mem_combCells] at hm
  exact hm.elim (fun h0 ↦ by have := (mem_allowedDiffs.mp hpd).1; omega) (hwb.2.2 _ hpd _ hd)

end SigmaStates

/-! ### Well-Based Digraph Classification and Theorem 4.4 (`T:wb`) -/

section Theorem4_4

private lemma walkTrace_snoc (C : Comb) (v : MetatileState) : ∀ xs a,
    walkTrace C v (xs ++ [a]) = walkTrace C v xs ++ [walkState C v (xs ++ [a])]
  | [], _ => by simp
  | _ :: _, _ => by simp only [List.cons_append, walkTrace_cons, walkState_cons, walkTrace_snoc]

section
variable {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)

private lemma walk_replicate_square : ∀ (j : ℕ) (hj : j < (allowedDiffList Q).length),
    walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hj⟩)
      (List.replicate j .square) = sigmaState Q hQ hpos ⟨j, hj⟩ ∧
    walkLengthFrom (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hj⟩)
      (List.replicate j .square) = 0
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := walk_replicate_square j (by omega)
    rw [List.replicate_succ', walkState_append, walkLengthFrom_append, ih.1, ih.2, zero_add,
      walkState_cons, walkState_nil, walkLengthFrom_cons, walkLengthFrom_nil, add_zero,
      stepLength_sigmaState_square, nextState_sigmaState_square_succ hQ hpos (by dsimp; omega)]
    exact ⟨rfl, rfl⟩
private lemma sum_metatile_of_allowedDiffs_empty (ha : ¬ 0 < (allowedDiffList Q).length)
    (f : ℕ → ℕ → ℤ) : ∃ _inst : Fintype (Metatile (combOfSet Q hQ hpos)),
      (∑ M : Metatile (combOfSet Q hQ hpos), f M.1 M.2.1.numCombs) =
        f 1 0 + f (maxSep Q + 1) 1 := by
  set C := combOfSet Q hQ hpos
  have hg : C.gaps = [] := by_contra fun hne ↦ ((gaps_nonempty_iff_allowedDiffs_nonempty hQ
    hpos).mp hne).ne_empty (card_eq_zero.mp (by rw [← length_allowedDiffList]; omega))
  let M₁ : Metatile C := ⟨1, squareMetatile C, isMetatile_squareMetatile C⟩
  let M₂ : Metatile C := ⟨C.length, combAllSquaresMetatile C, isMetatile_combAllSquaresMetatile C⟩
  have hne : M₁ ≠ M₂ := fun h ↦ by
    have := maxSep_pos hQ hpos; exact absurd (congrArg Sigma.fst h) (by simp [M₁, M₂, C]; omega)
  let _inst : Fintype (Metatile C) :=
    @Fintype.ofFinite _ (Set.finite_univ_iff.mp ((finite_metatile_iff C).mpr (Or.inl hg)))
  exact ⟨_inst, by
    rw [show (univ : Finset (Metatile C)) = {M₁, M₂} by
      ext M; simpa [M₁, M₂] using metatile_eq_of_gaps_nil hg M, sum_pair hne]
    simp [M₁, M₂, C, length_combOfSet]⟩
private lemma walkTrace_replicate_square_props {n : ℕ} (hn : n < (allowedDiffList Q).length) :
    let C := combOfSet Q hQ hpos; let σ₀ := sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt hn⟩
    (walkTrace C σ₀ (List.replicate n .square)).Nodup ∧
      ∀ s ∈ walkTrace C σ₀ (List.replicate n .square), s ≠ .zero := by
  refine ⟨List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun a b ha hb _ heq ↦ ?_),
    fun s hs ↦ ?_⟩
  · rw [length_walkTrace, List.length_replicate] at ha hb
    simp only [getElem_walkTrace, List.take_replicate, Nat.min_eq_left (by omega : a ≤ n),
      Nat.min_eq_left (by omega : b ≤ n), (walk_replicate_square hQ hpos a (by omega)).1,
      (walk_replicate_square hQ hpos b (by omega)).1, sigmaState_inj] at heq
    exact absurd (Fin.mk.inj heq) (by omega)
  · rcases mem_walkTrace_iff.mp hs with ⟨m, hm, rfl⟩; rw [List.length_replicate] at hm
    simp [List.take_replicate, Nat.min_eq_left hm, (walk_replicate_square hQ hpos m (by omega)).1]
private def wbOuterEquivFin (ha : 0 < (allowedDiffList Q).length) :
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
      simpa [walkTrace_cons, nextState_square,
        List.dropLast_cons_of_ne_nil (walkTrace_ne_nil _ _ _)] using hc.dropLast_nodup
    · exact absurd (mem_walkTrace_iff.mpr
        ⟨1, by simp, by simp [nextState_zero_comb_eq_sigmaState hQ hpos ha]⟩) hnz
  right_inv _ := Subsingleton.elim _ _
private lemma wb_common_p2_spec (ha : 0 < (allowedDiffList Q).length) :
    let C := combOfSet Q hQ hpos; let v := sigmaState Q hQ hpos ⟨0, ha⟩
    let p₂ := List.replicate (allowedDiffList Q).length TileStep.square
    walkState C v p₂ = .zero ∧ IsSimpleWalk C v p₂ ∧ walkLengthFrom C v p₂ = 0 := by
  let a := (allowedDiffList Q).length
  have hp2 : List.replicate a TileStep.square = List.replicate (a - 1) .square ++ [.square] :=
    by rw [← List.replicate_succ', Nat.sub_add_cancel ha]
  have hr := walk_replicate_square hQ hpos (a - 1) (by omega)
  have hend : walkState (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, ha⟩)
      (List.replicate a .square) = .zero := by
    rw [hp2, walkState_append, hr.1, walkState_cons, walkState_nil]
    exact nextState_sigmaState_square_last hQ hpos (by dsimp [a]; omega)
  have hp := walkTrace_replicate_square_props hQ hpos (n := a - 1) (by omega)
  exact ⟨hend, isSimpleWalk_iff.mpr (by
      rw [hp2, walkTrace_snoc, ← hp2, hend, List.nodup_append]
      exact ⟨hp.1, List.nodup_singleton _, fun _ h₁ _ h₂ ↦ List.mem_singleton.mp h₂ ▸ hp.2 _ h₁⟩),
    by rw [hp2, walkLengthFrom_append, hr.2, zero_add, hr.1, walkLengthFrom_cons,
      walkLengthFrom_nil, add_zero, stepLength_sigmaState_square]⟩
private lemma wb_inner_walkLengthFrom (i : Fin (allowedDiffList Q).length) :
    walkLengthFrom (combOfSet Q hQ hpos) (sigmaState Q hQ hpos ⟨0, Nat.zero_lt_of_lt i.2⟩)
      (List.replicate i.1 .square ++ [.comb]) = (allowedDiffList Q)[i.1] := by
  have hr := walk_replicate_square hQ hpos i.1 i.2
  simp [walkLengthFrom_append, hr.2, hr.1]
private lemma wb_common_walkLength (ha : 0 < (allowedDiffList Q).length) :
    walkLength (combOfSet Q hQ hpos) ([.comb] ++ List.replicate (allowedDiffList Q).length
      .square) = maxSep Q + 1 := by
  rw [List.singleton_append, walkLength_cons, stepLength_zero_comb,
    nextState_zero_comb_eq_sigmaState hQ hpos ha, length_combOfSet,
    (wb_common_p2_spec hQ hpos ha).2.2, add_zero]
private lemma sepFreeCount_at (m : ℕ) {z : ℤ} (hz : z = (m : ℤ) + maxSep Q) :
    (tilingCount (combOfSet Q hQ hpos) z : ℤ) = sepFreeCount Q m := by
  subst hz; rw [sepFreeCount_eq_tilingCount hQ hpos m]
private lemma sepFreeKCount_at (m : ℕ) (l : ℤ) {z : ℤ} (hz : z = (m : ℤ) + maxSep Q) :
    (tilingKCount (combOfSet Q hQ hpos) z l : ℤ) = sepFreeKCount Q m l := by
  subst hz; rw [sepFreeKCount_eq_tilingKCount hQ hpos m l]
end

section
variable {Q : Finset ℕ} (hwb : IsWellBased Q)

private lemma isCommonNode_sigmaState_zero (ha : 0 < (allowedDiffList Q).length) :
    IsCommonNode (combOfSet Q hwb.1 hwb.2.1) (sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩) := by
  set σ := sigmaState Q hwb.1 hwb.2.1; set S : Finset MetatileState := insert .zero (univ.image σ)
  have hmem : ∀ i, σ i ∈ S := fun i ↦ mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have h0c := nextState_zero_comb_eq_sigmaState hwb.1 hwb.2.1 ha
  refine isCommonNode_of_finset_measure S (mem_insert_self _ _) (reachableFromZero_iff.mpr
    ⟨[.comb], by rw [walkState_cons, walkState_nil, h0c]⟩) (sigmaState_ne_zero _ _ _ _) ?_
    MetatileState.length ?_
  · rintro s hs step; rcases mem_insert.mp hs with rfl | hs_img
    · cases step <;> [rw [nextState_square, MetatileState.stepSquare_zero]; rw [h0c]]
      exacts [mem_insert_self _ _, hmem _]
    · rcases mem_image.mp hs_img with ⟨i, _, rfl⟩; cases step
      · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
        · rw [nextState_sigmaState_square_succ hwb.1 hwb.2.1 hi]; exact hmem _
        · rw [nextState_sigmaState_square_last hwb.1 hwb.2.1 (by omega)]; exact mem_insert_self _ _
      · rw [nextState_sigmaState_comb_of_isWellBased hwb ha i]; exact hmem _
  · rintro s hs hs0 _ step; rcases mem_insert.mp hs with rfl | hs_img; · exact (hs0 rfl).elim
    rcases mem_image.mp hs_img with ⟨i, _, rfl⟩; cases step
    · by_cases hi : i.1 + 1 < (allowedDiffList Q).length
      · have := allowedDiffList_strictMono i.2 hi (Nat.lt_succ_self i.1)
        have := (allowedDiff_mem_of_idx hi).2.1
        exact .inr (.inr (by rw [nextState_sigmaState_square_succ hwb.1 hwb.2.1 hi,
          length_sigmaState, length_sigmaState]; dsimp; omega))
      · exact .inl (nextState_sigmaState_square_last hwb.1 hwb.2.1 (by omega))
    · exact .inr (.inl (nextState_sigmaState_comb_of_isWellBased hwb ha i))
private lemma walkState_take_ne_of_nodup {C : Comb} {s : MetatileState} {p : List TileStep}
    (hnd : (walkTrace C s p).Nodup) (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hne : i ≠ j) : walkState C s (p.take i) ≠ walkState C s (p.take j) := fun heq ↦ by
  have := length_walkTrace C s p; exact absurd ((List.Nodup.getElem_inj_iff hnd).mp (by
    rw [getElem_walkTrace, getElem_walkTrace]; exact heq :
    (walkTrace C s p)[i]'(by omega) = (walkTrace C s p)[j]'(by omega))) hne
private lemma wb_from_sigma_classify (ha : 0 < (allowedDiffList Q).length)
    (steps : List TileStep) (k : Fin (allowedDiffList Q).length) (hne : steps ≠ [])
    (hm : let C := combOfSet Q hwb.1 hwb.2.1; let σ := sigmaState Q hwb.1 hwb.2.1
      ∀ m, 1 ≤ m → m < steps.length →
        walkState C (σ k) (steps.take m) ≠ .zero ∧ walkState C (σ k) (steps.take m) ≠ σ ⟨0, ha⟩) :
    let C := combOfSet Q hwb.1 hwb.2.1; let σ := sigmaState Q hwb.1 hwb.2.1
    (walkState C (σ k) steps = σ ⟨0, ha⟩ → ∃ j, k.1 + j < (allowedDiffList Q).length ∧
      steps = List.replicate j .square ++ [.comb]) ∧ (walkState C (σ k) steps = .zero →
        steps = List.replicate ((allowedDiffList Q).length - k.1) .square) := by
  induction steps generalizing k with
  | nil => exact (hne rfl).elim
  | cons a rest ih => cases a with
    | comb =>
      have hc := nextState_sigmaState_comb_of_isWellBased hwb ha k
      cases rest <;> [exact ⟨fun _ ↦ ⟨0, k.2, rfl⟩, by simp [hc]⟩;
        exact absurd (by simpa using hc) (hm 1 le_rfl (by simp)).2]
    | square =>
      by_cases hk : k.1 + 1 < (allowedDiffList Q).length
      · have hn := nextState_sigmaState_square_succ hwb.1 hwb.2.1 hk; cases rest with
        | nil => exact ⟨fun hv ↦ by simp [hn, Fin.ext_iff] at hv, by simp [hn]⟩
        | cons _ _ =>
          have ih' := ih ⟨k.1 + 1, hk⟩ (List.cons_ne_nil _ _) fun m _ hm2 ↦ by
            rw [← hn, ← walkState_cons]; exact hm (m + 1) (by omega) (by simp at hm2 ⊢; omega)
          exact ⟨fun hv ↦ by
              rw [walkState_cons, hn] at hv; rcases ih'.1 hv with ⟨j', hjk', hj'⟩
              exact ⟨j' + 1, by dsimp at hjk' ⊢; omega, by simp [List.replicate_succ, ← hj']⟩,
            fun h0 ↦ by
              rw [walkState_cons, hn] at h0; rw [show (allowedDiffList Q).length - k.1 =
                (allowedDiffList Q).length - (k.1 + 1) + 1 by omega, List.replicate_succ, ih'.2 h0]⟩
      · have hn := nextState_sigmaState_square_last hwb.1 hwb.2.1 (i := k) (by omega)
        cases rest <;> [exact ⟨fun hv ↦ absurd (by simpa [hn] using hv.symm)
          (sigmaState_ne_zero Q hwb.1 hwb.2.1 ⟨0, ha⟩), fun _ ↦ by
            rw [show (allowedDiffList Q).length - k.1 = 1 by omega]; rfl⟩;
          exact absurd (by simpa using hn) (hm 1 le_rfl (by simp)).1]
private def wbInnerEquivFin (ha : 0 < (allowedDiffList Q).length) :
    {c : List TileStep // IsInnerCycle (combOfSet Q hwb.1 hwb.2.1)
      (sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩) c} ≃ Fin (allowedDiffList Q).length :=
  have heq : ∀ c, IsInnerCycle (combOfSet Q hwb.1 hwb.2.1) (sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩)
      c → ∃ j < (allowedDiffList Q).length, c = List.replicate j .square ++ [.comb] := fun c hc ↦ by
    let C := combOfSet Q hwb.1 hwb.2.1; let v := sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩
    have hnd : ∀ m, 1 ≤ m → m < c.length → walkState C v (c.take m) ≠ v := fun m hm1 hm2 heq ↦ by
      have := List.length_pos_of_ne_nil hc.isCycleWalk.ne_nil; have := length_walkTrace C v c
      exact absurd ((List.Nodup.getElem_inj_iff hc.isCycleWalk.dropLast_nodup).mp (show
        (walkTrace C v c).dropLast[m]'(by rw [List.length_dropLast]; omega) =
          (walkTrace C v c).dropLast[0]'(by rw [List.length_dropLast]; omega) by
        simp [List.getElem_dropLast, getElem_walkTrace, heq])) (by omega)
    simpa using (wb_from_sigma_classify hwb ha c ⟨0, ha⟩ hc.isCycleWalk.ne_nil fun m h1 h2 ↦
      ⟨fun h0 ↦ hc.zero_notMem (mem_walkTrace_iff.mpr ⟨m, h2.le, h0⟩), hnd m h1 h2⟩).1
      hc.isCycleWalk.walkState_eq
  { toFun := fun c ↦ ⟨c.1.length - 1, by rcases heq c.1 c.2 with ⟨j, hj, h⟩; rw [h]; simpa using hj⟩
    invFun := fun i ↦ ⟨List.replicate i.1 .square ++ [.comb], by
      have hend : walkState (combOfSet Q hwb.1 hwb.2.1) (sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩)
          (List.replicate i.1 .square ++ [.comb]) = sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩ := by
        simp [walkState_append, (walk_replicate_square hwb.1 hwb.2.1 i.1 i.2).1,
          nextState_sigmaState_comb_of_isWellBased hwb ha i]
      have hp := walkTrace_replicate_square_props hwb.1 hwb.2.1 i.2
      refine isInnerCycle_iff.mpr ⟨(isCommonNode_sigmaState_zero hwb ha).reachableFromZero,
        isCycleWalk_iff.mpr ⟨by simp, hend, by simpa [walkTrace_snoc] using hp.1⟩, fun hm ↦ by
          rw [walkTrace_snoc, hend, List.mem_append, List.mem_singleton] at hm
          exact hm.elim (fun h ↦ hp.2 _ h rfl) fun h ↦
            sigmaState_ne_zero Q hwb.1 hwb.2.1 _ h.symm⟩⟩
    left_inv := fun c ↦ Subtype.ext (by rcases heq c.1 c.2 with ⟨_, _, h⟩; dsimp; rw [h]; simp)
    right_inv := fun _ ↦ by ext; simp }
private def wbCommonEquivFin (ha : 0 < (allowedDiffList Q).length) :
    {p : List TileStep × List TileStep // IsCommonCircuit (combOfSet Q hwb.1 hwb.2.1)
      (sigmaState Q hwb.1 hwb.2.1 ⟨0, ha⟩) p} ≃ Fin 1 where
  toFun _ := 0
  invFun _ :=
    have hp := wb_common_p2_spec hwb.1 hwb.2.1 ha
    have h0c := nextState_zero_comb_eq_sigmaState hwb.1 hwb.2.1 ha
    ⟨([.comb], List.replicate (allowedDiffList Q).length .square), isCommonCircuit_iff.mpr
      ⟨List.cons_ne_nil _ _, by simp [h0c], isSimpleWalk_iff.mpr (by
        simp [walkTrace_cons, h0c, (sigmaState_ne_zero Q hwb.1 hwb.2.1 ⟨0, ha⟩).symm]),
        by rw [List.ne_nil_iff_length_pos, List.length_replicate]; exact ha, hp.1, hp.2.1⟩⟩
  left_inv := fun ⟨⟨p₁, p₂⟩, hp⟩ ↦ Subtype.ext <| by
    rcases isCommonCircuit_iff.mp hp with ⟨hp₁_ne, hp₁_end, hp₁_s, hp₂_ne, hp₂_end, hp₂_s⟩
    have h0c := nextState_zero_comb_eq_sigmaState hwb.1 hwb.2.1 ha
    have hp₁_eq : p₁ = [.comb] := by
      rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨_ | _, rest, rfl⟩
      · exact absurd (walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1 0
          (by simp) (Nat.zero_le _) (by omega)) (by simp)
      · cases rest with | nil => rfl | cons b rest' =>
          simpa [hp₁_end, h0c] using walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₁_s) 1
            (TileStep.comb :: b :: rest').length (by simp) le_rfl (by simp)
    have hns := walkState_take_ne_of_nodup (isSimpleWalk_iff.mp hp₂_s)
    have hp₂_eq := (wb_from_sigma_classify hwb ha p₂ ⟨0, ha⟩ hp₂_ne fun m _ hm2 ↦
      ⟨by simpa [hp₂_end] using hns m p₂.length hm2.le le_rfl (by omega),
       by simpa using hns m 0 hm2.le (Nat.zero_le _) (by omega)⟩).2 hp₂_end
    simp [hp₁_eq, hp₂_eq]
  right_inv _ := Subsingleton.elim _ _
end

private lemma list_sum_eq_fin :
    ∀ (l : List ℕ) (f : ℕ → ℤ), (l.map f).sum = ∑ i : Fin l.length, f l[i.1]
  | [], _ => by simp
  | _ :: tl, f => by
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    congr 1; exact list_sum_eq_fin tl f
private lemma sum_allowedDiffList_eq_sum_allowedDiffs (Q : Finset ℕ) (f : ℕ → ℤ) :
    ((allowedDiffList Q).map f).sum = ∑ p ∈ allowedDiffs Q, f p := by
  rw [← List.sum_toFinset f (allowedDiffList_sorted Q).nodup]; congr 1; ext p; simp
private lemma sum_sub_add_sub_sum {N : ℕ} (a b c : ℤ) (f g h : Fin N → ℤ) :
    a + (∑ r : Fin N, (f r - h r)) + (b - ∑ r : Fin N, g r) + c =
      a + b + c + ∑ r : Fin N, (f r - g r - h r) := by simp only [sum_sub_distrib]; ring

/-- Theorem 4.4 (`T:wb`, `e:wbn`, `Fin`-indexed form): recurrence for `tilingCount`. -/
theorem wellBased_tilingCount_eq_fin {Q : Finset ℕ} (hwb : IsWellBased Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
      tilingCount C (n - q - 1) + ∑ i : Fin ps.length, ((tilingCount C (n - ps[i.1]) : ℤ) -
        tilingCount C (n - ps[i.1] - 1) - if n = ps[i.1] then 1 else 0) := by
  by_cases ha : 0 < (allowedDiffList Q).length
  · have hcn := tilingCount_commonNode_of_equiv (isCommonNode_sigmaState_zero hwb ha)
      (wbInnerEquivFin hwb ha) (wbOuterEquivFin hwb.1 hwb.2.1 ha) (wbCommonEquivFin hwb ha)
      (fun r ↦ (allowedDiffList Q)[r.1]) (fun _ ↦ 1) (fun _ ↦ maxSep Q + 1)
      (fun r ↦ (wb_inner_walkLengthFrom hwb.1 hwb.2.1 r).symm)
      (fun _ ↦ by simp [wbOuterEquivFin, walkLength_cons])
      (fun _ ↦ (wb_common_walkLength hwb.1 hwb.2.1 ha).symm) n
    simp only [univ_unique, Fin.default_eq_zero, sum_singleton, Nat.cast_one, Nat.cast_add,
      sub_right_comm n 1, sub_add_eq_sub_sub n] at hcn
    dsimp only; rw [hcn]; exact sum_sub_add_sub_sum _ _ _ _ _ _
  · obtain ⟨_inst, hs⟩ := sum_metatile_of_allowedDiffs_empty hwb.1 hwb.2.1 ha
      (fun l _ ↦ (tilingCount (combOfSet Q hwb.1 hwb.2.1) (n - l) : ℤ))
    have h := congrArg (Nat.cast (R := ℤ))
      (tilingCount_eq_ite_add_sum_finite_metatiles (combOfSet Q hwb.1 hwb.2.1) n)
    simp only [Nat.cast_add, Nat.cast_sum, hs, apply_ite (Nat.cast (R := ℤ)), Nat.cast_one,
      Nat.cast_zero, sub_add_eq_sub_sub n] at h
    dsimp only; rw [sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim, add_zero, h]; ring

/-- Theorem 4.4 (`T:wb`, `e:wbn`, list-sum form): recurrence for `tilingCount`. -/
theorem wellBased_tilingCount_eq {Q : Finset ℕ} (hwb : IsWellBased Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos; let ps := allowedDiffList Q
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
      tilingCount C (n - q - 1) + (ps.map fun p : ℕ ↦ (tilingCount C (n - p) : ℤ) -
        tilingCount C (n - p - 1) - if n = p then 1 else 0).sum := by
  dsimp only; rw [wellBased_tilingCount_eq_fin hwb n]; congr 1; symm; exact list_sum_eq_fin _ _

/-- Theorem 4.4 (`T:wb`, `e:wbn`, `Finset`-sum form): recurrence for `tilingCount`. -/
theorem wellBased_tilingCount_eq_sum {Q : Finset ℕ} (hwb : IsWellBased Q) (n : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos
    (tilingCount C n : ℤ) = (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) +
      tilingCount C (n - q - 1) + ∑ p ∈ allowedDiffs Q, ((tilingCount C (n - p) : ℤ) -
        tilingCount C (n - p - 1) - if n = p then 1 else 0) := by
  dsimp only; rw [wellBased_tilingCount_eq hwb n, sum_allowedDiffList_eq_sum_allowedDiffs]

/-- Theorem 4.4 (`T:wb`, `e:wbn`, `Q = {1, …, q}` case with `a = 0`). -/
theorem wellBased_tilingCount_eq_Icc {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hIcc : Q = Icc 1 (maxSep Q)) (n : ℤ) : let q := maxSep Q; let C := combOfSet Q hQ hpos
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) + tilingCount C (n - 1) + tilingCount C (n - q - 1) := by
  have hd : allowedDiffs Q = ∅ := by rw [allowedDiffs_def, ← hIcc, sdiff_self, bot_eq_empty]
  simpa [hd] using wellBased_tilingCount_eq_sum ⟨hQ, hpos, fun x hx ↦ by simp [hd] at hx⟩ n

/-- Theorem 4.4 (`T:wb`, `e:wbnk`, `Fin`-indexed form): recurrence for `tilingKCount`. -/
theorem wellBased_tilingKCount_eq_fin {Q : Finset ℕ} (hwb : IsWellBased Q) (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q - 1) (k - 1) + ∑ i : Fin ps.length, ((tilingKCount C (n - ps[i.1])
        (k - 1) : ℤ) - tilingKCount C (n - ps[i.1] - 1) (k - 1) -
        if n = ps[i.1] ∧ k = 1 then 1 else 0) := by
  by_cases ha : 0 < (allowedDiffList Q).length
  · have hcn := tilingKCount_commonNode_of_equiv (isCommonNode_sigmaState_zero hwb ha)
      (wbInnerEquivFin hwb ha) (wbOuterEquivFin hwb.1 hwb.2.1 ha) (wbCommonEquivFin hwb ha)
      (fun r ↦ (allowedDiffList Q)[r.1]) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ maxSep Q + 1) (fun _ ↦ 1) (fun r ↦ (wb_inner_walkLengthFrom hwb.1 hwb.2.1 r).symm)
      (fun _ ↦ by simp [wbInnerEquivFin, walkCombs_def, List.count_append, List.count_replicate])
      (fun _ ↦ by simp [wbOuterEquivFin, walkLength_cons])
      (fun _ ↦ by simp [wbOuterEquivFin, walkCombs_def])
      (fun _ ↦ (wb_common_walkLength hwb.1 hwb.2.1 ha).symm)
      (fun _ ↦ by simp [wbCommonEquivFin, walkCombs_def, List.count_replicate]) n k
    simp only [univ_unique, Fin.default_eq_zero, sum_singleton, Nat.cast_one, Nat.cast_zero,
      sub_zero, Nat.cast_add, sub_right_comm n 1, sub_add_eq_sub_sub n] at hcn
    dsimp only; rw [hcn]; exact sum_sub_add_sub_sum _ _ _ _ _ _
  · obtain ⟨_inst, hs⟩ := sum_metatile_of_allowedDiffs_empty hwb.1 hwb.2.1 ha
      (fun l c ↦ (tilingKCount (combOfSet Q hwb.1 hwb.2.1) (n - l) (k - c) : ℤ))
    have h := congrArg (Nat.cast (R := ℤ))
      (tilingKCount_eq_ite_add_sum_finite_metatiles (combOfSet Q hwb.1 hwb.2.1) n k)
    simp only [Nat.cast_add, Nat.cast_sum, hs, apply_ite (Nat.cast (R := ℤ)), Nat.cast_one,
      Nat.cast_zero, sub_zero, sub_add_eq_sub_sub n] at h
    dsimp only; rw [sum_eq_zero fun i _ ↦ (by have := i.2; omega : False).elim, add_zero, h]; ring

/-- Theorem 4.4 (`T:wb`, `e:wbnk`, list-sum form): recurrence for `tilingKCount`. -/
theorem wellBased_tilingKCount_eq {Q : Finset ℕ} (hwb : IsWellBased Q) (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos; let ps := allowedDiffList Q
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q - 1) (k - 1) + (ps.map fun p : ℕ ↦ (tilingKCount C (n - p) (k - 1) :
        ℤ) - tilingKCount C (n - p - 1) (k - 1) - if n = p ∧ k = 1 then 1 else 0).sum := by
  dsimp only; rw [wellBased_tilingKCount_eq_fin hwb n k]; congr 1; symm; exact list_sum_eq_fin _ _

/-- Theorem 4.4 (`T:wb`, `e:wbnk`, `Finset`-sum form): recurrence for `tilingKCount`. -/
theorem wellBased_tilingKCount_eq_sum {Q : Finset ℕ} (hwb : IsWellBased Q) (n k : ℤ) :
    let q := maxSep Q; let C := combOfSet Q hwb.nonempty hwb.pos
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) + tilingKCount C (n - 1) k +
      tilingKCount C (n - q - 1) (k - 1) + ∑ p ∈ allowedDiffs Q, ((tilingKCount C (n - p) (k - 1) :
        ℤ) - tilingKCount C (n - p - 1) (k - 1) - if n = p ∧ k = 1 then 1 else 0) := by
  dsimp only; rw [wellBased_tilingKCount_eq hwb n k, sum_allowedDiffList_eq_sum_allowedDiffs]

/-- Theorem 4.4 (`T:wb`, `e:wbnk`, `Q = {1, …, q}` case with `a = 0`). -/
theorem wellBased_tilingKCount_eq_Icc {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hIcc : Q = Icc 1 (maxSep Q)) (n k : ℤ) : let q := maxSep Q; let C := combOfSet Q hQ hpos
    (tilingKCount C n k : ℤ) = (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
      tilingKCount C (n - 1) k + tilingKCount C (n - q - 1) (k - 1) := by
  have hd : allowedDiffs Q = ∅ := by rw [allowedDiffs_def, ← hIcc, sdiff_self, bot_eq_empty]
  simpa [hd] using wellBased_tilingKCount_eq_sum ⟨hQ, hpos, fun x hx ↦ by simp [hd] at hx⟩ n k

/-- Corollary of Theorem 4.4 (`T:wb`) for `sepFreeCount Q n` when `maxSep Q + 1 ≤ n`. -/
theorem wellBased_sepFreeCount_eq {Q : Finset ℕ} (hwb : IsWellBased Q) {n : ℕ}
    (hn : maxSep Q + 1 ≤ n) : let q := maxSep Q
    (sepFreeCount Q n : ℤ) = sepFreeCount Q (n - 1 : ℕ) + sepFreeCount Q (n - q - 1 : ℕ) +
      ∑ p ∈ allowedDiffs Q,
        ((sepFreeCount Q (n - p : ℕ) : ℤ) - sepFreeCount Q (n - p - 1 : ℕ)) := by
  dsimp only; rw [sepFreeCount_eq_tilingCount hwb.1 hwb.2.1 n, wellBased_tilingCount_eq_sum hwb
    ((n : ℤ) + maxSep Q), ite_eq_right_iff.mpr (by omega), zero_add, sepFreeCount_at hwb.1 hwb.2.1
    (n - 1) (by omega), sepFreeCount_at hwb.1 hwb.2.1 (n - maxSep Q - 1) (by omega)]
  refine congrArg (_ + ·) (sum_congr rfl fun p hp ↦ ?_); have := (mem_allowedDiffs.mp hp).2.1
  rw [ite_eq_right_iff.mpr (by omega), sub_zero, sepFreeCount_at hwb.1 hwb.2.1 (n - p) (by omega),
    sepFreeCount_at hwb.1 hwb.2.1 (n - p - 1) (by omega)]

/-- Corollary of Theorem 4.4 (`T:wb`) for `sepFreeKCount Q n k` when `maxSep Q + 1 ≤ n`. -/
theorem wellBased_sepFreeKCount_eq {Q : Finset ℕ} (hwb : IsWellBased Q) {n : ℕ}
    (hn : maxSep Q + 1 ≤ n) (k : ℤ) : let q := maxSep Q
    (sepFreeKCount Q n k : ℤ) = sepFreeKCount Q (n - 1 : ℕ) k +
      sepFreeKCount Q (n - q - 1 : ℕ) (k - 1) + ∑ p ∈ allowedDiffs Q,
        ((sepFreeKCount Q (n - p : ℕ) (k - 1) : ℤ) - sepFreeKCount Q (n - p - 1 : ℕ) (k - 1)) := by
  dsimp only; rw [sepFreeKCount_eq_tilingKCount hwb.1 hwb.2.1 n k, wellBased_tilingKCount_eq_sum hwb
    ((n : ℤ) + maxSep Q) k, ite_eq_right_iff.mpr (by omega), zero_add, sepFreeKCount_at hwb.1
    hwb.2.1 (n - 1) k (by omega), sepFreeKCount_at hwb.1 hwb.2.1 (n - maxSep Q - 1) (k - 1)
    (by omega)]
  refine congrArg (_ + ·) (sum_congr rfl fun p hp ↦ ?_); have := (mem_allowedDiffs.mp hp).2.1
  rw [ite_eq_right_iff.mpr (by omega), sub_zero, sepFreeKCount_at hwb.1 hwb.2.1 (n - p) (k - 1)
    (by omega), sepFreeKCount_at hwb.1 hwb.2.1 (n - p - 1) (k - 1) (by omega)]

end Theorem4_4

/-! ### Generating Function for Well-Based Sequences (Corollary 4.5, `e:wbgf`) -/

section GeneratingFunction

private lemma sum_Icc_ite_allowedDiffs {A : Type*} [AddCommMonoid A] (Q : Finset ℕ) (f : ℕ → A) :
    (∑ m ∈ Icc 1 (maxSep Q + 1), if m ∈ allowedDiffs Q then f m else 0) =
      ∑ p ∈ allowedDiffs Q, f p := by
  rw [← sum_filter]; congr 1; ext m; simp only [mem_filter, mem_Icc, mem_allowedDiffs]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1, by omega⟩, h⟩⟩
private lemma sum_Icc_ite_sub_one_allowedDiffs {A : Type*} [AddCommMonoid A] {Q : Finset ℕ}
    (hwb : IsWellBased Q) (f : ℕ → A) : (∑ m ∈ Icc 1 (maxSep Q + 1),
      if m - 1 ∈ allowedDiffs Q then f m else 0) = ∑ p ∈ allowedDiffs Q, f (p + 1) := by
  rw [← sum_filter]; refine sum_bij' (fun m _ ↦ m - 1) (fun p _ ↦ p + 1)
    (fun _ hm ↦ (mem_filter.mp hm).2) (fun p hp ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by
      have := mem_allowedDiffs.mp hp
      have : p ≠ maxSep Q := fun h ↦ this.2.2 (h ▸ maxSep_mem hwb.1); omega⟩, by simpa using hp⟩)
    (fun m hm ↦ by have := (mem_allowedDiffs.mp (mem_filter.mp hm).2).1; omega)
    (fun _ _ ↦ by omega) fun m hm ↦ by
      have := (mem_allowedDiffs.mp (mem_filter.mp hm).2).1; rw [Nat.sub_add_cancel (by omega)]
private lemma beta_mul_sum {R A : Type*} [CommRing R] [Ring A] (φ : R →+* A) {Q : Finset ℕ}
    (hwb : IsWellBased Q) (f : ℕ → A) : (∑ m ∈ Icc 1 (maxSep Q + 1), φ ((if m = 1 then (1 : R)
      else 0) + (if m = maxSep Q + 1 then 1 else 0) + (if m ∈ allowedDiffs Q then 1 else 0) -
      (if m - 1 ∈ allowedDiffs Q then 1 else 0)) * f m) =
      f 1 + f (maxSep Q + 1) + ∑ p ∈ allowedDiffs Q, (f p - f (p + 1)) := by
  simp only [map_sub, map_add, apply_ite φ, map_one, map_zero, sub_mul, add_mul, ite_mul, one_mul,
    zero_mul, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_Icc, le_rfl, Nat.le_add_left,
    and_self, ↓reduceIte, sum_Icc_ite_allowedDiffs, sum_Icc_ite_sub_one_allowedDiffs hwb,
    add_sub_assoc]
private lemma sum_Icc_sub_pred_add {R : Type*} [Ring R] (m : ℕ) (f : ℕ → R) :
    ∀ q : ℕ, (∑ j ∈ Icc 1 q, (f (m + j) - f (m + j - 1))) = f (m + q) - f m
  | 0 => by simp
  | n + 1 => by
    rw [sum_Icc_succ_top (by omega), sum_Icc_sub_pred_add m f n,
      show m + (n + 1) - 1 = m + n by omega]; abel

/-- Generating function product identity (Corollary 4.5, `e:wbgf`) over any commutative ring `R`. -/
theorem wellBased_generatingFunction_mul {R : Type*} [CommRing R] {Q : Finset ℕ}
    (hwb : IsWellBased Q) : let c : PowerSeries R := 1 + ∑ d ∈ Q, PowerSeries.X ^ d
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : R)) *
        ((1 - PowerSeries.X) * c - PowerSeries.X) = c := by
  intro c; have hQ := hwb.nonempty; have hpos := hwb.pos; have hq := maxSep_pos hQ hpos
  set q := maxSep Q; set C := combOfSet Q hQ hpos
  let α : ℕ → R := fun m ↦ if m ∈ allowedDiffs Q then -1 else 0
  let β : ℕ → R := fun m ↦ (if m = 1 then 1 else 0) + (if m = q + 1 then 1 else 0) +
    (if m ∈ allowedDiffs Q then 1 else 0) - (if m - 1 ∈ allowedDiffs Q then 1 else 0)
  have hm_not : ∀ k, q + 1 ≤ k → k ∉ allowedDiffs Q := fun k hk h ↦
    by have := (mem_allowedDiffs.mp h).2.1; omega
  have hgf := sepFreeCount_generatingFunction_mul_of_finite_support hQ hpos (q + 1) q le_rfl α β
    (fun m hm ↦ by
      simp only [α, β, hm_not m (by omega), hm_not (m - 1) (by omega), show m ≠ 1 by omega,
        show m ≠ q + 1 by omega, ↓reduceIte]
      exact ⟨trivial, by ring⟩) fun n ↦ by
    have hz := congrArg (Int.cast (R := R)) (wellBased_tilingCount_eq_sum hwb n)
    have hβ := beta_mul_sum (RingHom.id R) hwb (fun m ↦ (tilingCount C (n - m) : R))
    simp only [RingHom.id_apply, Nat.cast_one, Nat.cast_add, sub_add_eq_sub_sub n] at hβ
    have hα : (∑ m ∈ Icc 1 (maxSep Q + 1), α m * (if n = (m : ℤ) then (1 : R) else 0)) =
        ∑ p ∈ allowedDiffs Q, -(if n = (p : ℤ) then (1 : R) else 0) := by
      simp only [α, ite_mul, zero_mul, neg_one_mul]; exact sum_Icc_ite_allowedDiffs Q _
    dsimp only [q, C, β] at hβ ⊢; push_cast at hz; rw [hz, sum_add_distrib, hα, hβ]
    simp only [sub_eq_add_neg, sum_add_distrib, sum_neg_distrib]; ring
  have hden : 1 - ∑ m ∈ Icc 1 (q + 1), PowerSeries.C (β m) * PowerSeries.X ^ m =
      (1 - PowerSeries.X) * c - PowerSeries.X := by
    let cbar : PowerSeries R := ∑ p ∈ allowedDiffs Q, PowerSeries.X ^ p
    have hsum := beta_mul_sum (PowerSeries.C (R := R)) hwb (fun m ↦ (PowerSeries.X ^ m))
    rw [pow_one, sum_sub_distrib, ← add_sub_assoc, show ∑ p ∈ allowedDiffs Q,
      (PowerSeries.X ^ (p + 1) : PowerSeries R) = PowerSeries.X * cbar by
      rw [mul_sum]; exact sum_congr rfl fun p _ ↦ pow_succ' PowerSeries.X p] at hsum
    have hc_sum : c + cbar = ∑ i ∈ range (q + 1), (PowerSeries.X ^ i : PowerSeries R) := by
      dsimp only [c, cbar]; rw [add_assoc, ← sum_union disjoint_sdiff_self_right,
        allowedDiffs_def, union_sdiff_of_subset fun d hd ↦ mem_Icc.mpr ⟨hpos d hd,
          le_maxSep_of_mem hd⟩, (by ext x; simp only [mem_Icc, mem_Ico]; omega :
          Icc 1 q = Ico 1 (q + 1)), range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos q),
        pow_zero]
    rw [hsum, show 1 - (PowerSeries.X + PowerSeries.X ^ (q + 1) + cbar - PowerSeries.X * cbar) =
      (1 - PowerSeries.X ^ (q + 1)) - (1 - PowerSeries.X) * cbar - PowerSeries.X by ring,
      ← geom_sum_mul_neg PowerSeries.X (q + 1), ← hc_sum]; ring
  have hnum : (1 + ∑ m ∈ Icc 1 q, PowerSeries.C (α (m + q) + ∑ j ∈ Icc 1 q, β (m + j)) *
      PowerSeries.X ^ m) = c := by
    trans 1 + ∑ m ∈ Icc 1 q, if m ∈ Q then (PowerSeries.X ^ m : PowerSeries R) else 0
    · congr 1; refine sum_congr rfl fun m hm ↦ ?_; rcases mem_Icc.mp hm with ⟨hm1, hmq⟩
      have h1 : (∑ j ∈ Icc 1 q, if m + j = 1 then (1 : R) else 0) = 0 :=
        sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr (by have := (mem_Icc.mp hj).1; omega)
      have hq1 : (∑ j ∈ Icc 1 q, if m + j = q + 1 then (1 : R) else 0) = 1 := by
        rw [sum_eq_single (q + 1 - m) (fun _ _ hj ↦ ite_eq_right_iff.mpr (by omega))
          (fun hn ↦ (hn (mem_Icc.mpr ⟨by omega, by omega⟩)).elim), ite_eq_left_iff.mpr (by omega)]
      suffices α (m + q) + ∑ j ∈ Icc 1 q, β (m + j) = if m ∈ Q then (1 : R) else 0 by
        rw [this]; split_ifs <;> simp
      simp only [α, β, hm_not (m + q) (by omega), ↓reduceIte, zero_add, sum_sub_distrib,
        sum_add_distrib, h1, hq1]
      rw [add_sub_assoc, ← sum_sub_distrib, sum_Icc_sub_pred_add m (fun k ↦
        if k ∈ allowedDiffs Q then (1 : R) else 0) q,
        ite_eq_right_iff.mpr fun h ↦ (hm_not (m + q) (by omega) h).elim]
      by_cases hmQ : m ∈ Q <;> [simp [hmQ, show m ∉ allowedDiffs Q from fun h ↦
        (mem_allowedDiffs.mp h).2.2 hmQ]; simp [hmQ, mem_allowedDiffs.mpr ⟨hm1, hmq, hmQ⟩]]
    · rw [← sum_filter]; congr 1; refine sum_congr (by
        ext d; simp only [mem_filter, mem_Icc, and_iff_right_iff_imp]
        exact fun hd ↦ ⟨hpos d hd, le_maxSep_of_mem hd⟩) fun _ _ ↦ rfl
  rwa [hden, hnum] at hgf

/-- Rational generating function formula (Corollary 4.5, `e:wbgf`) over any field `K`. -/
theorem wellBased_generatingFunction_eq {K : Type*} [Field K] {Q : Finset ℕ}
    (hwb : IsWellBased Q) : let c : PowerSeries K := 1 + ∑ d ∈ Q, PowerSeries.X ^ d
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : K)) =
      c * ((1 - PowerSeries.X) * c - PowerSeries.X)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr (wellBased_generatingFunction_mul hwb)
  simp only [map_sub, map_mul, map_add, map_one, map_sum, map_pow, PowerSeries.constantCoeff_X]
  rw [sum_eq_zero fun d hd ↦ zero_pow (by have := hwb.pos d hd; omega)]; norm_num

end GeneratingFunction

end Papers.arxiv_2210_08167
