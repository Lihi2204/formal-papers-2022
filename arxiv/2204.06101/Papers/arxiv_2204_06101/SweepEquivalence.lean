module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06101.AllowableSequences
public import Papers.arxiv_2204_06101.PseudolineArrangements

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wiring-Diagram Realization of Allowable Sequences

This module formalizes the piecewise-linear wiring-diagram construction from Section 2
(Figs. 1–2) of Adrian Dumitrescu, *"The Dirac–Goodman–Pollack Conjecture"*
(`arXiv:2204.06101v3`, *Discrete & Computational Geometry*, 2023), establishing the reduction from
Conjecture 2 for Euclidean pseudoline arrangements to Statement
`\mathrm{B}'` in Section 1 for allowable sequences of permutations.

## Main definitions and results

- `Papers.arxiv_2204_06101.wiringGridY`, `Papers.arxiv_2204_06101.wiringDiagram`:
  the piecewise-linear $x$-monotone curves realizing an allowable $n$-sequence `seq`, linearly
  interpolating wire heights `((seq.getD t 1).symm i : ℝ)` on `[t, t + 1]` for `0 ≤ t < m`
  (`m := halfPeriod seq`) and extending linearly on `(-∞, 0]` and `[m, +∞)`.
- `Papers.arxiv_2204_06101.continuous_wiringDiagram`:
  every wire `wiringDiagram seq i` is continuous on `ℝ`.
- `Papers.arxiv_2204_06101.isEuclideanPseudolineArrangement_wiringDiagram`,
  `Papers.arxiv_2204_06101.crossingX_wiringDiagram_eq`:
  every allowable sequence `seq` induces a Euclidean pseudoline arrangement `wiringDiagram seq`
  whose distinct wires `i ≠ j` cross uniquely at `x₀ = k + 1/2` on the unique switching step `k`.
- `Papers.arxiv_2204_06101.ncard_vertices_inter_wiringDiagram`:
  for every `i : Fin n`, the number of arrangement vertices lying on wire `i` equals
  `localHalfPeriod seq i`.
- `Papers.arxiv_2204_06101.isNontrivialEuclideanArrangement_wiringDiagram`:
  nontrivial allowable sequences (`2 ≤ halfPeriod seq`) yield non-pencil Euclidean pseudoline
  arrangements.
- `Papers.arxiv_2204_06101.dirac_goodman_pollack_sequence_of_pseudoline`:
  any linear vertex-incidence lower bound for nontrivial Euclidean pseudoline arrangements
  implies the corresponding local half-period lower bound for nontrivial allowable sequences.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06101

section WiringDiagramDefs

/-- Height of wire `i` at integer column `t` in the wiring diagram of `seq`. -/
@[expose] def wiringGridY {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (t : ℕ) (i : Fin n) : ℝ :=
  ((seq.getD t 1).symm i : ℝ)

/-- Definitional unfolding of `wiringGridY`. -/
lemma wiringGridY_def {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (t : ℕ) (i : Fin n) :
    wiringGridY seq t i = ((seq.getD t 1).symm i : ℝ) := rfl

/-- Piecewise-linear wiring diagram realizing a permutation sequence `seq` in `ℝ²`.
For `m := halfPeriod seq`, wire `i` is defined by `(i : ℝ) * (1 - x)` for `x ≤ 0`,
`((Fin.revPerm i : Fin n) : ℝ) * (1 + (x - m))` for `x ≥ m` (when `1 ≤ m`), and linear
interpolation between `wiringGridY seq t i` and `wiringGridY seq (t + 1) i` on `[t, t + 1]` for
`0 ≤ t < m`. -/
@[expose] noncomputable def wiringDiagram {n : ℕ} (seq : List (Equiv.Perm (Fin n)))
    (i : Fin n) (x : ℝ) : ℝ :=
  let m := halfPeriod seq
  if x ≤ 0 then
    (i : ℝ) * (1 - x)
  else if (m : ℝ) ≤ x then
    if 1 ≤ m then
      ((Fin.revPerm i : Fin n) : ℝ) * (1 + (x - (m : ℝ)))
    else
      (i : ℝ) * (1 - x)
  else
    let t := ⌊x⌋₊
    (1 - (x - (t : ℝ))) * wiringGridY seq t i + (x - (t : ℝ)) * wiringGridY seq (t + 1) i

/-- Evaluation of `wiringDiagram` on `x ≤ 0`. -/
lemma wiringDiagram_of_le_zero {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (i : Fin n)
    {x : ℝ} (hx : x ≤ 0) :
    wiringDiagram seq i x = (i : ℝ) * (1 - x) := by
  simp [wiringDiagram, hx]

/-- Evaluation of `wiringDiagram` on `x ≥ halfPeriod seq` when `1 ≤ halfPeriod seq`. -/
lemma wiringDiagram_of_ge_halfPeriod {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (i : Fin n)
    (hm : 1 ≤ halfPeriod seq) {x : ℝ} (hx : (halfPeriod seq : ℝ) ≤ x) :
    wiringDiagram seq i x =
      ((Fin.revPerm i : Fin n) : ℝ) * (1 + (x - (halfPeriod seq : ℝ))) := by
  have hx0 : ¬ (x ≤ 0) := by
    have : (1 : ℝ) ≤ (halfPeriod seq : ℝ) := by exact_mod_cast hm
    linarith
  simp [wiringDiagram, hx0, hx, hm]

/-- When `halfPeriod seq = 0`, `wiringDiagram` reduces to `(i : ℝ) * (1 - x)` everywhere. -/
lemma wiringDiagram_of_halfPeriod_eq_zero {n : ℕ} (seq : List (Equiv.Perm (Fin n))) (i : Fin n)
    (hm : halfPeriod seq = 0) (x : ℝ) :
    wiringDiagram seq i x = (i : ℝ) * (1 - x) := by
  unfold wiringDiagram
  simp only [hm, Nat.cast_zero]
  split_ifs with hx0 hxm h1
  · rfl
  · omega
  · rfl
  · linarith

private lemma allowable_length_eq_succ {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) :
    seq.length = halfPeriod seq + 1 := by
  have hpos : 1 ≤ seq.length := List.length_pos_of_ne_nil hseq.1
  change seq.length = (seq.length - 1) + 1
  omega

private lemma allowable_getD_eq_getElem {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {t : ℕ} (ht : t ≤ halfPeriod seq) :
    seq.getD t 1 = seq[t]'(by have := allowable_length_eq_succ hseq; omega) := by
  have hlt : t < seq.length := by have := allowable_length_eq_succ hseq; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rfl

private lemma allowable_getD_zero {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) :
    seq.getD 0 1 = 1 := by
  have h0 : 0 < seq.length := List.length_pos_of_ne_nil hseq.1
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hseq.2.1]
  rfl

private lemma allowable_getD_halfPeriod {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) :
    seq.getD (halfPeriod seq) 1 = Fin.revPerm := by
  rw [List.getD_eq_getElem?_getD]
  have hgl : seq.getLast? = seq[halfPeriod seq]? := List.getLast?_eq_getElem?
  rw [← hgl, hseq.2.2.1]
  rfl

private lemma allowable_step_at {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {t : ℕ} (ht : t < halfPeriod seq) :
    IsAllowableStep
      (seq[t]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[t + 1]'(by have := allowable_length_eq_succ hseq; omega)) := by
  have hlen := allowable_length_eq_succ hseq
  have hm' : t < (seq.zip seq.tail).length := by
    simp only [List.length_zip, List.length_tail]
    omega
  have heq : (seq.zip seq.tail)[t]'hm' = (seq[t]'(by omega), seq[t + 1]'(by omega)) := by
    simp only [List.getElem_zip, List.getElem_tail]
  have hmem : (seq[t]'(by omega), seq[t + 1]'(by omega)) ∈ stepPairs seq := by
    rw [← heq]
    exact List.getElem_mem hm'
  exact hseq.2.2.2 _ hmem

private lemma wiringGridY_zero {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) :
    wiringGridY seq 0 i = (i : ℝ) := by
  rw [wiringGridY, allowable_getD_zero hseq]
  rfl

private lemma wiringGridY_halfPeriod {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) :
    wiringGridY seq (halfPeriod seq) i = ((Fin.revPerm i : Fin n) : ℝ) := by
  rw [wiringGridY, allowable_getD_halfPeriod hseq]
  simp

/-- At integer grid points `t ≤ halfPeriod seq`, `wiringDiagram seq i t` equals
`wiringGridY seq t i`. -/
lemma wiringDiagram_natCast {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) {t : ℕ} (ht : t ≤ halfPeriod seq) :
    wiringDiagram seq i (t : ℝ) = wiringGridY seq t i := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp [wiringDiagram_of_le_zero, wiringGridY_zero hseq]
  · rcases eq_or_lt_of_le ht with rfl | ht_lt
    · rw [wiringDiagram_of_ge_halfPeriod seq i ht_pos le_rfl, wiringGridY_halfPeriod hseq]
      ring
    · have hx0 : ¬ ((t : ℝ) ≤ 0) := by
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
        linarith
      have hxm : ¬ ((halfPeriod seq : ℝ) ≤ (t : ℝ)) := by
        have : (t : ℝ) < (halfPeriod seq : ℝ) := by exact_mod_cast ht_lt
        linarith
      have hfl : ⌊(t : ℝ)⌋₊ = t := Nat.floor_natCast t
      simp [wiringDiagram, hx0, hxm, hfl]

/-- On every step interval `[t, t + 1]` (`t < halfPeriod seq`), `wiringDiagram seq i x` linearly
interpolates `wiringGridY seq t i` and `wiringGridY seq (t + 1) i`. -/
lemma wiringDiagram_of_mem_Icc {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) {t : ℕ} (ht : t < halfPeriod seq)
    {x : ℝ} (hlo : (t : ℝ) ≤ x) (hhi : x ≤ (t : ℝ) + 1) :
    wiringDiagram seq i x =
      (1 - (x - (t : ℝ))) * wiringGridY seq t i + (x - (t : ℝ)) * wiringGridY seq (t + 1) i := by
  rcases eq_or_lt_of_le hlo with rfl | hlt_lo
  · rw [wiringDiagram_natCast hseq i (le_of_lt ht)]
    ring
  · rcases eq_or_lt_of_le hhi with rfl | hlt_hi
    · have hcast : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, wiringDiagram_natCast hseq i (Nat.succ_le_of_lt ht)]
      push_cast
      ring
    · have hx0 : ¬ (x ≤ 0) := by
        have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      have hxm : ¬ ((halfPeriod seq : ℝ) ≤ x) := by
        have : (t : ℝ) + 1 ≤ (halfPeriod seq : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht
        linarith
      have hfl : ⌊x⌋₊ = t :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨le_of_lt hlt_lo, hlt_hi⟩
      simp [wiringDiagram, hx0, hxm, hfl]

end WiringDiagramDefs

section WiringContinuity

/-- Every wire `wiringDiagram seq i` of an allowable sequence `seq` is continuous on `ℝ`. -/
theorem continuous_wiringDiagram {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) :
    Continuous (wiringDiagram seq i) := by
  set m := halfPeriod seq
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have heq : wiringDiagram seq i = fun x : ℝ ↦ (i : ℝ) * (1 - x) :=
      funext (wiringDiagram_of_halfPeriod_eq_zero seq i hm0)
    rw [heq]
    exact continuous_const.mul (continuous_const.sub continuous_id)
  · rw [← continuousOn_univ]
    have hcont_left : ContinuousOn (wiringDiagram seq i) (Set.Iic (0 : ℝ)) := by
      refine ContinuousOn.congr ?_ (fun x hx ↦ wiringDiagram_of_le_zero seq i hx)
      exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    have hcont_right : ContinuousOn (wiringDiagram seq i) (Set.Ici (m : ℝ)) := by
      refine ContinuousOn.congr ?_
        (fun x hx ↦ wiringDiagram_of_ge_halfPeriod seq i hm_pos hx)
      exact (continuous_const.mul
        (continuous_const.add (continuous_id.sub continuous_const))).continuousOn
    have hcont_seg : ∀ k : ℕ, (hk : k ≤ m) →
        ContinuousOn (wiringDiagram seq i) (⋃ t : Fin k, Set.Icc (t.1 : ℝ) ((t.1 : ℝ) + 1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hempty : (⋃ t : Fin 0, Set.Icc (t.1 : ℝ) ((t.1 : ℝ) + 1)) = ∅ := by
          ext x; simp
        rw [hempty]
        exact continuousOn_empty _
      | succ k ih =>
        intro hk
        have hunion_eq :
            (⋃ t : Fin (k + 1), Set.Icc (t.1 : ℝ) ((t.1 : ℝ) + 1)) =
              (⋃ t : Fin k, Set.Icc (t.1 : ℝ) ((t.1 : ℝ) + 1)) ∪
                Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨⟨t, ht⟩, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
            · exact Or.inl ⟨⟨t, hlt⟩, hx⟩
            · exact Or.inr hx
          · rintro (⟨⟨t, hlt⟩, hx⟩ | hx)
            · exact ⟨⟨t, Nat.lt_succ_of_lt hlt⟩, hx⟩
            · exact ⟨⟨k, Nat.lt_succ_self k⟩, hx⟩
        rw [hunion_eq]
        refine (ih (Nat.le_of_succ_le hk)).union_of_isClosed ?_
          (isClosed_iUnion_of_finite fun t ↦ isClosed_Icc) isClosed_Icc
        refine ContinuousOn.congr ?_
          (fun x hx ↦ wiringDiagram_of_mem_Icc hseq i (Nat.lt_of_succ_le hk) hx.1 hx.2)
        exact (((continuous_const.sub (continuous_id.sub continuous_const)).mul
          continuous_const).add
          ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
    have huniv :
        Set.univ ⊆ Set.Iic (0 : ℝ) ∪ (Set.Ici (m : ℝ) ∪
          ⋃ t : Fin m, Set.Icc (t.1 : ℝ) ((t.1 : ℝ) + 1)) := by
      intro x _
      by_cases hx0 : x ≤ 0
      · exact Or.inl hx0
      · by_cases hxm : (m : ℝ) ≤ x
        · exact Or.inr (Or.inl hxm)
        · push Not at hx0 hxm
          refine Or.inr (Or.inr (Set.mem_iUnion.mpr ?_))
          have hfl_lt : ⌊x⌋₊ < m := (Nat.floor_lt (le_of_lt hx0)).mpr hxm
          refine ⟨⟨⌊x⌋₊, hfl_lt⟩, ?_, ?_⟩
          · exact Nat.floor_le (le_of_lt hx0)
          · exact le_of_lt (Nat.lt_floor_add_one x)
    refine (hcont_left.union_of_isClosed (hcont_right.union_of_isClosed (hcont_seg m le_rfl)
      isClosed_Ici (isClosed_iUnion_of_finite fun t ↦ isClosed_Icc))
      isClosed_Iic (isClosed_Ici.union (isClosed_iUnion_of_finite fun t ↦ isClosed_Icc))).mono
      huniv

end WiringContinuity

section StepGeometry

private lemma allowableStep_symm_pos {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {lo hi : Fin n → ℕ}
    (hbounds : ∀ p : Fin n, lo p ≤ p.1 ∧ p.1 ≤ hi p ∧ hi p < n)
    (hsame : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → lo q = lo p ∧ hi q = hi p)
    (hrev : ∀ p : Fin n, w' p = w ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩)
    (i : Fin n) :
    (w'.symm i).1 = lo (w.symm i) + hi (w.symm i) - (w.symm i).1 := by
  let p := w.symm i
  have hp := hbounds p
  let p' : Fin n := ⟨lo p + hi p - p.1, by omega⟩
  have heq := hsame p p' (by dsimp [p']; omega) (by dsimp [p']; omega)
  have hw'_p' : w' p' = i := by
    rw [hrev p']
    have hidx : (⟨lo p' + hi p' - p'.1, by have := hbounds p'; omega⟩ : Fin n) = p := by
      ext; dsimp [p'] at heq ⊢; omega
    rw [hidx]
    exact Equiv.apply_symm_apply w i
  have hsymm : w'.symm i = p' := by rw [← hw'_p', Equiv.symm_apply_apply]
  rw [hsymm]

private lemma switches_iff_same_block {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {lo hi : Fin n → ℕ}
    (hbounds : ∀ p : Fin n, lo p ≤ p.1 ∧ p.1 ≤ hi p ∧ hi p < n)
    (hsame : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → lo q = lo p ∧ hi q = hi p)
    (hmono : ∀ p q : Fin n, lo p ≤ q.1 → q.1 ≤ hi p → p < q → w p < w q)
    (hrev : ∀ p : Fin n, w' p = w ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩)
    {i j : Fin n} (hij : i ≠ j) :
    switches w w' i j ↔ (lo (w.symm j) = lo (w.symm i) ∧ hi (w.symm j) = hi (w.symm i)) := by
  let p := w.symm i
  let q := w.symm j
  have hpq_ne : p ≠ q := fun h ↦ hij (w.symm.injective h)
  obtain ⟨hp_lo, hp_hi, hp_lt⟩ := hbounds p
  obtain ⟨hq_lo, hq_hi, hq_lt⟩ := hbounds q
  have hpos_p := allowableStep_symm_pos hbounds hsame hrev i
  have hpos_q := allowableStep_symm_pos hbounds hsame hrev j
  change (w'.symm i).1 = lo p + hi p - p.1 at hpos_p
  change (w'.symm j).1 = lo q + hi q - q.1 at hpos_q
  constructor
  · intro hsw
    have hnot_disj : ¬ (hi p < lo q ∨ hi q < lo p) := by
      intro hdisj
      rcases hsw with ⟨_, hpq, hqp'⟩ | ⟨_, hqp, hpq'⟩
      · change p.1 < q.1 at hpq
        change (w'.symm j).1 < (w'.symm i).1 at hqp'
        omega
      · change q.1 < p.1 at hqp
        change (w'.symm i).1 < (w'.symm j).1 at hpq'
        omega
    push Not at hnot_disj
    by_cases hhi_le : hi p ≤ hi q
    · let r : Fin n := ⟨hi p, hp_lt⟩
      obtain ⟨hlo_p, hhi_p⟩ := hsame p r (hp_lo.trans hp_hi) le_rfl
      obtain ⟨hlo_q, hhi_q⟩ := hsame q r hnot_disj.1 hhi_le
      exact ⟨hlo_q.symm.trans hlo_p, hhi_q.symm.trans hhi_p⟩
    · push Not at hhi_le
      let r : Fin n := ⟨hi q, hq_lt⟩
      obtain ⟨hlo_p, hhi_p⟩ := hsame p r hnot_disj.2 (le_of_lt hhi_le)
      obtain ⟨hlo_q, hhi_q⟩ := hsame q r (hq_lo.trans hq_hi) le_rfl
      exact ⟨hlo_q.symm.trans hlo_p, hhi_q.symm.trans hhi_p⟩
  · rintro ⟨hlo_eq, hhi_eq⟩
    change lo q = lo p at hlo_eq
    change hi q = hi p at hhi_eq
    rcases lt_trichotomy p q with hpq | heq | hqp
    · left
      have hpq_val : p.1 < q.1 := hpq
      have hwij : i < j := by
        rw [← Equiv.apply_symm_apply w i, ← Equiv.apply_symm_apply w j]
        exact hmono p q (by omega) (by omega) hpq
      refine ⟨hwij, hpq, ?_⟩
      change (w'.symm j).1 < (w'.symm i).1
      omega
    · exact absurd heq hpq_ne
    · right
      have hqp_val : q.1 < p.1 := hqp
      have hwji : j < i := by
        rw [← Equiv.apply_symm_apply w i, ← Equiv.apply_symm_apply w j]
        exact hmono q p (by omega) (by omega) hqp
      refine ⟨hwji, hqp, ?_⟩
      change (w'.symm i).1 < (w'.symm j).1
      omega

private lemma wiringDiagram_step_switch {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {t : ℕ} (ht : t < halfPeriod seq)
    {i j : Fin n} (hij : i ≠ j)
    (hsw : switches
      (seq[t]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[t + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j) :
    wiringDiagram seq i ((t : ℝ) + 1 / 2) = wiringDiagram seq j ((t : ℝ) + 1 / 2) ∧
      ∀ x ∈ Set.Icc (t : ℝ) ((t : ℝ) + 1),
        wiringDiagram seq i x - wiringDiagram seq j x =
          -2 * (x - ((t : ℝ) + 1 / 2)) *
            ((((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm j : Fin n) :
                ℝ)) := by
  have hlen := allowable_length_eq_succ hseq
  let w := seq[t]'(by omega)
  let w' := seq[t + 1]'(by omega)
  rcases allowable_step_at hseq ht with ⟨_, lo, hi, hbounds, hsame, hmono, hrev⟩
  obtain ⟨hlo_eq, hhi_eq⟩ := (switches_iff_same_block hbounds hsame hmono hrev hij).mp hsw
  have hpos_i := allowableStep_symm_pos hbounds hsame hrev i
  have hpos_j := allowableStep_symm_pos hbounds hsame hrev j
  have hp_le := hbounds (w.symm i)
  have hq_le := hbounds (w.symm j)
  have hy_ti : wiringGridY seq t i = ((w.symm i : Fin n) : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (le_of_lt ht)]
  have hy_tj : wiringGridY seq t j = ((w.symm j : Fin n) : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (le_of_lt ht)]
  have hy_t1i : wiringGridY seq (t + 1) i =
      (lo (w.symm i) : ℝ) + (hi (w.symm i) : ℝ) - ((w.symm i : Fin n) : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (Nat.succ_le_of_lt ht)]
    change ((w'.symm i : Fin n) : ℝ) = _
    have hnat : ((w'.symm i : Fin n) : ℝ) =
        ((lo (w.symm i) + hi (w.symm i) - (w.symm i).1 : ℕ) : ℝ) := by
      exact_mod_cast hpos_i
    rw [hnat, Nat.cast_sub (by omega), Nat.cast_add]
  have hy_t1j : wiringGridY seq (t + 1) j =
      (lo (w.symm i) : ℝ) + (hi (w.symm i) : ℝ) - ((w.symm j : Fin n) : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (Nat.succ_le_of_lt ht)]
    change ((w'.symm j : Fin n) : ℝ) = _
    have hnat : ((w'.symm j : Fin n) : ℝ) =
        ((lo (w.symm j) + hi (w.symm j) - (w.symm j).1 : ℕ) : ℝ) := by
      exact_mod_cast hpos_j
    rw [hnat, Nat.cast_sub (by omega), Nat.cast_add, hlo_eq, hhi_eq]
  have hdiff : ∀ x ∈ Set.Icc (t : ℝ) ((t : ℝ) + 1),
      wiringDiagram seq i x - wiringDiagram seq j x =
        -2 * (x - ((t : ℝ) + 1 / 2)) *
          (((w.symm i : Fin n) : ℝ) - ((w.symm j : Fin n) : ℝ)) := by
    intro x hx
    rw [wiringDiagram_of_mem_Icc hseq i ht hx.1 hx.2,
      wiringDiagram_of_mem_Icc hseq j ht hx.1 hx.2,
      hy_ti, hy_tj, hy_t1i, hy_t1j]
    ring
  refine ⟨?_, hdiff⟩
  have hmid : (t : ℝ) + 1 / 2 ∈ Set.Icc (t : ℝ) ((t : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have h0 := hdiff ((t : ℝ) + 1 / 2) hmid
  linarith

private lemma wiringDiagram_step_no_switch {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {t : ℕ} (ht : t < halfPeriod seq)
    {i j : Fin n} (hij : i ≠ j)
    (hnosw : ¬ switches
      (seq[t]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[t + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j) :
    ∀ x ∈ Set.Icc (t : ℝ) ((t : ℝ) + 1),
      ((((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm i : Fin n) : ℝ) -
          (((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm j : Fin n) : ℝ)) *
        (wiringDiagram seq i x - wiringDiagram seq j x) > 0 := by
  have hlen := allowable_length_eq_succ hseq
  let w := seq[t]'(by omega)
  let w' := seq[t + 1]'(by omega)
  rcases allowable_step_at hseq ht with ⟨_, lo, hi, hbounds, hsame, hmono, hrev⟩
  have hnot_same : ¬ (lo (w.symm j) = lo (w.symm i) ∧ hi (w.symm j) = hi (w.symm i)) :=
    fun h ↦ hnosw ((switches_iff_same_block hbounds hsame hmono hrev hij).mpr h)
  let p := w.symm i
  let q := w.symm j
  obtain ⟨hp_lo, hp_hi, hp_lt⟩ := hbounds p
  obtain ⟨hq_lo, hq_hi, hq_lt⟩ := hbounds q
  have hpos_p := allowableStep_symm_pos hbounds hsame hrev i
  have hpos_q := allowableStep_symm_pos hbounds hsame hrev j
  change (w'.symm i).1 = lo p + hi p - p.1 at hpos_p
  change (w'.symm j).1 = lo q + hi q - q.1 at hpos_q
  have hy_ti : wiringGridY seq t i = (p.1 : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (le_of_lt ht)]
  have hy_tj : wiringGridY seq t j = (q.1 : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (le_of_lt ht)]
  have hy_t1i : wiringGridY seq (t + 1) i = ((w'.symm i).1 : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (Nat.succ_le_of_lt ht)]
  have hy_t1j : wiringGridY seq (t + 1) j = ((w'.symm j).1 : ℝ) := by
    rw [wiringGridY, allowable_getD_eq_getElem hseq (Nat.succ_le_of_lt ht)]
  have hdisj : hi p < lo q ∨ hi q < lo p := by
    by_cases h1 : hi p < lo q
    · exact Or.inl h1
    · right
      by_cases h2 : hi q < lo p
      · exact h2
      · exfalso
        push Not at h1 h2
        apply hnot_same
        by_cases hhi_le : hi p ≤ hi q
        · let r : Fin n := ⟨hi p, hp_lt⟩
          obtain ⟨hlo_p, hhi_p⟩ := hsame p r (hp_lo.trans hp_hi) le_rfl
          obtain ⟨hlo_q, hhi_q⟩ := hsame q r h1 hhi_le
          exact ⟨hlo_q.symm.trans hlo_p, hhi_q.symm.trans hhi_p⟩
        · push Not at hhi_le
          let r : Fin n := ⟨hi q, hq_lt⟩
          obtain ⟨hlo_p, hhi_p⟩ := hsame p r h2 (le_of_lt hhi_le)
          obtain ⟨hlo_q, hhi_q⟩ := hsame q r (hq_lo.trans hq_hi) le_rfl
          exact ⟨hlo_q.symm.trans hlo_p, hhi_q.symm.trans hhi_p⟩
  intro x hx
  rw [wiringDiagram_of_mem_Icc hseq i ht hx.1 hx.2,
    wiringDiagram_of_mem_Icc hseq j ht hx.1 hx.2,
    hy_ti, hy_tj, hy_t1i, hy_t1j]
  have hs0 : 0 ≤ x - (t : ℝ) := by linarith [hx.1]
  have hs1 : 0 ≤ 1 - (x - (t : ℝ)) := by linarith [hx.2]
  have hlin_id :
      ((1 - (x - (t : ℝ))) * (p.1 : ℝ) + (x - (t : ℝ)) * ((w'.symm i).1 : ℝ)) -
        ((1 - (x - (t : ℝ))) * (q.1 : ℝ) + (x - (t : ℝ)) * ((w'.symm j).1 : ℝ)) =
      (1 - (x - (t : ℝ))) * ((p.1 : ℝ) - (q.1 : ℝ)) +
        (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) := by ring
  rw [hlin_id]
  rcases hdisj with hpq | hqp
  · have hlt0 : (p.1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (show p.1 < q.1 by omega)
    have hlt1 : ((w'.symm i).1 : ℝ) < ((w'.symm j).1 : ℝ) := by
      exact_mod_cast (show (w'.symm i).1 < (w'.symm j).1 by omega)
    have ht1 : (1 - (x - (t : ℝ))) * ((p.1 : ℝ) - (q.1 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs1 (by linarith)
    have ht2 : (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    have hsum_neg :
        (1 - (x - (t : ℝ))) * ((p.1 : ℝ) - (q.1 : ℝ)) +
          (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) < 0 := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · rw [← h0]; linarith
      · have : (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg hpos (by linarith)
        linarith
    nlinarith
  · have hgt0 : (q.1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show q.1 < p.1 by omega)
    have hgt1 : ((w'.symm j).1 : ℝ) < ((w'.symm i).1 : ℝ) := by
      exact_mod_cast (show (w'.symm j).1 < (w'.symm i).1 by omega)
    have ht1 : 0 ≤ (1 - (x - (t : ℝ))) * ((p.1 : ℝ) - (q.1 : ℝ)) :=
      mul_nonneg hs1 (by linarith)
    have ht2 : 0 ≤ (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) :=
      mul_nonneg hs0 (by linarith)
    have hsum_pos :
        0 < (1 - (x - (t : ℝ))) * ((p.1 : ℝ) - (q.1 : ℝ)) +
          (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · rw [← h0]; linarith
      · have : 0 < (x - (t : ℝ)) * (((w'.symm i).1 : ℝ) - ((w'.symm j).1 : ℝ)) :=
          mul_pos hpos (by linarith)
        linarith
    nlinarith

private lemma allowable_inv_ge {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {a b : Fin n} (hab : a < b)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ halfPeriod seq) :
    (seq[s]'(by have := allowable_length_eq_succ hseq; omega)).symm b <
        (seq[s]'(by have := allowable_length_eq_succ hseq; omega)).symm a →
      (seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm b <
        (seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm a := by
  induction t with
  | zero =>
    intro hinv
    have hs0 : s = 0 := by omega
    subst hs0
    exact hinv
  | succ t ih =>
    intro hinv
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact hinv
    · exact (allowable_step_at hseq (by omega)).inversion_subset hab
        (ih (by omega) (by omega) hinv)

private lemma allowable_pos_before_switch {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {i j : Fin n} (hij : i ≠ j)
    {k : Fin (halfPeriod seq)}
    (hsw : switches
      (seq[k.1]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[k.1 + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j)
    {t : ℕ} (ht : t ≤ k.1) :
    ((i : ℝ) - (j : ℝ)) *
      ((((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm i : Fin n) : ℝ) -
        (((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm j : Fin n) : ℝ)) > 0 := by
  have hlen := allowable_length_eq_succ hseq
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rcases hsw with ⟨_, hlt_k, _⟩ | ⟨hji, _, _⟩
    · have hlt_t : (seq[t]'(by omega)).symm i < (seq[t]'(by omega)).symm j := by
        rcases lt_trichotomy ((seq[t]'(by omega)).symm i) ((seq[t]'(by omega)).symm j) with
          h1 | h2 | h3
        · exact h1
        · exact absurd ((seq[t]'(by omega)).symm.injective h2) (ne_of_lt hlt)
        · exact absurd (allowable_inv_ge hseq hlt ht (le_of_lt k.2) h3) (lt_asymm hlt_k)
      have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hlt
      have hp_r : (((seq[t]'(by omega)).symm i : Fin n) : ℝ) <
          (((seq[t]'(by omega)).symm j : Fin n) : ℝ) := by exact_mod_cast hlt_t
      nlinarith
    · exact absurd hlt (lt_asymm hji)
  · exact absurd heq hij
  · rcases hsw with ⟨hij_lt, _, _⟩ | ⟨_, hlt_k, _⟩
    · exact absurd hgt (lt_asymm hij_lt)
    · have hlt_t : (seq[t]'(by omega)).symm j < (seq[t]'(by omega)).symm i := by
        rcases lt_trichotomy ((seq[t]'(by omega)).symm j) ((seq[t]'(by omega)).symm i) with
          h1 | h2 | h3
        · exact h1
        · exact absurd ((seq[t]'(by omega)).symm.injective h2) (ne_of_lt hgt)
        · exact absurd (allowable_inv_ge hseq hgt ht (le_of_lt k.2) h3) (lt_asymm hlt_k)
      have hij_r : (j : ℝ) < (i : ℝ) := by exact_mod_cast hgt
      have hp_r : (((seq[t]'(by omega)).symm j : Fin n) : ℝ) <
          (((seq[t]'(by omega)).symm i : Fin n) : ℝ) := by exact_mod_cast hlt_t
      nlinarith

private lemma allowable_pos_after_switch {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {i j : Fin n} (hij : i ≠ j)
    {k : Fin (halfPeriod seq)}
    (hsw : switches
      (seq[k.1]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[k.1 + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j)
    {t : ℕ} (ht1 : k.1 + 1 ≤ t) (ht2 : t ≤ halfPeriod seq) :
    ((i : ℝ) - (j : ℝ)) *
      ((((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm i : Fin n) : ℝ) -
        (((seq[t]'(by have := allowable_length_eq_succ hseq; omega)).symm j : Fin n) : ℝ)) < 0 := by
  have hlen := allowable_length_eq_succ hseq
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rcases hsw with ⟨_, _, hgt_k1⟩ | ⟨hji, _, _⟩
    · have hgt_t := allowable_inv_ge hseq hlt ht1 ht2 hgt_k1
      have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hlt
      have hp_r : (((seq[t]'(by omega)).symm j : Fin n) : ℝ) <
          (((seq[t]'(by omega)).symm i : Fin n) : ℝ) := by exact_mod_cast hgt_t
      nlinarith
    · exact absurd hlt (lt_asymm hji)
  · exact absurd heq hij
  · rcases hsw with ⟨hij_lt, _, _⟩ | ⟨_, _, hgt_k1⟩
    · exact absurd hgt (lt_asymm hij_lt)
    · have hgt_t := allowable_inv_ge hseq hgt ht1 ht2 hgt_k1
      have hij_r : (j : ℝ) < (i : ℝ) := by exact_mod_cast hgt
      have hp_r : (((seq[t]'(by omega)).symm i : Fin n) : ℝ) <
          (((seq[t]'(by omega)).symm j : Fin n) : ℝ) := by exact_mod_cast hgt_t
      nlinarith

end StepGeometry

section EuclideanArrangement

private lemma wiringDiagram_sign_lt_crossing {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {i j : Fin n} (hij : i ≠ j)
    {k : Fin (halfPeriod seq)}
    (hsw : switches
      (seq[k.1]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[k.1 + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j)
    (huniq : ∀ k' : Fin (halfPeriod seq),
      (∃ hk : k'.1 + 1 < seq.length, switches seq[k'.1] seq[k'.1 + 1] i j) → k' = k)
    {x : ℝ} (hx : x < (k.1 : ℝ) + 1 / 2) :
    ((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x) > 0 := by
  have hlen := allowable_length_eq_succ hseq
  by_cases hx0 : x ≤ 0
  · rw [wiringDiagram_of_le_zero seq i hx0, wiringDiagram_of_le_zero seq j hx0]
    have hij_ne : (i : ℝ) - (j : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hij (Fin.ext (Nat.cast_injective h)))
    have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 := sq_pos_of_ne_zero hij_ne
    have h1x : 0 < 1 - x := by linarith
    nlinarith
  · push Not at hx0
    by_cases hxk : (k.1 : ℝ) ≤ x
    · have hx_mem : x ∈ Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1) := ⟨hxk, by linarith⟩
      have hdiff := (wiringDiagram_step_switch hseq k.2 hij hsw).2 x hx_mem
      have hpos_k := allowable_pos_before_switch hseq hij hsw le_rfl
      have hsub : -2 * (x - ((k.1 : ℝ) + 1 / 2)) > 0 := by linarith
      rw [hdiff]
      have hmul :
          ((i : ℝ) - (j : ℝ)) *
            (-2 * (x - ((k.1 : ℝ) + 1 / 2)) *
              ((((seq[k.1]'(by omega)).symm i : Fin n) : ℝ) -
                (((seq[k.1]'(by omega)).symm j : Fin n) : ℝ))) =
          (-2 * (x - ((k.1 : ℝ) + 1 / 2))) *
            (((i : ℝ) - (j : ℝ)) *
              ((((seq[k.1]'(by omega)).symm i : Fin n) : ℝ) -
                (((seq[k.1]'(by omega)).symm j : Fin n) : ℝ))) := by ring
      rw [hmul]
      exact mul_pos hsub hpos_k
    · push Not at hxk
      let t := ⌊x⌋₊
      have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le (le_of_lt hx0)
      have hx_lt_t1 : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
      have ht_lt_k : t < k.1 := by
        exact_mod_cast (show (t : ℝ) < (k.1 : ℝ) by linarith)
      have ht_lt_m : t < halfPeriod seq := lt_trans ht_lt_k k.2
      have hnosw : ¬ switches
          (seq[t]'(by omega)) (seq[t + 1]'(by omega)) i j := by
        intro hsw_t
        have heq := huniq ⟨t, ht_lt_m⟩ ⟨by omega, hsw_t⟩
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      have hsign_t := wiringDiagram_step_no_switch hseq ht_lt_m hij hnosw x
        ⟨ht_le_x, le_of_lt hx_lt_t1⟩
      have hpos_t := allowable_pos_before_switch hseq hij hsw (le_of_lt ht_lt_k)
      have hprod :
          (((i : ℝ) - (j : ℝ)) *
            ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ))) *
          (((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) *
            (wiringDiagram seq i x - wiringDiagram seq j x)) =
          ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) ^ 2 *
            (((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x)) := by
        ring
      have hpos_prod := mul_pos hpos_t hsign_t
      rw [hprod] at hpos_prod
      have hsq_nonneg :
          0 ≤ ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
            (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) ^ 2 := sq_nonneg _
      nlinarith

private lemma wiringDiagram_sign_gt_crossing {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {i j : Fin n} (hij : i ≠ j)
    {k : Fin (halfPeriod seq)}
    (hsw : switches
      (seq[k.1]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[k.1 + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j)
    (huniq : ∀ k' : Fin (halfPeriod seq),
      (∃ hk : k'.1 + 1 < seq.length, switches seq[k'.1] seq[k'.1 + 1] i j) → k' = k)
    {x : ℝ} (hx : (k.1 : ℝ) + 1 / 2 < x) :
    ((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x) < 0 := by
  have hlen := allowable_length_eq_succ hseq
  have hm_pos : 1 ≤ halfPeriod seq := by have := k.2; omega
  by_cases hxm : (halfPeriod seq : ℝ) ≤ x
  · rw [wiringDiagram_of_ge_halfPeriod seq i hm_pos hxm,
      wiringDiagram_of_ge_halfPeriod seq j hm_pos hxm]
    have hrev_i : ((Fin.revPerm i : Fin n) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hi_lt : i.1 < n := i.2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hrev_j : ((Fin.revPerm j : Fin n) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hj_lt : j.1 < n := j.2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hrev_i, hrev_j]
    have hij_ne : (i : ℝ) - (j : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hij (Fin.ext (Nat.cast_injective h)))
    have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 := sq_pos_of_ne_zero hij_ne
    have h1x : 0 < 1 + (x - (halfPeriod seq : ℝ)) := by linarith
    nlinarith
  · push Not at hxm
    by_cases hxk1 : x ≤ (k.1 : ℝ) + 1
    · have hx_mem : x ∈ Set.Icc (k.1 : ℝ) ((k.1 : ℝ) + 1) := ⟨by linarith, hxk1⟩
      have hdiff := (wiringDiagram_step_switch hseq k.2 hij hsw).2 x hx_mem
      have hpos_k := allowable_pos_before_switch hseq hij hsw le_rfl
      have hsub : -2 * (x - ((k.1 : ℝ) + 1 / 2)) < 0 := by linarith
      rw [hdiff]
      have hmul :
          ((i : ℝ) - (j : ℝ)) *
            (-2 * (x - ((k.1 : ℝ) + 1 / 2)) *
              ((((seq[k.1]'(by omega)).symm i : Fin n) : ℝ) -
                (((seq[k.1]'(by omega)).symm j : Fin n) : ℝ))) =
          (-2 * (x - ((k.1 : ℝ) + 1 / 2))) *
            (((i : ℝ) - (j : ℝ)) *
              ((((seq[k.1]'(by omega)).symm i : Fin n) : ℝ) -
                (((seq[k.1]'(by omega)).symm j : Fin n) : ℝ))) := by ring
      rw [hmul]
      exact mul_neg_of_neg_of_pos hsub hpos_k
    · push Not at hxk1
      have hx0 : 0 ≤ x := by
        have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        linarith
      let t := ⌊x⌋₊
      have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le hx0
      have hx_lt_t1 : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
      have hk1_le_t : k.1 + 1 ≤ t := by
        have hlt : (k.1 : ℝ) < (t : ℝ) := by linarith
        have hnat : k.1 < t := by exact_mod_cast hlt
        omega
      have ht_lt_m : t < halfPeriod seq := (Nat.floor_lt hx0).mpr hxm
      have hnosw : ¬ switches
          (seq[t]'(by omega)) (seq[t + 1]'(by omega)) i j := by
        intro hsw_t
        have heq := huniq ⟨t, ht_lt_m⟩ ⟨by omega, hsw_t⟩
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      have hsign_t := wiringDiagram_step_no_switch hseq ht_lt_m hij hnosw x
        ⟨ht_le_x, le_of_lt hx_lt_t1⟩
      have hneg_t := allowable_pos_after_switch hseq hij hsw hk1_le_t (le_of_lt ht_lt_m)
      have hprod :
          (((i : ℝ) - (j : ℝ)) *
            ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ))) *
          (((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) *
            (wiringDiagram seq i x - wiringDiagram seq j x)) =
          ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
              (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) ^ 2 *
            (((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x)) := by
        ring
      have hneg_prod := mul_neg_of_neg_of_pos hneg_t hsign_t
      rw [hprod] at hneg_prod
      have hsq_nonneg :
          0 ≤ ((((seq[t]'(by omega)).symm i : Fin n) : ℝ) -
            (((seq[t]'(by omega)).symm j : Fin n) : ℝ)) ^ 2 := sq_nonneg _
      nlinarith

/-- Every allowable sequence `seq` induces a Euclidean pseudoline arrangement `wiringDiagram seq`
in `ℝ²`, with distinct wires `i ≠ j` crossing uniquely at `x₀ = k + 1/2` on the unique step `k`
where `i` and `j` switch order. -/
theorem isEuclideanPseudolineArrangement_wiringDiagram {n : ℕ}
    {seq : List (Equiv.Perm (Fin n))} (hseq : IsAllowableSequence seq) :
    IsEuclideanPseudolineArrangement (wiringDiagram seq) := by
  refine ⟨continuous_wiringDiagram hseq, fun i j hij ↦ ?_⟩
  obtain ⟨k, ⟨_, hsw⟩, huniq⟩ := exists_unique_switch hseq hij
  let x₀ : ℝ := (k.1 : ℝ) + 1 / 2
  have hx₀_eq : wiringDiagram seq i x₀ = wiringDiagram seq j x₀ :=
    (wiringDiagram_step_switch hseq k.2 hij hsw).1
  have hsign : ∀ x : ℝ, x ≠ x₀ →
      (wiringDiagram seq i x - wiringDiagram seq j x) * (x - x₀) *
        (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1)) > 0 := by
    intro x hx
    have hgt_x01 : (k.1 : ℝ) + 1 / 2 < x₀ + 1 := by dsimp only [x₀]; linarith
    have hneg_after := wiringDiagram_sign_gt_crossing hseq hij hsw huniq hgt_x01
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have hpos_before := wiringDiagram_sign_lt_crossing hseq hij hsw huniq hlt
      have hij_ne : (i : ℝ) - (j : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hij (Fin.ext (Nat.cast_injective h)))
      have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 := sq_pos_of_ne_zero hij_ne
      have hprod_id :
          (((i : ℝ) - (j : ℝ)) ^ 2) *
            ((wiringDiagram seq i x - wiringDiagram seq j x) * (x - x₀) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))) =
          (((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x)) *
            ((x₀ - x) * (-(((i : ℝ) - (j : ℝ)) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))))) := by ring
      have hrhs : 0 <
          (((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x)) *
            ((x₀ - x) * (-(((i : ℝ) - (j : ℝ)) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))))) :=
        mul_pos hpos_before (mul_pos (by linarith) (by linarith))
      rw [← hprod_id] at hrhs
      nlinarith
    · exact absurd heq hx
    · have hneg_x := wiringDiagram_sign_gt_crossing hseq hij hsw huniq hgt
      have hij_ne : (i : ℝ) - (j : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hij (Fin.ext (Nat.cast_injective h)))
      have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 := sq_pos_of_ne_zero hij_ne
      have hprod_id :
          (((i : ℝ) - (j : ℝ)) ^ 2) *
            ((wiringDiagram seq i x - wiringDiagram seq j x) * (x - x₀) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))) =
          (-(((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x))) *
            ((x - x₀) * (-(((i : ℝ) - (j : ℝ)) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))))) := by ring
      have hrhs : 0 <
          (-(((i : ℝ) - (j : ℝ)) * (wiringDiagram seq i x - wiringDiagram seq j x))) *
            ((x - x₀) * (-(((i : ℝ) - (j : ℝ)) *
              (wiringDiagram seq i (x₀ + 1) - wiringDiagram seq j (x₀ + 1))))) :=
        mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      rw [← hprod_id] at hrhs
      nlinarith
  refine ⟨x₀, ⟨hx₀_eq, hsign⟩, fun y ⟨hy_eq, _⟩ ↦ ?_⟩
  by_contra hy_ne
  have hpos := hsign y hy_ne
  rw [hy_eq, sub_self, zero_mul, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- The unique crossing `x`-coordinate of wires `i ≠ j` in `wiringDiagram seq` is `k + 1/2`,
where `k` is the unique step at which `i` and `j` switch order. -/
theorem crossingX_wiringDiagram_eq {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) {i j : Fin n} (hij : i ≠ j)
    (k : Fin (halfPeriod seq))
    (hsw : switches
      (seq[k.1]'(by have := allowable_length_eq_succ hseq; omega))
      (seq[k.1 + 1]'(by have := allowable_length_eq_succ hseq; omega)) i j) :
    (isEuclideanPseudolineArrangement_wiringDiagram hseq).crossingX hij =
      (k.1 : ℝ) + 1 / 2 := by
  exact ((isEuclideanPseudolineArrangement_wiringDiagram hseq).eq_crossingX_of_apply_eq hij
    (wiringDiagram_step_switch hseq k.2 hij hsw).1).symm

end EuclideanArrangement

section VertexIncidenceAndNontriviality

/-- For every element `i : Fin n`, the number of crossing vertices of `wiringDiagram seq` lying
on wire `i` equals `localHalfPeriod seq i`. -/
theorem ncard_vertices_inter_wiringDiagram {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (i : Fin n) :
    (LineArrangement.vertices (pseudolineFamily (wiringDiagram seq)) ∩
      pseudolineGraph (wiringDiagram seq i)).ncard = localHalfPeriod seq i := by
  let hf := isEuclideanPseudolineArrangement_wiringDiagram hseq
  have hlen := allowable_length_eq_succ hseq
  let S : Finset ℕ := (Finset.range (halfPeriod seq)).filter fun t ↦
    ∃ ht : t + 1 < seq.length, 2 ≤ (stepBlock seq[t] seq[t + 1] i).length
  let ψ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    mkPoint ((t : ℝ) + 1 / 2) (wiringDiagram seq i ((t : ℝ) + 1 / 2))
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp only [ψ, mkPoint_zero] at h0
    have hcast : (t₁ : ℝ) = (t₂ : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hset_eq :
      LineArrangement.vertices (pseudolineFamily (wiringDiagram seq)) ∩
        pseudolineGraph (wiringDiagram seq i) = ↑(S.image ψ) := by
    ext p
    simp only [Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hpV, hpi⟩
      rw [LineArrangement.mem_vertices_iff] at hpV
      rcases hpV with ⟨L₁, ⟨a, rfl⟩, L₂, ⟨b, rfl⟩, hne_L, hpa, hpb⟩
      have hab : a ≠ b :=
        fun h ↦ hne_L (congrArg (fun idx ↦ pseudolineGraph (wiringDiagram seq idx)) h)
      have hex_j : ∃ j : Fin n, j ≠ i ∧ p ∈ pseudolineGraph (wiringDiagram seq j) := by
        by_cases hai : a = i
        · exact ⟨b, fun hbi ↦ hab (hai.trans hbi.symm), hpb⟩
        · exact ⟨a, hai, hpa⟩
      rcases hex_j with ⟨j, hji, hpj⟩
      obtain ⟨k, ⟨hk1, hsw⟩, _⟩ := exists_unique_switch hseq hji.symm
      have hp_eq : p = hf.crossingPoint hji.symm := hf.eq_crossingPoint_of_mem hji.symm hpi hpj
      have hx_eq : hf.crossingX hji.symm = (k.1 : ℝ) + 1 / 2 :=
        crossingX_wiringDiagram_eq hseq hji.symm k hsw
      refine ⟨k.1, ⟨k.2, hk1, (two_le_stepBlock_length_iff _ _ _).mpr ⟨j, hji, hsw⟩⟩, ?_⟩
      have hcp : hf.crossingPoint hji.symm =
          mkPoint (hf.crossingX hji.symm) (wiringDiagram seq i (hf.crossingX hji.symm)) := rfl
      rw [hp_eq, hcp, hx_eq]
    · rintro ⟨t, ⟨htm, ht1, hblk⟩, rfl⟩
      rcases (two_le_stepBlock_length_iff _ _ _).mp hblk with ⟨j, hji, hsw⟩
      have hx_eq : hf.crossingX hji.symm = (t : ℝ) + 1 / 2 :=
        crossingX_wiringDiagram_eq hseq hji.symm ⟨t, htm⟩ hsw
      have hcp : hf.crossingPoint hji.symm =
          mkPoint (hf.crossingX hji.symm) (wiringDiagram seq i (hf.crossingX hji.symm)) := rfl
      have hψ_eq : ψ t = hf.crossingPoint hji.symm := by
        rw [hcp, hx_eq]
      rw [hψ_eq]
      exact ⟨hf.crossingPoint_mem_vertices hji.symm, hf.crossingPoint_mem_left hji.symm⟩
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hψ_inj,
    localHalfPeriod_eq_card_range hseq.1 i]

/-- Every nontrivial allowable sequence (`2 ≤ halfPeriod seq`) yields a nontrivial (non-pencil)
Euclidean pseudoline arrangement `wiringDiagram seq`. -/
theorem isNontrivialEuclideanArrangement_wiringDiagram {n : ℕ}
    {seq : List (Equiv.Perm (Fin n))} (hseq : IsAllowableSequence seq)
    (hnt : IsNontrivialSequence seq) :
    IsNontrivialEuclideanArrangement (wiringDiagram seq) := by
  let hf := isEuclideanPseudolineArrangement_wiringDiagram hseq
  refine ⟨hf, fun hpencil ↦ ?_⟩
  rw [LineArrangement.isPencil_iff] at hpencil
  rcases hpencil with ⟨p₀, hp₀⟩
  have hlen := allowable_length_eq_succ hseq
  have hex_step_switch : ∀ t : ℕ, (ht : t < halfPeriod seq) →
      ∃ i j : Fin n, i ≠ j ∧
        switches (seq[t]'(by omega)) (seq[t + 1]'(by omega)) i j := by
    intro t ht
    rcases allowable_step_at hseq ht with ⟨hne, lo, hi, hbounds, hsame, hmono, hrev⟩
    have hex_p : ∃ p : Fin n,
        (seq[t]'(by omega)) p ≠ (seq[t + 1]'(by omega)) p := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    rcases hex_p with ⟨p, hp⟩
    let p' : Fin n := ⟨lo p + hi p - p.1, by have := hbounds p; omega⟩
    have hpp' : p ≠ p' := by
      intro heq
      apply hp
      rw [hrev p]
      exact congrArg (seq[t]'(by omega)) heq
    let i := (seq[t]'(by omega)) p
    let j := (seq[t]'(by omega)) p'
    have hij : i ≠ j := fun h ↦ hpp' ((seq[t]'(by omega)).injective h)
    refine ⟨i, j, hij, (switches_iff_same_block hbounds hsame hmono hrev hij).mpr ?_⟩
    have hp'_in : lo p ≤ p'.1 ∧ p'.1 ≤ hi p := by have := hbounds p; dsimp [p']; omega
    have hsymm_i : (seq[t]'(by omega)).symm i = p := Equiv.symm_apply_apply _ _
    have hsymm_j : (seq[t]'(by omega)).symm j = p' := Equiv.symm_apply_apply _ _
    rw [hsymm_i, hsymm_j]
    exact hsame p p' hp'_in.1 hp'_in.2
  have hm_ge2 : 2 ≤ halfPeriod seq := hnt
  obtain ⟨i₀, j₀, hij₀, hsw₀⟩ := hex_step_switch 0 (by omega)
  obtain ⟨i₁, j₁, hij₁, hsw₁⟩ := hex_step_switch 1 (by omega)
  have hmem_i₀ : p₀ ∈ pseudolineGraph (wiringDiagram seq i₀) :=
    hp₀ _ (pseudolineGraph_mem_pseudolineFamily _ i₀)
  have hmem_j₀ : p₀ ∈ pseudolineGraph (wiringDiagram seq j₀) :=
    hp₀ _ (pseudolineGraph_mem_pseudolineFamily _ j₀)
  have hmem_i₁ : p₀ ∈ pseudolineGraph (wiringDiagram seq i₁) :=
    hp₀ _ (pseudolineGraph_mem_pseudolineFamily _ i₁)
  have hmem_j₁ : p₀ ∈ pseudolineGraph (wiringDiagram seq j₁) :=
    hp₀ _ (pseudolineGraph_mem_pseudolineFamily _ j₁)
  have hx₀_eq : p₀ 0 = ((0 : ℕ) : ℝ) + 1 / 2 := by
    rw [hf.eq_crossingX_of_apply_eq hij₀ (hmem_i₀.symm.trans hmem_j₀),
      crossingX_wiringDiagram_eq hseq hij₀ ⟨0, by omega⟩ hsw₀]
  have hx₁_eq : p₀ 0 = ((1 : ℕ) : ℝ) + 1 / 2 := by
    rw [hf.eq_crossingX_of_apply_eq hij₁ (hmem_i₁.symm.trans hmem_j₁),
      crossingX_wiringDiagram_eq hseq hij₁ ⟨1, by omega⟩ hsw₁]
  norm_num at hx₀_eq hx₁_eq
  linarith

/-- Any linear vertex-incidence lower bound for nontrivial Euclidean pseudoline arrangements
(Conjecture 2) implies the corresponding local half-period lower bound
for nontrivial allowable sequences (Statement `\mathrm{B}'`). -/
theorem dirac_goodman_pollack_sequence_of_pseudoline {c : ℝ}
    (hbound : ∀ {n : ℕ} (f : Fin n → ℝ → ℝ),
      IsNontrivialEuclideanArrangement f →
      ∃ i : Fin n,
        c * (n : ℝ) ≤
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ))
    {n : ℕ} (seq : List (Equiv.Perm (Fin n)))
    (hseq : IsAllowableSequence seq) (hnt : IsNontrivialSequence seq) :
    ∃ i : Fin n, c * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ) := by
  obtain ⟨i, hi⟩ := hbound (wiringDiagram seq)
    (isNontrivialEuclideanArrangement_wiringDiagram hseq hnt)
  rw [ncard_vertices_inter_wiringDiagram hseq i] at hi
  exact ⟨i, hi⟩

/-- Non-vacuity witness on the worked 5-sequence (`wiring2.pdf`): its wiring diagram is a
nontrivial Euclidean pseudoline arrangement whose wire vertex counts equal `[3, 4, 3, 4, 3]`. -/
theorem workedFiveSequence_wiringDiagram_witness :
    IsNontrivialEuclideanArrangement (wiringDiagram workedFiveSequence) ∧
      (LineArrangement.vertices (pseudolineFamily (wiringDiagram workedFiveSequence)) ∩
        pseudolineGraph (wiringDiagram workedFiveSequence 0)).ncard = 3 ∧
      (LineArrangement.vertices (pseudolineFamily (wiringDiagram workedFiveSequence)) ∩
        pseudolineGraph (wiringDiagram workedFiveSequence 1)).ncard = 4 ∧
      (LineArrangement.vertices (pseudolineFamily (wiringDiagram workedFiveSequence)) ∩
        pseudolineGraph (wiringDiagram workedFiveSequence 2)).ncard = 3 ∧
      (LineArrangement.vertices (pseudolineFamily (wiringDiagram workedFiveSequence)) ∩
        pseudolineGraph (wiringDiagram workedFiveSequence 3)).ncard = 4 ∧
      (LineArrangement.vertices (pseudolineFamily (wiringDiagram workedFiveSequence)) ∩
        pseudolineGraph (wiringDiagram workedFiveSequence 4)).ncard = 3 := by
  refine ⟨isNontrivialEuclideanArrangement_wiringDiagram
      workedFiveSequence_isAllowable workedFiveSequence_isNontrivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ncard_vertices_inter_wiringDiagram workedFiveSequence_isAllowable]
    decide

end VertexIncidenceAndNontriviality

end Papers.arxiv_2204_06101

end
