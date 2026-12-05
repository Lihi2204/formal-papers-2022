module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.AdditiveResidueGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The $(p - 1)$-Recurrent Property and Closed-Segment Decomposition (Proposition 4.5)

This module formalizes Proposition 4.5 (`\label{prop:walk_hits_p-1_with_every_i}`) and the
$(p - 1)$-recurrent walk decomposition of Section 4.3 of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824v2`).

## Main declarations

- `Papers.«arxiv-2207.01824».isPSubOneRecurrent_of_isLargest`: Proposition 4.5(a).
- `Papers.«arxiv-2207.01824».isPSubOneRecurrent_of_isLongest`: Proposition 4.5(b).
- `Papers.«arxiv-2207.01824».RecurrentSegment`: closed $(p - 1)$-to-$(p - 1)$ segment using
  `i`-edges followed by `(i + 1)`-edges while avoiding `0 : ZMod p`.
- `Papers.«arxiv-2207.01824».RecurrentSegment.eq_of_length_eq`: uniqueness of a closed segment of
  given total step count.
- `Papers.«arxiv-2207.01824».RecurrentSegment.dual`: reversal duality between `i` and `p - 1 - i`.
- `Papers.«arxiv-2207.01824».rowMultOfSegments`,
  `Papers.«arxiv-2207.01824».isValidRowMult_rowMultOfSegments`,
  `Papers.«arxiv-2207.01824».exists_segments_of_isPSubOneRecurrent`: decomposition of every valid
  $(p - 1)$-recurrent walk into independent segments at $2 \le i \le p - 2$ and a final
  $(p - 1)$-edge tail of length $\le p - 2$.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 4.2, `\label{prop:walk_hits_p-1_with_every_i}`, `\label{item:p-1-recurrent_partition}`:
  `isPSubOneRecurrent_of_isLargest`.
- Section 4.2, `\label{prop:walk_hits_p-1_with_every_i}`, `\label{item:p-1-recurrent_walk}`:
  `isPSubOneRecurrent_of_isLongest`.
- Section 4.3 (decomposition (i)–(iii) and `thm:longest_walk` / `cor:row_multiplicity_symmetry`):
  `RecurrentSegment`, `RecurrentSegment.eq_of_length_eq`, `RecurrentSegment.dual`,
  `rowMultOfSegments`, `isValidRowMult_rowMultOfSegments`,
  `exists_segments_of_isPSubOneRecurrent`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Proposition 4.5: $(p - 1)$-recurrence of largest partitions and longest walks -/

private theorem exists_return_path_of_not_reachable {p i : ℕ} (hp : Nat.Prime p)
    (hi : i ∈ Finset.Ico 1 p) {s : ZMod p} (hs0 : s ≠ 0) (hsm1 : s ≠ -1)
    (hnot : ¬ ∃ k : ℕ, 1 ≤ k ∧ s + (k : ZMod p) * (i : ZMod p) = s + 1 ∧
      ∀ t ∈ Finset.Icc 1 k, s + (t : ZMod p) * (i : ZMod p) ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (s + 1) + (k : ZMod p) * (i : ZMod p) = s ∧
      ∀ u ∈ Finset.Icc 1 k, (s + 1) + (u : ZMod p) * (i : ZMod p) ≠ 0 := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi; obtain ⟨u, hu⟩ := exists_unit_zmod_natCast hp hi1 hip
  set t₀ := (-s * ↑(u⁻¹)).val; set t₁ := (↑(u⁻¹) : ZMod p).val
  have ht₀_lt : t₀ < p := ZMod.val_lt _; have ht₁_lt : t₁ < p := ZMod.val_lt _
  have ht₀_eq : s + (t₀ : ZMod p) * (i : ZMod p) = 0 := by
    rw [ZMod.natCast_zmod_val, ← hu]
    calc s + (-s * ↑(u⁻¹)) * (u : ZMod p)
      _ = s - s * (↑(u⁻¹) * (u : ZMod p)) := by ring
      _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]
  have ht₁_eq : (t₁ : ZMod p) * (i : ZMod p) = 1 := by
    rw [ZMod.natCast_zmod_val, ← hu]; exact Units.inv_mul u
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0; have ht0 : t₀ = 0 := by omega
    rw [ht0, Nat.cast_zero, zero_mul, add_zero] at ht₀_eq; exact hs0 ht₀_eq
  have ht₁_pos : 1 ≤ t₁ := by
    by_contra h0; have ht1 : t₁ = 0 := by omega
    rw [ht1, Nat.cast_zero, zero_mul] at ht₁_eq; exact zero_ne_one ht₁_eq
  have ht₀_lt_t₁ : t₀ < t₁ := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [← heq] at ht₀_eq; apply hsm1; linear_combination ht₀_eq - ht₁_eq
    · apply hnot; refine ⟨t₁, ht₁_pos, by linear_combination ht₁_eq, fun t ht hz ↦ ?_⟩
      obtain ⟨ht1, htt₁⟩ := Finset.mem_Icc.mp ht
      have hdiff : ((t₀ - t : ℕ) : ZMod p) * (u : ZMod p) = 0 := by
        rw [Nat.cast_sub (by omega), hu]; linear_combination ht₀_eq - hz
      exact zmod_natCast_mul_unit_ne_zero u (by omega) (by omega) hdiff
  refine ⟨p - t₁, by omega, ?_, fun w hw ↦ ?_⟩
  · rw [Nat.cast_sub ht₁_lt.le, ZMod.natCast_self]; linear_combination -ht₁_eq
  · obtain ⟨hw1, hwk⟩ := Finset.mem_Icc.mp hw
    intro hz; have hdiff : ((t₁ + w - t₀ : ℕ) : ZMod p) * (u : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hu]; linear_combination hz + ht₁_eq - ht₀_eq
    exact zmod_natCast_mul_unit_ne_zero u (by omega) (by omega) hdiff

/-- **Proposition 4.5(a)**: For an odd prime `p`, the walk of a largest rightmost $p$-core
$p'$-partition `μ` is $(p - 1)$-recurrent (`IsPSubOneRecurrent p (rowMult p μ)`). -/
theorem isPSubOneRecurrent_of_isLargest {p n : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {μ : Nat.Partition n} (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ)
    (hrm : IsRightmostAbacus p μ)
    (hlargest : ∀ (n' : ℕ) (μ' : Nat.Partition n'), IsPCorePPrime p μ' → n' ≤ n) :
    IsPSubOneRecurrent p (rowMult p μ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let m := rowMult p μ
  have hm : IsValidRowMult p m := isValidRowMult_rowMult hp.two_le hcore hpprime hrm
  have hall_pos : ∀ j ∈ Finset.Ico 1 p, 0 < m j := fun j hj ↦
    rowMult_pos_of_isLargest hp hp_odd hj hcore hpprime hrm hlargest
  have hrec : (ofRowMult p m).1 = n :=
    congrArg Sigma.fst (ofRowMult_rowMult (by omega : 1 ≤ p) hcore hrm)
  have hgt_contra : ∀ (m' : ℕ → ℕ), IsValidRowMult p m' → (ofRowMult p m).1 < (ofRowMult p m').1 →
      False := by
    intro m' hm' hlt
    have hle := hlargest (ofRowMult p m').1 (ofRowMult p m').2
      ⟨isCore_ofRowMult (by omega) m', (isPPrimePartition_ofRowMult_iff hp.two_le m').mpr hm'.2⟩
    exact Nat.not_lt.mpr hle (hrec.symm ▸ hlt)
  have hge2 : ∀ i ∈ Finset.Ico 2 p, ∃ t < m i,
      walkVertexBefore p m i + (t : ZMod p) * (i : ZMod p) = -1 ∨
        walkVertexBefore p m i + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = -1 := by
    intro i hi; by_contra hno; push Not at hno
    obtain ⟨hi2, hip⟩ := Finset.mem_Ico.mp hi
    have hmi : 0 < m i := hall_pos i (Finset.mem_Ico.mpr ⟨by omega, hip⟩)
    have hmi_prev : 0 < m (i - 1) := hall_pos (i - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    set r := walkVertexBefore p m i; set s := walkVertexBefore p m (i + 1)
    have hnot_m1 : ∀ t ≤ m i, r + (t : ZMod p) * (i : ZMod p) ≠ -1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · have := (hno (m i - 1) (by omega)).2
        rwa [show m i - 1 + 1 = m i by omega] at this
      · exact (hno t hlt).1
    let m' : ℕ → ℕ := fun j ↦
      if j = i - 1 then m (i - 1) - 1 else if j = i then m i + 2
      else if j = i + 1 then m (i + 1) - 1 else m j
    have hvb_low : walkVertexBefore p m' (i - 1) = walkVertexBefore p m (i - 1) :=
      walkVertexBefore_congr fun x hx ↦ by
        simp [m', show x ≠ i - 1 by omega, show x ≠ i by omega, show x ≠ i + 1 by omega]
    have hrd : walkVertexBefore p m (i - 1) + (m (i - 1) : ZMod p) * ((i - 1 : ℕ) : ZMod p) = r :=
      by rw [← walkVertexBefore_succ (by omega), show i - 1 + 1 = i by omega]
    have hvb_i : walkVertexBefore p m' i = r - ((i - 1 : ℕ) : ZMod p) := by
      rw [show i = i - 1 + 1 by omega, walkVertexBefore_succ (by omega), hvb_low]
      simp only [m', ↓reduceIte, Nat.cast_sub hmi_prev, Nat.cast_one]; push_cast
      linear_combination hrd
    have hsd : r + (m i : ZMod p) * (i : ZMod p) = s := (walkVertexBefore_succ (by omega) m).symm
    have hvb_i1 : walkVertexBefore p m' (i + 1) = s + ((i + 1 : ℕ) : ZMod p) := by
      rw [walkVertexBefore_succ (by omega), hvb_i]
      simp only [m', show i ≠ i - 1 by omega, ↓reduceIte, Nat.cast_add]
      rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; linear_combination hsd
    have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := i - 1) (c := min (i + 2) p)
      (by omega) (by omega) hm
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m']; split_ifs with h1 h2 h3
        · omega
        · omega
        · subst h3
          have hm0 : m (i + 1) = 0 :=
            hm.1 (i + 1) (by simp only [Finset.mem_Ico, not_and_or, not_le, not_lt]; omega)
          simp [hm0]
        · exact hm.1 j (by simp only [Finset.mem_Ico, not_and_or, not_le, not_lt]; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt, min_le_iff] at hj
        simp only [m', show j ≠ i - 1 by omega, show j ≠ i by omega, ↓reduceIte]
        split_ifs with h3
        · subst h3
          have hm0 : m (i + 1) = 0 :=
            hm.1 (i + 1) (by simp only [Finset.mem_Ico, not_and_or, not_le, not_lt]; omega)
          simp [hm0]
        · rfl)
      (by rcases eq_or_lt_of_le (show i ≤ p - 1 by omega) with hip1 | hip2
          · have hmin : min (i + 2) p = p := by omega
            have hp_eq : i + 1 = p := by omega
            rw [hmin, ← congrArg (walkVertexBefore p m') hp_eq,
              ← congrArg (walkVertexBefore p m) hp_eq, hvb_i1, hip1,
              show p - 1 + 1 = p by omega, ZMod.natCast_self, add_zero]
            exact congrArg (walkVertexBefore p m) hp_eq
          · have hmin : min (i + 2) p = i + 2 := by omega
            rw [hmin, walkVertexBefore_succ (by omega : 1 ≤ i + 1), hvb_i1,
              walkVertexBefore_succ (by omega : 1 ≤ i + 1)]
            have hmi1 := hall_pos (i + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega, ↓reduceIte,
              Nat.cast_sub hmi1, Nat.cast_one]; push_cast; ring)
      (fun j hj t ht hz ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        rcases eq_or_lt_of_le hj1 with hj_eq | hgt1
        · subst hj_eq
          simp only [m', ↓reduceIte] at ht; rw [hvb_low] at hz
          exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr
            ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t, by omega, hz⟩)
        · rcases eq_or_lt_of_le (show i ≤ j by omega) with hji_eq | hgt2
          · subst hji_eq
            simp only [m', show i ≠ i - 1 by omega, ↓reduceIte] at ht
            rw [hvb_i, Nat.cast_sub (by omega : 1 ≤ i)] at hz; push_cast at hz
            by_cases htm : t ≤ m i
            · have heq : r - ((i : ZMod p) - 1) + ((t : ZMod p) + 1) * (i : ZMod p) =
                  (r + (t : ZMod p) * (i : ZMod p)) + 1 := by ring
              rw [heq] at hz; apply hnot_m1 t htm; linear_combination hz
            · have ht_eq : t = m i + 1 := by omega
              subst ht_eq
              have hltp : i < p - 1 := by
                by_contra hge
                have hi_pred : i = p - 1 := by omega
                rw [hi_pred, zmod_natCast_sub_one (by omega)] at hz hsd
                push_cast at hz
                apply mem_abacus_endpoint_ne_zero hm (Finset.mem_Ico.mpr ⟨by omega, hip⟩) hmi
                change s = 0; linear_combination hz - hsd
              have hmi1 := hall_pos (i + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
              refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, 0, hmi1, ?_⟩
              have heq : r - ((i : ZMod p) - 1) + (((m i + 1 : ℕ) : ZMod p) + 1) * (i : ZMod p) =
                  s + ((0 + 1 : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
                push_cast; linear_combination hsd
              rwa [heq] at hz
          · have hj_eq : j = i + 1 := by omega
            subst hj_eq
            have hip1 : i + 1 < p := by
              by_contra hge
              have hm0 : m (i + 1) = 0 := hm.1 (i + 1) (by simp [Finset.mem_Ico]; omega)
              simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega, ↓reduceIte,
                hm0] at ht
              omega
            simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega, ↓reduceIte] at ht
            rw [hvb_i1] at hz
            apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
            have ht1 : t + 1 < m (i + 1) := Nat.add_lt_of_lt_sub ht
            refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, hip1⟩, t + 1, ht1, ?_⟩
            rw [← hz]; push_cast; ring)
    apply hgt_contra m' hm'
    set b := beadMultOfRowMult m; set b' := beadMultOfRowMult m'
    have hb_eq : ∀ j ∈ Finset.Ico 1 p,
        (b' j : ℤ) = (b j : ℤ) + (if j = i then 1 else 0) - (if j = i - 1 then 1 else 0) := by
      have hall : ∀ j, j < p →
          (b' j : ℤ) = (b j : ℤ) + (if j = i then 1 else 0) - (if j = i - 1 then 1 else 0) := by
        intro j; induction j with
        | zero => intro _; simp [b, b', show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ i - 1 by omega]
        | succ j ih =>
          intro hjp
          have h1 : (b' (j + 1) : ℤ) = (b' j : ℤ) + (m' (j + 1) : ℤ) := by
            exact_mod_cast beadMultOfRowMult_succ m' j
          have h0 : (b (j + 1) : ℤ) = (b j : ℤ) + (m (j + 1) : ℤ) := by
            exact_mod_cast beadMultOfRowMult_succ m j
          rw [h1, h0, ih (by omega)]
          rcases lt_trichotomy (j + 1) (i - 1) with hlt1 | heq1 | hgt1
          · simp only [m', show j + 1 ≠ i - 1 by omega, show j + 1 ≠ i by omega,
              show j + 1 ≠ i + 1 by omega, show j ≠ i by omega, show j ≠ i - 1 by omega,
              ↓reduceIte]
            ring
          · simp only [m', heq1, show i - 1 ≠ i by omega, show j ≠ i by omega,
              show j ≠ i - 1 by omega, ↓reduceIte, Nat.cast_sub hmi_prev, Nat.cast_one]
            ring
          · rcases lt_trichotomy (j + 1) i with hlt2 | heq2 | hgt2
            · omega
            · rw [heq2, show j = i - 1 by omega]
              simp only [m', show i ≠ i - 1 by omega, show i - 1 ≠ i by omega, ↓reduceIte,
                Nat.cast_add, Nat.cast_ofNat]
              ring
            · rcases lt_trichotomy (j + 1) (i + 1) with hlt3 | heq3 | hgt3
              · omega
              · have hmi1 : 1 ≤ m (i + 1) :=
                  hall_pos (i + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                rw [heq3, show j = i by omega]
                simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega,
                  show i ≠ i - 1 by omega, ↓reduceIte, Nat.cast_sub hmi1, Nat.cast_one]
                ring
              · simp only [m', show j + 1 ≠ i - 1 by omega, show j + 1 ≠ i by omega,
                  show j + 1 ≠ i + 1 by omega, show j ≠ i by omega, show j ≠ i - 1 by omega,
                  ↓reduceIte]
                ring
      exact fun j hj ↦ hall j (Finset.mem_Ico.mp hj).2
    have hi_mem : i ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hip⟩
    have hip_mem : i - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hL_eq : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) = ∑ j ∈ Finset.Ico 1 p, (b j : ℤ) := by
      rw [Finset.sum_congr rfl hb_eq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', hi_mem,
        hip_mem, ↓reduceIte]; ring
    have hsq_eq : ∑ j ∈ Finset.Ico 1 p, ((b' j : ℤ) ^ 2 - (b j : ℤ) ^ 2) =
        2 * ((b i : ℤ) - (b (i - 1) : ℤ)) + 2 := by
      rw [Finset.sum_congr rfl fun (j : ℕ) hj ↦ show ((b' j : ℤ) ^ 2 - (b j : ℤ) ^ 2) =
        (if j = i then 2 * (b i : ℤ) + 1 else 0) +
          (if j = i - 1 then -2 * (b (i - 1) : ℤ) + 1 else 0) by
        rw [hb_eq j hj]; split_ifs <;> first | omega | (subst_vars; ring), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', hi_mem, hip_mem, ↓reduceIte]; ring
    have hlin_eq : ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * ((b' j : ℤ) - (b j : ℤ)) = 1 := by
      rw [Finset.sum_congr rfl fun (j : ℕ) hj ↦ show (j : ℤ) * ((b' j : ℤ) - (b j : ℤ)) =
        (if j = i then (i : ℤ) else 0) - (if j = i - 1 then ((i - 1 : ℕ) : ℤ) else 0) by
        rw [hb_eq j hj]; split_ifs <;> omega, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', hi_mem, hip_mem, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ i),
        Nat.cast_one]; ring
    have hb_ge : (b (i - 1) : ℤ) ≤ (b i : ℤ) := by
      exact_mod_cast monotone_beadMultOfRowMult m (by omega : i - 1 ≤ i)
    have hsub1 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ p) b'
    have hsub0 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ p) b
    rw [hL_eq] at hsub1
    rw [Finset.sum_sub_distrib] at hsq_eq
    simp only [mul_sub, Finset.sum_sub_distrib] at hlin_eq
    rw [ofRowMult_def, ofRowMult_def]
    generalize hN0 : (ofBeadMult p b).1 = N0 at hsub0 ⊢
    generalize hN1 : (ofBeadMult p b').1 = N1 at hsub1 ⊢
    set L : ℤ := ∑ j ∈ Finset.Ico 1 p, (b j : ℤ)
    set S2_0 : ℤ := ∑ j ∈ Finset.Ico 1 p, (b j : ℤ) ^ 2
    set S2_1 : ℤ := ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) ^ 2
    set S1_0 : ℤ := ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b j : ℤ)
    set S1_1 : ℤ := ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b' j : ℤ)
    change S2_1 - S2_0 = _ at hsq_eq
    change S1_1 - S1_0 = _ at hlin_eq
    change 2 * (N1 : ℤ) = L * (1 - L - (p : ℤ)) + (p : ℤ) * S2_1 + 2 * S1_1 at hsub1
    change 2 * (N0 : ℤ) = L * (1 - L - (p : ℤ)) + (p : ℤ) * S2_0 + 2 * S1_0 at hsub0
    have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hpos : (0 : ℤ) < (p : ℤ) * (2 * ((b i : ℤ) - (b (i - 1) : ℤ)) + 2) := by nlinarith
    have hdiff : 2 * (N1 : ℤ) - 2 * (N0 : ℤ) =
        (p : ℤ) * (2 * ((b i : ℤ) - (b (i - 1) : ℤ)) + 2) + 2 := by
      linear_combination hsub1 - hsub0 + (p : ℤ) * hsq_eq + 2 * hlin_eq
    linarith
  intro i hi; obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · by_contra hno; push Not at hno
    have hm1_pos : 0 < m 1 := hall_pos 1 hi
    have hm1_le : m 1 ≤ p - 2 := by
      by_contra hgt
      have hz := (hno (m 1 - 1) (by change m 1 - 1 < m 1; omega)).2
      change walkVertexBefore p m 1 + ((m 1 - 1 + 1 : ℕ) : ZMod p) * ((1 : ℕ) : ZMod p) ≠ -1 at hz
      rw [show m 1 - 1 + 1 = m 1 by omega, walkVertexBefore_one, zero_add, Nat.cast_one,
        mul_one] at hz
      by_cases hm1_eq : m 1 = p - 1
      · rw [hm1_eq, zmod_natCast_sub_one (by omega)] at hz; exact hz rfl
      · exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨1, hi, p - 1, by omega,
          by rw [walkVertexBefore_one, zero_add, show p - 1 + 1 = p by omega, Nat.cast_one,
            mul_one, ZMod.natCast_self]⟩)
    obtain ⟨t, ht, h2_eq⟩ := hge2 2 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hvb2 : walkVertexBefore p m 2 = (m 1 : ZMod p) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, walkVertexBefore_succ le_rfl]; simp
    rw [hvb2] at h2_eq
    set S := (Finset.range (m 2 + 1)).filter fun w ↦ ((m 1 + 2 * w : ℕ) : ZMod p) = -1
    have hS : S.Nonempty := by
      rcases h2_eq with h1 | h2
      · exact ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by push_cast at h1 ⊢; linear_combination h1⟩⟩
      · exact ⟨t + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by push_cast at h2 ⊢; linear_combination h2⟩⟩
    obtain ⟨u, hu_rng, hu_cast, hu_min⟩ :
        ∃ u ∈ Finset.range (m 2 + 1), ((m 1 + 2 * u : ℕ) : ZMod p) = -1 ∧
          ∀ v ∈ Finset.range (m 2 + 1), ((m 1 + 2 * v : ℕ) : ZMod p) = -1 → u ≤ v :=
      ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).1,
        (Finset.mem_filter.mp (Finset.min'_mem S hS)).2,
        fun v hv hvc ↦ Finset.min'_le S v (Finset.mem_filter.mpr ⟨hv, hvc⟩)⟩
    have hum2 : u ≤ m 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_rng)
    have hu_le : m 1 + 2 * u ≤ p - 1 := by
      have hbound : ∀ v ≤ u, m 1 + 2 * v ≤ p - 1 := by
        intro v; induction v with
        | zero => intro _; omega
        | succ v ih =>
          intro hvu; have hv_le := ih (by omega)
          have hv_ne : ((m 1 + 2 * v : ℕ) : ZMod p) ≠ -1 := fun h1 ↦ by
            have := hu_min v (Finset.mem_range.mpr (by omega)) h1; omega
          have hv_lt : m 1 + 2 * v < p - 1 := by
            rcases eq_or_lt_of_le hv_le with heq | hlt
            · exfalso; apply hv_ne; rw [heq, zmod_natCast_sub_one (by omega)]
            · exact hlt
          have hv1_ne : m 1 + 2 * (v + 1) ≠ p := fun heqp ↦ hm.2
            ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr
              ⟨2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, v, by omega, by
                rw [hvb2]; push_cast
                have : ((m 1 + 2 * (v + 1) : ℕ) : ZMod p) = 0 := by rw [heqp, ZMod.natCast_self]
                push_cast at this; linear_combination this⟩)
          omega
      exact hbound u le_rfl
    have hu_eq : m 1 + 2 * u = p - 1 := by
      by_contra hne
      have h0 : ((p - 1 - (m 1 + 2 * u) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hu_le, zmod_natCast_sub_one (by omega), hu_cast]; ring
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    have hu1 : 1 ≤ u := by
      by_contra h0; have hu0 : u = 0 := by omega
      rw [hu0] at hu_eq; omega
    let m' : ℕ → ℕ := fun j ↦ if j = 1 then p - 1 else if j = 2 then m 2 - u else m j
    have hucast : ((m 1 + 2 * u : ℕ) : ZMod p) = -1 := by
      rw [hu_eq, zmod_natCast_sub_one (by omega)]
    have hvb'_2 : walkVertexBefore p m' 2 = -1 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, walkVertexBefore_succ le_rfl]
      simp only [m', ↓reduceIte, walkVertexBefore_one, zero_add, Nat.cast_one, mul_one]
      exact zmod_natCast_sub_one (by omega)
    have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := 1) (c := 3)
      le_rfl (by omega) hm
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m', show j ≠ 1 by omega, show j ≠ 2 by omega, ↓reduceIte]
        exact hm.1 j (by simp only [Finset.mem_Ico, not_and_or, not_le, not_lt]; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp [m', show j ≠ 1 by omega, show j ≠ 2 by omega])
      (by rw [show (3 : ℕ) = 2 + 1 by rfl, walkVertexBefore_succ (by omega : 1 ≤ 2), hvb'_2,
            walkVertexBefore_succ (by omega : 1 ≤ 2), hvb2]
          simp only [m', show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, Nat.cast_sub hum2]
          push_cast at hucast ⊢; linear_combination -hucast)
      (fun j hj t ht hz ↦ by
        obtain ⟨hj1, hj3⟩ := Finset.mem_Ico.mp hj
        rcases eq_or_lt_of_le hj1 with hj_eq1 | _
        · subst hj_eq1
          simp only [m', ↓reduceIte, walkVertexBefore_one, zero_add, Nat.cast_one, mul_one] at ht hz
          exact zmod_natCast_ne_zero (by omega) (by omega) hz
        · have hj_eq : j = 2 := by omega
          subst hj_eq
          simp only [m', show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at ht; rw [hvb'_2] at hz
          apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
          refine ⟨2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t + u,
            Nat.add_lt_of_lt_sub ht, ?_⟩
          rw [hvb2]; push_cast at hucast hz ⊢; linear_combination hz + hucast)
    apply hgt_contra m' hm'
    set b := beadMultOfRowMult m; set b' := beadMultOfRowMult m'
    have hb_eq : ∀ j ∈ Finset.Ico 1 p,
        (b' j : ℤ) = (b j : ℤ) + (u : ℤ) + (if j = 1 then (u : ℤ) else 0) := by
      have hall : ∀ j, 1 ≤ j → j < p →
          (b' j : ℤ) = (b j : ℤ) + (u : ℤ) + (if j = 1 then (u : ℤ) else 0) := by
        intro j hj1; induction j, hj1 using Nat.le_induction with
        | base =>
          intro _
          simp only [b, b', beadMultOfRowMult_def, Finset.Icc_self, Finset.sum_singleton, m',
            ↓reduceIte]
          have : p - 1 = m 1 + 2 * u := hu_eq.symm; omega
        | succ j hj1 ih =>
          intro hjp
          have h1 : (b' (j + 1) : ℤ) = (b' j : ℤ) + (m' (j + 1) : ℤ) := by
            exact_mod_cast beadMultOfRowMult_succ m' j
          have h0 : (b (j + 1) : ℤ) = (b j : ℤ) + (m (j + 1) : ℤ) := by
            exact_mod_cast beadMultOfRowMult_succ m j
          rw [h1, h0, ih (by omega)]
          by_cases hj1_eq : j = 1
          · subst hj1_eq
            simp only [m', show (1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
            rw [Nat.cast_sub hum2]; push_cast; ring
          · simp only [m', hj1_eq, show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega, ↓reduceIte]
            ring
      exact fun j hj ↦ hall j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    set L : ℤ := ∑ j ∈ Finset.Ico 1 p, (b j : ℤ)
    have hL' : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) = L + (p : ℤ) * (u : ℤ) := by
      rw [Finset.sum_congr rfl hb_eq]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Finset.sum_ite_eq', hi, ↓reduceIte, L]
      ring
    have hsq : ∑ j ∈ Finset.Ico 1 p, ((b' j : ℤ) ^ 2 - (b j : ℤ) ^ 2) =
        (u : ℤ) * (2 * L + 2 * (b 1 : ℤ) + ((p : ℤ) + 2) * (u : ℤ)) := by
      rw [Finset.sum_congr rfl fun (j : ℕ) hj ↦ show ((b' j : ℤ) ^ 2 - (b j : ℤ) ^ 2) =
        2 * (u : ℤ) * (b j : ℤ) + (u : ℤ) ^ 2 +
          (if j = 1 then 2 * (u : ℤ) * (b 1 : ℤ) + 3 * (u : ℤ) ^ 2 else 0) by
        rw [hb_eq j hj]; split_ifs <;> subst_vars <;> ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Finset.sum_ite_eq', hi, ↓reduceIte, L]
      ring
    have hlin : 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * ((b' j : ℤ) - (b j : ℤ)) =
        (u : ℤ) * ((p : ℤ) ^ 2 - (p : ℤ) + 2) := by
      rw [Finset.sum_congr rfl fun (j : ℕ) hj ↦ show (j : ℤ) * ((b' j : ℤ) - (b j : ℤ)) =
        (u : ℤ) * (j : ℤ) + (if j = 1 then (u : ℤ) else 0) by
        rw [hb_eq j hj]; split_ifs <;> subst_vars <;> ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', hi, ↓reduceIte]
      have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (p - 1) 1
      simp only [zero_add] at h1; rw [show p - 1 + 1 = p by omega, Nat.Ico_zero_eq_range] at h1
      have h2 := Finset.sum_range_id_mul_two (p - 1)
      have hnat : ((2 * ∑ j ∈ Finset.Ico 1 p, j : ℕ) : ℤ) = (((p - 1) * p : ℕ) : ℤ) := by
        have h3 : 2 * ∑ j ∈ Finset.Ico 1 p, j = (p - 1) * p := by
          have h4 : 2 * ∑ j ∈ Finset.Ico 1 p, j = (p - 1) * (p - 1 - 1) + 2 * (p - 1) := by
            rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
            omega
          calc 2 * ∑ j ∈ Finset.Ico 1 p, j = (p - 1) * (p - 1 - 1) + 2 * (p - 1) := h4
            _ = (p - 1) * ((p - 1 - 1) + 2) := by ring
            _ = (p - 1) * p := by rw [show p - 1 - 1 + 2 = p by omega]
        exact_mod_cast h3
      push_cast at hnat; rw [Nat.cast_sub (by omega : 1 ≤ p)] at hnat; push_cast at hnat
      linear_combination (u : ℤ) * hnat
    rw [Finset.sum_sub_distrib] at hsq
    simp only [mul_sub, Finset.sum_sub_distrib] at hlin
    have hsub1 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ p) b'
    have hsub0 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ p) b
    rw [ofRowMult_def, ofRowMult_def]; dsimp only [L] at hL' hsq
    rw [hL'] at hsub1
    generalize hN0 : (ofBeadMult p b).1 = N0 at hsub0 ⊢
    generalize hN1 : (ofBeadMult p b').1 = N1 at hsub1 ⊢
    have hu_z : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu1
    have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hb1_z : (0 : ℤ) ≤ (b 1 : ℤ) := Nat.cast_nonneg _
    have hinner : (0 : ℤ) < 2 * (p : ℤ) * (b 1 : ℤ) + 2 * (p : ℤ) * (u : ℤ) + 2 := by nlinarith
    have hpos : (0 : ℤ) < (u : ℤ) * (2 * (p : ℤ) * (b 1 : ℤ) + 2 * (p : ℤ) * (u : ℤ) + 2) :=
      mul_pos (by linarith) hinner
    have hdiff : 2 * (N1 : ℤ) - 2 * (N0 : ℤ) =
        (u : ℤ) * (2 * (p : ℤ) * (b 1 : ℤ) + 2 * (p : ℤ) * (u : ℤ) + 2) := by
      linear_combination hsub1 - hsub0 + (p : ℤ) * hsq + hlin
    linarith
  · exact hge2 i (Finset.mem_Ico.mpr ⟨hi2, hip⟩)

/-- **Proposition 4.5(b)**: For an odd prime `p`, every longest walk `w` on $\mathcal{G}_p$ is
$(p - 1)$-recurrent (`IsPSubOneRecurrent p w.rowMult`). -/
theorem isPSubOneRecurrent_of_isLongest {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {w : AdditiveResidueWalk p} (hlongest : ∀ w' : AdditiveResidueWalk p, w'.length ≤ w.length) :
    IsPSubOneRecurrent p w.rowMult := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set m := w.rowMult; have hm := w.isValidRowMult_rowMult
  have hall_pos : ∀ j ∈ Finset.Ico 1 p, 0 < m j := fun j hj ↦
    walk_uses_all_labels_of_isLongest hp hp_odd hj hlongest
  intro i hi; by_contra hno; push Not at hno
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  have hmi : 0 < m i := hall_pos i hi
  set r := walkVertexBefore p m i; set s := walkVertexBefore p m (i + 1)
  have hs0 : s ≠ 0 := mem_abacus_endpoint_ne_zero hm hi hmi
  have hsm1 : s ≠ -1 := by
    have := (hno (m i - 1) (by omega)).2
    rwa [show m i - 1 + 1 = m i by omega, ← walkVertexBefore_succ hi1] at this
  have hnot_m1 : ∀ t ≤ m i, r + (t : ZMod p) * (i : ZMod p) ≠ -1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [← walkVertexBefore_succ hi1]; exact hsm1
    · exact (hno t hlt).1
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · apply not_reachable_succ_final_endpoint hp hp_odd hi hlongest
    refine ⟨1, le_rfl, by simp, fun t ht ↦ ?_⟩
    have ht_eq : t = 1 := by have := Finset.mem_Icc.mp ht; omega
    subst ht_eq
    intro hz; apply hsm1; linear_combination hz
  · obtain ⟨k, hk1, hret, havoid⟩ := exists_return_path_of_not_reachable hp hi hs0 hsm1
      (not_reachable_succ_final_endpoint hp hp_odd hi hlongest)
    have hmi_prev : 0 < m (i - 1) := hall_pos (i - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    let m' : ℕ → ℕ := fun j ↦
      if j = i - 1 then m (i - 1) - 1 else if j = i then m i + k + 1 else m j
    have hvb_low : walkVertexBefore p m' (i - 1) = walkVertexBefore p m (i - 1) :=
      walkVertexBefore_congr fun x hx ↦ by simp [m', show x ≠ i - 1 by omega, show x ≠ i by omega]
    have hrd : walkVertexBefore p m (i - 1) + (m (i - 1) : ZMod p) * ((i - 1 : ℕ) : ZMod p) = r :=
      by rw [← walkVertexBefore_succ (by omega), show i - 1 + 1 = i by omega]
    have hvb_i : walkVertexBefore p m' i = r - ((i - 1 : ℕ) : ZMod p) := by
      rw [show i = i - 1 + 1 by omega, walkVertexBefore_succ (by omega), hvb_low]
      simp only [m', ↓reduceIte, Nat.cast_sub hmi_prev, Nat.cast_one]; push_cast
      linear_combination hrd
    have hsd : r + (m i : ZMod p) * (i : ZMod p) = s := (walkVertexBefore_succ hi1 m).symm
    have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := i - 1) (c := i + 1)
      (by omega) (by omega) hm
      (fun j hj ↦ by
        have hj' := hj
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj'
        simp only [m', show j ≠ i - 1 by omega, show j ≠ i by omega, ↓reduceIte]
        change m j = 0; exact hm.1 j hj)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m', show j ≠ i - 1 by omega, show j ≠ i by omega, ↓reduceIte]
        rfl)
      (by rw [walkVertexBefore_succ hi1, hvb_i]
          simp only [m', show i ≠ i - 1 by omega, ↓reduceIte, Nat.cast_add]
          rw [Nat.cast_sub hi1]; push_cast; linear_combination hsd + hret)
      (fun j hj t ht hz ↦ by
        obtain ⟨hj1, hji⟩ := Finset.mem_Ico.mp hj
        rcases eq_or_lt_of_le hj1 with hj_eq | _
        · subst hj_eq
          simp only [m', ↓reduceIte] at ht; rw [hvb_low] at hz
          exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr
            ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t,
              Nat.lt_of_lt_of_le ht (Nat.sub_le _ _), hz⟩)
        · have hj_eq : j = i := by omega
          subst j
          simp only [m', show i ≠ i - 1 by omega, ↓reduceIte] at ht
          rw [hvb_i, Nat.cast_sub hi1] at hz; push_cast at hz
          by_cases htm : t ≤ m i
          · have heq : r - ((i : ZMod p) - 1) + ((t : ZMod p) + 1) * (i : ZMod p) =
                (r + (t : ZMod p) * (i : ZMod p)) + 1 := by ring
            rw [heq] at hz; apply hnot_m1 t htm; linear_combination hz
          · have heq : r - ((i : ZMod p) - 1) + ((t : ZMod p) + 1) * (i : ZMod p) =
                (s + 1) + ((t - m i : ℕ) : ZMod p) * (i : ZMod p) := by
              rw [Nat.cast_sub (by omega)]; linear_combination hsd
            rw [heq] at hz; exact havoid (t - m i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz)
    have hlen : (walkOfRowMult p m hm).length < (walkOfRowMult p m' hm').length := by
      rw [walkLength_eq_sum_rowMult, walkLength_eq_sum_rowMult]
      have hiprev_mem : i - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hi_mem : i ∈ (Finset.Ico 1 p).erase (i - 1) :=
        Finset.mem_erase.mpr ⟨by omega, hi⟩
      rw [← Finset.add_sum_erase _ _ hiprev_mem, ← Finset.add_sum_erase _ _ hi_mem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hiprev_mem, ← Finset.add_sum_erase _ _ hi_mem]
      have hrest : ∑ x ∈ ((Finset.Ico 1 p).erase (i - 1)).erase i, m x ≤
          ∑ x ∈ ((Finset.Ico 1 p).erase (i - 1)).erase i, m' x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        have hxip : x ≠ i - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        change m x ≤ m' x
        simp only [m', hxip, hxi, ↓reduceIte]; exact le_rfl
      have hmip_eq : m' (i - 1) = m (i - 1) - 1 := by simp [m']
      have hmi_eq : m' i = m i + k + 1 := by simp [m', show i ≠ i - 1 by omega]
      omega
    rw [walkOfRowMult_rowMult] at hlen; have := hlongest (walkOfRowMult p m' hm'); omega

/-! ### Closed $(p - 1)$-to-$(p - 1)$ segments and $(p - 1)$-recurrent decomposition -/

/-- A closed walk segment on $\mathcal{G}_p$ from `-1` back to `-1` traversing `fstSteps` edges
of label `i` followed by `sndSteps` edges of label `i + 1` while avoiding `0 : ZMod p`. -/
@[ext]
structure RecurrentSegment (p i : ℕ) where
  /-- Number of `i`-edges traversed after visiting `-1`. -/
  fstSteps : ℕ
  /-- Number of `(i + 1)`-edges traversed before returning to `-1`. -/
  sndSteps : ℕ
  /-- Bound `fstSteps < p`. -/
  fstSteps_lt : fstSteps < p
  /-- Bound `sndSteps < p`. -/
  sndSteps_lt : sndSteps < p
  /-- The segment starts at `-1` and ends at `-1`. -/
  closed_eq : (-1 : ZMod p) + (fstSteps : ZMod p) * (i : ZMod p) +
    (sndSteps : ZMod p) * ((i + 1 : ℕ) : ZMod p) = -1
  /-- None of the intermediate vertices on `i`-edges is `0 : ZMod p`. -/
  fst_avoids_zero : ∀ t ∈ Finset.Icc 1 fstSteps,
    (-1 : ZMod p) + (t : ZMod p) * (i : ZMod p) ≠ 0
  /-- None of the vertices on `(i + 1)`-edges is `0 : ZMod p`. -/
  snd_avoids_zero : ∀ u ∈ Finset.Icc 1 sndSteps,
    (-1 : ZMod p) + (fstSteps : ZMod p) * (i : ZMod p) +
      (u : ZMod p) * ((i + 1 : ℕ) : ZMod p) ≠ 0

/-- The trivial empty segment `(0, 0)` at `-1` for `1 ≤ p`. -/
def RecurrentSegment.zero (p i : ℕ) (hp : 1 ≤ p) : RecurrentSegment p i where
  fstSteps := 0
  sndSteps := 0
  fstSteps_lt := hp
  sndSteps_lt := hp
  closed_eq := by simp
  fst_avoids_zero t ht := by simp at ht
  snd_avoids_zero u hu := by simp at hu

/-- Total number of edges `fstSteps + sndSteps` in a closed segment. -/
def RecurrentSegment.length {p i : ℕ} (s : RecurrentSegment p i) : ℕ :=
  s.fstSteps + s.sndSteps

/-- Second step count of `RecurrentSegment.zero` is `0`. -/
@[simp]
theorem RecurrentSegment.zero_sndSteps (p i : ℕ) (hp : 1 ≤ p) :
    (RecurrentSegment.zero p i hp).sndSteps = 0 :=
  rfl

/-- Definitional formula for `RecurrentSegment.length`. -/
theorem RecurrentSegment.length_def {p i : ℕ} (s : RecurrentSegment p i) :
    s.length = s.fstSteps + s.sndSteps :=
  rfl

/-- Integer divisibility `p ∣ s.fstSteps * i + s.sndSteps * (i + 1)` for a closed segment. -/
theorem RecurrentSegment.dvd_closed {p i : ℕ} (s : RecurrentSegment p i) :
    (p : ℤ) ∣ (s.fstSteps : ℤ) * (i : ℤ) + (s.sndSteps : ℤ) * ((i : ℤ) + 1) := by
  have hz : (((s.fstSteps * i + s.sndSteps * (i + 1) : ℕ)) : ZMod p) = 0 := by
    have hcl := s.closed_eq
    push_cast at hcl ⊢; linear_combination hcl
  rw [ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨(k : ℤ), ?_⟩
  have hcast : ((s.fstSteps * i + s.sndSteps * (i + 1) : ℕ) : ℤ) = ((p * k : ℕ) : ℤ) := by
    exact_mod_cast hk
  push_cast at hcast
  exact hcast

/-- Uniqueness of a closed segment of given total length `s.length` for prime `p`. -/
theorem RecurrentSegment.eq_of_length_eq {p i : ℕ} (hp : Nat.Prime p)
    {s₁ s₂ : RecurrentSegment p i} (hlen : s₁.length = s₂.length) :
    s₁ = s₂ := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hsum_z : (s₁.fstSteps : ZMod p) + (s₁.sndSteps : ZMod p) =
      (s₂.fstSteps : ZMod p) + (s₂.sndSteps : ZMod p) := by
    have : ((s₁.fstSteps + s₁.sndSteps : ℕ) : ZMod p) =
        ((s₂.fstSteps + s₂.sndSteps : ℕ) : ZMod p) := congrArg Nat.cast hlen
    push_cast at this; exact this
  have h1 := s₁.closed_eq
  have h2 := s₂.closed_eq
  push_cast at h1 h2
  have hfst_z : (s₁.fstSteps : ZMod p) = (s₂.fstSteps : ZMod p) := by
    linear_combination -h1 + h2 + ((i : ZMod p) + 1) * hsum_z
  have hfst_val := congrArg ZMod.val hfst_z
  rw [ZMod.val_natCast_of_lt s₁.fstSteps_lt, ZMod.val_natCast_of_lt s₂.fstSteps_lt] at hfst_val
  have hsnd_val : s₁.sndSteps = s₂.sndSteps := by
    have : s₁.fstSteps + s₁.sndSteps = s₂.fstSteps + s₂.sndSteps := hlen
    omega
  ext
  · exact hfst_val
  · exact hsnd_val

/-- Reversal duality mapping a closed segment at `i` (`2 ≤ i ≤ p - 3`) to a closed segment at
`p - 1 - i` with swapped step counts `(sndSteps, fstSteps)`. -/
def RecurrentSegment.dual {p i : ℕ} (hp : 3 ≤ p) (_hi2 : 2 ≤ i) (hip3 : i ≤ p - 3)
    (s : RecurrentSegment p i) : RecurrentSegment p (p - 1 - i) where
  fstSteps := s.sndSteps
  sndSteps := s.fstSteps
  fstSteps_lt := s.sndSteps_lt
  sndSteps_lt := s.fstSteps_lt
  closed_eq := by
    have h1 : ((p - 1 - i : ℕ) : ZMod p) = -1 - (i : ZMod p) := by
      rw [Nat.cast_sub (by omega : i ≤ p - 1), zmod_natCast_sub_one (by omega)]
    have h2 : ((p - 1 - i + 1 : ℕ) : ZMod p) = -(i : ZMod p) := by
      rw [show p - 1 - i + 1 = p - i by omega, Nat.cast_sub (by omega : i ≤ p),
        ZMod.natCast_self]; ring
    have hcl := s.closed_eq
    push_cast at hcl
    rw [h1, h2]
    linear_combination -hcl
  fst_avoids_zero u hu := by
    obtain ⟨hu1, hus⟩ := Finset.mem_Icc.mp hu
    have h1 : ((p - 1 - i : ℕ) : ZMod p) = -1 - (i : ZMod p) := by
      rw [Nat.cast_sub (by omega : i ≤ p - 1), zmod_natCast_sub_one (by omega)]
    rw [h1]
    intro hz
    have hcl := s.closed_eq
    push_cast at hcl
    rcases eq_or_lt_of_le hus with rfl | hlt
    · have h0 : (-1 : ZMod p) + (s.fstSteps : ZMod p) * (i : ZMod p) = 0 := by
        linear_combination hcl + hz
      rcases Nat.eq_zero_or_pos s.fstSteps with hfst0 | hfst_pos
      · rw [hfst0] at h0; simp only [Nat.cast_zero, zero_mul, add_zero] at h0
        have hm1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := (zmod_natCast_sub_one (by omega)).symm
        rw [hm1] at h0
        exact zmod_natCast_ne_zero (by omega : 1 ≤ p - 1) (by omega : p - 1 < p) h0
      · exact s.fst_avoids_zero s.fstSteps (Finset.mem_Icc.mpr ⟨hfst_pos, le_rfl⟩) h0
    · apply s.snd_avoids_zero (s.sndSteps - u) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.cast_sub hus]; push_cast
      linear_combination hcl + hz
  snd_avoids_zero t ht := by
    obtain ⟨ht1, htf⟩ := Finset.mem_Icc.mp ht
    have h1 : ((p - 1 - i : ℕ) : ZMod p) = -1 - (i : ZMod p) := by
      rw [Nat.cast_sub (by omega : i ≤ p - 1), zmod_natCast_sub_one (by omega)]
    have h2 : ((p - 1 - i + 1 : ℕ) : ZMod p) = -(i : ZMod p) := by
      rw [show p - 1 - i + 1 = p - i by omega, Nat.cast_sub (by omega : i ≤ p),
        ZMod.natCast_self]; ring
    rw [h1, h2]
    intro hz
    have hcl := s.closed_eq
    push_cast at hcl
    rcases eq_or_lt_of_le htf with rfl | hlt
    · have h10 : (-1 : ZMod p) = 0 := by linear_combination hz + hcl
      have hm1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := (zmod_natCast_sub_one (by omega)).symm
      rw [hm1] at h10
      exact zmod_natCast_ne_zero (by omega : 1 ≤ p - 1) (by omega : p - 1 < p) h10
    · apply s.fst_avoids_zero (s.fstSteps - t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.cast_sub htf]
      linear_combination hcl + hz

/-- First step count of `s.dual` is `s.sndSteps`. -/
@[simp]
theorem RecurrentSegment.dual_fstSteps {p i : ℕ} (hp : 3 ≤ p) (hi2 : 2 ≤ i) (hip3 : i ≤ p - 3)
    (s : RecurrentSegment p i) : (s.dual hp hi2 hip3).fstSteps = s.sndSteps :=
  rfl

/-- Second step count of `s.dual` is `s.fstSteps`. -/
@[simp]
theorem RecurrentSegment.dual_sndSteps {p i : ℕ} (hp : 3 ≤ p) (hi2 : 2 ≤ i) (hip3 : i ≤ p - 3)
    (s : RecurrentSegment p i) : (s.dual hp hi2 hip3).sndSteps = s.fstSteps :=
  rfl

/-- Duality preserves segment length. -/
@[simp]
theorem RecurrentSegment.dual_length {p i : ℕ} (hp : 3 ≤ p) (hi2 : 2 ≤ i) (hip3 : i ≤ p - 3)
    (s : RecurrentSegment p i) : (s.dual hp hi2 hip3).length = s.length := by
  rw [RecurrentSegment.length, RecurrentSegment.length, RecurrentSegment.dual_fstSteps,
    RecurrentSegment.dual_sndSteps]
  ring

/-- Assemble row multiplicities `m : ℕ → ℕ` from closed segments at `2 ≤ i ≤ p - 2` and a final
`(p - 1)`-edge tail length `tail`. -/
def rowMultOfSegments (p : ℕ)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (tail : ℕ) (j : ℕ) : ℕ :=
  if j = 1 then p - 1
  else if hj : j ∈ Finset.Icc 2 (p - 2) then
    (if hj1 : j - 1 ∈ Finset.Icc 2 (p - 2) then (seg (j - 1) hj1).sndSteps else 0) +
      (seg j hj).fstSteps
  else if j = p - 1 then
    (if hjp2 : p - 2 ∈ Finset.Icc 2 (p - 2) then (seg (p - 2) hjp2).sndSteps else 0) + tail
  else 0

/-- Definitional formula for `rowMultOfSegments`. -/
theorem rowMultOfSegments_def (p : ℕ)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (tail : ℕ) (j : ℕ) :
    rowMultOfSegments p seg tail j =
      if j = 1 then p - 1
      else if hj : j ∈ Finset.Icc 2 (p - 2) then
        (if hj1 : j - 1 ∈ Finset.Icc 2 (p - 2) then (seg (j - 1) hj1).sndSteps else 0) +
          (seg j hj).fstSteps
      else if j = p - 1 then
        (if hjp2 : p - 2 ∈ Finset.Icc 2 (p - 2) then (seg (p - 2) hjp2).sndSteps else 0) + tail
      else 0 :=
  rfl

private def prevSndSteps (p : ℕ)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (k : ℕ) : ℕ :=
  if hk : k - 1 ∈ Finset.Icc 2 (p - 2) then (seg (k - 1) hk).sndSteps else 0

private theorem prevSndSteps_pred {p : ℕ} (hp : 3 ≤ p)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) :
    (if hjp2 : p - 2 ∈ Finset.Icc 2 (p - 2) then (seg (p - 2) hjp2).sndSteps else 0) =
      prevSndSteps p seg (p - 1) := by
  rw [prevSndSteps]
  split_ifs with h1 h2 h3
  · rfl
  · simp only [Finset.mem_Icc] at h1 h2; omega
  · simp only [Finset.mem_Icc] at h1 h3; omega
  · rfl

private theorem walkVertexBefore_rowMultOfSegments {p : ℕ} (hp : 3 ≤ p)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (tail : ℕ) :
    ∀ k ∈ Finset.Icc 2 (p - 1),
      walkVertexBefore p (rowMultOfSegments p seg tail) k +
        (prevSndSteps p seg k : ZMod p) * (k : ZMod p) = -1 := by
  intro k hk
  obtain ⟨hk2, hkp1⟩ := Finset.mem_Icc.mp hk
  induction k, hk2 using Nat.le_induction with
  | base =>
    have hvb2 : walkVertexBefore p (rowMultOfSegments p seg tail) 2 = -1 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, walkVertexBefore_succ le_rfl, walkVertexBefore_one,
        zero_add]
      simp only [rowMultOfSegments, ↓reduceIte, Nat.cast_one, mul_one]
      exact zmod_natCast_sub_one (by omega)
    have hprev2 : prevSndSteps p seg 2 = 0 := by simp [prevSndSteps]
    rw [hvb2, hprev2]; simp
  | succ k hk2 ih =>
    have hk_mem : k ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨hk2, by omega⟩
    have hm_k : rowMultOfSegments p seg tail k =
        prevSndSteps p seg k + (seg k hk_mem).fstSteps := by
      simp [rowMultOfSegments, prevSndSteps, show k ≠ 1 by omega, hk_mem]
    have hprev_k1 : prevSndSteps p seg (k + 1) = (seg k hk_mem).sndSteps := by
      simp [prevSndSteps, hk_mem]
    rw [walkVertexBefore_succ (by omega), hm_k, hprev_k1, Nat.cast_add]
    have hih := ih (Finset.mem_Icc.mpr ⟨hk2, by omega⟩) (by omega)
    have hcl := (seg k hk_mem).closed_eq
    push_cast at hcl ⊢
    linear_combination hih + hcl

/-- Total walk length of `rowMultOfSegments p seg tail` for `3 ≤ p`. -/
theorem sum_rowMultOfSegments {p : ℕ} (hp : 3 ≤ p)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (tail : ℕ) :
    ∑ j ∈ Finset.Ico 1 p, rowMultOfSegments p seg tail j =
      (p - 1) + (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length) + tail := by
  have hsplit1 : Finset.Ico 1 p = insert 1 (Finset.Icc 2 (p - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit2 : Finset.Icc 2 (p - 1) = insert (p - 1) (Finset.Icc 2 (p - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp; omega)]
  have hm1 : rowMultOfSegments p seg tail 1 = p - 1 := by simp [rowMultOfSegments]
  have hmp1 : rowMultOfSegments p seg tail (p - 1) =
      prevSndSteps p seg (p - 1) + tail := by
    have hnotmem : ¬(p - 1 ∈ Finset.Icc 2 (p - 2)) := by simp only [Finset.mem_Icc]; omega
    simp only [rowMultOfSegments, show p - 1 ≠ 1 by omega, hnotmem, ↓reduceIte, ↓reduceDIte,
      prevSndSteps_pred hp]
  rw [hm1, hmp1, ← Finset.sum_attach (Finset.Icc 2 (p - 2)) (rowMultOfSegments p seg tail)]
  have hmid : (∑ j ∈ (Finset.Icc 2 (p - 2)).attach, rowMultOfSegments p seg tail j.1) +
      prevSndSteps p seg (p - 1) =
      ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length := by
    have hterm : ∀ j ∈ (Finset.Icc 2 (p - 2)).attach,
        rowMultOfSegments p seg tail j.1 = prevSndSteps p seg j.1 + (seg j.1 j.2).fstSteps := by
      intro j _
      have hj := j.2
      have hj1 : j.1 ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [rowMultOfSegments, prevSndSteps, hj1, hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift : (∑ j ∈ (Finset.Icc 2 (p - 2)).attach, prevSndSteps p seg j.1) +
        prevSndSteps p seg (p - 1) =
        ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).sndSteps := by
      rw [Finset.sum_attach (Finset.Icc 2 (p - 2)) (prevSndSteps p seg)]
      rcases eq_or_lt_of_le (show 3 ≤ p by omega) with rfl | hp4
      · have hzero1 : ∑ j ∈ Finset.Icc 2 (3 - 2), prevSndSteps 3 seg j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp at hj
        have hzero2 : ∑ i ∈ (Finset.Icc 2 (3 - 2)).attach, (seg i.1 i.2).sndSteps = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := i.2; simp at this
        rw [hzero1, hzero2]; simp [prevSndSteps]
      · have hsum_lhs : (∑ j ∈ Finset.Icc 2 (p - 2), prevSndSteps p seg j) +
            prevSndSteps p seg (p - 1) =
            ∑ j ∈ Finset.Icc 3 (p - 1), prevSndSteps p seg j := by
          have hs1 : Finset.Icc 2 (p - 2) = insert 2 (Finset.Icc 3 (p - 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hs2 : Finset.Icc 3 (p - 1) = insert (p - 1) (Finset.Icc 3 (p - 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs1, Finset.sum_insert (by simp),
            show prevSndSteps p seg 2 = 0 by simp [prevSndSteps], zero_add,
            hs2, Finset.sum_insert (by simp; omega)]
          ring
        rw [hsum_lhs]
        refine Finset.sum_bij
          (fun j hj ↦ (⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega⟩ :
            {x // x ∈ Finset.Icc 2 (p - 2)}))
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_attach _ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have hv : j₁ - 1 = j₂ - 1 := congrArg Subtype.val heq
          simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i _
          have hi := i.2; simp only [Finset.mem_Icc] at hi
          refine ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          ext; dsimp only; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hj' : j - 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          change prevSndSteps p seg j = (seg (j - 1) hj').sndSteps
          rw [prevSndSteps]
          simp only [hj', ↓reduceDIte]
    have hlen_sum : ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length =
        (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).fstSteps) +
          ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).sndSteps := by
      simp only [RecurrentSegment.length, Finset.sum_add_distrib]
    linarith
  linarith

/-- Any segment family with `tail ≤ p - 2` produces a valid walk avoiding `0 : ZMod p`. -/
theorem isValidRowMult_rowMultOfSegments {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) {tail : ℕ} (htail : tail ≤ p - 2) :
    IsValidRowMult p (rowMultOfSegments p seg tail) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rw [rowMultOfSegments, ite_eq_right (fun h ↦ by omega),
      dite_eq_right (fun h ↦ by simp only [Finset.mem_Icc] at h; omega),
      ite_eq_right (fun h ↦ by omega)]
  · rw [mem_abacusResidueSeqOfRowMult_iff]
    rintro ⟨j, hj, t, ht, hz⟩
    obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp only [rowMultOfSegments, ↓reduceIte] at ht
      simp only [walkVertexBefore_one, zero_add, Nat.cast_one, mul_one] at hz
      exact zmod_natCast_ne_zero (by omega) (by omega) hz
    · have hvb_j := walkVertexBefore_rowMultOfSegments hp3 seg tail j
        (Finset.mem_Icc.mpr ⟨hj2, by omega⟩)
      by_cases hj_mid : j ∈ Finset.Icc 2 (p - 2)
      · simp only [rowMultOfSegments, show j ≠ 1 by omega, hj_mid, ↓reduceDIte] at ht
        change t < prevSndSteps p seg j + (seg j hj_mid).fstSteps at ht
        by_cases ht_prev : t < prevSndSteps p seg j
        · have hj3 : 3 ≤ j := by
            by_contra hlt; have hj_eq2 : j = 2 := by omega
            subst hj_eq2; rw [prevSndSteps] at ht_prev
            split_ifs at ht_prev with h_mem
            · simp only [Finset.mem_Icc] at h_mem; omega
            · omega
          have hj1_mem : j - 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hprev_eq : prevSndSteps p seg j = (seg (j - 1) hj1_mem).sndSteps := by
            simp [prevSndSteps, hj1_mem]
          have hvb_j1 := walkVertexBefore_rowMultOfSegments hp3 seg tail (j - 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hm_j1 : rowMultOfSegments p seg tail (j - 1) =
              prevSndSteps p seg (j - 1) + (seg (j - 1) hj1_mem).fstSteps := by
            simp [rowMultOfSegments, prevSndSteps, show j - 1 ≠ 1 by omega, hj1_mem]
          apply (seg (j - 1) hj1_mem).snd_avoids_zero (t + 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hstep : walkVertexBefore p (rowMultOfSegments p seg tail) j =
              walkVertexBefore p (rowMultOfSegments p seg tail) (j - 1) +
                (rowMultOfSegments p seg tail (j - 1) : ZMod p) * ((j - 1 : ℕ) : ZMod p) := by
            rw [← walkVertexBefore_succ (by omega), show j - 1 + 1 = j by omega]
          rw [show j - 1 + 1 = j by omega]
          rw [hstep, hm_j1, Nat.cast_add] at hz
          linear_combination hz - hvb_j1
        · apply (seg j hj_mid).fst_avoids_zero (t + 1 - prevSndSteps p seg j)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [Nat.cast_sub (by omega)]; push_cast at hz ⊢
          linear_combination hz - hvb_j
      · have hj_pred : j = p - 1 := by simp only [Finset.mem_Icc] at hj_mid; omega
        subst hj_pred
        have hp11 : p - 1 - 1 = p - 2 := by omega
        simp only [rowMultOfSegments, show p - 1 ≠ 1 by omega, hj_mid, ↓reduceDIte, ↓reduceIte]
          at ht
        rw [prevSndSteps_pred hp3] at ht
        by_cases ht_prev : t < prevSndSteps p seg (p - 1)
        · have hp4 : 4 ≤ p := by
            by_contra hlt; have hp_eq3 : p = 3 := by omega
            subst hp_eq3; rw [prevSndSteps] at ht_prev
            split_ifs at ht_prev with h_mem
            · simp only [Finset.mem_Icc] at h_mem; omega
            · omega
          have hjp2_mem : p - 2 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          have hprev_eq : prevSndSteps p seg (p - 1) = (seg (p - 2) hjp2_mem).sndSteps := by
            rw [prevSndSteps, hp11]; simp only [hjp2_mem, ↓reduceDIte]
          have hvb_p2 := walkVertexBefore_rowMultOfSegments hp3 seg tail (p - 2)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hm_p2 : rowMultOfSegments p seg tail (p - 2) =
              prevSndSteps p seg (p - 2) + (seg (p - 2) hjp2_mem).fstSteps := by
            simp [rowMultOfSegments, prevSndSteps, show p - 2 ≠ 1 by omega, hjp2_mem]
          apply (seg (p - 2) hjp2_mem).snd_avoids_zero (t + 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hstep : walkVertexBefore p (rowMultOfSegments p seg tail) (p - 1) =
              walkVertexBefore p (rowMultOfSegments p seg tail) (p - 2) +
                (rowMultOfSegments p seg tail (p - 2) : ZMod p) * ((p - 2 : ℕ) : ZMod p) := by
            rw [← walkVertexBefore_succ (by omega), show p - 2 + 1 = p - 1 by omega]
          rw [show p - 2 + 1 = p - 1 by omega]
          rw [hstep, hm_p2, Nat.cast_add] at hz
          linear_combination hz - hvb_p2
        · have hu1 : 1 ≤ t + 1 - prevSndSteps p seg (p - 1) := by omega
          have hu_le : t + 1 - prevSndSteps p seg (p - 1) ≤ p - 2 := by omega
          have hres : ((p - 1 - (t + 1 - prevSndSteps p seg (p - 1)) : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_sub (by omega), zmod_natCast_sub_one (by omega),
              Nat.cast_sub (by omega)]
            push_cast at hz ⊢
            have hp1_z : ((p - 1 : ℕ) : ZMod p) = -1 := zmod_natCast_sub_one (by omega)
            rw [hp1_z] at hz hvb_j
            linear_combination hz - hvb_j
          exact zmod_natCast_ne_zero (by omega) (by omega) hres

/-- Every valid $(p - 1)$-recurrent row-multiplicity sequence arises from a segment family on
`2 ≤ i ≤ p - 2` and a final tail `tail ≤ p - 2`. -/
theorem exists_segments_of_isPSubOneRecurrent {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {m : ℕ → ℕ} (hm : IsValidRowMult p m) (hrec : IsPSubOneRecurrent p m) :
    ∃ (seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i) (tail : ℕ),
      tail ≤ p - 2 ∧ m = rowMultOfSegments p seg tail := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hm_pos : ∀ j ∈ Finset.Ico 1 p, 0 < m j := fun j hj ↦ by
    obtain ⟨t, ht, _⟩ := hrec j hj; omega
  have hm_le : ∀ j ∈ Finset.Ico 1 p, m j ≤ p - 1 := fun j hj ↦
    rowMult_le_pred_of_isValidRowMult hp hm hj
  have hm1_eq : m 1 = p - 1 := by
    obtain ⟨t, ht, hcase⟩ := hrec 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hm1_le := hm_le 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rcases hcase with h1 | h2
    · rw [walkVertexBefore_one, zero_add, Nat.cast_one, mul_one,
        ← zmod_natCast_sub_one (by omega)] at h1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
    · rw [walkVertexBefore_one, zero_add, Nat.cast_one, mul_one,
        ← zmod_natCast_sub_one (by omega)] at h2
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  have hvb2 : walkVertexBefore p m 2 = -1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, walkVertexBefore_succ le_rfl, walkVertexBefore_one,
      zero_add, hm1_eq, Nat.cast_one, mul_one, zmod_natCast_sub_one (by omega)]
  have hex_visit : ∀ j ∈ Finset.Icc 2 (p - 1), ∃ t ≤ m j,
      walkVertexBefore p m j + (t : ZMod p) * (j : ZMod p) = -1 := by
    intro j hj
    obtain ⟨t, ht, h1 | h2⟩ := hrec j
      (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩)
    · exact ⟨t, ht.le, h1⟩
    · exact ⟨t + 1, ht, h2⟩
  choose tVisit htVisit_le htVisit_eq using hex_visit
  have ht2_zero : tVisit 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) = 0 := by
    have h2_mem : 2 ∈ Finset.Icc 2 (p - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h2 := htVisit_eq 2 h2_mem
    have hle := htVisit_le 2 h2_mem
    have hm2_le := hm_le 2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hvb2] at h2
    have hmul0 : ((tVisit 2 h2_mem * 2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h2
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_mul] at hmul0
    rcases hmul0 with hd1 | hd2
    · by_contra hne
      have := Nat.le_of_dvd (by omega) hd1; omega
    · have := Nat.le_of_dvd (by omega) hd2; omega
  let seg : ∀ i ∈ Finset.Icc 2 (p - 2), RecurrentSegment p i := fun i hi ↦
    let hi_mem : i ∈ Finset.Icc 2 (p - 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
    let hi1_mem : i + 1 ∈ Finset.Icc 2 (p - 1) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩
    { fstSteps := m i - tVisit i hi_mem
      sndSteps := tVisit (i + 1) hi1_mem
      fstSteps_lt := by
        have := hm_le i (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩); omega
      sndSteps_lt := by
        have h1 := htVisit_le (i + 1) hi1_mem
        have h2 := hm_le (i + 1) (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩); omega
      closed_eq := by
        have h1 := htVisit_eq i hi_mem
        have h2 := htVisit_eq (i + 1) hi1_mem
        have hle := htVisit_le i hi_mem
        rw [walkVertexBefore_succ (by have := (Finset.mem_Icc.mp hi).1; omega)] at h2
        rw [Nat.cast_sub hle]; push_cast at h2 ⊢
        linear_combination h2 - h1
      fst_avoids_zero := fun u hu ↦ by
        obtain ⟨hu1, huf⟩ := Finset.mem_Icc.mp hu
        have hle := htVisit_le i hi_mem
        have h1 := htVisit_eq i hi_mem
        intro hz
        apply hm.2
        rw [mem_abacusResidueSeqOfRowMult_iff]
        refine ⟨i, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩, tVisit i hi_mem + u - 1, by omega, ?_⟩
        rw [show tVisit i hi_mem + u - 1 + 1 = tVisit i hi_mem + u by omega, Nat.cast_add]
        linear_combination hz + h1
      snd_avoids_zero := fun v hv ↦ by
        obtain ⟨hv1, hvs⟩ := Finset.mem_Icc.mp hv
        have hle := htVisit_le i hi_mem
        have h1 := htVisit_eq i hi_mem
        intro hz
        apply hm.2
        rw [mem_abacusResidueSeqOfRowMult_iff]
        refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩, v - 1,
          by have := htVisit_le (i + 1) hi1_mem; omega, ?_⟩
        rw [show v - 1 + 1 = v by omega,
          walkVertexBefore_succ (by have := (Finset.mem_Icc.mp hi).1; omega)]
        rw [Nat.cast_sub hle] at hz; push_cast at hz ⊢
        linear_combination hz + h1 }
  let hp1_mem : p - 1 ∈ Finset.Icc 2 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let tail := m (p - 1) - tVisit (p - 1) hp1_mem
  have htail_le : tail ≤ p - 2 := by
    by_contra hgt
    have hmp1_le := hm_le (p - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have ht_le := htVisit_le (p - 1) hp1_mem
    have ht0 : tVisit (p - 1) hp1_mem = 0 := by omega
    have hmp1_eq : m (p - 1) = p - 1 := by omega
    have hvb_p1 := htVisit_eq (p - 1) hp1_mem
    rw [ht0] at hvb_p1; simp only [Nat.cast_zero, zero_mul, add_zero] at hvb_p1
    apply hm.2
    rw [mem_abacusResidueSeqOfRowMult_iff]
    refine ⟨p - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, p - 2, by omega, ?_⟩
    rw [hvb_p1, show p - 2 + 1 = p - 1 by omega, zmod_natCast_sub_one (by omega)]
    ring
  refine ⟨seg, tail, htail_le, ?_⟩
  ext j
  by_cases hj1 : j = 1
  · subst hj1; simp [rowMultOfSegments, hm1_eq]
  · by_cases hj_mid : j ∈ Finset.Icc 2 (p - 2)
    · simp only [rowMultOfSegments, hj1, ↓reduceIte, hj_mid, ↓reduceDIte]
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj_mid).1 with rfl | hj3
      · simp [seg, ht2_zero]
      · have hj_top := (Finset.mem_Icc.mp hj_mid).2
        have hj1_mem : j - 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [hj1_mem, ↓reduceDIte, seg, show j - 1 + 1 = j by omega]
        have := htVisit_le j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
    · by_cases hjp1 : j = p - 1
      · subst hjp1
        simp only [rowMultOfSegments, hj1, ↓reduceIte, hj_mid, ↓reduceDIte]
        rcases eq_or_lt_of_le (show 3 ≤ p by omega) with rfl | hp4
        · simp [tail, ht2_zero]
        · have hjp2_mem : p - 2 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          simp only [hjp2_mem, ↓reduceDIte, seg, show p - 2 + 1 = p - 1 by omega, tail]
          have := htVisit_le (p - 1) hp1_mem
          omega
      · have hj_not : j ∉ Finset.Ico 1 p := by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj_mid ⊢; omega
        simp [rowMultOfSegments, hj1, hj_mid, hjp1, hm.1 j hj_not]

end Papers.arxiv_2207_01824
