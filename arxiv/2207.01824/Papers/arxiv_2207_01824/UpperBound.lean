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

public import Papers.arxiv_2207_01824.RightmostBound
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Sharpened Upper Bound on $p$-Core $p'$-Partitions (Proposition 2.6)

This module formalizes Proposition 2.6 and the remark following it in Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824v2`),
together with a sharpness witness at composite $p = 4$ showing that primality of $p$ is necessary.

## Main declarations

- `Papers.«arxiv-2207.01824».twentyFour_mul_card_le_upper_bound`,
  `Papers.«arxiv-2207.01824».card_rat_le_upper_bound`: sharpened upper bound
  $|\lambda| \le \frac{1}{24}(p^6 - 4p^5 + 5p^4 + 12p^3 - 42p^2 + 52p - 24)$ for prime $p$
  (Proposition 2.6).
- `Papers.«arxiv-2207.01824».upper_bound_fails_composite_four`: sharpness witness at composite
  $p = 4$ showing the `Nat.Prime p` hypothesis of Proposition 2.6 is necessary (the $4$-core
  $4'$-partition with row multiplicities $(1, 5, 0)$ has size $73 > 65$).
- `Papers.«arxiv-2207.01824».adding_bead_may_decrease_card`: witness at $p = 3$ for the remark
  after Proposition 2.6 showing that adding a bead to a $p$-abacus can strictly decrease partition
  size ($10 < 12$), in contrast to increasing a row multiplicity.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- `\label{prop:upper_bound}`: `twentyFour_mul_card_le_upper_bound`, `card_rat_le_upper_bound`,
  `upper_bound_fails_composite_four`.
- Remark after `\label{prop:upper_bound}`: `adding_bead_may_decrease_card`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

private theorem range'_split_at {p i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    List.range' 1 (p - 1) = List.range' 1 (i - 1) ++ (i :: List.range' (i + 1) (p - 1 - i)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi1
  have hsub1 : i - 1 = k := by omega
  rw [hsub1]
  have h1 : p - 1 = k + (1 + (p - 1 - i)) := by omega
  conv_lhs => rw [h1]
  rw [← List.range'_append]
  have h3 : 1 + 1 * k = i := by omega
  rw [h3, ← List.range'_append, List.range'_one]
  simp

private theorem no_p_consecutive_steps {p : ℕ} (hp : Nat.Prime p) (m : ℕ → ℕ)
    (hnot0 : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m) {i : ℕ}
    (hi : i ∈ Finset.Ico 1 p) :
    m i ≤ p - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  by_contra hge
  have hpm : p ≤ m i := by omega
  let pref := (List.range' 1 (i - 1)).flatMap fun j ↦ List.replicate (m j) j
  let suff := (List.range' (i + 1) (p - 1 - i)).flatMap fun j ↦ List.replicate (m j) j
  have hgap : gapSeqOfRowMult p m = pref ++ (List.replicate (m i) i ++ suff) := by
    rw [gapSeqOfRowMult_def, range'_split_at hi1 hip, List.flatMap_append, List.flatMap_cons]
  let z : ZMod p := (pref.sum : ZMod p)
  have hunit : IsUnit ((i : ℕ) : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro hzero
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at hzero
    exact absurd (Nat.le_of_dvd hi1 hzero) (by omega)
  obtain ⟨u, hu⟩ := hunit
  let target : ZMod p := -z * (↑u⁻¹ : ZMod p)
  let k : ℕ := if target.val = 0 then p else target.val
  have hk1 : 1 ≤ k := by
    simp only [k]; split_ifs with h0
    · exact hp.pos
    · omega
  have hkp : k ≤ p := by
    simp only [k]; split_ifs with h0
    · exact le_refl p
    · exact (ZMod.val_lt target).le
  have hk_cast : (k : ZMod p) = target := by
    simp only [k]
    split_ifs with h0
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero target).mp h0).symm
    · exact ZMod.natCast_zmod_val target
  have hlen_gap : (gapSeqOfRowMult p m).length = pref.length + m i + suff.length := by
    rw [hgap, List.length_append, List.length_append, List.length_replicate]
    omega
  have hlen_res : (abacusResidueSeqOfRowMult p m).length = (gapSeqOfRowMult p m).length := by
    rw [abacusResidueSeqOfRowMult_def, List.length_tail, List.length_scanl]
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hidx_lt : pref.length + (k - 1) < (abacusResidueSeqOfRowMult p m).length := by
    omega
  have htake : (gapSeqOfRowMult p m).take (pref.length + (k - 1) + 1) =
      pref ++ List.replicate k i := by
    have h1 : pref.length + (k - 1) + 1 = pref.length + k := by omega
    rw [h1, hgap, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append, List.take_replicate,
      Nat.min_eq_left (by omega)]
    have hzero : k - (List.replicate (m i) i).length = 0 := by
      simp only [List.length_replicate]; omega
    rw [hzero, List.take_zero, List.append_nil]
  have hget : (abacusResidueSeqOfRowMult p m)[pref.length + (k - 1)] =
      (((gapSeqOfRowMult p m).take (pref.length + (k - 1) + 1)).sum : ZMod p) :=
    scanl_add_nat_tail_getElem (gapSeqOfRowMult p m) p (pref.length + (k - 1)) hidx_lt
  apply hnot0
  rw [List.mem_iff_getElem]
  refine ⟨pref.length + (k - 1), hidx_lt, ?_⟩
  rw [hget, htake, List.sum_append,
    List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hk_cast]
  dsimp only [z, target]
  rw [← hu, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]

private theorem no_p_sub_one_after_first {p : ℕ} (hp : Nat.Prime p) (m : ℕ → ℕ)
    (hm1 : 0 < m 1) (hnot0 : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m) {i : ℕ}
    (hi : i ∈ Finset.Ico 2 p) :
    m i ≤ p - 2 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨hi2, hip⟩ := Finset.mem_Ico.mp hi
  by_contra hge
  have hpm : p - 1 ≤ m i := by omega
  let pref := (List.range' 1 (i - 1)).flatMap fun j ↦ List.replicate (m j) j
  let suff := (List.range' (i + 1) (p - 1 - i)).flatMap fun j ↦ List.replicate (m j) j
  have hgap : gapSeqOfRowMult p m = pref ++ (List.replicate (m i) i ++ suff) := by
    rw [gapSeqOfRowMult_def, range'_split_at (by omega) hip, List.flatMap_append, List.flatMap_cons]
  have hlen_res : (abacusResidueSeqOfRowMult p m).length = (gapSeqOfRowMult p m).length := by
    rw [abacusResidueSeqOfRowMult_def, List.length_tail, List.length_scanl]
    omega
  have hlen_gap : (gapSeqOfRowMult p m).length = pref.length + m i + suff.length := by
    rw [hgap, List.length_append, List.length_append, List.length_replicate]
    omega
  have hpref_pos : 1 ≤ pref.length := by
    have h1_mem : 1 ∈ List.range' 1 (i - 1) := List.mem_range'.mpr ⟨0, by omega, by simp⟩
    have hlen_p : pref.length =
        ((List.range' 1 (i - 1)).map fun j ↦ (List.replicate (m j) j).length).sum := by
      rw [List.length_flatMap]
    have hle : (List.replicate (m 1) 1).length ≤ pref.length := by
      rw [hlen_p]
      exact List.le_sum_of_mem (List.mem_map_of_mem h1_mem)
    simp only [List.length_replicate] at hle
    omega
  let z : ZMod p := (pref.sum : ZMod p)
  have hz_ne_zero : z ≠ 0 := by
    intro hz0
    apply hnot0
    rw [List.mem_iff_getElem]
    have hidx_lt : pref.length - 1 < (abacusResidueSeqOfRowMult p m).length := by omega
    have htake : (gapSeqOfRowMult p m).take (pref.length - 1 + 1) = pref := by
      have h1 : pref.length - 1 + 1 = pref.length := by omega
      rw [h1, hgap, List.take_append, List.take_of_length_le le_rfl, Nat.sub_self,
        List.take_zero, List.append_nil]
    have hget : (abacusResidueSeqOfRowMult p m)[pref.length - 1] =
        (((gapSeqOfRowMult p m).take (pref.length - 1 + 1)).sum : ZMod p) :=
      scanl_add_nat_tail_getElem (gapSeqOfRowMult p m) p (pref.length - 1) hidx_lt
    refine ⟨pref.length - 1, hidx_lt, ?_⟩
    rw [hget, htake]
    exact hz0
  have hunit : IsUnit ((i : ℕ) : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro hzero
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at hzero
    exact absurd (Nat.le_of_dvd (by omega) hzero) (by omega)
  obtain ⟨u, hu⟩ := hunit
  let target : ZMod p := -z * (↑u⁻¹ : ZMod p)
  have htarget_ne : target ≠ 0 := by
    simp only [target, mul_ne_zero_iff, neg_ne_zero]
    exact ⟨hz_ne_zero, Units.ne_zero _⟩
  let k : ℕ := target.val
  have hk1 : 1 ≤ k := by
    have hval_ne : target.val ≠ 0 := fun h0 ↦ htarget_ne ((ZMod.val_eq_zero target).mp h0)
    omega
  have hkp : k ≤ p - 1 := by
    have := ZMod.val_lt target
    omega
  have hk_cast : (k : ZMod p) = target := ZMod.natCast_zmod_val target
  have hidx_lt : pref.length + (k - 1) < (abacusResidueSeqOfRowMult p m).length := by omega
  have htake : (gapSeqOfRowMult p m).take (pref.length + (k - 1) + 1) =
      pref ++ List.replicate k i := by
    have h1 : pref.length + (k - 1) + 1 = pref.length + k := by omega
    rw [h1, hgap, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append, List.take_replicate,
      Nat.min_eq_left (by omega)]
    have hzero : k - (List.replicate (m i) i).length = 0 := by
      simp only [List.length_replicate]; omega
    rw [hzero, List.take_zero, List.append_nil]
  have hget : (abacusResidueSeqOfRowMult p m)[pref.length + (k - 1)] =
      (((gapSeqOfRowMult p m).take (pref.length + (k - 1) + 1)).sum : ZMod p) :=
    scanl_add_nat_tail_getElem (gapSeqOfRowMult p m) p (pref.length + (k - 1)) hidx_lt
  apply hnot0
  rw [List.mem_iff_getElem]
  refine ⟨pref.length + (k - 1), hidx_lt, ?_⟩
  rw [hget, htake, List.sum_append,
    List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hk_cast]
  dsimp only [z, target]
  rw [← hu, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]

private theorem shift_first_rowMult_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ → ℕ)
    (hm1 : m 1 = 0) (hnot0 : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m) :
    ∃ m' : ℕ → ℕ,
      (0 < m' 1 ∨ ∀ i ∈ Finset.Ico 1 p, m' i = 0) ∧
      (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m' ∧
      (ofRowMult p m).1 ≤ (ofRowMult p m').1 := by
  by_cases hall0 : ∀ i ∈ Finset.Ico 1 p, m i = 0
  · exact ⟨m, Or.inr hall0, hnot0, le_refl _⟩
  · push Not at hall0
    have hne : ({i ∈ Finset.Ico 1 p | 0 < m i}).Nonempty := by
      obtain ⟨i, hi, hne0⟩ := hall0
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hne0⟩⟩
    set i₀ := ({i ∈ Finset.Ico 1 p | 0 < m i}).min' hne
    have hi₀_mem : i₀ ∈ {i ∈ Finset.Ico 1 p | 0 < m i} := Finset.min'_mem _ hne
    obtain ⟨hi₀_ico, hmi₀_pos⟩ := Finset.mem_filter.mp hi₀_mem
    obtain ⟨hi₀_1, hi₀_p⟩ := Finset.mem_Ico.mp hi₀_ico
    have hi₀_ge2 : 2 ≤ i₀ := by
      by_contra hlt
      have hi₀_eq1 : i₀ = 1 := by omega
      rw [hi₀_eq1] at hmi₀_pos
      omega
    have hm_before : ∀ j ∈ Finset.Ico 1 i₀, m j = 0 := by
      intro j hj
      obtain ⟨hj1, hji₀⟩ := Finset.mem_Ico.mp hj
      by_contra hne0
      have hmem : j ∈ {i ∈ Finset.Ico 1 p | 0 < m i} :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, Nat.pos_of_ne_zero hne0⟩
      have hle : i₀ ≤ j := Finset.min'_le _ j hmem
      omega
    let m' : ℕ → ℕ := fun j ↦
      if j = 1 then i₀ else if j = i₀ then m i₀ - 1 else m j
    have hm'1_pos : 0 < m' 1 := by
      simp [m']
      omega
    let suff := (List.range' (i₀ + 1) (p - 1 - i₀)).flatMap fun j ↦ List.replicate (m j) j
    have hpref_empty : ((List.range' 1 (i₀ - 1)).flatMap fun j ↦ List.replicate (m j) j) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
      have hj_ico : 1 + 1 * k ∈ Finset.Ico 1 i₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hm_before _ hj_ico, List.replicate_zero]
    have hgap_m : gapSeqOfRowMult p m = i₀ :: (List.replicate (m i₀ - 1) i₀ ++ suff) := by
      rw [gapSeqOfRowMult_def, range'_split_at hi₀_1 hi₀_p, List.flatMap_append, hpref_empty,
        List.nil_append, List.flatMap_cons]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmi₀_pos
      rw [hk, Nat.add_comm 1 k, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]
    have hsplit_1 : List.range' 1 (i₀ - 1) = 1 :: List.range' 2 (i₀ - 2) := by
      have h1 : i₀ - 1 = 1 + (i₀ - 2) := by omega
      conv_lhs => rw [h1]
      rw [← List.range'_append, List.range'_one]
      simp
    have hmid_empty : ((List.range' 2 (i₀ - 2)).flatMap fun j ↦ List.replicate (m' j) j) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
      have hj_ico : 2 + 1 * k ∈ Finset.Ico 1 i₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simp only [m', show 2 + 1 * k ≠ 1 by omega, show 2 + 1 * k ≠ i₀ by omega, ↓reduceIte,
        hm_before _ hj_ico, List.replicate_zero]
    have hsuff_eq :
        ((List.range' (i₀ + 1) (p - 1 - i₀)).flatMap fun j ↦ List.replicate (m' j) j) = suff := by
      refine List.flatMap_congr fun j hj ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
      simp [m', show i₀ + 1 + k ≠ 1 by omega, show i₀ + 1 + k ≠ i₀ by omega]
    have hgap_m' : gapSeqOfRowMult p m' =
        List.replicate i₀ 1 ++ (List.replicate (m i₀ - 1) i₀ ++ suff) := by
      rw [gapSeqOfRowMult_def, range'_split_at hi₀_1 hi₀_p, hsplit_1, List.flatMap_append,
        List.flatMap_cons, List.flatMap_cons, hmid_empty, hsuff_eq]
      simp [m', show i₀ ≠ 1 by omega]
    have hnot0' : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m' := by
      have : NeZero p := ⟨by omega⟩
      rw [abacusResidueSeqOfRowMult_def, List.mem_iff_getElem]
      rintro ⟨r, hr, heq⟩
      have hr_lt : r < (gapSeqOfRowMult p m').length := by
        rw [List.length_tail, List.length_scanl] at hr; omega
      rw [scanl_add_nat_tail_getElem _ p r hr] at heq
      by_cases hri : r < i₀
      · have htake : (gapSeqOfRowMult p m').take (r + 1) = List.replicate (r + 1) 1 := by
          rw [hgap_m', List.take_append, List.take_replicate,
            Nat.min_eq_left (by omega)]
          have hzero : r + 1 - (List.replicate i₀ 1).length = 0 := by
            simp only [List.length_replicate]; omega
          rw [hzero, List.take_zero, List.append_nil]
        rw [htake, List.sum_replicate, smul_eq_mul, mul_one,
          CharP.cast_eq_zero_iff (ZMod p) p] at heq
        exact absurd (Nat.le_of_dvd (by omega) heq) (by omega)
      · have htake : (gapSeqOfRowMult p m').take (r + 1) =
            List.replicate i₀ 1 ++
              (List.replicate (m i₀ - 1) i₀ ++ suff).take (r + 1 - i₀) := by
          rw [hgap_m', List.take_append]
          have hmin : min (r + 1) i₀ = i₀ := Nat.min_eq_right (by omega)
          simp [hmin]
        rw [htake, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at heq
        have htake_m : (gapSeqOfRowMult p m).take (r + 1 - i₀ + 1) =
            i₀ :: (List.replicate (m i₀ - 1) i₀ ++ suff).take (r + 1 - i₀) := by
          rw [hgap_m, List.take_succ_cons]
        have hidx_m :
            r + 1 - i₀ <
              ((gapSeqOfRowMult p m).scanl
                (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail.length := by
          rw [List.length_tail, List.length_scanl]
          have hlen1 : (gapSeqOfRowMult p m').length =
              i₀ + (List.replicate (m i₀ - 1) i₀ ++ suff).length := by
            rw [hgap_m', List.length_append, List.length_replicate]
          have hlen2 : (gapSeqOfRowMult p m).length =
              1 + (List.replicate (m i₀ - 1) i₀ ++ suff).length := by
            rw [hgap_m, List.length_cons, Nat.add_comm]
          have hi₀_le : i₀ ≤ r := by omega
          omega
        apply hnot0
        rw [abacusResidueSeqOfRowMult_def, List.mem_iff_getElem]
        refine ⟨r + 1 - i₀, hidx_m, ?_⟩
        rw [scanl_add_nat_tail_getElem _ p _ hidx_m, htake_m, List.sum_cons]
        exact heq
    have hm_le_m' : (ofRowMult p m).1 ≤ (ofRowMult p m').1 := by
      have hp1 : 1 ≤ p := by omega
      rw [ofRowMult_def, ofRowMult_def]
      have h2_m := two_mul_card_ofBeadMult_int hp1 (beadMultOfRowMult m)
      have h2_m' := two_mul_card_ofBeadMult_int hp1 (beadMultOfRowMult m')
      have hb_m_before : ∀ j ∈ Finset.Ico 1 i₀, (beadMultOfRowMult m j : ℤ) = 0 := by
        intro j hj
        obtain ⟨_, hji₀⟩ := Finset.mem_Ico.mp hj
        have hb_m : beadMultOfRowMult m j = 0 := by
          simp only [beadMultOfRowMult_def]
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          simp only [Finset.mem_Icc] at hu
          exact hm_before u (Finset.mem_Ico.mpr ⟨hu.1, by omega⟩)
        simp [hb_m]
      have hset_lt : {j ∈ Finset.Ico 1 p | j < i₀} = Finset.Ico 1 i₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hb_m'_direct : ∀ j ∈ Finset.Ico 1 p,
          (beadMultOfRowMult m' j : ℤ) =
            (beadMultOfRowMult m j : ℤ) + ((i₀ : ℤ) - 1) + if j < i₀ then 1 else 0 := by
        intro j hj
        obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp hj
        by_cases hji : j < i₀
        · have hb_m' : beadMultOfRowMult m' j = i₀ := by
            simp only [beadMultOfRowMult_def, m']
            rw [Finset.sum_eq_single 1]
            · simp
            · intro u hu hne1
              simp only [Finset.mem_Icc] at hu
              have hnei : u ≠ i₀ := by omega
              simp [hne1, hnei, hm_before u (Finset.mem_Ico.mpr ⟨hu.1, by omega⟩)]
            · intro h1; simp at h1; omega
          rw [hb_m_before j (Finset.mem_Ico.mpr ⟨hj1, hji⟩), hb_m']
          simp only [hji, ↓reduceIte]
          ring
        · have hb_nat : beadMultOfRowMult m' j = beadMultOfRowMult m j + (i₀ - 1) := by
            simp only [beadMultOfRowMult_def, m']
            have h1_mem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_refl 1, hj1⟩
            have hi₀_mem : i₀ ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hi₀_1, by omega⟩
            rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
            have hne1i : i₀ ∈ (Finset.Icc 1 j).erase 1 :=
              Finset.mem_erase.mpr ⟨by omega, hi₀_mem⟩
            rw [← Finset.add_sum_erase _ _ hne1i, ← Finset.add_sum_erase _ _ hne1i]
            have hrest : ∑ u ∈ ((Finset.Icc 1 j).erase 1).erase i₀,
                (if u = 1 then i₀ else if u = i₀ then m i₀ - 1 else m u) =
                ∑ u ∈ ((Finset.Icc 1 j).erase 1).erase i₀, m u := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hne1 : u ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              have hnei : u ≠ i₀ := (Finset.mem_erase.mp hu).1
              simp [hne1, hnei]
            rw [hrest]
            simp only [↓reduceIte, show i₀ ≠ 1 by omega, hm1, zero_add]
            omega
          rw [hb_nat, Nat.cast_add, Nat.cast_sub hi₀_1, Nat.cast_one]
          simp only [hji, ↓reduceIte, add_zero]
      have hsum_b0 : ∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult m' j : ℤ) =
          (∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult m j : ℤ)) +
            ((p : ℤ) - 1) * ((i₀ : ℤ) - 1) + ((i₀ : ℤ) - 1) := by
        rw [Finset.sum_congr rfl hb_m'_direct, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · simp [Nat.card_Ico, Nat.cast_sub hp1]
            ring
        · rw [← Finset.sum_filter, hset_lt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            mul_one, Nat.cast_sub hi₀_1, Nat.cast_one]
      have hsum_sq0 : ∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult m' j : ℤ) ^ 2 =
          (∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult m j : ℤ) ^ 2) +
            2 * ((i₀ : ℤ) - 1) * (∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult m j : ℤ)) +
            ((p : ℤ) - 1) * ((i₀ : ℤ) - 1) ^ 2 +
            ((i₀ : ℤ) - 1) * (2 * (i₀ : ℤ) - 1) := by
        have hterm : ∀ j ∈ Finset.Ico 1 p,
            (beadMultOfRowMult m' j : ℤ) ^ 2 =
              (beadMultOfRowMult m j : ℤ) ^ 2 +
                2 * ((i₀ : ℤ) - 1) * (beadMultOfRowMult m j : ℤ) +
                ((i₀ : ℤ) - 1) ^ 2 +
                (if j < i₀ then 2 * ((beadMultOfRowMult m j : ℤ) + ((i₀ : ℤ) - 1)) + 1 else 0) := by
          intro j hj; rw [hb_m'_direct j hj]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1
          · simp [Nat.card_Ico, Nat.cast_sub hp1]
        · rw [← Finset.sum_filter, hset_lt]
          have hterm2 : ∀ j ∈ Finset.Ico 1 i₀,
              2 * ((beadMultOfRowMult m j : ℤ) + ((i₀ : ℤ) - 1)) + 1 = 2 * (i₀ : ℤ) - 1 := by
            intro j hj; rw [hb_m_before j hj]; ring
          rw [Finset.sum_congr rfl hterm2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            Nat.cast_sub hi₀_1, Nat.cast_one]
      have hsum_lin0 : 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (beadMultOfRowMult m' j : ℤ) =
          2 * (∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (beadMultOfRowMult m j : ℤ)) +
            ((i₀ : ℤ) - 1) * (p : ℤ) * ((p : ℤ) - 1) +
            ((i₀ : ℤ) - 1) * (i₀ : ℤ) := by
        have hterm : ∀ j ∈ Finset.Ico 1 p,
            (j : ℤ) * (beadMultOfRowMult m' j : ℤ) =
              (j : ℤ) * (beadMultOfRowMult m j : ℤ) +
                ((i₀ : ℤ) - 1) * (j : ℤ) +
                (if j < i₀ then (j : ℤ) else 0) := by
          intro j hj; rw [hb_m'_direct j hj]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hsum_1p : 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
          have hnat : 2 * ∑ j ∈ Finset.Ico 1 p, j = (p - 1) * p := by
            have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (p - 1) 1
            simp only [zero_add] at h1
            have hp1_add : p - 1 + 1 = p := by omega
            rw [hp1_add, Nat.Ico_zero_eq_range] at h1
            rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
            have htri := Finset.sum_range_id_mul_two (p - 1)
            zify at htri ⊢
            rw [Nat.cast_sub (by omega : 1 ≤ p - 1)] at htri
            rw [Nat.cast_sub hp1] at htri ⊢
            push_cast at htri ⊢
            linarith
          have hcast : ((2 * ∑ j ∈ Finset.Ico 1 p, j : ℕ) : ℤ) = (((p - 1) * p : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          rw [Nat.cast_sub hp1, Nat.cast_one] at hcast
          linarith
        have hsum_1i : 2 * ∑ j ∈ Finset.Ico 1 i₀, (j : ℤ) = ((i₀ : ℤ) - 1) * (i₀ : ℤ) := by
          have hnat : 2 * ∑ j ∈ Finset.Ico 1 i₀, j = (i₀ - 1) * i₀ := by
            have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (i₀ - 1) 1
            simp only [zero_add] at h1
            have hi1_add : i₀ - 1 + 1 = i₀ := by omega
            rw [hi1_add, Nat.Ico_zero_eq_range] at h1
            rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
            have htri := Finset.sum_range_id_mul_two (i₀ - 1)
            zify at htri ⊢
            rw [Nat.cast_sub (by omega : 1 ≤ i₀ - 1)] at htri
            rw [Nat.cast_sub hi₀_1] at htri ⊢
            push_cast at htri ⊢
            linarith
          have hcast : ((2 * ∑ j ∈ Finset.Ico 1 i₀, j : ℕ) : ℤ) = (((i₀ - 1) * i₀ : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          rw [Nat.cast_sub hi₀_1, Nat.cast_one] at hcast
          exact hcast
        rw [← Finset.sum_filter, hset_lt]
        linear_combination ((i₀ : ℤ) - 1) * hsum_1p + hsum_1i
      have hcancel : 2 * ((ofBeadMult p (beadMultOfRowMult m')).1 : ℤ) -
          2 * ((ofBeadMult p (beadMultOfRowMult m)).1 : ℤ) =
          ((i₀ : ℤ) - 1) * ((p : ℤ) + 1) * (i₀ : ℤ) := by
        rw [h2_m', h2_m, hsum_b0, hsum_sq0, hsum_lin0]
        ring
      have hpos : (0 : ℤ) < 2 * ((ofBeadMult p (beadMultOfRowMult m')).1 : ℤ) -
          2 * ((ofBeadMult p (beadMultOfRowMult m)).1 : ℤ) := by
        rw [hcancel]
        have hp_pos : (0 : ℤ) < (p : ℤ) + 1 := by omega
        have hi_pos : (0 : ℤ) < (i₀ : ℤ) := by omega
        have hi_sub : (0 : ℤ) < (i₀ : ℤ) - 1 := by omega
        positivity
      omega
    exact ⟨m', Or.inl hm'1_pos, hnot0', hm_le_m'⟩

private theorem twentyFour_mul_card_max_rowMult {p : ℕ} (hp : 2 ≤ p) :
    let M : ℕ → ℕ := fun i ↦ if i = 1 then p - 1 else p - 2
    24 * ((ofRowMult p M).1 : ℤ) =
      (p : ℤ) ^ 6 - 4 * (p : ℤ) ^ 5 + 5 * (p : ℤ) ^ 4 + 12 * (p : ℤ) ^ 3 -
        42 * (p : ℤ) ^ 2 + 52 * (p : ℤ) - 24 := by
  intro M
  have hp1 : 1 ≤ p := by omega
  set b := beadMultOfRowMult M
  have hb_formula : ∀ i ∈ Finset.Ico 1 p, (b i : ℤ) = ((p : ℤ) - 2) * (i : ℤ) + 1 := by
    intro i hi
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
    clear hi
    have hnat : b i = (p - 2) * i + 1 := by
      induction i, hi1 using Nat.le_induction with
      | base => simp [b, beadMultOfRowMult_def, M]; omega
      | succ k hk ih =>
        dsimp only [b] at ih ⊢
        rw [beadMultOfRowMult_succ, ih (by omega)]
        simp only [M, show k + 1 ≠ 1 by omega, ↓reduceIte]
        have : (p - 2) * (k + 1) = (p - 2) * k + (p - 2) := by ring
        omega
    rw [hnat]
    push_cast
    rw [Nat.cast_sub hp]
    push_cast
    ring
  have hsum_1p : 2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    have hnat : 2 * ∑ i ∈ Finset.Ico 1 p, i = (p - 1) * p := by
      have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (p - 1) 1
      simp only [zero_add] at h1
      have hp1_add : p - 1 + 1 = p := by omega
      rw [hp1_add, Nat.Ico_zero_eq_range] at h1
      rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have htri := Finset.sum_range_id_mul_two (p - 1)
      have hp11 : p - 1 - 1 = p - 2 := by omega
      rw [hp11] at htri
      zify at htri ⊢
      rw [Nat.cast_sub hp1] at htri ⊢
      push_cast at htri ⊢
      have hsub2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by rw [Nat.cast_sub hp]; push_cast; ring
      rw [hsub2] at htri
      linear_combination htri
    have hcast : ((2 * ∑ i ∈ Finset.Ico 1 p, i : ℕ) : ℤ) = (((p - 1) * p : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_sub hp1, Nat.cast_one] at hcast
    linarith
  have hsum_sq_1p : 6 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ 2 =
      (p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) := by
    have hnat : 6 * ∑ i ∈ Finset.Ico 1 p, i ^ 2 = (p - 1) * p * (2 * p - 1) := by
      have h1 := Finset.sum_Ico_add' (fun x ↦ x ^ 2) 0 (p - 1) 1
      rw [zero_add] at h1
      have hp1_add : p - 1 + 1 = p := by omega
      rw [hp1_add, Nat.Ico_zero_eq_range] at h1
      have hsq_exp : ∑ k ∈ Finset.range (p - 1), (k + 1) ^ 2 =
          (∑ k ∈ Finset.range (p - 1), k ^ 2) + 2 * (∑ k ∈ Finset.range (p - 1), k) + (p - 1) := by
        have hstep : ∀ k, (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := fun k ↦ by ring
        rw [Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      have hind : ∀ q : ℕ, 6 * ∑ k ∈ Finset.range q, k ^ 2 = q * (q - 1) * (2 * q - 1) := by
        intro q
        induction q with
        | zero => simp
        | succ q' ihq =>
          rw [Finset.sum_range_succ, mul_add, ihq]
          rcases Nat.eq_zero_or_pos q' with rfl | hq'
          · simp
          · have hsub1 : q' + 1 - 1 = q' := by omega
            have hsub2 : 2 * (q' + 1) - 1 = 2 * q' + 1 := by omega
            rw [hsub1, hsub2]
            zify
            rw [Nat.cast_sub hq', Nat.cast_sub (by omega : 1 ≤ 2 * q')]
            push_cast
            ring
      have hsq_id := hind (p - 1)
      have hs1 : p - 1 - 1 = p - 2 := by omega
      have hs2 : 2 * (p - 1) - 1 = 2 * p - 3 := by omega
      rw [hs1, hs2] at hsq_id
      have htri := Finset.sum_range_id_mul_two (p - 1)
      have hp11 : p - 1 - 1 = p - 2 := by omega
      rw [hp11] at htri
      rw [← h1, hsq_exp]
      zify at hsq_id htri ⊢
      rw [Nat.cast_sub hp] at hsq_id htri
      rw [Nat.cast_sub hp1] at hsq_id htri ⊢
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at hsq_id
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]
      push_cast at hsq_id htri ⊢
      linear_combination hsq_id + 6 * htri
    have hcast : ((6 * ∑ i ∈ Finset.Ico 1 p, i ^ 2 : ℕ) : ℤ) =
        (((p - 1) * p * (2 * p - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_sub hp1, Nat.cast_sub (by omega : 1 ≤ 2 * p)] at hcast
    push_cast at hcast
    linarith
  have hsum_b : 2 * ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) =
      ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 2 * (p : ℤ) + 2) := by
    rw [Finset.sum_congr rfl hb_formula, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hp1, Nat.cast_one]
    linear_combination ((p : ℤ) - 2) * hsum_1p
  have hsum_b_sq : 6 * ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2 =
      ((p : ℤ) - 1) *
        (2 * (p : ℤ) ^ 4 - 9 * (p : ℤ) ^ 3 + 18 * (p : ℤ) ^ 2 - 16 * (p : ℤ) + 6) := by
    have hterm : ∀ i ∈ Finset.Ico 1 p,
        (b i : ℤ) ^ 2 = ((p : ℤ) - 2) ^ 2 * (i : ℤ) ^ 2 + 2 * ((p : ℤ) - 2) * (i : ℤ) + 1 := by
      intro i hi; rw [hb_formula i hi]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hp1, Nat.cast_one]
    linear_combination ((p : ℤ) - 2) ^ 2 * hsum_sq_1p + 6 * ((p : ℤ) - 2) * hsum_1p
  have hsum_ib : 6 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - 5 * (p : ℤ) + 5) := by
    have hterm : ∀ i ∈ Finset.Ico 1 p,
        (i : ℤ) * (b i : ℤ) = ((p : ℤ) - 2) * (i : ℤ) ^ 2 + (i : ℤ) := by
      intro i hi; rw [hb_formula i hi]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination ((p : ℤ) - 2) * hsum_sq_1p + 3 * hsum_1p
  rw [ofRowMult_def]
  have h2 := two_mul_card_ofBeadMult_int hp1 b
  set L := ∑ i ∈ Finset.Ico 1 p, (b i : ℤ)
  set S2 := ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2
  set S1 := ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ)
  have h24 : 24 * ((ofBeadMult p b).1 : ℤ) =
      3 * (2 * L) * (2 - (2 * L) - 2 * (p : ℤ)) + 2 * (p : ℤ) * (6 * S2) + 4 * (6 * S1) := by
    calc 24 * ((ofBeadMult p b).1 : ℤ)
      _ = 12 * (2 * ((ofBeadMult p b).1 : ℤ)) := by ring
      _ = 12 * (L * (1 - L - (p : ℤ)) + (p : ℤ) * S2 + 2 * S1) := by rw [h2]
      _ = 3 * (2 * L) * (2 - (2 * L) - 2 * (p : ℤ)) + 2 * (p : ℤ) * (6 * S2) + 4 * (6 * S1) := by
        ring
  rw [h24, hsum_b, hsum_b_sq, hsum_ib]
  ring

/-- **Proposition 2.6 (cleared-denominator integer form)**: For any prime $p$ and any $p$-core
$p'$-partition $\lambda \vdash n$,
$$24 n \le p^6 - 4p^5 + 5p^4 + 12p^3 - 42p^2 + 52p - 24.$$ -/
theorem twentyFour_mul_card_le_upper_bound {p n : ℕ} (hp : Nat.Prime p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ) :
    24 * (n : ℤ) ≤
      (p : ℤ) ^ 6 - 4 * (p : ℤ) ^ 5 + 5 * (p : ℤ) ^ 4 + 12 * (p : ℤ) ^ 3 -
        42 * (p : ℤ) ^ 2 + 52 * (p : ℤ) - 24 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  suffices hrm_case : ∀ {n₀ : ℕ} {μ₀ : Nat.Partition n₀},
      μ₀.IsCore p → IsPPrimePartition p μ₀ → IsRightmostAbacus p μ₀ →
        24 * (n₀ : ℤ) ≤
          (p : ℤ) ^ 6 - 4 * (p : ℤ) ^ 5 + 5 * (p : ℤ) ^ 4 + 12 * (p : ℤ) ^ 3 -
            42 * (p : ℤ) ^ 2 + 52 * (p : ℤ) - 24 by
    by_cases hrm : IsRightmostAbacus p μ
    · exact hrm_case hcore hpprime hrm
    · obtain ⟨n', μ', ⟨hcore', hpprime'⟩, hrm', hlt⟩ :=
        exists_rightmost_gt_of_not_isRightmost hp2 hcore hpprime hrm
      have hbound' := hrm_case hcore' hpprime' hrm'
      have hn_lt : (n : ℤ) < (n' : ℤ) := by exact_mod_cast hlt
      linarith
  intro n₀ μ₀ hcore₀ hpprime₀ hrm₀
  have hrec := ofRowMult_rowMult hp1 hcore₀ hrm₀
  have hcard_eq : (ofRowMult p (rowMult p μ₀)).1 = n₀ := congrArg Sigma.fst hrec
  have hnot0 : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p (rowMult p μ₀) := by
    rw [← abacusResidueSeq_def]
    exact (isPPrimePartition_iff_zero_notMem_abacusResidueSeq hp2 hcore₀ hrm₀).mp hpprime₀
  have ⟨m', hm'_case, hnot0', hle_m'⟩ :
      ∃ m' : ℕ → ℕ,
        (0 < m' 1 ∨ ∀ i ∈ Finset.Ico 1 p, m' i = 0) ∧
        (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m' ∧
        n₀ ≤ (ofRowMult p m').1 := by
    by_cases hm1 : 0 < rowMult p μ₀ 1
    · exact ⟨rowMult p μ₀, Or.inl hm1, hnot0, hcard_eq.ge⟩
    · obtain ⟨m', hc', hn', hl'⟩ := shift_first_rowMult_le hp2 (rowMult p μ₀) (by omega) hnot0
      exact ⟨m', hc', hn', hcard_eq.symm.trans_le hl'⟩
  let M : ℕ → ℕ := fun i ↦ if i = 1 then p - 1 else p - 2
  have hm'_le_M : ∀ i ∈ Finset.Ico 1 p, m' i ≤ M i := by
    rcases hm'_case with hm1_pos | hall_zero
    · intro i hi
      obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
      simp only [M]
      split_ifs with h1
      · subst h1
        exact no_p_consecutive_steps hp m' hnot0' hi
      · exact no_p_sub_one_after_first hp m' hm1_pos hnot0' (Finset.mem_Ico.mpr ⟨by omega, hip⟩)
    · intro i hi
      rw [hall_zero i hi]
      exact Nat.zero_le _
  have hle_max := card_ofRowMult_le_of_le hp2 m' M hm'_le_M
  have hmax_val := twentyFour_mul_card_max_rowMult hp2
  dsimp only at hmax_val
  have hn_le : (n₀ : ℤ) ≤ ((ofRowMult p M).1 : ℤ) := by
    exact_mod_cast hle_m'.trans hle_max
  linarith

/-- **Proposition 2.6 (rational form)**: For any prime $p$ and any $p$-core $p'$-partition
$\lambda \vdash n$,
$$|\lambda| \le \frac{1}{24}(p^6 - 4p^5 + 5p^4 + 12p^3 - 42p^2 + 52p - 24).$$ -/
theorem card_rat_le_upper_bound {p n : ℕ} (hp : Nat.Prime p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ) :
    (n : ℚ) ≤
      (1 / 24 : ℚ) *
        ((p : ℚ) ^ 6 - 4 * (p : ℚ) ^ 5 + 5 * (p : ℚ) ^ 4 + 12 * (p : ℚ) ^ 3 -
          42 * (p : ℚ) ^ 2 + 52 * (p : ℚ) - 24) := by
  have h24 : (24 * (n : ℤ) : ℚ) ≤
      ((p : ℤ) ^ 6 - 4 * (p : ℤ) ^ 5 + 5 * (p : ℤ) ^ 4 + 12 * (p : ℤ) ^ 3 -
        42 * (p : ℤ) ^ 2 + 52 * (p : ℤ) - 24 : ℚ) := by
    exact_mod_cast twentyFour_mul_card_le_upper_bound hp hcore hpprime
  push_cast at h24
  linarith

/-- **Sharpness of primality at composite $p = 4$ (Proposition 2.6)**: At $p = 4$, the rightmost
$4$-core partition with row multiplicities $(m_1, m_2, m_3) = (1, 5, 0)$ is a $4$-core
$4'$-partition of size $73 > 65$, whereas
$\frac{1}{24}(4^6 - 4\cdot 4^5 + 5\cdot 4^4 + 12\cdot 4^3 - 42\cdot 4^2 + 52\cdot 4 - 24) = 65$,
showing that the `Nat.Prime p` hypothesis of Proposition 2.6 is necessary. -/
theorem upper_bound_fails_composite_four :
    let m : ℕ → ℕ := fun i ↦ if i = 1 then 1 else if i = 2 then 5 else 0
    let μ := (ofRowMult 4 m).2
    IsPCorePPrime 4 μ ∧
      (ofRowMult 4 m).1 = 73 ∧
      65 < (ofRowMult 4 m).1 := by
  intro m μ
  have hpprime : IsPPrimePartition 4 μ := by
    rw [isPPrimePartition_ofRowMult_iff (by omega)]
    have hgap_val : gapSeqOfRowMult 4 m = [1, 2, 2, 2, 2, 2] := by
      simp only [gapSeqOfRowMult_def, List.range'_succ, List.range'_zero, List.flatMap_cons,
        List.flatMap_nil]
      decide
    rw [abacusResidueSeqOfRowMult_def, hgap_val]
    simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
    decide
  have hcard : (ofRowMult 4 m).1 = 73 := by
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 4) (beadMultOfRowMult m)
    have hsum1 : ∑ i ∈ Finset.Ico (1 : ℕ) 4, (beadMultOfRowMult m i : ℤ) = 13 := by decide
    have hsum2 : ∑ i ∈ Finset.Ico (1 : ℕ) 4, (beadMultOfRowMult m i : ℤ) ^ 2 = 73 := by decide
    have hsum3 : ∑ i ∈ Finset.Ico (1 : ℕ) 4, (i : ℤ) * (beadMultOfRowMult m i : ℤ) = 31 := by
      decide
    rw [ofRowMult_def]
    rw [hsum1, hsum2, hsum3] at h2
    push_cast at h2
    linarith
  exact ⟨⟨isCore_ofRowMult (by omega) m, hpprime⟩, hcard, by omega⟩

/-- **Remark after Proposition 2.6**: Adding a bead to a $p$-abacus need not increase partition
size (unlike increasing a row multiplicity, cf. `card_ofRowMult_lt_succ_single`). At $p = 3$,
passing from bead multiplicities $(0, 3)$ (the $3$-core partition $(6, 4, 2)$ of size $12$) to
$(1, 3)$ (the $3$-core partition $(5, 3, 1, 1)$ of size $10$) increases every bead multiplicity
entrywise while strictly decreasing the partition size. -/
theorem adding_bead_may_decrease_card :
    let b : ℕ → ℕ := fun i ↦ if i = 2 then 3 else 0
    let b' : ℕ → ℕ := fun i ↦ if i = 1 then 1 else if i = 2 then 3 else 0
    (∀ i, b i ≤ b' i) ∧
      (ofBeadMult 3 b').1 = 10 ∧
      (ofBeadMult 3 b).1 = 12 ∧
      (ofBeadMult 3 b').1 < (ofBeadMult 3 b).1 := by
  intro b b'
  have hle : ∀ i, b i ≤ b' i := by
    intro i
    dsimp only [b, b']
    split_ifs <;> omega
  have hb : (ofBeadMult 3 b).1 = 12 := by
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 3) b
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (b i : ℤ) = 3 := by decide
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (b i : ℤ) ^ 2 = 9 := by decide
    have hs3 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (i : ℤ) * (b i : ℤ) = 6 := by decide
    rw [hs1, hs2, hs3] at h2
    push_cast at h2
    linarith
  have hb' : (ofBeadMult 3 b').1 = 10 := by
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 3) b'
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (b' i : ℤ) = 4 := by decide
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (b' i : ℤ) ^ 2 = 10 := by decide
    have hs3 : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (i : ℤ) * (b' i : ℤ) = 7 := by decide
    rw [hs1, hs2, hs3] at h2
    push_cast at h2
    linarith
  exact ⟨hle, hb', hb, by omega⟩

end Papers.arxiv_2207_01824
