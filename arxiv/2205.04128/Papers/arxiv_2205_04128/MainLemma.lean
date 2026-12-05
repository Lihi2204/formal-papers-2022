module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04128.ExtremalEven
public import Papers.arxiv_2205_04128.ExtremalOdd

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Lemmas (Lemmas 2.1 and 2.2 of `arxiv-2205.04128`)

This module combines the Section 3 counting and extremal inequalities (`ExtremalEven` and
`ExtremalOdd`) to establish **Lemma 2.1** (`main.tex:115-125`, `451-462`), the `scriptL`
membership bridge, a general subsequence/complement-lower-bound `limsup` criterion, and
**Lemma 2.2** (`main.tex:202-223`) for periodic radix sequences of odd block length `l`.

## Main declarations

- `Papers.arxiv_2205_04128.IsAdmissibleRadix.limsup_erealRatioAB_compA_compB`:
  `limsup_{x → +∞} A(x)B(x)/x = limsup_{k → +∞} 2 / (1 + D_k)`.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.natCount_compA_seqA_two_mul_sub_one`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.natCount_compB_seqA_two_mul_sub_one`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.excess_seqA_two_mul_sub_one`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.infinite_nat_excess_eq_one_compA_compB`:
  exact evaluation `A(a_{2k} - 1) B(a_{2k} - 1) - (a_{2k} - 1) = 1` for all `k ≥ 1`.
- `Papers.arxiv_2205_04128.lemma_2_1`: Lemma 2.1 (`main.tex:115-125`).
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.two_div_one_add_mem_scriptL`: `\mathcal{L}`
  membership from `IsAdmissibleRadix`.
- `Papers.arxiv_2205_04128.limsup_two_div_one_add_of_subseq_and_other_ge`: `limsup` evaluation
  from a convergent subsequence below an off-subsequence lower bound.
- `Papers.arxiv_2205_04128.lemma_2_2`: Lemma 2.2 (`main.tex:202-223`).

## Source correspondence

Corresponds to Lemma 2.1 (`main.tex:115-125`, proof at `main.tex:451-462`) and Lemma 2.2
(`main.tex:202-223`) in `main.tex` (`arXiv:2205.04128`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_04128

open Filter

/-! ### 1. Proof of Lemma 2.1 (`main.tex:451-462`) -/

section Lemma21

private lemma exists_nat_radix_even_rep {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {m : ℕ}
    (hm : 0 < m) (hmA : m ∈ compA b) :
    ∃ (k : ℕ) (ε : ℕ → ℕ), (∀ j ≤ k, ε j ≤ b (2 * j + 1) - 1) ∧ 1 ≤ ε k ∧
      ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j) = m := by
  classical
  obtain ⟨N, ε, hε_le, hsum⟩ := hb.mem_compA_iff.mp hmA
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun j ↦ ε j ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : m = 0 := by
      rw [← hsum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : j ∉ S := by rw [hempty]; exact Finset.notMem_empty j
      rw [Finset.mem_filter] at hnot
      have hj0 : ε j = 0 := by tauto
      rw [hj0, zero_mul]
    omega
  let k : ℕ := S.max' hS
  have hk_mem := Finset.max'_mem S hS
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  refine ⟨k, ε, fun j hj ↦ hε_le j (by omega), Nat.pos_of_ne_zero hk_mem.2, ?_⟩
  rw [← hsum]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hjN hjk ↦ ?_
  rw [Finset.mem_range] at hjN hjk
  have hnot : j ∉ S := fun hmem ↦ by have := Finset.le_max' S j hmem; omega
  rw [Finset.mem_filter, Finset.mem_range] at hnot
  have hj0 : ε j = 0 := by tauto
  rw [hj0, zero_mul]

private lemma exists_nat_radix_odd_rep {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {m : ℕ}
    (hm : 0 < m) (hmB : m ∈ compB b) :
    ∃ (k : ℕ) (ε : ℕ → ℕ), (∀ j ≤ k, ε j ≤ b (2 * j + 2) - 1) ∧ 1 ≤ ε k ∧
      ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1) = m := by
  classical
  obtain ⟨N, ε, hε_le, hsum⟩ := hb.mem_compB_iff.mp hmB
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun j ↦ ε j ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : m = 0 := by
      rw [← hsum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : j ∉ S := by rw [hempty]; exact Finset.notMem_empty j
      rw [Finset.mem_filter] at hnot
      have hj0 : ε j = 0 := by tauto
      rw [hj0, zero_mul]
    omega
  let k : ℕ := S.max' hS
  have hk_mem := Finset.max'_mem S hS
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  refine ⟨k, ε, fun j hj ↦ hε_le j (by omega), Nat.pos_of_ne_zero hk_mem.2, ?_⟩
  rw [← hsum]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hjN hjk ↦ ?_
  rw [Finset.mem_range] at hjN hjk
  have hnot : j ∉ S := fun hmem ↦ by have := Finset.le_max' S j hmem; omega
  rw [Finset.mem_filter, Finset.mem_range] at hnot
  have hj0 : ε j = 0 := by tauto
  rw [hj0, zero_mul]

private lemma mem_compA_or_compB_ratioAB_le {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {K m : ℕ}
    (hm : seqA b (2 * K) ≤ m) (hmAB : m ∈ compA b ∨ m ∈ compB b) :
    ∃ k ≥ K, ratioAB (compA b) (compB b) (m : ℝ) ≤ 2 / (1 + termDStar b k) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (hb.seqA_pos (2 * K)) hm
  rcases hmAB with hmA | hmB
  · obtain ⟨k, ε, hε_le, hk_pos, hsum⟩ := exists_nat_radix_even_rep hb hm_pos hmA
    have hKk : K ≤ k := by
      by_contra hlt
      have hlt_m : m < seqA b (2 * k + 1) := by
        rw [← hsum]
        simpa [add_zero] using parity_sum_lt_seqA hb 0 (by decide) k hε_le
      have hmono : seqA b (2 * k + 1) ≤ seqA b (2 * K) := hb.seqA_mono (by omega)
      omega
    refine ⟨2 * k, by omega, ?_⟩
    rw [← hsum]
    exact (hb.ratioAB_le_seqY hε_le hk_pos).trans_eq (hb.ratioAB_seqY k)
  · obtain ⟨k, ε, hε_le, hk_pos, hsum⟩ := exists_nat_radix_odd_rep hb hm_pos hmB
    have hKk : K ≤ k := by
      by_contra hlt
      have hlt_m : m < seqA b (2 * k + 2) := by
        rw [← hsum]
        have hε' : ∀ j ≤ k, ε j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
          simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε_le j hj
        simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using
          parity_sum_lt_seqA hb 1 (by decide) k hε'
      have hmono : seqA b (2 * k + 2) ≤ seqA b (2 * K) := hb.seqA_mono (by omega)
      omega
    refine ⟨2 * k + 1, by omega, ?_⟩
    rw [← hsum]
    exact (hb.ratioAB_le_seqZ hε_le hk_pos).trans_eq (hb.ratioAB_seqZ k)

private lemma seqA_two_mul_mem_compA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (K : ℕ) :
    seqA b (2 * K) ∈ compA b := by
  rw [hb.mem_compA_iff]
  refine ⟨K, fun j ↦ if j = K then 1 else 0, fun j _ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · have h2 := hb.two_le (show 1 ≤ 2 * j + 1 by omega); omega
    · exact Nat.zero_le _
  · simp [Finset.sum_ite_eq']

private lemma limsup_erealRatioAB_eq_termDStar {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    limsup (erealRatioAB (compA b) (compB b)) atTop =
      limsup (fun k ↦ ((2 / (1 + termDStar b k) : ℝ) : EReal)) atTop := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_bot (hy.trans_le' bot_le)).elim
    | top => exact Eventually.of_forall fun x ↦ by rw [erealRatioAB_def]; exact EReal.coe_lt_top _
    | coe r =>
      obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hy)
      refine eventually_atTop.mpr ⟨(seqA b (2 * K) : ℝ), fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr (hb.seqA_pos (2 * K))) hx
      let n : ℕ := ⌊x⌋₊
      have hn_ge : seqA b (2 * K) ≤ n := Nat.le_floor hx
      have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_pos.le
      let S : Finset ℕ := (Finset.Iic n).filter fun t ↦ t ∈ compA b ∨ t ∈ compB b
      have hS : S.Nonempty := ⟨seqA b (2 * K), Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr hn_ge, Or.inl (seqA_two_mul_mem_compA hb K)⟩⟩
      let m : ℕ := S.max' hS
      have hm_mem := Finset.max'_mem S hS
      rw [Finset.mem_filter, Finset.mem_Iic] at hm_mem
      have hm_ge : seqA b (2 * K) ≤ m :=
        Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr hn_ge, Or.inl (seqA_two_mul_mem_compA hb K)⟩)
      have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (hb.seqA_pos (2 * K)) hm_ge)
      have hdisjA : Disjoint (compA b) (Set.Ioc m n) := by
        rw [Set.disjoint_left]
        rintro t ht ⟨htm, htn⟩
        have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr htn, Or.inl ht⟩
        have := Finset.le_max' S t htS
        omega
      have hdisjB : Disjoint (compB b) (Set.Ioc m n) := by
        rw [Set.disjoint_left]
        rintro t ht ⟨htm, htn⟩
        have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr htn, Or.inr ht⟩
        have := Finset.le_max' S t htS
        omega
      have hAx : (compA b).realCount x = (compA b).natCount m := by
        rw [Set.realCount_eq_natCount_floor _ hx_pos.le]
        exact Set.natCount_eq_of_disjoint_Ioc hm_mem.1 hdisjA
      have hBx : (compB b).realCount x = (compB b).natCount m := by
        rw [Set.realCount_eq_natCount_floor _ hx_pos.le]
        exact Set.natCount_eq_of_disjoint_Ioc hm_mem.1 hdisjB
      have hmx : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hm_mem.1) hn_le_x
      have hratio_le_m : ratioAB (compA b) (compB b) x ≤ ratioAB (compA b) (compB b) (m : ℝ) := by
        rw [ratioAB_def, ratioAB_natCast, hAx, hBx]
        exact div_le_div_of_nonneg_left (by positivity) hm_pos hmx
      obtain ⟨k, hkK, hk_le⟩ := mem_compA_or_compB_ratioAB_le hb hm_ge hm_mem.2
      have hk_lt : ((2 / (1 + termDStar b k) : ℝ) : EReal) < (r : EReal) := hK k hkK
      rw [EReal.coe_lt_coe_iff] at hk_lt
      rw [erealRatioAB_def]
      exact EReal.coe_lt_coe_iff.mpr ((hratio_le_m.trans hk_le).trans_lt hk_lt)
  · let w : ℕ → ℕ := fun k ↦ if Even k then seqY b (k / 2) else seqZ b (k / 2)
    have hw_tend : Tendsto (fun k ↦ (w k : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt B
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hb.tendsto_seqY_atTop (Ici_mem_atTop N))
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hb.tendsto_seqZ_atTop (Ici_mem_atTop N))
      refine ⟨2 * max M₁ M₂, fun k hk ↦ ?_⟩
      have hk_div : max M₁ M₂ ≤ k / 2 := by omega
      have hN_le : N ≤ w k := by
        dsimp only [w]; split_ifs
        · exact hM₁ (k / 2) ((le_max_left _ _).trans hk_div)
        · exact hM₂ (k / 2) ((le_max_right _ _).trans hk_div)
      exact hN.le.trans (by exact_mod_cast hN_le)
    rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_bot (hy.trans_le' bot_le)).elim
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      obtain ⟨X, hX⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hy)
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hw_tend (Ici_mem_atTop X))
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hwk : erealRatioAB (compA b) (compB b) (w k : ℝ) < (r : EReal) := hX (w k : ℝ) (hK k hk)
      have heq : 2 / (1 + termDStar b k) = ratioAB (compA b) (compB b) (w k : ℝ) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hw : w (m + m) = seqY b m := by
            dsimp only [w]
            split_ifs with hev
            · congr 1; omega
            · exact (hev ⟨m, rfl⟩).elim
          rw [hw, hb.ratioAB_seqY m, show m + m = 2 * m by omega]
        · have hw : w (2 * m + 1) = seqZ b m := by
            dsimp only [w]; rw [ite_eq_right (Nat.not_even_two_mul_add_one m)]
            congr 1; omega
          rw [hw, hb.ratioAB_seqZ m]
      rw [erealRatioAB_def, ← heq] at hwk
      exact hwk

private lemma limsup_two_div_one_add_termDStar_eq_termD {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    limsup (fun k ↦ ((2 / (1 + termDStar b k) : ℝ) : EReal)) atTop =
      limsup (fun k ↦ ((2 / (1 + termD b k) : ℝ) : EReal)) atTop := by
  let g : ℕ → ℝ := fun k ↦ 2 / (1 + termDStar b k)
  let h : ℕ → ℝ := fun k ↦ 2 / (1 + termD b k)
  have hDStar0 : termDStar b 0 = 0 := by
    have h0 := termDStar_even b 0
    simpa [termD_zero] using h0
  have hg_bd : ∀ k : ℕ, 0 ≤ g k ∧ g k ≤ 2 := fun k ↦ by
    dsimp only [g]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [hDStar0]; norm_num
    · have hnn : 0 ≤ termDStar b k := (hb.termDStar_bounds hk).1
      exact ⟨by positivity, div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)⟩
  have hh_bd : ∀ k : ℕ, 0 ≤ h k ∧ h k ≤ 2 := fun k ↦ by
    dsimp only [h]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [termD_zero]; norm_num
    · have hpos : 0 < termD b k := (hb.termD_bounds hk).1
      exact ⟨by positivity, div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)⟩
  have hdiff_nn : ∀ k : ℕ, 0 ≤ g k - h k := fun k ↦ by
    dsimp only [g, h]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [hDStar0, termD_zero, sub_self]
    · have h1 := hb.termDStar_bounds hk
      have h2 := (hb.termD_bounds hk).1
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hdiff_le : ∀ k : ℕ, g k - h k ≤ 2 * (termD b k - termDStar b k) := fun k ↦ by
    dsimp only [g, h]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [hDStar0, termD_zero]; norm_num
    · have hD_nn : 0 ≤ termD b k := (hb.termD_bounds hk).1.le
      have hDs_bd := hb.termDStar_bounds hk
      have h1 : 0 < 1 + termDStar b k := by linarith
      have h2 : 0 < 1 + termD b k := by linarith
      have heq : 2 / (1 + termDStar b k) - 2 / (1 + termD b k) =
          2 * (termD b k - termDStar b k) / ((1 + termDStar b k) * (1 + termD b k)) := by
        field_simp [h1.ne', h2.ne']
        ring
      have hden1 : 1 ≤ (1 + termDStar b k) * (1 + termD b k) := by nlinarith
      rw [heq]
      exact div_le_self (by linarith [hDs_bd.2]) hden1
  have hdiff_tend : Tendsto (fun k ↦ g k - h k) atTop (nhds 0) :=
    squeeze_zero hdiff_nn hdiff_le (by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hb.tendsto_termD_sub_termDStar)
  have hbdd_le_g : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨2, eventually_atTop.mpr ⟨0, fun k _ ↦ (hg_bd k).2⟩⟩
  have hbdd_ge_g : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ (hg_bd k).1⟩⟩
  have hbdd_le_h : atTop.IsBoundedUnder (· ≤ ·) h :=
    ⟨2, eventually_atTop.mpr ⟨0, fun k _ ↦ (hh_bd k).2⟩⟩
  have hbdd_ge_h : atTop.IsBoundedUnder (· ≥ ·) h :=
    ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ (hh_bd k).1⟩⟩
  have h_le : limsup g atTop ≤ limsup h atTop := by
    rw [Filter.limsup_le_iff hbdd_ge_g.isCobounded_flip hbdd_le_g]
    intro y hy
    let ε : ℝ := (y - limsup h atTop) / 2
    have hε_eq : ε = (y - limsup h atTop) / 2 := rfl
    have hε : 0 < ε := by linarith
    have hev1 : ∀ᶠ k in atTop, h k < limsup h atTop + ε :=
      eventually_lt_of_limsup_lt (by linarith) hbdd_le_h
    have hev2 : ∀ᶠ k in atTop, g k - h k < ε := hdiff_tend (Iio_mem_nhds hε)
    exact (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ by linarith
  have h_ge : limsup h atTop ≤ limsup g atTop := by
    rw [Filter.limsup_le_iff hbdd_ge_h.isCobounded_flip hbdd_le_h]
    intro y hy
    let ε : ℝ := (y - limsup g atTop) / 2
    have hε_eq : ε = (y - limsup g atTop) / 2 := rfl
    have hε : 0 < ε := by linarith
    have hev1 : ∀ᶠ k in atTop, g k < limsup g atTop + ε :=
      eventually_lt_of_limsup_lt (by linarith) hbdd_le_g
    have hneg_tend : Tendsto (fun k ↦ h k - g k) atTop (nhds 0) := by
      simpa using hdiff_tend.neg
    have hev2 : ∀ᶠ k in atTop, h k - g k < ε := hneg_tend (Iio_mem_nhds hε)
    exact (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ by linarith
  have hreal : limsup g atTop = limsup h atTop := le_antisymm h_le h_ge
  rw [limsup_coe_ereal_eq hbdd_le_g hbdd_ge_g hreal,
    limsup_coe_ereal_eq hbdd_le_h hbdd_ge_h rfl]

/-- Evaluation of the limit superior `limsup_{x → +∞} A(x) B(x) / x = limsup_{k → +∞} 2 / (1 + D_k)`
for the Cantor additive complements `compA b` and `compB b`. -/
theorem IsAdmissibleRadix.limsup_erealRatioAB_compA_compB {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) :
    limsup (erealRatioAB (compA b) (compB b)) atTop =
      limsup (fun k ↦ ((2 / (1 + termD b k) : ℝ) : EReal)) atTop :=
  (limsup_erealRatioAB_eq_termDStar hb).trans (limsup_two_div_one_add_termDStar_eq_termD hb)

/-- Exact count `A(a_{2k} - 1) = ∏_{i < k} b_{2i+1}` for `k ≥ 1`. -/
theorem IsAdmissibleRadix.natCount_compA_seqA_two_mul_sub_one {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) {k : ℕ} (hk : 1 ≤ k) :
    (compA b).natCount (seqA b (2 * k) - 1) = ∏ i ∈ Finset.range k, b (2 * i + 1) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  have hAk1 : 1 ≤ seqA b (2 * k0 + 1) := hb.seqA_pos (2 * k0 + 1)
  have hAk2 : seqA b (2 * (k0 + 1)) = seqA b (2 * k0 + 1) * b (2 * k0 + 2) := by
    rw [show 2 * (k0 + 1) = (2 * k0 + 1) + 1 by omega, seqA_succ]
  have hb2 : 2 ≤ b (2 * k0 + 2) := hb.two_le (by omega)
  have hlo : seqA b (2 * k0 + 1) ≤ seqA b (2 * (k0 + 1)) - 1 := by
    have hmul : 2 * seqA b (2 * k0 + 1) ≤ seqA b (2 * (k0 + 1)) := by
      rw [hAk2, mul_comm]; exact Nat.mul_le_mul_left _ hb2
    omega
  have hhi : seqA b (2 * (k0 + 1)) - 1 < seqA b (2 * k0 + 2) := by
    have hpos : 0 < seqA b (2 * (k0 + 1)) := hb.seqA_pos (2 * (k0 + 1))
    rw [show 2 * k0 + 2 = 2 * (k0 + 1) by omega]; omega
  exact hb.compA_natCount_of_between hlo hhi

/-- Exact count `B(a_{2k} - 1) = ∏_{i < k} b_{2i+2}` for `k ≥ 1`. -/
theorem IsAdmissibleRadix.natCount_compB_seqA_two_mul_sub_one {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) {k : ℕ} (hk : 1 ≤ k) :
    (compB b).natCount (seqA b (2 * k) - 1) = ∏ i ∈ Finset.range k, b (2 * i + 2) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  let x' : ℕ := ∑ j ∈ Finset.range (k0 + 1), (b (2 * j + 2) - 1) * seqA b (2 * j + 1)
  have hx'_lt : x' < seqA b (2 * (k0 + 1)) := by
    dsimp only [x']
    have hlt := parity_sum_lt_seqA hb 1 (by decide) k0 (fun j _ ↦ by
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega])
    simpa [show 2 * k0 + 1 + 1 = 2 * (k0 + 1) by omega] using hlt
  have hx'_le : x' ≤ seqA b (2 * (k0 + 1)) - 1 := by omega
  have hBx' : (compB b).natCount x' = ∏ i ∈ Finset.range (k0 + 1), b (2 * i + 2) := by
    dsimp only [x']
    rw [hb.compB_natCount_eq (fun j _ ↦ le_rfl)]
    exact one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) (k0 + 1)
  have hBA : (compB b).natCount (seqA b (2 * (k0 + 1))) =
      ∏ i ∈ Finset.range (k0 + 1), b (2 * i + 2) :=
    hb.compB_natCount_of_between le_rfl (hb.seqA_strictMono (by omega))
  exact le_antisymm
    (hBA ▸ Set.natCount_mono (compB b) (Nat.sub_le _ _))
    (hBx' ▸ Set.natCount_mono (compB b) hx'_le)

/-- Excess identity `A(a_{2k} - 1) B(a_{2k} - 1) - (a_{2k} - 1) = 1` for `k ≥ 1`. -/
theorem IsAdmissibleRadix.excess_seqA_two_mul_sub_one {b : ℕ → ℕ} (hb : IsAdmissibleRadix b)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < seqA b (2 * k) - 1 ∧
      ((compA b).natCount (seqA b (2 * k) - 1) : ℤ) *
          ((compB b).natCount (seqA b (2 * k) - 1) : ℤ) -
        ((seqA b (2 * k) - 1 : ℕ) : ℤ) = 1 := by
  have hA := hb.natCount_compA_seqA_two_mul_sub_one hk
  have hB := hb.natCount_compB_seqA_two_mul_sub_one hk
  have hAk_ge : 4 ≤ seqA b (2 * k) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ seqA b (2 * k) := hb.two_pow_le_seqA (2 * k)
  refine ⟨by omega, ?_⟩
  have hprod : (compA b).natCount (seqA b (2 * k) - 1) *
      (compB b).natCount (seqA b (2 * k) - 1) = seqA b (2 * k) := by
    rw [hA, hB, prod_even_odd_shift hb.zero_eq k]
  have hprod_z : ((compA b).natCount (seqA b (2 * k) - 1) : ℤ) *
      ((compB b).natCount (seqA b (2 * k) - 1) : ℤ) = (seqA b (2 * k) : ℤ) := by
    exact_mod_cast hprod
  rw [hprod_z, Nat.cast_sub (by omega : 1 ≤ seqA b (2 * k)), Nat.cast_one]
  ring

/-- Infinitely many positive integers `n` satisfy `A(n) B(n) - n = 1` for `(compA b, compB b)`. -/
theorem IsAdmissibleRadix.infinite_nat_excess_eq_one_compA_compB {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) :
    {n : ℕ | 0 < n ∧
      ((compA b).natCount n : ℤ) * ((compB b).natCount n : ℤ) - (n : ℤ) = 1}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ seqA b (2 * (k + 1)) - 1
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hge1 : 1 ≤ seqA b (2 * (k₁ + 1)) := hb.seqA_pos _
    have hge2 : 1 ≤ seqA b (2 * (k₂ + 1)) := hb.seqA_pos _
    have hseq : seqA b (2 * (k₁ + 1)) = seqA b (2 * (k₂ + 1)) := by dsimp only [f] at heq; omega
    have hidx := hb.seqA_strictMono.injective hseq
    omega
  refine ((Set.infinite_univ : (Set.univ : Set ℕ).Infinite).image
    (fun k₁ _ k₂ _ h ↦ hf_inj h)).mono ?_
  rintro n ⟨k, _, rfl⟩
  exact hb.excess_seqA_two_mul_sub_one (by omega : 1 ≤ k + 1)

/-- For every admissible radix sequence `{b_j}` (`b 0 = 1`, `2 ≤ b j` for `j ≥ 1`), there exist
infinite additive complements `A, B ⊆ ℕ` such that
`limsup_{x → +∞} A(x)B(x)/x = limsup_{k → +∞} 2 / (1 + D_k)` and `A(x)B(x) - x = 1` for
infinitely many positive integers `x`. -/
theorem lemma_2_1 {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
      limsup (erealRatioAB A B) atTop =
        limsup (fun k ↦ ((2 / (1 + termD b k) : ℝ) : EReal)) atTop ∧
      {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}.Infinite :=
  ⟨compA b, compB b, hb.compA_infinite, hb.compB_infinite, hb.compA_isAdditiveComplement_compB,
    hb.limsup_erealRatioAB_compA_compB, hb.infinite_nat_excess_eq_one_compA_compB⟩

/-- Membership criterion in `scriptL` for any admissible radix `b` whose `2 / (1 + D_k)` `limsup`
equals `(r : EReal)`. -/
theorem IsAdmissibleRadix.two_div_one_add_mem_scriptL {b : ℕ → ℕ} (hb : IsAdmissibleRadix b)
    {r : ℝ} (hr : limsup (fun k ↦ ((2 / (1 + termD b k) : ℝ) : EReal)) atTop = (r : EReal)) :
    r ∈ scriptL := by
  rw [mem_scriptL_iff]
  exact ⟨compA b, compB b, hb.compA_infinite, hb.compB_infinite,
    hb.compA_isAdditiveComplement_compB, hb.limsup_erealRatioAB_compA_compB.trans hr,
    (infinite_real_excess_eq_one_iff_nat (compA b) (compB b)).mpr
      hb.infinite_nat_excess_eq_one_compA_compB⟩

end Lemma21

/-! ### 2. Subsequence/complement `limsup` criterion and Lemma 2.2 (`main.tex:202-223`) -/

section Lemma22

/-- Evaluates `limsup (fun t ↦ ((2 / (1 + D t) : ℝ) : EReal)) atTop` when `D` is eventually
nonnegative, converges to `L ≥ 0` along a subsequence `φ`, and satisfies `M ≤ D t` with `L < M`
eventually off `Set.range φ`. -/
theorem limsup_two_div_one_add_of_subseq_and_other_ge {D : ℕ → ℝ} {L M : ℝ} (hL_nn : 0 ≤ L)
    (hLM : L < M) (hD_nn : ∀ᶠ t in atTop, 0 ≤ D t) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (htend : Tendsto (fun j ↦ D (φ j)) atTop (nhds L))
    (hother : ∀ᶠ t in atTop, t ∉ Set.range φ → M ≤ D t) :
    limsup (fun t ↦ ((2 / (1 + D t) : ℝ) : EReal)) atTop = ((2 / (1 + L) : ℝ) : EReal) := by
  let g : ℕ → ℝ := fun t ↦ 2 / (1 + D t)
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨2, hD_nn.mono fun t ht ↦ show 2 / (1 + D t) ≤ 2 from
      div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)⟩
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, hD_nn.mono fun t ht ↦ show (0 : ℝ) ≤ 2 / (1 + D t) from
      div_nonneg (by norm_num) (by linarith)⟩
  have hbelow : ∀ L' < L, ∀ᶠ t in atTop, L' ≤ D t := by
    intro L' hL'
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend (Ici_mem_nhds hL'))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hother
    let Mφ : ℕ := (Finset.range J).sup φ
    refine eventually_atTop.mpr ⟨max T₀ (Mφ + 1), fun t ht ↦ ?_⟩
    by_cases hmem : t ∈ Set.range φ
    · rcases hmem with ⟨j, rfl⟩
      have hj : J ≤ j := by
        by_contra hlt
        have hle : φ j ≤ Mφ := Finset.le_sup (f := φ) (Finset.mem_range.mpr (by omega))
        have : Mφ + 1 ≤ φ j := (le_max_right T₀ (Mφ + 1)).trans ht
        omega
      exact hJ j hj
    · exact le_trans (hL'.le.trans hLM.le) (hT₀ t ((le_max_left _ _).trans ht) hmem)
  have hL1 : 0 < 1 + L := by linarith
  have hreal_le : limsup g atTop ≤ 2 / (1 + L) := by
    rw [Filter.limsup_le_iff hbdd_ge.isCobounded_flip hbdd_le]
    intro y hy
    let y₀ : ℝ := min y (2 / (1 + L) + 1)
    have hy₀_gt : 2 / (1 + L) < y₀ := lt_min hy (by linarith)
    have hy₀_pos : 0 < y₀ := lt_trans (div_pos (by norm_num) hL1) hy₀_gt
    have h2y₀ : 2 / y₀ < 1 + L := by
      rw [div_lt_iff₀ hy₀_pos]
      have hmul : 2 < y₀ * (1 + L) := (div_lt_iff₀ hL1).mp hy₀_gt
      linarith
    let L' : ℝ := (2 / y₀ - 1 + L) / 2
    have hL'_lt : L' < L := by dsimp only [L']; linarith
    have hL'_gt : 2 / y₀ - 1 < L' := by dsimp only [L']; linarith
    have h1L'_pos : 0 < 1 + L' := by
      have hdiv_pos : 0 < 2 / y₀ := div_pos (by norm_num) hy₀_pos
      linarith
    have hbound : 2 / (1 + L') < y₀ := by
      rw [div_lt_iff₀ h1L'_pos]
      have h2y_lt : 2 / y₀ < 1 + L' := by linarith
      have hmul : 2 < (1 + L') * y₀ := (div_lt_iff₀ hy₀_pos).mp h2y_lt
      linarith
    refine (hbelow L' hL'_lt).mono fun t ht ↦ ?_
    have hg_le : g t ≤ 2 / (1 + L') :=
      div_le_div_of_nonneg_left (by norm_num) h1L'_pos (by linarith)
    exact (hg_le.trans_lt hbound).trans_le (min_le_left _ _)
  have hreal_ge : 2 / (1 + L) ≤ limsup g atTop := by
    rw [Filter.le_limsup_iff hbdd_ge.isCobounded_flip hbdd_le]
    intro y hy
    have htend_g : Tendsto (fun j ↦ g (φ j)) atTop (nhds (2 / (1 + L))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add htend) hL1.ne'
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (htend_g (Ioi_mem_nhds hy))
    rw [frequently_atTop]
    intro N
    obtain ⟨j₂, hj₂⟩ := eventually_atTop.mp (hφ (Ici_mem_atTop N))
    exact ⟨φ (max j₁ j₂), hj₂ _ (le_max_right _ _), hj₁ _ (le_max_left _ _)⟩
  exact limsup_coe_ereal_eq hbdd_le hbdd_ge (le_antisymm hreal_le hreal_ge)

private def periodicRadix (a b l : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 1 else if (l + 1) ∣ j then b else a

private lemma periodicRadix_admissible {a b l : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsAdmissibleRadix (periodicRadix a b l) := by
  refine isAdmissibleRadix_iff.mpr ⟨rfl, fun j hj ↦ ?_⟩
  dsimp only [periodicRadix]
  rw [ite_eq_right (by omega)]
  split_ifs <;> assumption

private lemma periodicRadix_prod {a b l k : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∀ i < (l + 1) * k,
      ∏ j ∈ Finset.range (i + 1), (periodicRadix a b l ((l + 1) * k - j) : ℝ) =
        ((a : ℝ) ^ l * (b : ℝ)) ^ (i / (l + 1)) * ((b : ℝ) * (a : ℝ) ^ (i % (l + 1))) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hnz : (l + 1) * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hdvd : (l + 1) ∣ (l + 1) * k := dvd_mul_right _ _
    simp [periodicRadix, hnz, hdvd]
  | succ i ih =>
    intro hi1
    have hi : i < (l + 1) * k := Nat.lt_of_succ_lt hi1
    have ih' := ih hi
    rw [Finset.prod_range_succ, ih']
    have hnz : (l + 1) * k - (i + 1) ≠ 0 := by omega
    have hl_pos : 0 < l + 1 := Nat.succ_pos l
    let q := i / (l + 1)
    let r := i % (l + 1)
    have hdiv_mod : (l + 1) * q + r = i := Nat.div_add_mod i (l + 1)
    have hr_lt : r < l + 1 := Nat.mod_lt i hl_pos
    by_cases hmod : (i + 1) % (l + 1) = 0
    · have hdvd_i1 : (l + 1) ∣ i + 1 := Nat.dvd_of_mod_eq_zero hmod
      have hdvd_sub : (l + 1) ∣ (l + 1) * k - (i + 1) :=
        Nat.dvd_sub (dvd_mul_right _ _) hdvd_i1
      have hfac : periodicRadix a b l ((l + 1) * k - (i + 1)) = b := by
        dsimp only [periodicRadix]
        rw [ite_eq_right hnz]
        split_ifs
        rfl
      have hr_eq : r = l := by
        have hmul_eq : (l + 1) * q + (r + 1) = i + 1 := by
          calc (l + 1) * q + (r + 1) = (l + 1) * q + r + 1 := by ring
            _ = i + 1 := by rw [hdiv_mod]
        have hrem : (r + 1) % (l + 1) = 0 := by
          rw [← hmul_eq, Nat.mul_add_mod] at hmod; exact hmod
        rcases Nat.lt_or_eq_of_le hr_lt with hlt | heq
        · have : (r + 1) % (l + 1) = r + 1 := Nat.mod_eq_of_lt hlt
          omega
        · omega
      have hi1_eq : i + 1 = (l + 1) * (q + 1) := by
        calc i + 1 = (l + 1) * q + r + 1 := by rw [hdiv_mod]
          _ = (l + 1) * q + l + 1 := by rw [hr_eq]
          _ = (l + 1) * (q + 1) := by ring
      have hdiv_s : (i + 1) / (l + 1) = q + 1 := by
        rw [hi1_eq, Nat.mul_div_right _ hl_pos]
      have hmod_s : (i + 1) % (l + 1) = 0 := hmod
      change ((a : ℝ) ^ l * (b : ℝ)) ^ q * ((b : ℝ) * (a : ℝ) ^ r) *
          (periodicRadix a b l ((l + 1) * k - (i + 1)) : ℝ) =
        ((a : ℝ) ^ l * (b : ℝ)) ^ ((i + 1) / (l + 1)) *
          ((b : ℝ) * (a : ℝ) ^ ((i + 1) % (l + 1)))
      rw [hfac, hdiv_s, hmod_s, hr_eq, pow_zero, mul_one, pow_succ]
      ring
    · have hndvd_i1 : ¬ (l + 1) ∣ i + 1 := fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)
      have hndvd_sub : ¬ (l + 1) ∣ (l + 1) * k - (i + 1) := fun hdvd ↦ by
        apply hndvd_i1
        have hsum : ((l + 1) * k - (i + 1)) + (i + 1) = (l + 1) * k :=
          Nat.sub_add_cancel hi1.le
        have htot : (l + 1) ∣ ((l + 1) * k - (i + 1)) + (i + 1) := by
          rw [hsum]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_right hdvd).mp htot
      have hfac : periodicRadix a b l ((l + 1) * k - (i + 1)) = a := by
        dsimp only [periodicRadix]; rw [ite_eq_right hnz, ite_eq_right hndvd_sub]
      have hr1_lt : r + 1 < l + 1 := by
        by_contra hge
        have hr_eq : r = l := by omega
        have hi1_eq : i + 1 = (l + 1) * (q + 1) := by
          calc i + 1 = (l + 1) * q + r + 1 := by rw [hdiv_mod]
            _ = (l + 1) * q + l + 1 := by rw [hr_eq]
            _ = (l + 1) * (q + 1) := by ring
        exact hndvd_i1 ⟨q + 1, hi1_eq⟩
      have hi1_eq : i + 1 = (l + 1) * q + (r + 1) := by
        calc i + 1 = (l + 1) * q + r + 1 := by rw [hdiv_mod]
          _ = (l + 1) * q + (r + 1) := by ring
      have hdiv_s : (i + 1) / (l + 1) = q := by
        rw [hi1_eq, Nat.mul_add_div hl_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
      have hmod_s : (i + 1) % (l + 1) = r + 1 := by
        rw [hi1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
      change ((a : ℝ) ^ l * (b : ℝ)) ^ q * ((b : ℝ) * (a : ℝ) ^ r) *
          (periodicRadix a b l ((l + 1) * k - (i + 1)) : ℝ) =
        ((a : ℝ) ^ l * (b : ℝ)) ^ ((i + 1) / (l + 1)) *
          ((b : ℝ) * (a : ℝ) ^ ((i + 1) % (l + 1)))
      rw [hfac, hdiv_s, hmod_s, pow_succ]
      ring

private lemma sum_range_mul_eq (f : ℕ → ℝ) (n k : ℕ) :
    ∑ i ∈ Finset.range (n * k), f i =
      ∑ q ∈ Finset.range k, ∑ s ∈ Finset.range n, f (n * q + s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma periodicRadix_termD_eq {a b l k : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hl_odd : Odd l) :
    termD (periodicRadix a b l) ((l + 1) * k) =
      (∑ s ∈ Finset.range (l + 1), (-1 : ℝ) ^ s / ((b : ℝ) * (a : ℝ) ^ s)) *
        ∑ q ∈ Finset.range k, (1 / ((a : ℝ) ^ l * (b : ℝ))) ^ q := by
  rw [termD_def, sum_range_mul_eq]
  have heven : Even (l + 1) := Odd.add_one hl_odd
  have hpow : (-1 : ℝ) ^ (l + 1) = 1 := heven.neg_one_pow
  have hl_pos : 0 < l + 1 := Nat.succ_pos l
  have hinner : ∀ q ∈ Finset.range k,
      ∑ s ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ ((l + 1) * q + s) /
          ∏ j ∈ Finset.range ((l + 1) * q + s + 1),
            (periodicRadix a b l ((l + 1) * k - j) : ℝ) =
      (∑ s ∈ Finset.range (l + 1), (-1 : ℝ) ^ s / ((b : ℝ) * (a : ℝ) ^ s)) *
        (1 / ((a : ℝ) ^ l * (b : ℝ))) ^ q := by
    intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hi_lt : (l + 1) * q + s < (l + 1) * k := by nlinarith
    have hdiv : ((l + 1) * q + s) / (l + 1) = q := by
      rw [Nat.mul_add_div hl_pos, Nat.div_eq_of_lt hs, add_zero]
    have hmod : ((l + 1) * q + s) % (l + 1) = s := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    rw [periodicRadix_prod hk hl _ hi_lt, hdiv, hmod, pow_add, pow_mul, hpow, one_pow, one_mul]
    rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- For any integers `a, b, l` with `a ≥ 2`, `b ≥ a + 2`, and `l` a positive odd integer, there
exist infinite additive complements `A, B ⊆ ℕ` with
`limsup_{x → +∞} A(x)B(x)/x = 2 / (1 + (1 - 1/a^{l+1}) / (b (1 + 1/a)(1 - 1/(a^l b))))`
and `A(x)B(x) - x = 1` for infinitely many positive integers `x`. -/
theorem lemma_2_2 {a b l : ℤ} (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hl_pos : 0 < l)
    (hl_odd : Odd l) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
      limsup (erealRatioAB A B) atTop =
        ((2 / (1 + (1 - 1 / (a : ℝ) ^ (l + 1)) /
          ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ l * (b : ℝ))))) : ℝ) : EReal) ∧
      {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}.Infinite := by
  let aN : ℕ := a.toNat
  let bN : ℕ := b.toNat
  let lN : ℕ := l.toNat
  have haN : 2 ≤ aN := by omega
  have habN : aN + 2 ≤ bN := by omega
  have hlN : 1 ≤ lN := by omega
  have hlN_odd : Odd lN := by
    rcases hl_odd with ⟨m, rfl⟩
    refine ⟨m.toNat, ?_⟩
    omega
  have ha_eq : (a : ℝ) = (aN : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  have hb_eq : (b : ℝ) = (bN : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  have hl_eq : l = (lN : ℤ) := (Int.toNat_of_nonneg hl_pos.le).symm
  have ha_pos : (0 : ℝ) < (aN : ℝ) := by exact_mod_cast (by omega : 0 < aN)
  have hb_pos : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast (by omega : 0 < bN)
  let rSeq := periodicRadix aN bN lN
  have hr : IsAdmissibleRadix rSeq := periodicRadix_admissible haN (by omega)
  let block : ℝ := ∑ s ∈ Finset.range (lN + 1), (-1 : ℝ) ^ s / ((bN : ℝ) * (aN : ℝ) ^ s)
  let q₀ : ℝ := 1 / ((aN : ℝ) ^ lN * (bN : ℝ))
  have ha_ge2 : (2 : ℝ) ≤ (aN : ℝ) := by exact_mod_cast haN
  have hb_ge4 : (4 : ℝ) ≤ (bN : ℝ) := by exact_mod_cast (by omega : 4 ≤ bN)
  have hq₀_nn : 0 ≤ q₀ := by dsimp only [q₀]; positivity
  have hq₀_lt1 : q₀ < 1 := by
    dsimp only [q₀]
    rw [div_lt_one (by positivity)]
    have hpow : (2 : ℝ) ≤ (aN : ℝ) ^ lN := by
      calc (2 : ℝ) ≤ (aN : ℝ) ^ 1 := by linarith
        _ ≤ (aN : ℝ) ^ lN := pow_le_pow_right₀ (by linarith) hlN
    nlinarith
  have hblock : block =
      (1 - 1 / (aN : ℝ) ^ (lN + 1)) / ((bN : ℝ) * (1 + 1 / (aN : ℝ))) := by
    dsimp only [block]
    have hsum : ∑ s ∈ Finset.range (lN + 1), (-1 : ℝ) ^ s / ((bN : ℝ) * (aN : ℝ) ^ s) =
        (1 / (bN : ℝ)) * ∑ s ∈ Finset.range (lN + 1), (-(1 / (aN : ℝ))) ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← neg_one_mul (1 / (aN : ℝ)), mul_pow, one_div_pow, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv]
      ring
    have hne1 : -(1 / (aN : ℝ)) ≠ 1 := by
      have : 0 < 1 / (aN : ℝ) := by positivity
      linarith
    have heven : Even (lN + 1) := Odd.add_one hlN_odd
    have hpow_neg : (-(1 / (aN : ℝ))) ^ (lN + 1) = 1 / (aN : ℝ) ^ (lN + 1) := by
      rw [heven.neg_pow, one_div, inv_pow, one_div]
    have hden : -(1 / (aN : ℝ)) - 1 = -(1 + 1 / (aN : ℝ)) := by ring
    rw [hsum, geom_sum_eq hne1 (lN + 1), hpow_neg, hden]
    have ha1_pos : (0 : ℝ) < 1 + 1 / (aN : ℝ) := by positivity
    field_simp [hb_pos.ne', ha1_pos.ne', ha_pos.ne']
    ring
  let L : ℝ :=
    (1 - 1 / (aN : ℝ) ^ (lN + 1)) /
      ((bN : ℝ) * (1 + 1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ lN * (bN : ℝ))))
  have hL_nn : 0 ≤ L := by
    dsimp only [L]
    have h1 : (1 : ℝ) ≤ (aN : ℝ) ^ (lN + 1) := one_le_pow₀ (by linarith)
    have h2 : 1 / (aN : ℝ) ^ (lN + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    have h3 : (1 : ℝ) ≤ (aN : ℝ) ^ lN * (bN : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h4 : 1 / ((aN : ℝ) ^ lN * (bN : ℝ)) ≤ 1 := div_le_one_of_le₀ h3 (by positivity)
    positivity
  have hL_lt_b : L < 1 / (bN : ℝ) := by
    dsimp only [L]
    have ha1_pos : (0 : ℝ) < 1 + 1 / (aN : ℝ) := by positivity
    have h1q_pos : 0 < 1 - 1 / ((aN : ℝ) ^ lN * (bN : ℝ)) := by linarith [hq₀_lt1]
    have hden_pos :
        0 < (bN : ℝ) * (1 + 1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ lN * (bN : ℝ))) := by
      positivity
    rw [div_lt_div_iff₀ hden_pos hb_pos]
    have hdiff : (1 + 1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ lN * (bN : ℝ))) -
          (1 - 1 / (aN : ℝ) ^ (lN + 1)) =
        (1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ (lN - 1) * (bN : ℝ)) -
          1 / ((aN : ℝ) ^ lN * (bN : ℝ))) + 1 / (aN : ℝ) ^ (lN + 1) := by
      have hpow_l : (aN : ℝ) ^ lN = (aN : ℝ) ^ (lN - 1) * (aN : ℝ) := by
        conv_lhs => rw [show lN = (lN - 1) + 1 by omega, pow_succ]
      field_simp [ha_pos.ne', hb_pos.ne']
      rw [hpow_l]
      ring
    have hpow_pre : (1 : ℝ) ≤ (aN : ℝ) ^ (lN - 1) := one_le_pow₀ (by linarith)
    have hpow_l : (2 : ℝ) ≤ (aN : ℝ) ^ lN := by
      calc (2 : ℝ) ≤ (aN : ℝ) ^ 1 := by linarith
        _ ≤ (aN : ℝ) ^ lN := pow_le_pow_right₀ (by linarith) hlN
    have hterm1 : 1 / ((aN : ℝ) ^ (lN - 1) * (bN : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hterm2 : 1 / ((aN : ℝ) ^ lN * (bN : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hpos1 :
        0 < (1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ (lN - 1) * (bN : ℝ)) -
          1 / ((aN : ℝ) ^ lN * (bN : ℝ))) := by
      exact mul_pos (by positivity) (by linarith)
    have hpos2 : 0 < 1 / (aN : ℝ) ^ (lN + 1) := by positivity
    have hstrict :
        1 - 1 / (aN : ℝ) ^ (lN + 1) <
          (1 + 1 / (aN : ℝ)) * (1 - 1 / ((aN : ℝ) ^ lN * (bN : ℝ))) := by
      linarith
    nlinarith [hb_pos]
  let φ : ℕ → ℕ := fun j ↦ (lN + 1) * (j + 1)
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun j hj ↦ ?_⟩
    dsimp only [φ]
    nlinarith
  have htend_subseq : Tendsto (fun j ↦ termD rSeq (φ j)) atTop (nhds L) := by
    have heq : (fun j ↦ termD rSeq (φ j)) =
        fun j ↦ block * ((1 - q₀ ^ (j + 1)) / (1 - q₀)) := by
      funext j
      dsimp only [φ]
      rw [periodicRadix_termD_eq (by omega) hlN hlN_odd, geom_sum_eq hq₀_lt1.ne]
      have h1 : (q₀ ^ (j + 1) - 1) / (q₀ - 1) = (1 - q₀ ^ (j + 1)) / (1 - q₀) := by
        field_simp [sub_ne_zero.mpr hq₀_lt1.ne, sub_ne_zero.mpr hq₀_lt1.ne.symm]
        ring
      rw [h1]
    have hpow_tend : Tendsto (fun j ↦ q₀ ^ (j + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nn hq₀_lt1).comp (tendsto_add_atTop_nat 1)
    have hgeom_tend : Tendsto (fun j ↦ (1 - q₀ ^ (j + 1)) / (1 - q₀)) atTop
        (nhds (1 / (1 - q₀))) := by
      have hsub : Tendsto (fun j ↦ 1 - q₀ ^ (j + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hpow_tend
      rw [sub_zero] at hsub
      exact hsub.div_const (1 - q₀)
    have hL_eq : block * (1 / (1 - q₀)) = L := by
      rw [hblock]
      dsimp only [q₀, L]
      rw [mul_one_div, div_div]
    rw [heq, ← hL_eq]
    exact tendsto_const_nhds.mul hgeom_tend
  have hother : ∀ᶠ t in atTop, t ∉ Set.range φ → 1 / (bN : ℝ) ≤ termD rSeq t := by
    refine eventually_atTop.mpr ⟨lN + 1, fun t ht hnot ↦ ?_⟩
    have hndvd : ¬ (lN + 1) ∣ t := by
      rintro ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at ht
        · exact hpos
      exact hnot ⟨m - 1, by dsimp only [φ]; rw [show m - 1 + 1 = m by omega]⟩
    have ht2 : 2 ≤ t := by omega
    have hrt : rSeq t = aN := by
      dsimp only [rSeq, periodicRadix]
      rw [ite_eq_right (by omega), ite_eq_right hndvd]
    have hprev_ge : (aN : ℝ) ≤ (rSeq (t - 1) : ℝ) := by
      have ht1 : t - 1 ≠ 0 := by omega
      dsimp only [rSeq, periodicRadix]
      rw [ite_eq_right ht1]
      split_ifs
      · exact_mod_cast (by omega : aN ≤ bN)
      · exact le_rfl
    have hge := hr.termD_ge_two_terms ht2
    rw [hrt] at hge
    have hstep1 : 1 / (aN : ℝ) - 1 / ((aN : ℝ) * (aN : ℝ)) ≤
        1 / (aN : ℝ) - 1 / ((aN : ℝ) * (rSeq (t - 1) : ℝ)) := by
      have hinv : 1 / ((aN : ℝ) * (rSeq (t - 1) : ℝ)) ≤ 1 / ((aN : ℝ) * (aN : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hprev_ge ha_pos.le)
      linarith
    have hstep2 : 1 / (bN : ℝ) ≤ 1 / (aN : ℝ) - 1 / ((aN : ℝ) * (aN : ℝ)) := by
      have hab_r : (aN : ℝ) + 2 ≤ (bN : ℝ) := by exact_mod_cast habN
      have hdiff : ((aN : ℝ) - 1) * (bN : ℝ) - (aN : ℝ) * (aN : ℝ) =
          ((aN : ℝ) - 1) * ((bN : ℝ) - ((aN : ℝ) + 2)) + ((aN : ℝ) - 2) := by ring
      have hnum : (aN : ℝ) * (aN : ℝ) ≤ ((aN : ℝ) - 1) * (bN : ℝ) := by nlinarith
      have hdiv : 1 / (bN : ℝ) ≤ ((aN : ℝ) - 1) / ((aN : ℝ) * (aN : ℝ)) := by
        rw [div_le_div_iff₀ hb_pos (by positivity)]
        linarith
      have heq : 1 / (aN : ℝ) - 1 / ((aN : ℝ) * (aN : ℝ)) =
          ((aN : ℝ) - 1) / ((aN : ℝ) * (aN : ℝ)) := by
        field_simp [ha_pos.ne']
      linarith
    exact hstep2.trans (hstep1.trans hge)
  have hD_nn : ∀ᶠ t in atTop, 0 ≤ termD rSeq t :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ (hr.termD_bounds ht).1.le⟩
  have hlim := limsup_two_div_one_add_of_subseq_and_other_ge hL_nn hL_lt_b hD_nn hφ
    htend_subseq hother
  have hgoal_eq : 2 / (1 + L) =
      2 / (1 + (1 - 1 / (a : ℝ) ^ (l + 1)) /
        ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ l * (b : ℝ))))) := by
    rw [ha_eq, hb_eq, hl_eq, zpow_natCast, zpow_add₀ ha_pos.ne', zpow_natCast, zpow_one, ← pow_succ]
  obtain ⟨A, B, hA, hB, hAB, hlimAB, hinf⟩ := lemma_2_1 hr
  refine ⟨A, B, hA, hB, hAB, ?_, hinf⟩
  rwa [hlim, hgoal_eq] at hlimAB

end Lemma22

end Papers.arxiv_2205_04128
