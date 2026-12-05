module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.VosperStability
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_07196.MediumIntSubsetSumset
import Papers.arxiv_2210_07196.MediumPollardReduction
import Papers.arxiv_2210_07196.MediumZModPieces

/-!
# Initial Medium-Sized Subset Sumset Bound in `ZMod p` via Integer Lifting

Proves `exists_init_medium_sumset` in `ZMod p` for `#A = #B ≤ ((1 - β) / 2) * p`, combining
`MediumPollardReduction`, `PaperLib.ZMod.exists_ap_cover_of_card_add_le`, `MediumIntSubsetSumset`,
and `MediumZModPieces`.

## Main declarations

* `Papers.arxiv_2210_07196.exists_init_medium_sumset`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, §2.2, lines 255–278):
* Initial `2n - 1` step for : `exists_init_medium_sumset`.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

private lemma init_medium_normalized_cases {p : ℕ} [Fact p.Prime] {β C_int : ℝ}
    (hβ : 0 < β) (hC_int_pos : 0 < C_int)
    (hC_int : ∀ (U V : Finset ℤ), U.Nonempty → V.Nonempty → #U = #V →
      ∃ U' ⊆ U, ∃ V' ⊆ V, (#U' : ℝ) ≤ C_int * Real.sqrt (#U : ℝ) ∧
        (#V' : ℝ) ≤ C_int * Real.sqrt (#U : ℝ) ∧ (2 : ℝ) * (#U : ℝ) - 1 ≤ (#(U' + V') : ℝ))
    {A₀ B₀ A''₀ B''₀ : Finset (ZMod p)} {n n'' L g : ℕ}
    (hA₀_card : #A₀ = n) (hB₀_card : #B₀ = n) (hn_pos : 1 ≤ n)
    (hA''₀_ne : A''₀.Nonempty) (hB''₀_ne : B''₀.Nonempty)
    (hA''₀_sub : A''₀ ⊆ A₀) (hB''₀_sub : B''₀ ⊆ B₀)
    (hA''₀_card : #A''₀ = n'') (hB''₀_card : #B''₀ = n'') (hn''_le_n : n'' ≤ n)
    (hA''₀_good : A''₀ ⊆ goodSet L 0 p) (hB''₀_good : B''₀ ⊆ goodSet L 0 p)
    (hgap_master : 48 * (n - n'') + 24 * Nat.ceil (Real.sqrt (n : ℝ)) ≤ g - (L + 1 - n''))
    (hpiece3_half : (2 * ((n - n'' : ℕ) : ℝ)) ≤ ((β / 4) / 2) * (n'' : ℝ))
    (hpiece3_hit : (β / 4) * (n'' : ℝ) ≤ (((p - 2 * L - 1) - (L + 1 - n'') : ℕ) : ℝ))
    (h2L_12g : 2 * L + 12 * g < p) (hg_pos : 10 ≤ g) (hg_le_L : g ≤ L) :
    ∃ A'₀ ⊆ A₀, ∃ B'₀ ⊆ B₀,
      (#A'₀ : ℝ) ≤ (C_int + 16 / β + 24) * Real.sqrt (n : ℝ) ∧
      (#B'₀ : ℝ) ≤ (C_int + 16 / β + 24) * Real.sqrt (n : ℝ) ∧ 2 * n - 1 ≤ #(A'₀ + B'₀) := by
  let k_bad := n - n''; let m := Nat.ceil (Real.sqrt (n : ℝ)); let w₁ := g; let w₂ := 3 * g
  have hw₂_eq : w₂ = 2 * w₁ + g := by dsimp [w₁, w₂]; omega
  have h2L_4w2 : 2 * L + 4 * w₂ < p := by dsimp [w₂]; omega
  have hsqrt_nn := Real.sqrt_nonneg n
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
  have hm_ge : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    linarith only [Nat.ceil_lt_add_one hsqrt_nn, hsqrt_ge1]
  let R : ℕ → ℕ := fun w ↦ #(A₀ \ goodSet L w p) + #(B₀ \ goodSet L w p)
  by_cases hR2 : R w₂ = 0
  · have hA_in : A₀ ∩ goodSet L w₂ p = A₀ := Finset.inter_eq_left.mpr
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by dsimp [R] at hR2; omega)))
    have hB_in : B₀ ∩ goodSet L w₂ p = B₀ := Finset.inter_eq_left.mpr
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by dsimp [R] at hR2; omega)))
    have hn_in_eq : min #(A₀ ∩ goodSet L w₂ p) #(B₀ ∩ goodSet L w₂ p) = n := by
      rw [hA_in, hB_in, hA₀_card, hB₀_card, min_self]
    obtain ⟨A'₁, hA'₁, B'₁, hB'₁, hcA'₁, hcB'₁, hsum'₁, _⟩ := lift_interval_medium_sumset
      hC_int_pos.le hC_int h2L_4w2 (hn_in_eq ▸ hn_pos) hn_in_eq.le
    rw [hn_in_eq] at hsum'₁
    have hc_le : C_int ≤ C_int + 16 / β + 24 := by
      linarith only [show 0 ≤ 16 / β + 24 by positivity]
    exact ⟨A'₁, hA'₁, B'₁, hB'₁, hcA'₁.trans (mul_le_mul_of_nonneg_right hc_le hsqrt_nn),
      hcB'₁.trans (mul_le_mul_of_nonneg_right hc_le hsqrt_nn), hsum'₁⟩
  · by_cases hR1 : R w₁ < 6 * m
    · let n_in := min #(A₀ ∩ goodSet L w₁ p) #(B₀ ∩ goodSet L w₁ p)
      have hn_in_ge : n - R w₁ ≤ n_in := by
        have hAs := Finset.card_sdiff_add_card_inter A₀ (goodSet L w₁ p)
        have hBs := Finset.card_sdiff_add_card_inter B₀ (goodSet L w₁ p)
        dsimp [n_in, R] at *; omega
      have hn_in_le : n_in ≤ n := by
        have : #(A₀ ∩ goodSet L w₁ p) ≤ #A₀ := Finset.card_le_card Finset.inter_subset_left
        dsimp [n_in] at *; omega
      obtain ⟨A'₁, hA'₁, B'₁, hB'₁, hcA'₁, hcB'₁, hsum'₁, hgood'₁⟩ := lift_interval_medium_sumset
        hC_int_pos.le hC_int (by omega : 2 * L + 4 * w₁ < p) (by omega : 1 ≤ n_in) hn_in_le
      let k_rem := n - n_in; have hk_rem_le : k_rem ≤ R w₁ := by dsimp [k_rem]; omega
      have hc_le : C_int + 24 ≤ C_int + 16 / β + 24 := by
        linarith only [show 0 ≤ 16 / β by positivity]
      have h2k_rem_le : ((2 * k_rem : ℕ) : ℝ) ≤ 24 * Real.sqrt (n : ℝ) := by
        linarith only [show ((2 * k_rem : ℕ) : ℝ) ≤ 12 * (m : ℝ) from by
          exact_mod_cast (by omega : 2 * k_rem ≤ 12 * m), hm_le]
      have hgap_rem : 2 * k_rem ≤ g - (L + 1 - n'') := by dsimp [m] at *; omega
      by_cases hA_out : (A₀ \ goodSet L w₂ p).Nonempty
      · obtain ⟨x, hx⟩ := hA_out
        obtain ⟨A_o, hAo, B_o, hBo, hcAo, hcBo, hsumo⟩ := case2_outlier_pair hB''₀_sub hB''₀_good
          h2L_4w2 hw₂_eq (by omega) hg_le_L (hB''₀_card ▸ hgap_rem) hx
        exact union_disjoint_recovery hA'₁ hB'₁ hAo hBo hgood'₁ le_rfl hc_le hsqrt_nn
          hcA'₁ hcB'₁ (by rw [hcAo, Nat.cast_one]; linarith only [hsqrt_ge1])
          (hcBo ▸ h2k_rem_le) hsum'₁ hsumo
      · have hB_out : (B₀ \ goodSet L w₂ p).Nonempty := by
          rw [Finset.not_nonempty_iff_eq_empty] at hA_out
          dsimp [R] at hR2; rw [hA_out] at hR2
          simp only [Finset.card_empty, zero_add, Finset.card_eq_zero] at hR2
          exact Finset.nonempty_iff_ne_empty.mpr hR2
        obtain ⟨y, hy⟩ := hB_out
        obtain ⟨B_o, hBo, A_o, hAo, hcBo, hcAo, hsumo⟩ := case2_outlier_pair hA''₀_sub hA''₀_good
          h2L_4w2 hw₂_eq (by omega) hg_le_L (hA''₀_card ▸ hgap_rem) hy
        exact union_disjoint_recovery hA'₁ hB'₁ hAo hBo hgood'₁ le_rfl hc_le hsqrt_nn
          hcA'₁ hcB'₁ (hcAo ▸ h2k_rem_le)
          (by rw [hcBo, Nat.cast_one]; linarith only [hsqrt_ge1]) hsum'₁ (by rwa [add_comm A_o B_o])
    · push Not at hR1
      let n_in := min #(A₀ ∩ goodSet L 0 p) #(B₀ ∩ goodSet L 0 p)
      have hn''_pos : 1 ≤ n'' := hA''₀_card ▸ hA''₀_ne.card_pos
      have hn_in_ge : n'' ≤ n_in := le_min
        (hA''₀_card ▸ Finset.card_le_card (Finset.subset_inter hA''₀_sub hA''₀_good))
        (hB''₀_card ▸ Finset.card_le_card (Finset.subset_inter hB''₀_sub hB''₀_good))
      have hn_in_le : n_in ≤ n := by
        have : #(A₀ ∩ goodSet L 0 p) ≤ #A₀ := Finset.card_le_card Finset.inter_subset_left
        dsimp [n_in] at *; omega
      obtain ⟨A'₁, hA'₁, B'₁, hB'₁, hcA'₁, hcB'₁, hsum'₁, hgood'₁⟩ := lift_interval_medium_sumset
        hC_int_pos.le hC_int (by omega : 2 * L + 4 * 0 < p) (by omega : 1 ≤ n_in) hn_in_le
      have hk_bad_pos : 1 ≤ k_bad := by
        have h1 := Finset.card_le_card
          (Finset.subset_inter hA''₀_sub (hA''₀_good.trans (goodSet_mono (Nat.zero_le w₁))))
        have h2 := Finset.card_le_card
          (Finset.subset_inter hB''₀_sub (hB''₀_good.trans (goodSet_mono (Nat.zero_le w₁))))
        have hAs := Finset.card_sdiff_add_card_inter A₀ (goodSet L w₁ p)
        have hBs := Finset.card_sdiff_add_card_inter B₀ (goodSet L w₁ p)
        have hm1 : 1 ≤ m := by exact_mod_cast (hsqrt_ge1.trans hm_ge)
        dsimp [k_bad, R] at *; omega
      have hpool_small : 48 * k_bad ≤ g - (L + 1 - n'') := by dsimp [k_bad, m] at *; omega
      have hgood'₁_zero : A'₁ + B'₁ ⊆ goodSet (2 * L) 0 p := by simpa using hgood'₁
      have h16_bound : (2 : ℝ) * Real.sqrt (n : ℝ) ≤ (16 / β + 24) * Real.sqrt (n : ℝ) := by
        linarith only [show 0 ≤ (16 / β + 22) * Real.sqrt (n : ℝ) by positivity]
      have hk_rem_le : n - n_in ≤ k_bad := Nat.sub_le_sub_left hn_in_ge n
      have hc_le : C_int + (16 / β + 24) ≤ C_int + 16 / β + 24 := by linarith only []
      by_cases hA_big : 3 * m ≤ #(A₀ \ goodSet L w₁ p)
      · obtain ⟨A_o, hAo, B_o, hBo, hcAo, hcBo, hsumo⟩ := case1_piece_recovery hβ hm_ge hm_le
          hn_pos hk_bad_pos (Nat.sub_le n n'') hB''₀_ne hB''₀_sub hB''₀_good
          (by dsimp [w₁] at *; omega) (by omega) hg_le_L (hB''₀_card ▸ hpool_small)
          (hB''₀_card ▸ hpiece3_half) (hB''₀_card ▸ hpiece3_hit) hA_big
        exact union_disjoint_recovery hA'₁ hB'₁ hAo hBo hgood'₁_zero hk_rem_le
          hc_le hsqrt_nn hcA'₁ hcB'₁ (hcAo.trans h16_bound) hcBo hsum'₁ hsumo
      · have hB_big : 3 * m ≤ #(B₀ \ goodSet L w₁ p) := by dsimp [R] at hR1; omega
        obtain ⟨B_o, hBo, A_o, hAo, hcBo, hcAo, hsumo⟩ := case1_piece_recovery hβ hm_ge hm_le
          hn_pos hk_bad_pos (Nat.sub_le n n'') hA''₀_ne hA''₀_sub hA''₀_good
          (by dsimp [w₁] at *; omega) (by omega) hg_le_L (hA''₀_card ▸ hpool_small)
          (hA''₀_card ▸ hpiece3_half) (hA''₀_card ▸ hpiece3_hit) hB_big
        exact union_disjoint_recovery hA'₁ hB'₁ hAo hBo hgood'₁_zero hk_rem_le
          hc_le hsqrt_nn hcA'₁ hcB'₁ hcAo (hcBo.trans h16_bound) hsum'₁
          (by rwa [add_comm A_o B_o])

/-- Initial `2n - 1` Cauchy–Davenport small-subset theorem in `ZMod p`: for every `β > 0`, there
exists `c_init > 0` such that for any prime `p` and nonempty equal-sized `A, B ⊆ ZMod p` with
`#A = #B ≤ ((1 - β) / 2) * p`, there exist subsets `A' ⊆ A` and `B' ⊆ B` of cardinality at most
`c_init * √(#A)` satisfying `#(A' + B') ≥ 2 * #A - 1`. -/
theorem exists_init_medium_sumset
    {β : ℝ} (hβ : 0 < β) :
    ∃ c_init : ℝ, 0 < c_init ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → B.Nonempty → #A = #B → (#A : ℝ) ≤ ((1 - β) / 2) * (p : ℝ) →
        ∃ A' ⊆ A, ∃ B' ⊆ B, (#A' : ℝ) ≤ c_init * Real.sqrt (#A : ℝ) ∧
          (#B' : ℝ) ≤ c_init * Real.sqrt (#A : ℝ) ∧
          (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A' + B') : ℝ) := by
  by_cases hβ1 : 1 ≤ β
  · refine ⟨1, zero_lt_one, fun {p} _ A _ hA _ _ hAp ↦ ?_⟩
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hle0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hβ1] : (1 - β) / 2 ≤ 0)
      (Nat.cast_nonneg p)
    linarith only [hA_pos, hAp, hle0]
  push Not at hβ1
  obtain ⟨ε_vs, M₀, hε_vs, _, hvs⟩ :=
    PaperLib.ZMod.exists_ap_cover_of_card_add_le (β := β / 2) (by positivity)
  let ε_keep : ℝ := min (1 / 10 ^ 6 : ℝ) (β / 10 ^ 5)
  let η₂ : ℝ := min ε_vs (min (1 / 10 ^ 6 : ℝ) (β / 10 ^ 5))
  obtain ⟨C_red, _, hred⟩ := exists_medium_sumset_or_small_doubling hβ
    (by positivity : 0 < ε_keep) (lt_min hε_vs (by positivity) : 0 < η₂)
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := exists_int_medium_subset_sumset
  let N₀ := max (2 * M₀) (max (10 ^ 10) (Nat.ceil ((10 ^ 6 / β) ^ 2)))
  let c_init := max (Real.sqrt (N₀ : ℝ) + 1) (max C_red (C_int + 16 / β + 24))
  refine ⟨c_init, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {p} hp A B hA hB hAB hAp ↦ ?_⟩
  let n := #A; have hn_pos : 1 ≤ n := hA.card_pos
  have hrn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrt_nn := Real.sqrt_nonneg n
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have h2n_le_p : 2 * n ≤ p := by
    exact_mod_cast (by nlinarith only [hAp, hβ, hp_pos] : (2 : ℝ) * (n : ℝ) ≤ (p : ℝ))
  by_cases hn_small : n ≤ N₀
  · have hn_le : (n : ℝ) ≤ c_init * Real.sqrt (n : ℝ) := by
      have hsq := Real.sqrt_le_sqrt (by exact_mod_cast hn_small : (n : ℝ) ≤ (N₀ : ℝ))
      calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hrn_pos.le).symm
        _ ≤ c_init * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right
            ((by linarith only [hsq] : Real.sqrt (n : ℝ) ≤ Real.sqrt (N₀ : ℝ) + 1).trans
              (le_max_left _ _)) hsqrt_nn
    have hcd := ZMod.cauchy_davenport hp.out hA hB
    rw [show #A + #B - 1 = 2 * n - 1 from by dsimp [n]; omega, min_eq_right (by omega)] at hcd
    have h1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (#(A + B) : ℝ) := Nat.cast_le.mpr hcd
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
    exact ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, hn_le, hAB ▸ hn_le, h1⟩
  · push Not at hn_small
    rcases hred A B hA hB hAB hAp with
      ⟨A', hA', B', hB', hcA', hcB', hsum'⟩ |
      ⟨A'', hA'', B'', hB'', hA''_ne, hB''_ne, hA''B'', hkeep_raw, hdoub_raw⟩
    · have hc : C_red ≤ c_init := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨A', hA', B', hB', hcA'.trans (mul_le_mul_of_nonneg_right hc hsqrt_nn),
        hcB'.trans (mul_le_mul_of_nonneg_right hc hsqrt_nn), hsum'⟩
    · have hkeep : (1 - ε_keep) * (#A : ℝ) ≤ (#A'' : ℝ) := hkeep_raw
      have hdoub : (#(A'' + B'') : ℝ) ≤ (2 + η₂) * (#A'' : ℝ) := hdoub_raw
      let n'' := #A''; have hn''_le_n : n'' ≤ n := Finset.card_le_card hA''
      have hn_gt_sq : (10 ^ 6 / β) ^ 2 < (n : ℝ) := (Nat.le_ceil _).trans_lt (by
        exact_mod_cast lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_small)
      have hsqrt_gt : 10 ^ 6 / β < Real.sqrt (n : ℝ) := by
        have h := Real.sqrt_lt_sqrt (by positivity) hn_gt_sq
        rwa [Real.sqrt_sq (by positivity)] at h
      have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (β / 10 ^ 6) * (n : ℝ) := by
        have hmul := (mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hrn_pos)).le
        rw [Real.mul_self_sqrt hrn_pos.le] at hmul
        calc Real.sqrt (n : ℝ) = (β / 10 ^ 6) * ((10 ^ 6 / β) * Real.sqrt (n : ℝ)) := by field_simp
          _ ≤ (β / 10 ^ 6) * (n : ℝ) := mul_le_mul_of_nonneg_left hmul (by positivity)
      have hbn_big : (10 ^ 12 : ℝ) < β * (n : ℝ) := by
        have hsq_eq : β * (10 ^ 6 / β) ^ 2 = 10 ^ 12 / β := by field_simp
        have hlt : (10 ^ 12 : ℝ) < 10 ^ 12 / β := (lt_div_iff₀ hβ).mpr (by nlinarith only [hβ, hβ1])
        exact (hsq_eq ▸ hlt).trans (mul_lt_mul_of_pos_left hn_gt_sq hβ)
      have hη₂_pos : 0 < η₂ := lt_min hε_vs (by positivity)
      have hη₂_vs : η₂ ≤ ε_vs := min_le_left _ _
      have hη₂_leb : η₂ ≤ β / 10 ^ 5 := (min_le_right _ _).trans (min_le_right _ _)
      have hn''_half : (n : ℝ) / 2 < (n'' : ℝ) := by
        have h1 : ε_keep ≤ 1 / 10 ^ 6 := min_le_left _ _; nlinarith only [hkeep, h1, hrn_pos]
      have hM0_A'' : M₀ ≤ #A'' := by
        have h2m : (2 * M₀ : ℝ) < (n : ℝ) := by
          exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn_small
        exact_mod_cast (by linarith only [h2m, hn''_half] : (M₀ : ℝ) ≤ (n'' : ℝ))
      have hdoub_p : (#(A'' + B'') : ℝ) ≤ (1 - β / 2) * (p : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left
          ((by exact_mod_cast hn''_le_n : (#A'' : ℝ) ≤ (n : ℝ)).trans hAp)
          (by positivity : 0 ≤ 2 + η₂)
        have h2 : (2 + η₂) * ((1 - β) / 2) ≤ 1 - β / 2 := by
          nlinarith only [hβ, hβ1, hη₂_pos, hη₂_leb]
        exact hdoub.trans (h1.trans (by nlinarith only [h2, hp_pos]))
      obtain ⟨x₀, y₀, d, hd, hA''_ap, hB''_ap⟩ := hvs A'' B'' hM0_A'' (hA''B'' ▸ hM0_A'') hA''B''
        (hdoub.trans (mul_le_mul_of_nonneg_right (by linarith only [hη₂_vs]) (Nat.cast_nonneg _)))
        hdoub_p
      let L := #(A'' + B'') - n''; have hn''_pos : 1 ≤ n'' := hA''_ne.card_pos
      have h2n''_sum : 2 * n'' - 1 ≤ #(A'' + B'') := by
        have hcd := ZMod.cauchy_davenport hp.out hA''_ne hB''_ne
        rwa [show #A'' + #B'' - 1 = 2 * n'' - 1 from by dsimp [n'']; omega,
          min_eq_right (by omega)] at hcd
      have hL_real : (L : ℝ) ≤ (1 + η₂) * (n'' : ℝ) := by
        have hL_eq : (L : ℝ) + (n'' : ℝ) = (#(A'' + B'') : ℝ) := by
          exact_mod_cast (by dsimp [L]; omega : L + n'' = #(A'' + B''))
        linarith only [hL_eq, hdoub]
      have hL_gap_real : ((L + 1 - n'' : ℕ) : ℝ) ≤ η₂ * (n : ℝ) + 1 := by
        have h1 : ((L + 1 - n'' : ℕ) : ℝ) = (L : ℝ) + 1 - (n'' : ℝ) := by
          rw [Nat.cast_sub (by omega : n'' ≤ L + 1), Nat.cast_add, Nat.cast_one]
        have h2 := mul_le_mul_of_nonneg_left (by exact_mod_cast hn''_le_n : (n'' : ℝ) ≤ (n : ℝ))
          hη₂_pos.le
        linarith only [h1, hL_real, h2]
      have hk_bad_bound : ((n - n'' : ℕ) : ℝ) ≤ (β / 10 ^ 5) * (n : ℝ) := by
        have h1 : ((n - n'' : ℕ) : ℝ) = (n : ℝ) - (n'' : ℝ) := Nat.cast_sub hn''_le_n
        have hkeep' : (1 - ε_keep) * (n : ℝ) ≤ (n'' : ℝ) := hkeep
        have h2 : ε_keep * (n : ℝ) ≤ (β / 10 ^ 5) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hrn_pos.le
        have h3 : (n : ℝ) - (n'' : ℝ) ≤ ε_keep * (n : ℝ) := by linarith only [hkeep']
        linarith only [h1, h2, h3]
      let m := Nat.ceil (Real.sqrt (n : ℝ))
      have hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
        linarith only [Nat.ceil_lt_add_one hsqrt_nn, h1]
      let g := Nat.ceil (η₂ * (n : ℝ) + 48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) + 10)
      have hg_ge := Nat.le_ceil (η₂ * (n : ℝ) + 48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) + 10)
      have hg_pos : 10 ≤ g := by
        have hnn : 0 ≤ η₂ * (n : ℝ) + 48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) := by positivity
        exact_mod_cast (by linarith only [hg_ge, hnn] : (10 : ℝ) ≤ (g : ℝ))
      have hg_lt_bound : (g : ℝ) < (β / 1800) * (n : ℝ) := by
        have hceil := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ η₂ * (n : ℝ) + 48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) + 10)
        have h1 := mul_le_mul_of_nonneg_right hη₂_leb hrn_pos.le
        have h3 : (m : ℝ) ≤ 2 * ((β / 10 ^ 6) * (n : ℝ)) :=
          hm_le.trans (by linarith only [hsqrt_le_n])
        linarith only [hceil, h1, hk_bad_bound, h3, hbn_big,
          show (0 : ℝ) ≤ β * (n : ℝ) by positivity]
      have h2L_12g_real : 2 * (L : ℝ) + 12 * (g : ℝ) < (1 - β / 2) * (p : ℝ) := by
        have hL_p : 2 * (L : ℝ) ≤ (1 + η₂) * (1 - β) * (p : ℝ) := by
          have hLn : (L : ℝ) ≤ (1 + η₂) * (n : ℝ) := hL_real.trans
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hn''_le_n) (by positivity))
          nlinarith only [hLn, hAp, hη₂_pos]
        have h2np : (2 : ℝ) * (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2n_le_p
        have hg_p : 12 * (g : ℝ) < (β / 300) * (p : ℝ) := by nlinarith only [hg_lt_bound, h2np, hβ]
        nlinarith only [hL_p, hg_p, hβ, hβ1, hη₂_pos, hη₂_leb, hp_pos]
      have h2L_12g : 2 * L + 12 * g < p := by
        exact_mod_cast (by nlinarith only [h2L_12g_real, hβ, hp_pos] :
          2 * (L : ℝ) + 12 * (g : ℝ) < (p : ℝ))
      have hg_le_L : g ≤ L := by
        have hn10 : (10 ^ 10 : ℝ) < (n : ℝ) := by
          exact_mod_cast lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_small
        have h1 : (n'' : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : n'' ≤ L + 1)
        exact_mod_cast (by nlinarith only [hg_lt_bound, hβ, hβ1, hrn_pos, hn10, hn''_half, h1] :
          (g : ℝ) ≤ (L : ℝ))
      have hgap_master : 48 * (n - n'') + 24 * m ≤ g - (L + 1 - n'') := by
        have hnn : (0 : ℝ) ≤ 48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) := by positivity
        have hle : L + 1 - n'' ≤ g := by
          exact_mod_cast (by linarith only [hL_gap_real, hg_ge, hnn] :
            ((L + 1 - n'' : ℕ) : ℝ) ≤ (g : ℝ))
        have h1 : (g : ℝ) - (η₂ * (n : ℝ) + 1) ≤ ((g - (L + 1 - n'') : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle]; linarith only [hL_gap_real]
        exact_mod_cast (by linarith only [hg_ge, h1] :
          48 * ((n - n'' : ℕ) : ℝ) + 24 * (m : ℝ) ≤ ((g - (L + 1 - n'') : ℕ) : ℝ))
      have hpiece3_half : (2 * ((n - n'' : ℕ) : ℝ)) ≤ ((β / 4) / 2) * (n'' : ℝ) := by
        have h1 : (β / 16) * (n : ℝ) ≤ ((β / 4) / 2) * (n'' : ℝ) := by
          nlinarith only [hn''_half, hβ]
        linarith only [hk_bad_bound, h1, show (0 : ℝ) ≤ β * (n : ℝ) by positivity]
      have hpiece3_hit : (β / 4) * (n'' : ℝ) ≤ (((p - 2 * L - 1) - (L + 1 - n'') : ℕ) : ℝ) := by
        have hg0 : 0 ≤ 12 * (g : ℝ) := by positivity
        have h2np : (2 : ℝ) * (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2n_le_p
        have hbn_le_p2L : β * (n : ℝ) ≤ (p : ℝ) - 2 * (L : ℝ) := by
          have hbp : β * (n : ℝ) ≤ (β / 2) * (p : ℝ) := by nlinarith only [h2np, hβ]
          linarith only [h2L_12g_real, hg0, hbp]
        have hη := mul_le_mul_of_nonneg_right hη₂_leb hrn_pos.le
        have hbn0 : (0 : ℝ) ≤ β * (n : ℝ) := by positivity
        have h1 : L + 1 - n'' ≤ p - 2 * L - 1 := by
          have hn_p : L + 1 - n'' + 2 * L + 1 ≤ p := by
            exact_mod_cast (by linarith only [hL_gap_real, hη, hbn_le_p2L, hbn_big, hbn0] :
              ((L + 1 - n'' : ℕ) : ℝ) + 2 * (L : ℝ) + 1 ≤ (p : ℝ))
          omega
        have hcast1 : ((p - 2 * L - 1 : ℕ) : ℝ) = (p : ℝ) - 2 * (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p - 2 * L),
            Nat.cast_sub (by omega : 2 * L ≤ p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [Nat.cast_sub h1, hcast1]
        have hbn_sub := mul_le_mul_of_nonneg_left
          (by exact_mod_cast hn''_le_n : (n'' : ℝ) ≤ (n : ℝ)) (by positivity : 0 ≤ β / 4)
        linarith only [hbn_le_p2L, hL_gap_real, hη, hbn_big, hbn_sub, hbn0]
      have hnorm_inj : ∀ c : ZMod p, Function.Injective (fun a ↦ d⁻¹ * (a - c)) := fun c _ _ h ↦ by
        have h1 := congrArg (d * ·) h
        simp only [← mul_assoc, zmod_mul_inv_cancel hd, one_mul] at h1; exact sub_left_inj.mp h1
      have hgood_im : ∀ (S : Finset (ZMod p)) (c : ZMod p),
          (∀ a ∈ S, ∃ i ≤ L, a = c + i • d) → S.image (fun a ↦ d⁻¹ * (a - c)) ⊆ goodSet L 0 p :=
        fun S c hS z hz ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨i, hi, rfl⟩ := hS a ha
          have hnorm : d⁻¹ * (c + i • d - c) = ((i : ℕ) : ZMod p) := by
            rw [add_sub_cancel_left, nsmul_eq_mul, mul_comm (i : ZMod p) d, ← mul_assoc,
              mul_comm d⁻¹ d, zmod_mul_inv_cancel hd, one_mul]
          exact hnorm ▸ natCast_mem_goodSet_zero hi
      obtain ⟨A'₀, hA'₀, B'₀, hB'₀, hcA'₀, hcB'₀, hsum₀⟩ := init_medium_normalized_cases hβ
        hC_int_pos hC_int (Finset.card_image_of_injective A (hnorm_inj x₀))
        ((Finset.card_image_of_injective B (hnorm_inj y₀)).trans hAB.symm) hn_pos
        (hA''_ne.image _) (hB''_ne.image _) (Finset.image_subset_image hA'')
        (Finset.image_subset_image hB'') (Finset.card_image_of_injective A'' (hnorm_inj x₀))
        ((Finset.card_image_of_injective B'' (hnorm_inj y₀)).trans hA''B''.symm) hn''_le_n
        (hgood_im A'' x₀ fun a ha ↦ let ⟨i, hi, he⟩ := hA''_ap a ha; ⟨i, by omega, he⟩)
        (hgood_im B'' y₀ fun b hb ↦ let ⟨j, hj, he⟩ := hB''_ap b hb; ⟨j, by omega, he⟩)
        hgap_master hpiece3_half hpiece3_hit h2L_12g hg_pos hg_le_L
      obtain ⟨A', hA', B', hB', hcA_eq, hcB_eq, hsum_eq⟩ := pullback_affine_zmod hd hA'₀ hB'₀
      have hc_le : C_int + 16 / β + 24 ≤ c_init := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨A', hA', B', hB', hcA_eq ▸ hcA'₀.trans (mul_le_mul_of_nonneg_right hc_le hsqrt_nn),
        hcB_eq ▸ hcB'₀.trans (mul_le_mul_of_nonneg_right hc_le hsqrt_nn), ?_⟩
      rw [hsum_eq]
      have h1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (#(A'₀ + B'₀) : ℝ) := Nat.cast_le.mpr hsum₀
      rwa [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1

end Papers.arxiv_2210_07196
