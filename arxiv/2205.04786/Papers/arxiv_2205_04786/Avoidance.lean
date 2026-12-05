module

/- Source paper attribution (adapted work):
   Adapted from: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   "Large subsets of Euclidean space avoiding infinite arithmetic progressions",
   arXiv:2205.04786 (2023-04-19), https://arxiv.org/abs/2205.04786,
   Proc. Amer. Math. Soc. (2023), https://doi.org/10.1090/proc/16404.
   Copyright (c) 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_04786.Defs

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.Equidistribution.Polynomial
import Papers.arxiv_2205_04786.Construction

/-!
# Arithmetic Progression Avoidance and Main Result

This file proves that the explicitly constructed set `avoidSet N` ($N \ge 1$) avoids all infinite
arithmetic progressions in $\mathbb{R}$ with nonzero rational or irrational gap length (both
positive and negative), establishing the main existence theorem of Bradford, Kohut, and Mooroogen
(`arXiv:2205.04786`).

## Main declarations

* `avoidSet_not_infArithProg_int_pos`, `avoidSet_not_infArithProg_int`,
  `avoidSet_not_infArithProg_rat`: avoidance of infinite arithmetic progressions with positive
  integer, arbitrary nonzero integer, and arbitrary nonzero rational gap lengths.
* `avoidSet_not_infArithProg_irrational_pos`, `avoidSet_not_infArithProg_irrational`: avoidance of
  infinite arithmetic progressions with positive and arbitrary irrational gap lengths via Weyl
  equidistribution modulo one.
* `not_containsInfArithProg_avoidSet`, `not_containsPosGapArithProg_avoidSet`: full and
  positive-gap progression avoidance for `avoidSet N`.
* `exists_avoidSet_mainResult`, `exists_avoidSet_posGap_mainResult`,
  `exists_avoidSet_mainResult_witness`: existence of measurable subsets of $\mathbb{R}$
  intersecting every unit interval $[m, m + 1]$ ($m \in \mathbb{Z}$) in measure $1 - 1 / N$ while
  avoiding all nonzero-gap (respectively positive-gap) infinite arithmetic progressions, together
  with a non-degenerate witness at $N = 2$.

## Source correspondence

* `main.tex`:
  * Introduction (, lines 83–89): `exists_avoidSet_mainResult`,
    `exists_avoidSet_posGap_mainResult`, `exists_avoidSet_mainResult_witness`.
  * Section 2.2 (lines 170–192): `avoidSet_not_infArithProg_int_pos`,
    `avoidSet_not_infArithProg_int`, `avoidSet_not_infArithProg_rat`.
  * Section 2.3 (lines 194–264): `avoidSet_not_infArithProg_irrational_pos`,
    `avoidSet_not_infArithProg_irrational`, `not_containsInfArithProg_avoidSet`,
    `not_containsPosGapArithProg_avoidSet`.
-/

public section

namespace Papers.arxiv_2205_04786

open MeasureTheory

/-! ### Private auxiliary lemmas -/

private lemma le_blockEnd (N k : ℕ) : k ≤ blockEnd N k :=
  (blockEnd_strictMono N).id_le k

private lemma lt_pow_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : k < (N + 1) ^ k :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) k)

private lemma blockIndex_natAbs_floor_of_Ico {N k : ℕ} {y : ℝ}
    (hlo : (blockEnd N k : ℝ) ≤ y) (hhi : y < (blockEnd N (k + 1) : ℝ)) :
    blockIndex N ⌊y⌋.natAbs = k := by
  have hy0 : (0 : ℝ) ≤ y := le_trans (Nat.cast_nonneg _) hlo
  have hfl_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hfl_lo : (blockEnd N k : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hlo)
  have hfl_hi : ⌊y⌋ < (blockEnd N (k + 1) : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
  have hnat_eq : (⌊y⌋.natAbs : ℤ) = ⌊y⌋ := Int.natAbs_of_nonneg hfl_nonneg
  exact blockIndex_eq_of_le_lt (by omega) (by omega)

private lemma blockIndex_natAbs_floor_of_neg_Ico {N k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hlo : -(blockEnd N (k + 1) : ℝ) + 1 ≤ y) (hhi : y < -(blockEnd N k : ℝ) + 1) :
    blockIndex N ⌊y⌋.natAbs = k := by
  have hB1_pos : 1 ≤ blockEnd N k := le_trans hk (le_blockEnd N k)
  have hfl_lo : -(blockEnd N (k + 1) : ℤ) + 1 ≤ ⌊y⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hlo)
  have hfl_hi : ⌊y⌋ < -(blockEnd N k : ℤ) + 1 :=
    Int.floor_lt.mpr (by exact_mod_cast hhi)
  have hfl_nonpos : ⌊y⌋ ≤ 0 := by omega
  have hnat_eq : (⌊y⌋.natAbs : ℤ) = -⌊y⌋ := Int.ofNat_natAbs_of_nonpos hfl_nonpos
  exact blockIndex_eq_of_le_lt (by omega) (by omega)

private lemma floor_one_sub_of_not_int {z : ℝ} (hz : ∀ m : ℤ, z ≠ (m : ℝ)) :
    ⌊1 - z⌋ = -⌊z⌋ := by
  rw [Int.floor_eq_iff]
  have hlt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (hz ⌊z⌋).symm
  have hgt : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
  push_cast
  constructor <;> linarith

private lemma fract_one_sub_of_not_int {z : ℝ} (hz : ∀ m : ℤ, z ≠ (m : ℝ)) :
    Int.fract (1 - z) = 1 - Int.fract z := by
  rw [Int.fract, Int.fract, floor_one_sub_of_not_int hz]
  push_cast
  ring

private lemma claim1_prop_lt {N : ℕ} (hN : 1 ≤ N) {x₀ δ β : ℝ} (hδ : 0 < δ)
    (hx₀ : ((2 * (N : ℝ) + 1) / (N : ℝ)) * δ < x₀)
    (hβ : ((N : ℝ) + 1) * x₀ < β) :
    (⌈(β / ((N : ℝ) + 1) - x₀) / δ⌉₊ : ℝ) / (⌈(β - x₀) / δ⌉₊ : ℝ) <
      1 / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hx₀_pos : 0 < x₀ := lt_trans (by positivity) hx₀
  have hβ_gt : x₀ < β := by nlinarith
  have hM1_ge : (β - x₀) / δ ≤ (⌈(β - x₀) / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hM1_pos : (0 : ℝ) < (⌈(β - x₀) / δ⌉₊ : ℝ) :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hβ_gt) hδ) hM1_ge
  have harg0_nonneg : 0 ≤ (β / ((N : ℝ) + 1) - x₀) / δ := by
    apply div_nonneg _ hδ.le
    rw [sub_nonneg, le_div_iff₀ hN1pos]
    linarith
  have hM0_lt : (⌈(β / ((N : ℝ) + 1) - x₀) / δ⌉₊ : ℝ) <
      (β / ((N : ℝ) + 1) - x₀) / δ + 1 :=
    Nat.ceil_lt_add_one harg0_nonneg
  have hNx₀ : (2 * (N : ℝ) + 1) * δ < (N : ℝ) * x₀ := by
    have hmul := (div_lt_iff₀ hNpos).mp (by
      calc (2 * (N : ℝ) + 1) / (N : ℝ) = (((2 * (N : ℝ) + 1) / (N : ℝ)) * δ) / δ := by
            field_simp [hδ.ne']
        _ < x₀ / δ := div_lt_div_of_pos_right hx₀ hδ)
    have hmul' := mul_lt_mul_of_pos_right hmul hδ
    have hsimp : x₀ / δ * (N : ℝ) * δ = (N : ℝ) * x₀ := by field_simp [hδ.ne']
    linarith
  have hprod_lt : ((N : ℝ) + 1) * (⌈(β / ((N : ℝ) + 1) - x₀) / δ⌉₊ : ℝ) <
      (⌈(β - x₀) / δ⌉₊ : ℝ) := by
    have h1 : ((N : ℝ) + 1) * (⌈(β / ((N : ℝ) + 1) - x₀) / δ⌉₊ : ℝ) <
        ((N : ℝ) + 1) * ((β / ((N : ℝ) + 1) - x₀) / δ + 1) :=
      mul_lt_mul_of_pos_left hM0_lt hN1pos
    have h2 : ((N : ℝ) + 1) * ((β / ((N : ℝ) + 1) - x₀) / δ + 1) =
        (β - x₀) / δ - ((N : ℝ) * x₀ - ((N : ℝ) + 1) * δ) / δ := by
      field_simp [hN1pos.ne', hδ.ne']
      ring
    have h3 : 0 < ((N : ℝ) * x₀ - ((N : ℝ) + 1) * δ) / δ :=
      div_pos (by nlinarith) hδ
    linarith
  rw [div_lt_div_iff₀ hM1_pos hN1pos]
  linarith

private lemma false_of_tendsto_density_avoid_blocks {N : ℕ} (hN : 1 ≤ N)
    {y₀ δ : ℝ} (hδ : 0 < δ) (hy₀ : ((2 * (N : ℝ) + 1) / (N : ℝ)) * δ < y₀)
    {P : ℕ → Prop} [DecidablePred P]
    (hlim : Filter.Tendsto
      (fun M : ℕ ↦ (((Finset.Icc 1 M).filter P).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (1 / (N : ℝ))))
    (havoid : ∀ k : ℕ, 1 ≤ k → (k - 1) % N = 0 → ∀ n : ℕ, 1 ≤ n →
      (blockEnd N (k - 1) : ℝ) ≤ (n : ℝ) * δ + (y₀ - δ) →
      (n : ℝ) * δ + (y₀ - δ) < (blockEnd N k : ℝ) → ¬ P n) :
    False := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / (2 * ((N : ℝ) * ((N : ℝ) + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hlim ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (((N : ℝ) + 1) * y₀) (y₀ + (L : ℝ) * δ))
  set k : ℕ := m * N + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 (m * N)
  have hkmod : (k - 1) % N = 0 := by simp [k]
  have hmk : (m : ℝ) < (blockEnd N k : ℝ) := by
    have hm_lt_k : m < k := by
      have : m * 1 ≤ m * N := Nat.mul_le_mul_left m hN
      omega
    exact_mod_cast lt_of_lt_of_le hm_lt_k (le_blockEnd N k)
  set β : ℝ := (blockEnd N k : ℝ)
  have hβ_y₀ : ((N : ℝ) + 1) * y₀ < β :=
    lt_trans (lt_of_le_of_lt (le_max_left _ _) hm) hmk
  have hβ_L : y₀ + (L : ℝ) * δ < β :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hm) hmk
  set M₁ : ℕ := ⌈(β - y₀) / δ⌉₊
  set M₀ : ℕ := ⌈(β / ((N : ℝ) + 1) - y₀) / δ⌉₊
  have hLM1 : L ≤ M₁ := by
    have hLlt : (L : ℝ) < (β - y₀) / δ := (lt_div_iff₀ hδ).mpr (by linarith)
    exact le_of_lt (Nat.lt_ceil.mpr hLlt)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by
    have hy₀_pos : 0 < y₀ := lt_trans (by positivity) hy₀
    have hβ_gt : y₀ < β := by nlinarith
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr hβ_gt) hδ) (Nat.le_ceil _)
  have hdist := hL M₁ hLM1
  rw [Real.dist_eq] at hdist
  have hlower : 1 / (N : ℝ) - ε < (((Finset.Icc 1 M₁).filter P).card : ℝ) / (M₁ : ℝ) := by
    linarith [(abs_lt.mp hdist).1]
  have hsub_filter : (Finset.Icc 1 M₁).filter P ⊆ Finset.Icc 1 M₀ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    refine ⟨hn.1.1, ?_⟩
    by_contra hnot
    have hM0_le : M₀ ≤ n - 1 := by omega
    have hn_sub_lt : n - 1 < M₁ := by omega
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn.1.1, Nat.cast_one]
    have hval_eq : (n : ℝ) * δ + (y₀ - δ) = y₀ + ((n - 1 : ℕ) : ℝ) * δ := by
      rw [hcast_sub]; ring
    have hhi : (n : ℝ) * δ + (y₀ - δ) < (blockEnd N k : ℝ) := by
      rw [hval_eq]
      have hlt : ((n - 1 : ℕ) : ℝ) < (β - y₀) / δ := Nat.lt_ceil.mp hn_sub_lt
      linarith [(lt_div_iff₀ hδ).mp hlt]
    have hge_div : β / ((N : ℝ) + 1) ≤ (n : ℝ) * δ + (y₀ - δ) := by
      rw [hval_eq]
      have hnotlt : ¬ ((n - 1 : ℕ) : ℝ) < (β / ((N : ℝ) + 1) - y₀) / δ := by
        intro hlt
        exact not_lt_of_ge hM0_le (Nat.lt_ceil.mpr hlt)
      have hge := not_lt.mp hnotlt
      linarith [(div_le_iff₀ hδ).mp hge]
    have hlo : (blockEnd N (k - 1) : ℝ) ≤ (n : ℝ) * δ + (y₀ - δ) :=
      le_trans (blockEnd_prev_lt_div N hk1).le hge_div
    exact havoid k hk1 hkmod n hn.1.1 hlo hhi hn.2
  have hcard_le : (((Finset.Icc 1 M₁).filter P).card : ℝ) ≤ (M₀ : ℝ) := by
    have hle : ((Finset.Icc 1 M₁).filter P).card ≤ (Finset.Icc 1 M₀).card :=
      Finset.card_le_card hsub_filter
    have hcard_Icc : (Finset.Icc 1 M₀).card = M₀ := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast hcard_Icc ▸ hle
  have hupper : (((Finset.Icc 1 M₁).filter P).card : ℝ) / (M₁ : ℝ) < 1 / ((N : ℝ) + 1) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hcard_le hM1_pos.le)
      (claim1_prop_lt hN hδ hy₀ hβ_y₀)
  have hgap : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) - ε := by
    have hdiff : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      field_simp [hNpos.ne', hN1pos.ne']
      ring
    have hε_lt : ε < 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      dsimp only [ε]
      have hpos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
      rw [div_lt_div_iff₀ (by positivity) hpos]
      linarith
    linarith
  linarith

/-! ### Avoiding arithmetic progressions with rational gap length -/

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with strictly positive
natural-number gap length. -/
theorem avoidSet_not_infArithProg_int_pos {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {d : ℕ} (hd : 0 < d) :
    ¬ infArithProg x (d : ℝ) ⊆ avoidSet N := by
  intro hsub
  have hmem : ∀ n : ℕ, x + (n : ℝ) * (d : ℝ) ∈ avoidSet N := fun n ↦ by
    simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
  obtain ⟨j, hj, hxj⟩ :=
    exists_subintervalQ_mem hN ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max x (d : ℝ))
  set k : ℕ := m * N + j
  have hmk : m ≤ k := by
    have : m * 1 ≤ m * N := Nat.mul_le_mul_left m hN
    omega
  have hkmod : k % N = j := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  have hx_lt : x < (blockEnd N k : ℝ) := by
    have hm_le : (m : ℝ) ≤ (blockEnd N k : ℝ) :=
      Nat.cast_le.mpr (le_trans hmk (le_blockEnd N k))
    linarith [le_max_left x (d : ℝ)]
  have hd_lt : (d : ℝ) < (blockEnd N (k + 1) : ℝ) - (blockEnd N k : ℝ) := by
    have hdm : d < m := by
      exact_mod_cast lt_of_le_of_lt (le_max_right x (d : ℝ)) hm
    have hdk : d < (N + 1) ^ k := lt_trans (lt_of_lt_of_le hdm hmk) (lt_pow_succ hN k)
    have hcast : (blockEnd N (k + 1) : ℝ) = (blockEnd N k : ℝ) + ((N + 1) ^ k : ℝ) := by
      exact_mod_cast blockEnd_succ N k
    have hdk' : (d : ℝ) < ((N + 1) ^ k : ℝ) := by exact_mod_cast hdk
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hex : ∃ n : ℕ, (blockEnd N k : ℝ) ≤ x + (n : ℝ) * (d : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (((blockEnd N k : ℝ) - x) / (d : ℝ))
    exact ⟨n, by linarith [(div_lt_iff₀ hd_pos).mp hn]⟩
  classical
  let n := Nat.find hex
  have hn_ge : (blockEnd N k : ℝ) ≤ x + (n : ℝ) * (d : ℝ) := Nat.find_spec hex
  have hn_ne : n ≠ 0 := by
    intro h0
    have : (blockEnd N k : ℝ) ≤ x := by simpa [n, h0] using hn_ge
    linarith
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hn'_lt : x + (n' : ℝ) * (d : ℝ) < (blockEnd N k : ℝ) := by
    have hmin : ¬ (blockEnd N k : ℝ) ≤ x + (n' : ℝ) * (d : ℝ) :=
      Nat.find_min hex (by change n' < n; rw [hn']; exact Nat.lt_succ_self n')
    exact lt_of_not_ge hmin
  have hn_lt : x + (n : ℝ) * (d : ℝ) < (blockEnd N (k + 1) : ℝ) := by
    rw [hn', Nat.cast_succ]
    linarith
  set y : ℝ := x + (n : ℝ) * (d : ℝ)
  have hbi : blockIndex N ⌊y⌋.natAbs = k :=
    blockIndex_natAbs_floor_of_Ico hn_ge hn_lt
  have hfract : Int.fract y = Int.fract x := by
    have hy_eq : y = x + (((n * d : ℕ) : ℤ) : ℝ) := by
      dsimp only [y]
      push_cast
      ring
    rw [hy_eq, Int.fract_add_intCast]
  have hnotmem := mem_avoidSet_iff_fract.mp (hmem n)
  rw [hbi, hkmod, hfract] at hnotmem
  exact hnotmem hxj

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with nonzero integer gap
length (positive or negative). -/
theorem avoidSet_not_infArithProg_int {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {d : ℤ} (hd : d ≠ 0) :
    ¬ infArithProg x (d : ℝ) ⊆ avoidSet N := by
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · intro hsub
    have hmem : ∀ n : ℕ, x + (n : ℝ) * (d : ℝ) ∈ avoidSet N := fun n ↦ by
      simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
    obtain ⟨j, hj, hxj⟩ :=
      exists_subintervalQ_mem hN ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    set a : ℕ := d.natAbs
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hd
    have hd_eq : (d : ℝ) = -(a : ℝ) := by
      have : (a : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd_neg.le
      exact_mod_cast (show d = -(a : ℤ) by omega)
    obtain ⟨m, hm⟩ := exists_nat_gt (max (max (1 - x) (a : ℝ)) 1)
    set k : ℕ := m * N + j
    have hmk : m ≤ k := by
      have : m * 1 ≤ m * N := Nat.mul_le_mul_left m hN
      omega
    have hk1 : 1 ≤ k := by
      have hm1 : 1 < m := by
        exact_mod_cast lt_of_le_of_lt (le_max_right _ 1) hm
      omega
    have hkmod : k % N = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    have hx_gt : -(blockEnd N k : ℝ) + 1 < x := by
      have hm_le : (m : ℝ) ≤ (blockEnd N k : ℝ) :=
        Nat.cast_le.mpr (le_trans hmk (le_blockEnd N k))
      have h1x : 1 - x < (m : ℝ) :=
        lt_of_le_of_lt ((le_max_left (1 - x) (a : ℝ)).trans (le_max_left _ 1)) hm
      linarith
    have ha_lt : (a : ℝ) < (blockEnd N (k + 1) : ℝ) - (blockEnd N k : ℝ) := by
      have ham : a < m := by
        exact_mod_cast
          lt_of_le_of_lt ((le_max_right (1 - x) (a : ℝ)).trans (le_max_left _ 1)) hm
      have hak : a < (N + 1) ^ k := lt_trans (lt_of_lt_of_le ham hmk) (lt_pow_succ hN k)
      have hcast : (blockEnd N (k + 1) : ℝ) = (blockEnd N k : ℝ) + ((N + 1) ^ k : ℝ) := by
        exact_mod_cast blockEnd_succ N k
      have hak' : (a : ℝ) < ((N + 1) ^ k : ℝ) := by exact_mod_cast hak
      linarith
    have ha_pos' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have hex : ∃ n : ℕ, x - (n : ℝ) * (a : ℝ) < -(blockEnd N k : ℝ) + 1 := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((x + (blockEnd N k : ℝ) - 1) / (a : ℝ))
      exact ⟨n, by linarith [(div_lt_iff₀ ha_pos').mp hn]⟩
    classical
    let n := Nat.find hex
    have hn_lt : x - (n : ℝ) * (a : ℝ) < -(blockEnd N k : ℝ) + 1 := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      have : x < -(blockEnd N k : ℝ) + 1 := by simpa [n, h0] using hn_lt
      linarith
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hn'_ge : -(blockEnd N k : ℝ) + 1 ≤ x - (n' : ℝ) * (a : ℝ) := by
      have hmin : ¬ x - (n' : ℝ) * (a : ℝ) < -(blockEnd N k : ℝ) + 1 :=
        Nat.find_min hex (by change n' < n; rw [hn']; exact Nat.lt_succ_self n')
      exact le_of_not_gt hmin
    have hn_ge : -(blockEnd N (k + 1) : ℝ) + 1 ≤ x - (n : ℝ) * (a : ℝ) := by
      rw [hn', Nat.cast_succ]
      linarith
    set y : ℝ := x + (n : ℝ) * (d : ℝ)
    have hy_eq : y = x - (n : ℝ) * (a : ℝ) := by
      dsimp only [y]
      rw [hd_eq]
      ring
    have hbi : blockIndex N ⌊y⌋.natAbs = k :=
      blockIndex_natAbs_floor_of_neg_Ico hk1 (hy_eq ▸ hn_ge) (hy_eq ▸ hn_lt)
    have hfract : Int.fract y = Int.fract x := by
      have hy_int : y = x + (((n : ℤ) * d : ℤ) : ℝ) := by
        dsimp only [y]
        push_cast
        ring
      rw [hy_int, Int.fract_add_intCast]
    have hnotmem := mem_avoidSet_iff_fract.mp (hmem n)
    rw [hbi, hkmod, hfract] at hnotmem
    exact hnotmem hxj
  · have hpos : 0 < d.toNat := by omega
    have hcast : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hd_pos.le
    rw [← hcast]
    exact avoidSet_not_infArithProg_int_pos hN x hpos

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with nonzero rational gap
length. -/
theorem avoidSet_not_infArithProg_rat {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {q : ℚ} (hq : q ≠ 0) :
    ¬ infArithProg x (q : ℝ) ⊆ avoidSet N := by
  intro hsub
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp [hden_ne]
  have hsub_int : infArithProg x (q.num : ℝ) ⊆ avoidSet N := by
    rw [infArithProg_subset_iff]
    intro n
    have hterm := infArithProg_subset_iff.mp hsub (n * q.den)
    have heq : x + (n : ℝ) • (q.num : ℝ) = x + ((n * q.den : ℕ) : ℝ) • (q : ℝ) := by
      simp only [smul_eq_mul, Nat.cast_mul]
      linear_combination (n : ℝ) * hmul.symm
    rwa [heq]
  exact avoidSet_not_infArithProg_int hN x hnum_ne hsub_int

/-! ### Avoiding arithmetic progressions with irrational gap length -/

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with strictly positive
irrational gap length. -/
theorem avoidSet_not_infArithProg_irrational_pos {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_irr : Irrational Δ) :
    ¬ infArithProg x Δ ⊆ avoidSet N := by
  intro hsub
  have hmem : ∀ n : ℕ, x + (n : ℝ) * Δ ∈ avoidSet N := fun n ↦ by
    simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((((2 * (N : ℝ) + 1) / (N : ℝ)) * Δ - x) / Δ)
  set x₀ : ℝ := x + (m₀ : ℝ) * Δ
  have hx₀ : ((2 * (N : ℝ) + 1) / (N : ℝ)) * Δ < x₀ := by
    dsimp only [x₀]
    linarith [(div_lt_iff₀ hΔ_pos).mp hm₀]
  set s : ℕ → ℝ := fun n ↦ (n : ℝ) * Δ + (x₀ - Δ)
  have hs_mem : ∀ n : ℕ, 1 ≤ n → s n ∈ avoidSet N := fun n hn ↦ by
    have heq : s n = x + ((m₀ + (n - 1) : ℕ) : ℝ) * Δ := by
      dsimp only [s, x₀]
      rw [Nat.cast_add, Nat.cast_sub hn]
      push_cast
      ring
    rw [heq]
    exact hmem (m₀ + (n - 1))
  have heqdist : Real.IsEquidistributedModOne s :=
    (Real.isEquidistributedModOne_nat_mul_add_iff Δ (x₀ - Δ)).mpr hΔ_irr
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ (((Finset.Icc 1 M).filter fun n ↦
        0 ≤ Int.fract (s n) ∧ Int.fract (s n) < 1 / (N : ℝ)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (1 / (N : ℝ))) := by
    have h1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
    simpa only [sub_zero] using
      (Real.isEquidistributedModOne_iff_Ico s).mp heqdist 0 (1 / (N : ℝ)) le_rfl (by positivity) h1
  refine false_of_tendsto_density_avoid_blocks hN hΔ_pos hx₀ hlim ?_
  intro k hk1 hkmod n hn hlo hhi hP
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hbi : blockIndex N ⌊s n⌋.natAbs = k - 1 :=
    blockIndex_natAbs_floor_of_Ico hlo (hk_eq.symm ▸ hhi)
  have hnotmem := mem_avoidSet_iff_fract.mp (hs_mem n hn)
  rw [hbi, hkmod] at hnotmem
  apply hnotmem
  rw [mem_subintervalQ_iff]
  simpa only [Nat.cast_zero, zero_div, zero_add] using hP

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with irrational gap
length (positive or negative). -/
theorem avoidSet_not_infArithProg_irrational {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {Δ : ℝ}
    (hΔ_irr : Irrational Δ) :
    ¬ infArithProg x Δ ⊆ avoidSet N := by
  rcases lt_or_gt_of_ne hΔ_irr.ne_zero with hΔ_neg | hΔ_pos
  · intro hsub
    have hmem : ∀ n : ℕ, x + (n : ℝ) * Δ ∈ avoidSet N := fun n ↦ by
      simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
    set δ : ℝ := -Δ
    have hδ_pos : 0 < δ := neg_pos.mpr hΔ_neg
    have hδ_irr : Irrational δ := hΔ_irr.neg
    have hex_no_int : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℤ, x + (n : ℝ) * Δ ≠ (m : ℝ) := by
      by_cases h : ∃ n₁ : ℕ, ∃ m₁ : ℤ, x + (n₁ : ℝ) * Δ = (m₁ : ℝ)
      · rcases h with ⟨n₁, m₁, hn₁⟩
        refine ⟨n₁ + 1, fun n hn m hm ↦ ?_⟩
        have hdiff_pos : 0 < n - n₁ := by omega
        have hdiff_ne : ((n - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdiff_pos.ne'
        have hrat : ((((m - m₁ : ℤ) : ℚ) / ((n - n₁ : ℕ) : ℚ) : ℚ) : ℝ) = Δ := by
          push_cast
          rw [div_eq_iff hdiff_ne]
          have hsub_cast : ((n - n₁ : ℕ) : ℝ) = (n : ℝ) - (n₁ : ℝ) :=
            Nat.cast_sub (by omega)
          rw [hsub_cast]
          linarith
        exact hΔ_irr.ne_rat (((m - m₁ : ℤ) : ℚ) / ((n - n₁ : ℕ) : ℚ)) hrat.symm
      · push Not at h
        exact ⟨0, fun n _ m ↦ h n m⟩
    obtain ⟨n₀, hn₀⟩ := hex_no_int
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((((2 * (N : ℝ) + 1) / (N : ℝ)) * δ - (1 - x)) / δ)
    set m₀ : ℕ := max n₀ m₁
    set x₀ : ℝ := x + (m₀ : ℝ) * Δ
    set y₀ : ℝ := 1 - x₀
    have hy₀ : ((2 * (N : ℝ) + 1) / (N : ℝ)) * δ < y₀ := by
      have hm1_le : (m₁ : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr (le_max_right n₀ m₁)
      have hmul := (div_lt_iff₀ hδ_pos).mp hm₁
      have hy₀_eq : y₀ = (1 - x) + (m₀ : ℝ) * δ := by
        dsimp only [y₀, x₀, δ]
        ring
      rw [hy₀_eq]
      nlinarith
    set t : ℕ → ℝ := fun n ↦ (n : ℝ) * δ + (y₀ - δ)
    have heqdist : Real.IsEquidistributedModOne t :=
      (Real.isEquidistributedModOne_nat_mul_add_iff δ (y₀ - δ)).mpr hδ_irr
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlim : Filter.Tendsto
        (fun M : ℕ ↦ (((Finset.Icc 1 M).filter fun n ↦
          1 - 1 / (N : ℝ) < Int.fract (t n) ∧ Int.fract (t n) < 1).card : ℝ) / (M : ℝ))
        Filter.atTop (nhds (1 / (N : ℝ))) := by
      have h0le : 0 ≤ 1 - 1 / (N : ℝ) := by
        have h1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
        linarith
      have hlt1 : 1 - 1 / (N : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        linarith
      have hsub_eq : 1 - (1 - 1 / (N : ℝ)) = 1 / (N : ℝ) := by ring
      simpa only [hsub_eq] using
        (Real.isEquidistributedModOne_iff_Ioo t).mp heqdist (1 - 1 / (N : ℝ)) 1 h0le hlt1 le_rfl
    refine false_of_tendsto_density_avoid_blocks hN hδ_pos hy₀ hlim ?_
    intro k hk1 hkmod n hn hlo hhi hP
    set z : ℝ := x + ((m₀ + (n - 1) : ℕ) : ℝ) * Δ
    have hz_mem : z ∈ avoidSet N := hmem (m₀ + (n - 1))
    have hz_not_int : ∀ m : ℤ, z ≠ (m : ℝ) :=
      hn₀ (m₀ + (n - 1)) (le_trans (le_max_left n₀ m₁) (Nat.le_add_right m₀ (n - 1)))
    have ht_eq : t n = 1 - z := by
      dsimp only [t, y₀, x₀, z, δ]
      rw [Nat.cast_add, Nat.cast_sub hn]
      push_cast
      ring
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hbi_t : blockIndex N ⌊t n⌋.natAbs = k - 1 :=
      blockIndex_natAbs_floor_of_Ico hlo (hk_eq.symm ▸ hhi)
    have hfl_eq : ⌊z⌋.natAbs = ⌊t n⌋.natAbs := by
      rw [ht_eq, floor_one_sub_of_not_int hz_not_int, Int.natAbs_neg]
    have hnotmem := mem_avoidSet_iff_fract.mp hz_mem
    rw [hfl_eq, hbi_t, hkmod] at hnotmem
    apply hnotmem
    rw [mem_subintervalQ_iff]
    have hfract_t : Int.fract (t n) = 1 - Int.fract z := by
      rw [ht_eq, fract_one_sub_of_not_int hz_not_int]
    rw [hfract_t] at hP
    simp only [Nat.cast_zero, zero_div, zero_add]
    exact ⟨Int.fract_nonneg z, by linarith [hP.1]⟩
  · exact avoidSet_not_infArithProg_irrational_pos hN x hΔ_pos hΔ_irr

/-! ### Main existence theorem -/

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with nonzero gap
length. -/
theorem not_containsInfArithProg_avoidSet {N : ℕ} (hN : 1 ≤ N) :
    ¬ ContainsInfArithProg (avoidSet N) := by
  intro hAP
  rcases (containsInfArithProg_def (avoidSet N)).mp hAP with ⟨x, -, Δ, hΔ, hsub⟩
  by_cases hΔ_irr : Irrational Δ
  · exact avoidSet_not_infArithProg_irrational hN x hΔ_irr hsub
  · obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hΔ_irr
    exact avoidSet_not_infArithProg_rat hN x (Rat.cast_ne_zero.mp hΔ) hsub

/-- For `1 ≤ N`, `avoidSet N` contains no infinite arithmetic progression with strictly positive
gap length. -/
theorem not_containsPosGapArithProg_avoidSet {N : ℕ} (hN : 1 ≤ N) :
    ¬ ContainsPosGapArithProg (avoidSet N) :=
  fun h ↦ not_containsInfArithProg_avoidSet hN h.containsInfArithProg

/-- For every natural number `N ≥ 1`, there exists a Lebesgue measurable subset `S` of `ℝ`
intersecting every closed integer unit interval `[m, m + 1]` in measure `1 - 1 / N` that contains
no infinite arithmetic progression with nonzero gap length. -/
theorem exists_avoidSet_mainResult {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      (∀ m : ℤ, volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) =
        ENNReal.ofReal (1 - 1 / (N : ℝ))) ∧
      ¬ ContainsInfArithProg S :=
  ⟨avoidSet N, measurableSet_avoidSet N, volume_avoidSet_inter_Icc hN,
    not_containsInfArithProg_avoidSet hN⟩

/-- For every natural number `N ≥ 1`, there exists a Lebesgue measurable subset `S` of `ℝ`
intersecting every closed integer unit interval `[m, m + 1]` in measure `1 - 1 / N` that contains
no infinite arithmetic progression with strictly positive gap length. -/
theorem exists_avoidSet_posGap_mainResult {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      (∀ m : ℤ, volume (S ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) =
        ENNReal.ofReal (1 - 1 / (N : ℝ))) ∧
      ¬ ContainsPosGapArithProg S :=
  ⟨avoidSet N, measurableSet_avoidSet N, volume_avoidSet_inter_Icc hN,
    not_containsPosGapArithProg_avoidSet hN⟩

/-- Non-degenerate witness for `exists_avoidSet_mainResult` at `N = 2`. -/
theorem exists_avoidSet_mainResult_witness :
    (1 / 2 : ℝ) ∈ avoidSet 2 ∧ MeasurableSet (avoidSet 2) ∧
      (∀ m : ℤ, volume (avoidSet 2 ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) =
        ENNReal.ofReal (1 - 1 / (2 : ℝ))) ∧
      ¬ ContainsInfArithProg (avoidSet 2) :=
  ⟨avoidSet_nondegenerate_witness.1, measurableSet_avoidSet 2,
    volume_avoidSet_inter_Icc (by decide : 1 ≤ 2),
    not_containsInfArithProg_avoidSet (by decide : 1 ≤ 2)⟩

end Papers.arxiv_2205_04786
