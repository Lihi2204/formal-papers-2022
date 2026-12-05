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

public import Papers.arxiv_2207_01824.AbacusSequence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Adjacent-Row Replacements on Rightmost Abaci (Lemma 4.7)

This module formalizes Lemma 4.7 (`\label{lemma:replacing_rows}`) and Figure 4.3
(`\label{fig:abaci_replacements}`) of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824v2`),
together with the general adjacent-pair replacement bound used in Theorem 4.8:

## Main declarations

- `Papers.«arxiv-2207.01824».card_ofRowMult_lt_replace_gaps` (**Lemma 4.7(a)**): for `1 ≤ i < p - 1`
  and `u < v` with `u * (i + 1) ≤ v * i`, replacing `u` consecutive rows of `i + 1` gaps by `v`
  rows of `i` gaps (`m i ↦ m i + v`, `m (i + 1) ↦ m (i + 1) - u`) strictly increases partition
  size.
- `Papers.«arxiv-2207.01824».card_ofRowMult_lt_replace_gaps_pred`: boundary case `i = p - 1` of
  Lemma 4.7(a) (`m (p - 1) ↦ m (p - 1) + v`).
- `Papers.«arxiv-2207.01824».card_ofRowMult_lt_replace_beads` (**Lemma 4.7(b)**): for
  `1 ≤ i < p - 1` and `u < v` with `u * (i + 1) ≤ v * i`, replacing `u` consecutive rows of
  `i + 1` beads (`p - i - 1` gaps) by `v` rows of `i` beads (`p - i` gaps),
  `m (p - i - 1) ↦ m (p - i - 1) - u` and `m (p - i) ↦ m (p - i) + v`, strictly increases partition
  size.
- `Papers.«arxiv-2207.01824».card_ofRowMult_lt_replace_beads_pred`: boundary case `i = p - 1` of
  Lemma 4.7(b) (`m 1 ↦ m 1 + v`).
- `Papers.«arxiv-2207.01824».fig_abaci_replacements_seven`: concrete verification of **Figure 4.3**
  at `p = 7`, `i = 2`, `u = 3`, `v = 5` (size `72 < 150` in both parts).
- `Papers.«arxiv-2207.01824».card_ofRowMult_lt_of_segment_replace`: general size comparison when
  replacing a closed-segment pair `(x, y)` at `(i, i + 1)` satisfying `x * i + y * (i + 1) ≡ 0`
  mod `p` by a strictly longer pair `(x', y')` (`x + y < x' + y'`).

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 4.3, `\label{lemma:replacing_rows}`, `\label{item:replacing_gaps}`:
  `card_ofRowMult_lt_replace_gaps`, `card_ofRowMult_lt_replace_gaps_pred`.
- Section 4.3, `\label{lemma:replacing_rows}`, `\label{item:replacing_beads}`:
  `card_ofRowMult_lt_replace_beads`, `card_ofRowMult_lt_replace_beads_pred`.
- Section 4.3, `\label{fig:abaci_replacements}`: `fig_abaci_replacements_seven`.
- Section 4.3, `\label{thm:largest_partition}` (adjacent-pair step comparison):
  `card_ofRowMult_lt_of_segment_replace`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

private theorem two_mul_sum_Ico_succ_int {p i : ℕ} (hip2 : i + 1 < p) :
    2 * ∑ j ∈ Finset.Ico (i + 1) p, (j : ℤ) =
      ((p : ℤ) - 1 - (i : ℤ)) * ((p : ℤ) + (i : ℤ)) := by
  have hnat : 2 * ∑ j ∈ Finset.Ico (i + 1) p, j = (p - 1 - i) * (p + i) := by
    have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (p - (i + 1)) (i + 1)
    simp only [zero_add] at h1
    have hpi : p - (i + 1) + (i + 1) = p := by omega
    rw [hpi, Nat.Ico_zero_eq_range] at h1
    rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htri := Finset.sum_range_id_mul_two (p - (i + 1))
    zify at htri ⊢
    rw [Nat.cast_sub (by omega : 1 ≤ p - (i + 1))] at htri
    rw [Nat.cast_sub (by omega : i ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
    rw [Nat.cast_sub (by omega : i + 1 ≤ p)] at htri ⊢
    push_cast at htri ⊢
    linarith
  have hcast : ((2 * ∑ j ∈ Finset.Ico (i + 1) p, j : ℕ) : ℤ) =
      (((p - 1 - i) * (p + i) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (by omega : i ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)] at hcast
  push_cast at hcast
  exact hcast

private theorem delta_adjacent_pair_two_mul_card {p i : ℕ} (hi1 : 1 ≤ i) (hip2 : i + 1 < p)
    (m m' : ℕ → ℕ) (Δx Δy : ℤ)
    (hm'_i : (m' i : ℤ) = (m i : ℤ) + Δx)
    (hm'_i1 : (m' (i + 1) : ℤ) = (m (i + 1) : ℤ) + Δy)
    (hm'_other : ∀ j, j ≠ i → j ≠ i + 1 → m' j = m j) :
    let ΔL : ℤ := Δx + Δy
    let r : ℤ := (p : ℤ) - 1 - (i : ℤ)
    let b := beadMultOfRowMult m
    2 * ((ofRowMult p m').1 : ℤ) - 2 * ((ofRowMult p m).1 : ℤ) =
      2 * (((i : ℤ) + 1) * ΔL - Δx) * ∑ j ∈ Finset.Ico (i + 1) p, ((b j : ℤ) - (b i : ℤ)) +
      2 * (Δx + r * ΔL) * ∑ j ∈ Finset.Ico 1 i, ((b i : ℤ) - (b j : ℤ)) +
      2 * (Δx + r * ΔL) * (b i : ℤ) +
      (((p : ℤ) - 1) * Δx ^ 2 - 2 * r * Δx * ΔL + r * ((i : ℤ) + 1) * ΔL ^ 2 +
        ((i : ℤ) - r) * Δx + r * ((i : ℤ) + 1) * ΔL) := by
  intro ΔL r b
  have hp1 : 1 ≤ p := by omega
  set b' := beadMultOfRowMult m'
  have hb'_eq : ∀ j ∈ Finset.Ico 1 p,
      (b' j : ℤ) = (b j : ℤ) + (if j = i then Δx else 0) + (if i < j then ΔL else 0) := by
    have hall : ∀ j, j < p →
        (b' j : ℤ) = (b j : ℤ) + (if j = i then Δx else 0) + (if i < j then ΔL else 0) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [b, b', show (0 : ℕ) ≠ i by omega]
      | succ j ih =>
        intro hjp
        have h1 : (b' (j + 1) : ℤ) = (b' j : ℤ) + (m' (j + 1) : ℤ) := by
          exact_mod_cast beadMultOfRowMult_succ m' j
        have h0 : (b (j + 1) : ℤ) = (b j : ℤ) + (m (j + 1) : ℤ) := by
          exact_mod_cast beadMultOfRowMult_succ m j
        rw [h1, h0, ih (by omega)]
        by_cases hj1 : j + 1 = i
        · have hne_j : j ≠ i := by omega
          have hnot1 : ¬ (i < j) := by omega
          have hm_step : (m' (j + 1) : ℤ) = (m (j + 1) : ℤ) + Δx := by rwa [hj1]
          rw [hm_step]; simp [hj1, hne_j, hnot1]
          ring
        · by_cases hj2 : j + 1 = i + 1
          · have hjeq : j = i := by omega
            have hm_step : (m' (j + 1) : ℤ) = (m (j + 1) : ℤ) + Δy := by rwa [hj2]
            rw [hm_step]; simp [hjeq]
            dsimp only [ΔL]; ring
          · have hne_j : j ≠ i := by omega
            rw [hm'_other (j + 1) hj1 hj2]
            by_cases hij : i < j
            · have hij2 : i < j + 1 := by omega
              simp [hj1, hne_j, hij, hij2]
              ring
            · have hij2 : ¬ (i < j + 1) := by omega
              simp [hj1, hne_j, hij, hij2]
    exact fun j hj ↦ hall j (Finset.mem_Ico.mp hj).2
  have hi_mem : i ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hi1, by omega⟩
  have hset_gt : {j ∈ Finset.Ico 1 p | i < j} = Finset.Ico (i + 1) p := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  have hcard_gt : ((Finset.Ico (i + 1) p).card : ℤ) = r := by
    rw [Nat.card_Ico, Nat.cast_sub hip2.le]
    push_cast
    simp only [r]
    ring
  have hsum_b' : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) =
      (∑ j ∈ Finset.Ico 1 p, (b j : ℤ)) + Δx + r * ΔL := by
    rw [Finset.sum_congr rfl hb'_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [hi_mem, ↓reduceIte]
    have hite : ∑ j ∈ Finset.Ico 1 p, (if i < j then ΔL else 0) =
        ∑ _ ∈ Finset.Ico (i + 1) p, ΔL := by
      rw [← Finset.sum_filter, hset_gt]
    rw [hite, Finset.sum_const, nsmul_eq_mul, hcard_gt]
  have hsum_sq : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) ^ 2 =
      (∑ j ∈ Finset.Ico 1 p, (b j : ℤ) ^ 2) + (2 * Δx * (b i : ℤ) + Δx ^ 2) +
        (2 * ΔL * ∑ j ∈ Finset.Ico (i + 1) p, (b j : ℤ)) + r * ΔL ^ 2 := by
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        (b' j : ℤ) ^ 2 = (b j : ℤ) ^ 2 +
          (if j = i then 2 * Δx * (b i : ℤ) + Δx ^ 2 else 0) +
          (if i < j then 2 * ΔL * (b j : ℤ) + ΔL ^ 2 else 0) := by
      intro j hj
      rw [hb'_eq j hj]
      split_ifs <;> subst_vars <;> first | omega | ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [hi_mem, ↓reduceIte]
    have hite : ∑ j ∈ Finset.Ico 1 p, (if i < j then 2 * ΔL * (b j : ℤ) + ΔL ^ 2 else 0) =
        ∑ j ∈ Finset.Ico (i + 1) p, (2 * ΔL * (b j : ℤ) + ΔL ^ 2) := by
      rw [← Finset.sum_filter, hset_gt]
    rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_gt]
    ring
  have hsum_lin : 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b' j : ℤ) =
      2 * (∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b j : ℤ)) +
        2 * (i : ℤ) * Δx + ΔL * r * ((p : ℤ) + (i : ℤ)) := by
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        (j : ℤ) * (b' j : ℤ) = (j : ℤ) * (b j : ℤ) +
          (if j = i then (i : ℤ) * Δx else 0) +
          (if i < j then (j : ℤ) * ΔL else 0) := by
      intro j hj
      rw [hb'_eq j hj]
      split_ifs <;> subst_vars <;> first | omega | ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [hi_mem, ↓reduceIte]
    have hite : ∑ j ∈ Finset.Ico 1 p, (if i < j then (j : ℤ) * ΔL else 0) =
        ∑ j ∈ Finset.Ico (i + 1) p, (j : ℤ) * ΔL := by
      rw [← Finset.sum_filter, hset_gt]
    rw [hite, ← Finset.sum_mul, mul_add, mul_add,
      show 2 * ((∑ j ∈ Finset.Ico (i + 1) p, (j : ℤ)) * ΔL) =
        (2 * ∑ j ∈ Finset.Ico (i + 1) p, (j : ℤ)) * ΔL by ring,
      two_mul_sum_Ico_succ_int hip2]
    ring
  have hsplit_L : ∑ j ∈ Finset.Ico 1 p, (b j : ℤ) =
      (∑ j ∈ Finset.Ico 1 i, (b j : ℤ)) + (b i : ℤ) +
        ∑ j ∈ Finset.Ico (i + 1) p, (b j : ℤ) := by
    have h1 := Finset.sum_Ico_consecutive (fun j ↦ (b j : ℤ)) hi1 (by omega : i ≤ p)
    have h2 := Finset.sum_Ico_consecutive (fun j ↦ (b j : ℤ)) (by omega : i ≤ i + 1) hip2.le
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h2
    linarith
  have hsum_bi_lo : ∑ j ∈ Finset.Ico 1 i, ((b i : ℤ) - (b j : ℤ)) =
      ((i : ℤ) - 1) * (b i : ℤ) - ∑ j ∈ Finset.Ico 1 i, (b j : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hi1]
    push_cast
    ring
  have hsum_bi_hi : ∑ j ∈ Finset.Ico (i + 1) p, ((b j : ℤ) - (b i : ℤ)) =
      (∑ j ∈ Finset.Ico (i + 1) p, (b j : ℤ)) - r * (b i : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_gt]
  rw [ofRowMult_def, ofRowMult_def, two_mul_card_ofBeadMult_int hp1 b',
    two_mul_card_ofBeadMult_int hp1 b, hsum_b', hsum_sq, hsum_lin, hsplit_L, hsum_bi_lo,
    hsum_bi_hi]
  have hp_eq : (p : ℤ) = (i : ℤ) + 1 + r := by simp only [r]; ring
  rw [hp_eq]
  ring

private theorem card_ofRowMult_lt_of_adjacent_delta {p i : ℕ} (hi1 : 1 ≤ i) (hip2 : i + 1 < p)
    (m m' : ℕ → ℕ) (Δx Δy : ℤ)
    (hm'_i : (m' i : ℤ) = (m i : ℤ) + Δx)
    (hm'_i1 : (m' (i + 1) : ℤ) = (m (i + 1) : ℤ) + Δy)
    (hm'_other : ∀ j, j ≠ i → j ≠ i + 1 → m' j = m j)
    (hc1 : 0 ≤ ((i : ℤ) + 1) * (Δx + Δy) - Δx)
    (hc2 : 0 ≤ Δx + ((p : ℤ) - 1 - (i : ℤ)) * (Δx + Δy))
    (hrem : 0 < ((p : ℤ) - 1) * Δx ^ 2 - 2 * ((p : ℤ) - 1 - (i : ℤ)) * Δx * (Δx + Δy) +
      ((p : ℤ) - 1 - (i : ℤ)) * ((i : ℤ) + 1) * (Δx + Δy) ^ 2 +
      ((i : ℤ) - ((p : ℤ) - 1 - (i : ℤ))) * Δx +
      ((p : ℤ) - 1 - (i : ℤ)) * ((i : ℤ) + 1) * (Δx + Δy)) :
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  have hdelta := delta_adjacent_pair_two_mul_card hi1 hip2 m m' Δx Δy hm'_i hm'_i1 hm'_other
  dsimp only at hdelta
  have hmono := monotone_beadMultOfRowMult m
  have hsum_hi : (0 : ℤ) ≤ ∑ j ∈ Finset.Ico (i + 1) p, ((beadMultOfRowMult m j : ℤ) -
      (beadMultOfRowMult m i : ℤ)) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hle : beadMultOfRowMult m i ≤ beadMultOfRowMult m j :=
      hmono (by have := (Finset.mem_Ico.mp hj).1; omega)
    have : (beadMultOfRowMult m i : ℤ) ≤ (beadMultOfRowMult m j : ℤ) := by exact_mod_cast hle
    linarith
  have hsum_lo : (0 : ℤ) ≤ ∑ j ∈ Finset.Ico 1 i, ((beadMultOfRowMult m i : ℤ) -
      (beadMultOfRowMult m j : ℤ)) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hle : beadMultOfRowMult m j ≤ beadMultOfRowMult m i :=
      hmono (Finset.mem_Ico.mp hj).2.le
    have : (beadMultOfRowMult m j : ℤ) ≤ (beadMultOfRowMult m i : ℤ) := by exact_mod_cast hle
    linarith
  have ht1 : 0 ≤ 2 * (((i : ℤ) + 1) * (Δx + Δy) - Δx) *
      ∑ j ∈ Finset.Ico (i + 1) p, ((beadMultOfRowMult m j : ℤ) - (beadMultOfRowMult m i : ℤ)) :=
    mul_nonneg (by linarith) hsum_hi
  have ht2 : 0 ≤ 2 * (Δx + ((p : ℤ) - 1 - (i : ℤ)) * (Δx + Δy)) *
      ∑ j ∈ Finset.Ico 1 i, ((beadMultOfRowMult m i : ℤ) - (beadMultOfRowMult m j : ℤ)) :=
    mul_nonneg (by linarith) hsum_lo
  have ht3 : 0 ≤ 2 * (Δx + ((p : ℤ) - 1 - (i : ℤ)) * (Δx + Δy)) *
      (beadMultOfRowMult m i : ℤ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  generalize hN : (ofRowMult p m).1 = N at hdelta ⊢
  generalize hN' : (ofRowMult p m').1 = N' at hdelta ⊢
  have hpos : (0 : ℤ) < 2 * (N' : ℤ) - 2 * (N : ℤ) := by linarith
  omega

/-- **Lemma 4.7(a)**: On a rightmost $p$-abacus (`1 ≤ i < p - 1`, `u < v`, `u * (i + 1) ≤ v * i`,
and `u ≤ m (i + 1)`), replacing `u` consecutive rows of `i + 1` gaps by `v` rows of `i` gaps
(`m i ↦ m i + v`, `m (i + 1) ↦ m (i + 1) - u`) strictly increases partition size. -/
theorem card_ofRowMult_lt_replace_gaps {p i u v : ℕ} (hi1 : 1 ≤ i) (hip2 : i + 1 < p)
    (huv : u < v) (hcond : u * (i + 1) ≤ v * i) (m : ℕ → ℕ) (hmi1 : u ≤ m (i + 1)) :
    let m' := fun j ↦ if j = i then m i + v else if j = i + 1 then m (i + 1) - u else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'
  have hcond_z : (0 : ℤ) ≤ (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
    have : (u : ℤ) * ((i : ℤ) + 1) ≤ (v : ℤ) * (i : ℤ) := by exact_mod_cast hcond
    linarith
  refine card_ofRowMult_lt_of_adjacent_delta hi1 hip2 m m' (v : ℤ) (-(u : ℤ)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [m', ↓reduceIte, Nat.cast_add]
  · simp only [m', show i + 1 ≠ i by omega, ↓reduceIte, Nat.cast_sub hmi1]; ring
  · intro j hj1 hj2; simp only [m', hj1, hj2, ↓reduceIte]
  · have heq : ((i : ℤ) + 1) * ((v : ℤ) + -(u : ℤ)) - (v : ℤ) =
        (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by ring
    linarith
  · have hr1 : (1 : ℤ) ≤ (p : ℤ) - 1 - (i : ℤ) := by omega
    have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
    have hΔL1 : (1 : ℤ) ≤ (v : ℤ) + -(u : ℤ) := by omega
    nlinarith
  · let r : ℤ := (p : ℤ) - 1 - (i : ℤ)
    have hr_nn : 0 ≤ r := by dsimp only [r]; omega
    have hi_pos : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
    have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
    have hlead : (0 : ℤ) < (i : ℤ) * (v : ℤ) * ((v : ℤ) + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hsq1 : 0 ≤ r * (u : ℤ) ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
    have hsq2 : 0 ≤ (i : ℤ) * r * ((v : ℤ) - (u : ℤ)) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hr_nn) (sq_nonneg _)
    have hlin : 0 ≤ r * ((v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1)) :=
      mul_nonneg hr_nn hcond_z
    have hid : ((p : ℤ) - 1) * (v : ℤ) ^ 2 -
        2 * ((p : ℤ) - 1 - (i : ℤ)) * (v : ℤ) * ((v : ℤ) + -(u : ℤ)) +
        ((p : ℤ) - 1 - (i : ℤ)) * ((i : ℤ) + 1) * ((v : ℤ) + -(u : ℤ)) ^ 2 +
        ((i : ℤ) - ((p : ℤ) - 1 - (i : ℤ))) * (v : ℤ) +
        ((p : ℤ) - 1 - (i : ℤ)) * ((i : ℤ) + 1) * ((v : ℤ) + -(u : ℤ)) =
        (i : ℤ) * (v : ℤ) * ((v : ℤ) + 1) + r * (u : ℤ) ^ 2 +
          (i : ℤ) * r * ((v : ℤ) - (u : ℤ)) ^ 2 +
          r * ((v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1)) := by
      have hp_eq : (p : ℤ) = (i : ℤ) + 1 + r := by dsimp only [r]; ring
      have hr_eq : (p : ℤ) - 1 - (i : ℤ) = r := rfl
      rw [hr_eq, hp_eq]
      ring
    linarith

/-- **Lemma 4.7(a) (`i = p - 1` boundary case)**: Adding `v` rows of `p - 1` gaps
(`m (p - 1) ↦ m (p - 1) + v`, where `u < v`) strictly increases partition size. -/
theorem card_ofRowMult_lt_replace_gaps_pred {p u v : ℕ} (hp : 2 ≤ p) (huv : u < v)
    (m : ℕ → ℕ) :
    let m' := fun j ↦ if j = p - 1 then m (p - 1) + v else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'
  refine card_ofRowMult_lt_of_le_of_lt hp m m' (fun j _ ↦ ?_) (k := p - 1)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ?_
  · dsimp only [m']
    split_ifs with h
    · subst h; omega
    · exact le_rfl
  · simp only [m', ↓reduceIte]
    omega

/-- **Lemma 4.7(b)**: On a rightmost $p$-abacus (`1 ≤ i < p - 1`, `u < v`, `u * (i + 1) ≤ v * i`,
and `u ≤ m (p - i - 1)`), replacing `u` consecutive rows of `i + 1` beads (`p - i - 1` gaps) by
`v` rows of `i` beads (`p - i` gaps), `m (p - i - 1) ↦ m (p - i - 1) - u` and
`m (p - i) ↦ m (p - i) + v`, strictly increases partition size. -/
theorem card_ofRowMult_lt_replace_beads {p i u v : ℕ} (hi1 : 1 ≤ i) (hip2 : i + 1 < p)
    (huv : u < v) (hcond : u * (i + 1) ≤ v * i) (m : ℕ → ℕ) (hmi : u ≤ m (p - i - 1)) :
    let m' := fun j ↦
      if j = p - i - 1 then m (p - i - 1) - u else if j = p - i then m (p - i) + v else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'
  have hk1 : 1 ≤ p - i - 1 := by omega
  have hkp2 : p - i - 1 + 1 < p := by omega
  have hk1_eq : p - i - 1 + 1 = p - i := by omega
  have hcond_z : (0 : ℤ) ≤ (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
    have : (u : ℤ) * ((i : ℤ) + 1) ≤ (v : ℤ) * (i : ℤ) := by exact_mod_cast hcond
    linarith
  have hk_cast : ((p - i - 1 : ℕ) : ℤ) = (p : ℤ) - (i : ℤ) - 1 := by omega
  refine card_ofRowMult_lt_of_adjacent_delta hk1 hkp2 m m' (-(u : ℤ)) (v : ℤ) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [m', ↓reduceIte, Nat.cast_sub hmi]; ring
  · rw [hk1_eq]
    simp only [m', show p - i ≠ p - i - 1 by omega, ↓reduceIte, Nat.cast_add]
  · intro j hj1 hj2
    simp only [m', hj1, show j ≠ p - i by omega, ↓reduceIte]
  · have hk_pos : (1 : ℤ) ≤ ((p - i - 1 : ℕ) : ℤ) := by exact_mod_cast hk1
    have hΔL1 : (1 : ℤ) ≤ (v : ℤ) - (u : ℤ) := by omega
    have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
    have heq : (((p - i - 1 : ℕ) : ℤ) + 1) * (-(u : ℤ) + (v : ℤ)) - -(u : ℤ) =
        ((p - i - 1 : ℕ) : ℤ) * ((v : ℤ) - (u : ℤ)) + (v : ℤ) := by ring
    nlinarith
  · have heq : -(u : ℤ) + ((p : ℤ) - 1 - ((p - i - 1 : ℕ) : ℤ)) * (-(u : ℤ) + (v : ℤ)) =
        (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
      rw [hk_cast]; ring
    linarith
  · let k : ℤ := ((p - i - 1 : ℕ) : ℤ)
    have hk_nn : 0 ≤ k := by dsimp only [k]; omega
    have hi_pos : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
    have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
    have hlead : (0 : ℤ) < (i : ℤ) * (v : ℤ) * ((v : ℤ) + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hsq1 : 0 ≤ k * (u : ℤ) ^ 2 := mul_nonneg hk_nn (sq_nonneg _)
    have hsq2 : 0 ≤ (i : ℤ) * k * ((v : ℤ) - (u : ℤ)) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hk_nn) (sq_nonneg _)
    have hlin : 0 ≤ k * ((v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1)) :=
      mul_nonneg hk_nn hcond_z
    have hid : ((p : ℤ) - 1) * (-(u : ℤ)) ^ 2 -
        2 * ((p : ℤ) - 1 - ((p - i - 1 : ℕ) : ℤ)) * (-(u : ℤ)) * (-(u : ℤ) + (v : ℤ)) +
        ((p : ℤ) - 1 - ((p - i - 1 : ℕ) : ℤ)) * (((p - i - 1 : ℕ) : ℤ) + 1) *
          (-(u : ℤ) + (v : ℤ)) ^ 2 +
        (((p - i - 1 : ℕ) : ℤ) - ((p : ℤ) - 1 - ((p - i - 1 : ℕ) : ℤ))) * (-(u : ℤ)) +
        ((p : ℤ) - 1 - ((p - i - 1 : ℕ) : ℤ)) * (((p - i - 1 : ℕ) : ℤ) + 1) *
          (-(u : ℤ) + (v : ℤ)) =
        (i : ℤ) * (v : ℤ) * ((v : ℤ) + 1) + k * (u : ℤ) ^ 2 +
          (i : ℤ) * k * ((v : ℤ) - (u : ℤ)) ^ 2 +
          k * ((v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1)) := by
      have hp_eq : (p : ℤ) = k + 1 + (i : ℤ) := by dsimp only [k]; omega
      have hk_eq : ((p - i - 1 : ℕ) : ℤ) = k := rfl
      rw [hk_eq, hp_eq]
      ring
    linarith

/-- **Lemma 4.7(b) (`i = p - 1` boundary case)**: Adding `v` rows of `p - 1` beads (`1` gap)
(`m 1 ↦ m 1 + v`, where `u < v`) strictly increases partition size. -/
theorem card_ofRowMult_lt_replace_beads_pred {p u v : ℕ} (hp : 2 ≤ p) (huv : u < v)
    (m : ℕ → ℕ) :
    let m' := fun j ↦ if j = 1 then m 1 + v else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'
  refine card_ofRowMult_lt_of_le_of_lt hp m m' (fun j _ ↦ ?_) (k := 1)
    (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) ?_
  · dsimp only [m']
    split_ifs with h
    · subst h; omega
    · exact le_rfl
  · simp only [m', ↓reduceIte]
    omega

/-- **Figure 4.3 verification**: At $p = 7$, $i = 2$, $u = 3$, $v = 5$:
(a) replacing $3$ rows of $3$ gaps by $5$ rows of $2$ gaps increases the partition size from
$72$ to $150$;
(b) replacing $3$ rows of $3$ beads ($4$ gaps) by $5$ rows of $2$ beads ($5$ gaps) also
increases the partition size from $72$ to $150$. -/
theorem fig_abaci_replacements_seven :
    let mA : ℕ → ℕ := fun j ↦ if j = 3 then 3 else 0
    let mA' : ℕ → ℕ := fun j ↦ if j = 2 then 5 else 0
    let mB : ℕ → ℕ := fun j ↦ if j = 4 then 3 else 0
    let mB' : ℕ → ℕ := fun j ↦ if j = 5 then 5 else 0
    ((ofRowMult 7 mA).1 = 72 ∧ (ofRowMult 7 mA').1 = 150 ∧
        (ofRowMult 7 mA).1 < (ofRowMult 7 mA').1) ∧
      ((ofRowMult 7 mB).1 = 72 ∧ (ofRowMult 7 mB').1 = 150 ∧
        (ofRowMult 7 mB).1 < (ofRowMult 7 mB').1) := by
  intro mA mA' mB mB'
  have eval_card : ∀ (m : ℕ → ℕ) (s1 s2 s3 : ℤ) (N : ℕ),
      ∑ j ∈ Finset.Ico (1 : ℕ) 7, ((beadMultOfRowMult m j : ℕ) : ℤ) = s1 →
      ∑ j ∈ Finset.Ico (1 : ℕ) 7, ((beadMultOfRowMult m j : ℕ) : ℤ) ^ 2 = s2 →
      ∑ j ∈ Finset.Ico (1 : ℕ) 7, (j : ℤ) * ((beadMultOfRowMult m j : ℕ) : ℤ) = s3 →
      2 * (N : ℤ) = s1 * (1 - s1 - 7) + 7 * s2 + 2 * s3 →
      (ofRowMult 7 m).1 = N := by
    intro m s1 s2 s3 N hs1 hs2 hs3 hN
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 7) (beadMultOfRowMult m)
    rw [hs1, hs2, hs3, ← ofRowMult_def] at h2
    simp only [Nat.cast_ofNat] at h2
    have hz : ((ofRowMult 7 m).1 : ℤ) = (N : ℤ) := by linarith
    exact_mod_cast hz
  have hA : (ofRowMult 7 mA).1 = 72 :=
    eval_card mA 12 36 54 72 (by decide) (by decide) (by decide) (by omega)
  have hA' : (ofRowMult 7 mA').1 = 150 :=
    eval_card mA' 25 125 100 150 (by decide) (by decide) (by decide) (by omega)
  have hB : (ofRowMult 7 mB).1 = 72 :=
    eval_card mB 9 27 45 72 (by decide) (by decide) (by decide) (by omega)
  have hB' : (ofRowMult 7 mB').1 = 150 :=
    eval_card mB' 10 50 55 150 (by decide) (by decide) (by decide) (by omega)
  exact ⟨⟨hA, hA', by omega⟩, ⟨hB, hB', by omega⟩⟩

/-- General adjacent-pair comparison for Theorem 4.8: for `1 ≤ i ≤ p - 2`, if `(x, y)` and
`(x', y')` lie in `{0, ..., p - 1}^2`, satisfy `p ∣ (x * i + y * (i + 1))` and
`p ∣ (x' * i + y' * (i + 1))` (expressed in $\mathbb{Z}$), and `x + y < x' + y'`, then
replacing `(x, y)` by `(x', y')` at `(i, i + 1)` strictly increases `(ofRowMult p m).1`. -/
theorem card_ofRowMult_lt_of_segment_replace {p i x y x' y' : ℕ} (hi1 : 1 ≤ i) (hip2 : i + 1 < p)
    (hx : x < p) (hy : y < p) (hx' : x' < p) (hy' : y' < p)
    (hdvd : ((p : ℤ) ∣ (x : ℤ) * (i : ℤ) + (y : ℤ) * ((i : ℤ) + 1)))
    (hdvd' : ((p : ℤ) ∣ (x' : ℤ) * (i : ℤ) + (y' : ℤ) * ((i : ℤ) + 1)))
    (hlen : x + y < x' + y')
    (m : ℕ → ℕ) (hmi : x ≤ m i) (hmi1 : y ≤ m (i + 1)) :
    let m' := fun j ↦
      if j = i then m i - x + x' else if j = i + 1 then m (i + 1) - y + y' else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'
  have hp2 : 2 ≤ p := by omega
  by_cases hle : x ≤ x' ∧ y ≤ y'
  · have hle_all : ∀ k ∈ Finset.Ico 1 p, m k ≤ m' k := by
      intro k _
      dsimp only [m']
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · exact le_rfl
    rcases lt_or_eq_of_le hle.1 with hlt_x | _
    · refine card_ofRowMult_lt_of_le_of_lt hp2 m m' hle_all (k := i)
        (Finset.mem_Ico.mpr ⟨hi1, by omega⟩) ?_
      simp only [m', ↓reduceIte]
      omega
    · refine card_ofRowMult_lt_of_le_of_lt hp2 m m' hle_all (k := i + 1)
        (Finset.mem_Ico.mpr ⟨by omega, hip2⟩) ?_
      simp only [m', show i + 1 ≠ i by omega, ↓reduceIte]
      omega
  · rcases not_and_or.mp hle with hgt_x | hgt_y
    · have hxx' : x' < x := by omega
      have hyy' : y < y' := by omega
      set u : ℕ := x - x'
      set v : ℕ := y' - y
      set j : ℕ := p - 1 - i
      have hj1 : 1 ≤ j := by dsimp only [j]; omega
      have hjp2 : j + 1 < p := by dsimp only [j]; omega
      have huvp : 0 < u ∧ u < v ∧ v < p :=
        ⟨by omega, by omega, Nat.lt_of_le_of_lt (Nat.sub_le y' y) hy'⟩
      have hu_lt : u < p := Nat.lt_of_le_of_lt (Nat.sub_le x x') hx
      have hdvd_diff : (p : ℤ) ∣ (v : ℤ) * (j : ℤ) - (u : ℤ) * ((j : ℤ) + 1) := by
        have hj_eq : (j : ℤ) = (p : ℤ) - 1 - (i : ℤ) := by
          dsimp only [j]
          rw [Nat.cast_sub (by omega : i ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
          push_cast; ring
        have heq : (v : ℤ) * (j : ℤ) - (u : ℤ) * ((j : ℤ) + 1) =
            (p : ℤ) * ((v : ℤ) - (u : ℤ)) -
              (((x' : ℤ) * (i : ℤ) + (y' : ℤ) * ((i : ℤ) + 1)) -
                ((x : ℤ) * (i : ℤ) + (y : ℤ) * ((i : ℤ) + 1))) := by
          rw [hj_eq]
          dsimp only [u, v]
          rw [Nat.cast_sub hxx'.le, Nat.cast_sub hyy'.le]
          ring
        rw [heq]
        exact dvd_sub (dvd_mul_right _ _) (dvd_sub hdvd' hdvd)
      obtain ⟨q, hq⟩ := hdvd_diff
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hgt_neg_p : -(p : ℤ) < (v : ℤ) * (j : ℤ) - (u : ℤ) * ((j : ℤ) + 1) := by
        have huv_lt : u < v := huvp.2.1
        have h1 : (1 : ℤ) ≤ (v : ℤ) - (u : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
        have h3 : (1 : ℤ) ≤ ((v : ℤ) - (u : ℤ)) * (j : ℤ) := by nlinarith
        have h4 : (v : ℤ) * (j : ℤ) - (u : ℤ) * ((j : ℤ) + 1) =
            ((v : ℤ) - (u : ℤ)) * (j : ℤ) - (u : ℤ) := by ring
        have h5 : (u : ℤ) < (p : ℤ) := by exact_mod_cast hu_lt
        linarith
      have hq_nonneg : 0 ≤ q := by
        by_contra hneg
        have hle1 : q ≤ -1 := by omega
        have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
        linarith
      have hcond : u * (j + 1) ≤ v * j := by
        have hz : (0 : ℤ) ≤ (v : ℤ) * (j : ℤ) - (u : ℤ) * ((j : ℤ) + 1) := by
          rw [hq]; exact mul_nonneg hp_pos.le hq_nonneg
        have : (u : ℤ) * ((j : ℤ) + 1) ≤ (v : ℤ) * (j : ℤ) := by linarith
        exact_mod_cast this
      have hpk1 : p - j - 1 = i := by dsimp only [j]; omega
      have hpk2 : p - j = i + 1 := by dsimp only [j]; omega
      have hmi' : u ≤ m (p - j - 1) := by rw [hpk1]; dsimp only [u]; omega
      have hmain := card_ofRowMult_lt_replace_beads hj1 hjp2 huvp.2.1 hcond m hmi'
      have hm'_eq : m' = (fun k ↦
          if k = p - j - 1 then m (p - j - 1) - u else
            if k = p - j then m (p - j) + v else m k) := by
        ext k
        simp only [m']
        rw [hpk1, hpk2]
        split_ifs <;> dsimp only [u, v] <;> omega
      rwa [hm'_eq]
    · have hyy' : y' < y := by omega
      have hxx' : x < x' := by omega
      set u : ℕ := y - y'
      set v : ℕ := x' - x
      have huvp : 0 < u ∧ u < v ∧ v < p :=
        ⟨by omega, by omega, Nat.lt_of_le_of_lt (Nat.sub_le x' x) hx'⟩
      have hu_lt : u < p := Nat.lt_of_le_of_lt (Nat.sub_le y y') hy
      have hdvd_diff : (p : ℤ) ∣ (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
        have hsub := dvd_sub hdvd' hdvd
        have heq : ((x' : ℤ) * (i : ℤ) + (y' : ℤ) * ((i : ℤ) + 1)) -
            ((x : ℤ) * (i : ℤ) + (y : ℤ) * ((i : ℤ) + 1)) =
            (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
          dsimp only [u, v]
          rw [Nat.cast_sub hxx'.le, Nat.cast_sub hyy'.le]
          ring
        rwa [heq] at hsub
      obtain ⟨q, hq⟩ := hdvd_diff
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hgt_neg_p : -(p : ℤ) < (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
        have huv_lt : u < v := huvp.2.1
        have h1 : (1 : ℤ) ≤ (v : ℤ) - (u : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
        have h3 : (1 : ℤ) ≤ ((v : ℤ) - (u : ℤ)) * (i : ℤ) := by nlinarith
        have h4 : (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) =
            ((v : ℤ) - (u : ℤ)) * (i : ℤ) - (u : ℤ) := by ring
        have h5 : (u : ℤ) < (p : ℤ) := by exact_mod_cast hu_lt
        linarith
      have hq_nonneg : 0 ≤ q := by
        by_contra hneg
        have hle1 : q ≤ -1 := by omega
        have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
        linarith
      have hcond : u * (i + 1) ≤ v * i := by
        have hz : (0 : ℤ) ≤ (v : ℤ) * (i : ℤ) - (u : ℤ) * ((i : ℤ) + 1) := by
          rw [hq]; exact mul_nonneg hp_pos.le hq_nonneg
        have : (u : ℤ) * ((i : ℤ) + 1) ≤ (v : ℤ) * (i : ℤ) := by linarith
        exact_mod_cast this
      have hmi1' : u ≤ m (i + 1) := by dsimp only [u]; omega
      have hmain := card_ofRowMult_lt_replace_gaps hi1 hip2 huvp.2.1 hcond m hmi1'
      have hm'_eq : m' =
          (fun k ↦ if k = i then m i + v else if k = i + 1 then m (i + 1) - u else m k) := by
        ext k
        simp only [m']
        split_ifs <;> dsimp only [u, v] <;> omega
      rwa [hm'_eq]

end Papers.arxiv_2207_01824
