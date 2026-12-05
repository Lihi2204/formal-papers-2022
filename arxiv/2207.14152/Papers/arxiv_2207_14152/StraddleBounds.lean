module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.SplitOptimality

import Mathlib.Topology.Order.IntermediateValue

/-!
# Straddle Upper Bounds, Convexity Tail Elimination, and Integer Root Certificates

This module provides constructive upper bounds via explicit straddling cut vectors, discrete
convexity tail-elimination theorems for decoupled split bounds, and fast integer-cleared decidable
certificates for bounding, refuting, and locating real roots of `straddleQuad p D c = 0`.

## Main declarations

- `mkStraddleCuts`, `two_mul_minPartitionCost_le_straddleUpperBound`,
  `two_mul_minRightFixedPartitionCost_le_straddleUpperBound`: explicit candidate partitions and
  upper bounds via `straddleUpperBound`.
- `evenStraddleTail_elim`, `oddStraddleTail_elim`: discrete strict convexity tail elimination on
  $[0, N)$.
- `quadCoeffAInt`, `quadCoeffBInt`, `quadCoeffCInt`, `quadPolyInt`, `remGtInt`, `remLtInt`,
  `checkStraddleEntry`, `checkRootBracket`, `checkNoRealRoot`, `straddleQuad_cert_sound`,
  `exists_straddleRoot_of_bracket`, `no_straddleQuad_root_of_cert`,
  `linearRem_lt_of_interval`: integer-cleared certificates and soundness theorems.

## Source correspondence

- `07.28.2022.Overlap_mixed_distribution.tex` (`arXiv:2207.14152`):
  - Technical bounds and certificates supporting Section 4 (`\label{rem90}` and Subsection 4.1
    computations for `n = 9, 50, 1001`).

## Formalization Notes

None in this module.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Candidate Straddling Partitions for Explicit Upper Bounds -/

/-- Explicit $N$-partition of $[0, 3/4]$ with $p$ uniform cells on $[0, u]$, straddling cell
$[u, v]$, and $D$-uniform cells on $[v, 3/4]$ ($D = 2q$ even, $D = 2q + 1$ odd). -/
@[expose] noncomputable def mkStraddleCuts (N p D : ℕ) (u v : ℝ) : Fin (N + 1) → ℝ := fun i ↦
  if i.1 ≤ p then (if p = 0 then 0 else (i.1 : ℝ) * u / (p : ℝ))
  else if D = 0 then 3 / 4 else v + 2 * ((i.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ)

/-- Upper bound `2 * minPartitionCost 0 (3 / 4) N ≤ straddleUpperBound p (2*q) u v c₀` from an
explicit straddling cut vector ($p < N$, $q = N - 1 - p$). -/
theorem two_mul_minPartitionCost_le_straddleUpperBound {N p : ℕ} (hp : p < N) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v)
    (hp0 : p = 0 → u = 0) (hq0 : N - 1 - p = 0 → v = 3 / 4) (c₀ : ℝ) :
    2 * minPartitionCost 0 (3 / 4) N ≤ straddleUpperBound p (2 * (N - 1 - p)) u v c₀ := by
  let q := N - 1 - p
  let D := 2 * q
  let y := mkStraddleCuts N p D u v
  have hy_cuts : IsPartitionCuts 0 (3 / 4) N y := by
    refine ⟨?_, ?_, fun i j hij ↦ ?_⟩
    · by_cases hp0' : p = 0 <;> simp [y, mkStraddleCuts, hp0']
    · have hnp : ¬ N ≤ p := by omega
      simp only [y, mkStraddleCuts, Fin.val_last, hnp, ↓reduceIte]
      by_cases hD0 : D = 0
      · simp [hD0]
      · simp only [hD0, ↓reduceIte]
        have hDq : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
        have heq : ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) / 2 := by
          have : 2 * (N - (p + 1)) = D := by dsimp only [D, q]; omega
          have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
          linarith
        rw [heq]; field_simp [hDq]; ring
    · by_cases hi : i.1 ≤ p <;> by_cases hj : j.1 ≤ p
      · by_cases hp0' : p = 0
        · have hi0 : i.1 = 0 := by omega
          have hj0 : j.1 = 0 := by omega
          simp [y, mkStraddleCuts, hi0, hj0, hp0']
        · simp only [y, mkStraddleCuts, hi, hj, hp0', ↓reduceIte]
          have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
          gcongr
      · have hle_u : y i ≤ u := by
          by_cases hp0' : p = 0
          · have hi0 : i.1 = 0 := by omega
            simpa [y, mkStraddleCuts, hi0, hp0'] using hu0
          · simp only [y, mkStraddleCuts, hi, hp0', ↓reduceIte]
            have hip : (i.1 : ℝ) ≤ p := Nat.cast_le.mpr hi
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
            rw [div_le_iff₀ hp_pos]; nlinarith [hu0]
        have hge_v : v ≤ y j := by
          by_cases hD0 : D = 0
          · simp [y, mkStraddleCuts, hj, hD0, hv34]
          · simp only [y, mkStraddleCuts, hj, hD0, ↓reduceIte]
            have hnn : 0 ≤ 2 * ((j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
              have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34; positivity
            linarith
        exact hle_u.trans (huv.le.trans hge_v)
      · omega
      · by_cases hD0 : D = 0
        · simp [y, mkStraddleCuts, hi, hj, hD0]
        · simp only [y, mkStraddleCuts, hi, hj, hD0, ↓reduceIte]
          have hle : ((i.1 - (p + 1) : ℕ) : ℝ) ≤ ((j.1 - (p + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le_sub_right hij _)
          have hnn : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          gcongr
  have hcost : partitionCost N y = straddleHalfCost p D u v := by
    rw [split_cost_at_p p hp y, straddleHalfCost_def]
    have hL : partitionCost p (fun i ↦ y ⟨i.1, by omega⟩) =
        if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2) := by
      by_cases hp0' : p = 0
      · subst hp0'; simp [partitionCost_def]
      · simp only [hp0', ↓reduceIte]
        rw [partitionCost_def]
        have hterm : ∀ i : Fin p,
            halfIntervalVariance (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) =
              u ^ 3 / (24 * (p : ℝ) ^ 3) := fun i ↦ by
          have hi1 : i.1 ≤ p := by omega
          have hi2 : i.1 + 1 ≤ p := i.2
          simp only [y, mkStraddleCuts, hi1, hi2, hp0', ↓reduceIte]
          have h0 : 0 ≤ (i.1 : ℝ) * u / (p : ℝ) := by positivity
          have h12 : ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) ≤ 1 / 2 := by
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
            have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr hi2
            rw [div_le_iff₀ hp_pos]; nlinarith [hu0, hu]
          have hle_step : (i.1 : ℝ) * u / (p : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) := by
            have : (i.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
            gcongr
          rw [halfIntervalVariance_of_le_half h0 hle_step h12]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
          push_cast; field_simp [hp_ne]; ring
        have hsum_eq : (∑ j : Fin p,
              halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
            ∑ _ : Fin p, u ^ 3 / (24 * (p : ℝ) ^ 3) := Finset.sum_congr rfl fun j _ ↦ hterm j
        rw [show (∑ j : Fin p,
              halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
            ∑ _ : Fin p, u ^ 3 / (24 * (p : ℝ) ^ 3) from hsum_eq,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
        field_simp [hp_ne]
    have hM : halfIntervalVariance (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) =
        halfIntervalVariance u v := by
      have h1 : y ⟨p, by omega⟩ = u := by
        by_cases hp0' : p = 0
        · subst hp0'; simp [y, mkStraddleCuts, hp0 rfl]
        · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
          simp [y, mkStraddleCuts, hp0', mul_div_cancel_left₀ _ hp_ne]
      have h2 : y ⟨p + 1, by omega⟩ = v := by
        have hnp : ¬ p + 1 ≤ p := by omega
        simp only [y, mkStraddleCuts, hnp, ↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero,
          zero_mul, zero_div, add_zero]
        split_ifs with hD0
        · exact (hq0 (by omega)).symm
        · rfl
      rw [h1, h2]
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) =
        if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      by_cases hD0 : D = 0
      · have hq0' : N - (p + 1) = 0 := by omega
        simp [hD0, hq0', partitionCost_def]
      · simp only [hD0, ↓reduceIte]
        rw [partitionCost_def]
        have hterm : ∀ j : Fin (N - (p + 1)),
            halfIntervalVariance (y ⟨p + 1 + j.1, by omega⟩) (y ⟨p + 1 + j.1 + 1, by omega⟩) =
              8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) := fun j ↦ by
          have h1 : ¬ p + 1 + j.1 ≤ p := by omega
          have h2 : ¬ p + 1 + j.1 + 1 ≤ p := by omega
          simp only [y, mkStraddleCuts, h1, h2, hD0, ↓reduceIte]
          have h0 : 1 / 2 ≤ v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
            have hnn : 0 ≤ 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
              have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34; positivity
            linarith
          have hstep : v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
              v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
            have hle : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) ≤
                ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
            gcongr
          have h34 : v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
              3 / 4 := by
            have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
            have hle : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
              have : 2 * (p + 1 + j.1 + 1 - (p + 1)) ≤ D := by dsimp only [D, q]; omega
              exact_mod_cast this
            have hnn : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
            have hfrac : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
                3 / 4 - v := by
              rw [div_le_iff₀ hD_pos]; nlinarith
            linarith
          rw [halfIntervalVariance_of_half_le h0 hstep h34]
          have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
          have heq1 : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) := by
            congr 1; omega
          have heq2 : ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
            rw [show p + 1 + j.1 + 1 - (p + 1) = j.1 + 1 by omega]; push_cast; ring
          rw [heq1, heq2]; field_simp [hD_ne]; ring
        have hsum_eq : (∑ j : Fin (N - (p + 1)),
              halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
                (y ⟨p + 1 + j.succ.1, by omega⟩)) =
            ∑ _ : Fin (N - (p + 1)), 8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
        change (∑ j : Fin (N - (p + 1)),
            halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
              (y ⟨p + 1 + j.succ.1, by omega⟩)) = (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)
        rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
        have hDq : ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) / 2 := by
          have : 2 * (N - (p + 1)) = D := by dsimp only [D, q]; omega
          have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
          linarith
        rw [hDq]; field_simp [hD_ne]; ring
    rw [hL, hM, hR]
  have hle : 2 * minPartitionCost 0 (3 / 4) N ≤ 2 * straddleHalfCost p D u v := by
    have := minPartitionCost_le hy_cuts; linarith
  exact hle.trans (two_mul_straddleHalfCost_le p D hu0 hu hv hv34 huv c₀)

/-- Upper bound `2 * minRightFixedPartitionCost 0 (3 / 4) N ≤ straddleUpperBound p (2*q + 1) u v c₀`
from an explicit straddling cut vector ($p < N$, $q = N - 1 - p$). -/
theorem two_mul_minRightFixedPartitionCost_le_straddleUpperBound {N p : ℕ} (hp : p < N) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hv : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v)
    (hp0 : p = 0 → u = 0) (c₀ : ℝ) :
    2 * minRightFixedPartitionCost 0 (3 / 4) N ≤
      straddleUpperBound p (2 * (N - 1 - p) + 1) u v c₀ := by
  let q := N - 1 - p
  let D := 2 * q + 1
  let y := mkStraddleCuts N p D u v
  have hD_ne0 : D ≠ 0 := by omega
  have hy_rf : IsRightFixedCuts 0 (3 / 4) N y := by
    refine ⟨?_, ?_, fun i j hij ↦ ?_⟩
    · by_cases hp0' : p = 0 <;> simp [y, mkStraddleCuts, hp0']
    · have hnp : ¬ N ≤ p := by omega
      simp only [y, mkStraddleCuts, Fin.val_last, hnp, hD_ne0, ↓reduceIte]
      have hD_pos : (0 : ℝ) < D := by positivity
      have hle : 2 * ((N - (p + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
        have : 2 * (N - (p + 1)) ≤ D := by dsimp only [D, q]; omega
        exact_mod_cast this
      have hnn : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
      have hfrac : 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤ 3 / 4 - v := by
        rw [div_le_iff₀ hD_pos]; nlinarith
      linarith
    · by_cases hi : i.1 ≤ p <;> by_cases hj : j.1 ≤ p
      · by_cases hp0' : p = 0
        · have hi0 : i.1 = 0 := by omega
          have hj0 : j.1 = 0 := by omega
          simp [y, mkStraddleCuts, hi0, hj0, hp0']
        · simp only [y, mkStraddleCuts, hi, hj, hp0', ↓reduceIte]
          have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
          gcongr
      · have hle_u : y i ≤ u := by
          by_cases hp0' : p = 0
          · have hi0 : i.1 = 0 := by omega
            simpa [y, mkStraddleCuts, hi0, hp0'] using hu0
          · simp only [y, mkStraddleCuts, hi, hp0', ↓reduceIte]
            have hip : (i.1 : ℝ) ≤ p := Nat.cast_le.mpr hi
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
            rw [div_le_iff₀ hp_pos]; nlinarith [hu0]
        have hge_v : v ≤ y j := by
          simp only [y, mkStraddleCuts, hj, hD_ne0, ↓reduceIte]
          have hnn : 0 ≤ 2 * ((j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
            have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34; positivity
          linarith
        exact hle_u.trans (huv.le.trans hge_v)
      · omega
      · simp only [y, mkStraddleCuts, hi, hj, hD_ne0, ↓reduceIte]
        have hle : ((i.1 - (p + 1) : ℕ) : ℝ) ≤ ((j.1 - (p + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le_sub_right hij _)
        have hnn : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
        gcongr
  have hcost : rightFixedPartitionCost (3 / 4) N y = straddleHalfCost p D u v := by
    rw [rightFixedPartitionCost_def, split_cost_at_p p hp y, straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn hD_ne0)]
    have hL : partitionCost p (fun i ↦ y ⟨i.1, by omega⟩) =
        if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2) := by
      by_cases hp0' : p = 0
      · subst hp0'; simp [partitionCost_def]
      · simp only [hp0', ↓reduceIte]
        rw [partitionCost_def]
        have hterm : ∀ i : Fin p,
            halfIntervalVariance (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) =
              u ^ 3 / (24 * (p : ℝ) ^ 3) := fun i ↦ by
          have hi1 : i.1 ≤ p := by omega
          have hi2 : i.1 + 1 ≤ p := i.2
          simp only [y, mkStraddleCuts, hi1, hi2, hp0', ↓reduceIte]
          have h0 : 0 ≤ (i.1 : ℝ) * u / (p : ℝ) := by positivity
          have h12 : ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) ≤ 1 / 2 := by
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0')
            have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr hi2
            rw [div_le_iff₀ hp_pos]; nlinarith [hu0, hu]
          have hle_step : (i.1 : ℝ) * u / (p : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * u / (p : ℝ) := by
            have : (i.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
            gcongr
          rw [halfIntervalVariance_of_le_half h0 hle_step h12]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
          push_cast; field_simp [hp_ne]; ring
        have hsum_eq : (∑ j : Fin p,
              halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
            ∑ _ : Fin p, u ^ 3 / (24 * (p : ℝ) ^ 3) := Finset.sum_congr rfl fun j _ ↦ hterm j
        change (∑ j : Fin p,
            halfIntervalVariance (y ⟨j.castSucc.1, by omega⟩) (y ⟨j.succ.1, by omega⟩)) =
          u ^ 3 / (24 * (p : ℝ) ^ 2)
        rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
        field_simp [hp_ne]
    have hM : halfIntervalVariance (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) =
        halfIntervalVariance u v := by
      have h1 : y ⟨p, by omega⟩ = u := by
        by_cases hp0' : p = 0
        · subst hp0'; simp [y, mkStraddleCuts, hp0 rfl]
        · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0'
          simp [y, mkStraddleCuts, hp0', mul_div_cancel_left₀ _ hp_ne]
      have h2 : y ⟨p + 1, by omega⟩ = v := by
        have hnp : ¬ p + 1 ≤ p := by omega
        simp only [y, mkStraddleCuts, hnp, hD_ne0, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
          mul_zero, zero_mul, zero_div, add_zero]
      rw [h1, h2]
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) +
          rightFixedCost (3 / 4) (y (Fin.last N)) =
        (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      rw [partitionCost_def]
      have hterm : ∀ j : Fin (N - (p + 1)),
          halfIntervalVariance (y ⟨p + 1 + j.1, by omega⟩) (y ⟨p + 1 + j.1 + 1, by omega⟩) =
            8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) := fun j ↦ by
        have h1 : ¬ p + 1 + j.1 ≤ p := by omega
        have h2 : ¬ p + 1 + j.1 + 1 ≤ p := by omega
        simp only [y, mkStraddleCuts, h1, h2, hD_ne0, ↓reduceIte]
        have h0 : 1 / 2 ≤ v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
          have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          have hnn : 0 ≤ 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
            positivity
          linarith
        have hstep : v + 2 * ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
            v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) := by
          have hle : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) ≤
              ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          gcongr
        have h34 : v + 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
            3 / 4 := by
          have hD_pos : (0 : ℝ) < D := by positivity
          have hle : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
            have : 2 * (p + 1 + j.1 + 1 - (p + 1)) ≤ D := by dsimp only [D, q]; omega
            exact_mod_cast this
          have hnn : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          have hfrac : 2 * ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) ≤
              3 / 4 - v := by
            rw [div_le_iff₀ hD_pos]; nlinarith
          linarith
        rw [halfIntervalVariance_of_half_le h0 hstep h34]
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        have heq1 : ((p + 1 + j.1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) := by congr 1; omega
        have heq2 : ((p + 1 + j.1 + 1 - (p + 1) : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
          rw [show p + 1 + j.1 + 1 - (p + 1) = j.1 + 1 by omega]; push_cast; ring
        rw [heq1, heq2]; field_simp [hD_ne]; ring
      have hrf : rightFixedCost (3 / 4) (y (Fin.last N)) =
          (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 3) := by
        have hnp : ¬ N ≤ p := by omega
        have h0 : 1 / 2 ≤ y (Fin.last N) := by
          simp only [y, mkStraddleCuts, Fin.val_last, hnp, hD_ne0, ↓reduceIte]
          have : 0 ≤ 3 / 4 - v := sub_nonneg.mpr hv34
          linarith [show 0 ≤ 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ) by positivity]
        rw [rightFixedCost_of_half_le h0 hy_rf.2.1 le_rfl]
        simp only [y, mkStraddleCuts, Fin.val_last, hnp, hD_ne0, ↓reduceIte]
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        have heq : 3 / 4 - (v + 2 * ((N - (p + 1) : ℕ) : ℝ) * (3 / 4 - v) / (D : ℝ)) =
            (3 / 4 - v) / (D : ℝ) := by
          have hDq : (D : ℝ) = 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 := by
            have : D = 2 * (N - (p + 1)) + 1 := by dsimp only [D, q]; omega
            exact_mod_cast this
          rw [hDq]; field_simp [hD_ne]; ring
        rw [heq]; ring
      have hsum_eq : (∑ j : Fin (N - (p + 1)),
            halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
              (y ⟨p + 1 + j.succ.1, by omega⟩)) =
          ∑ _ : Fin (N - (p + 1)), 8 * (3 / 4 - v) ^ 3 / (12 * (D : ℝ) ^ 3) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      change (∑ j : Fin (N - (p + 1)),
          halfIntervalVariance (y ⟨p + 1 + j.castSucc.1, by omega⟩)
            (y ⟨p + 1 + j.succ.1, by omega⟩)) + rightFixedCost (3 / 4) (y (Fin.last N)) =
        (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2)
      rw [hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hrf]
      have hD_ne : (D : ℝ) ≠ 0 := by positivity
      have h2q : ((N - (p + 1) : ℕ) : ℝ) = ((D : ℝ) - 1) / 2 := by
        have : 2 * (N - (p + 1)) + 1 = D := by dsimp only [D, q]; omega
        have h1 : 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast this
        linarith
      rw [h2q]; field_simp [hD_ne]; ring
    rw [hL, hM]; linarith
  have hle : 2 * minRightFixedPartitionCost 0 (3 / 4) N ≤ 2 * straddleHalfCost p D u v := by
    have := minRightFixedPartitionCost_le hy_rf; linarith
  exact hle.trans (two_mul_straddleHalfCost_le p D hu0 hu hv hv34 huv c₀)

/-! ### Convexity Tail Elimination -/

private lemma strictConvex_inv_sq_left {n : ℕ} (hn : 1 ≤ n) :
    2 * (1 / (192 * ((n : ℝ) + 1) ^ 2)) <
      1 / (192 * (n : ℝ) ^ 2) + 1 / (192 * ((n : ℝ) + 2) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < n + 2 := by positivity
  rw [← sub_pos]
  have hid : 1 / (192 * (n : ℝ) ^ 2) + 1 / (192 * ((n : ℝ) + 2) ^ 2) -
      2 * (1 / (192 * ((n : ℝ) + 1) ^ 2)) =
      (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 4) /
        (192 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
    field_simp [hn0.ne', h1.ne', h2.ne']; ring
  rw [hid]; positivity

private lemma strictConvex_inv_sq_right {n : ℕ} (_ : 1 ≤ n) :
    2 * (1 / (192 * (2 * (n : ℝ) + 2) ^ 2)) <
      1 / (192 * (2 * (n : ℝ)) ^ 2) + 1 / (192 * (2 * (n : ℝ) + 4) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 4 := by positivity
  rw [← sub_pos]
  have hid : 1 / (192 * (2 * (n : ℝ)) ^ 2) + 1 / (192 * (2 * (n : ℝ) + 4) ^ 2) -
      2 * (1 / (192 * (2 * (n : ℝ) + 2) ^ 2)) =
      (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 4) /
        (768 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
    field_simp [hn0.ne', h1.ne', h2.ne']; ring
  rw [hid]; positivity

private lemma strictConvex_inv_sq_oddRight {n : ℕ} (hn : 1 ≤ n) :
    2 * (1 / (192 * (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ 2)) <
      1 / (192 * (2 * (n : ℝ) - 1) ^ 2) + 1 / (192 * (2 * ((n + 2 : ℕ) : ℝ) - 1) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have e1 : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
  have e2 : 2 * ((n + 2 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 3 := by push_cast; ring
  rw [e1, e2, ← sub_pos]
  have hid : 1 / (192 * (2 * (n : ℝ) - 1) ^ 2) +
      1 / (192 * (2 * (n : ℝ) + 3) ^ 2) -
      2 * (1 / (192 * (2 * (n : ℝ) + 1) ^ 2)) =
      (96 * (n : ℝ) ^ 2 + 96 * (n : ℝ) - 8) /
        (192 * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) ^ 2) := by
    field_simp [h1.ne', h2.ne', h3.ne']; ring
  rw [hid]
  have hnum : 0 < 96 * (n : ℝ) ^ 2 + 96 * (n : ℝ) - 8 := by nlinarith
  positivity

private lemma tail_left_of_convex {g : ℕ → ℝ} {M : ℕ}
    (hconv : ∀ k, k + 1 < M → 2 * g (k + 1) < g k + g (k + 2))
    {p₀ p : ℕ} (hpp₀ : p ≤ p₀) (hp₀M : p₀ < M) (hdec : g (p₀ + 1) ≤ g p₀) : g p₀ ≤ g p := by
  have hstep : ∀ d, d ≤ p₀ → g (p₀ - d + 1) ≤ g (p₀ - d) ∧ g p₀ ≤ g (p₀ - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hdec
    | succ d ih =>
        intro hd
        have ⟨ih1, ih2⟩ := ih (by omega)
        let k := p₀ - (d + 1)
        have hk1 : k + 1 = p₀ - d := by dsimp only [k]; omega
        have hk2 : k + 2 = p₀ - d + 1 := by dsimp only [k]; omega
        have hc := hconv k (by omega)
        change g (k + 1) ≤ g k ∧ g p₀ ≤ g k
        rw [hk1, hk2] at hc
        rw [hk1]
        exact ⟨by linarith, by linarith⟩
  simpa [Nat.sub_sub_self hpp₀] using (hstep (p₀ - p) (Nat.sub_le _ _)).2

private lemma tail_right_of_convex {g : ℕ → ℝ} {N : ℕ}
    (hconv : ∀ k, k + 2 < N → 2 * g (k + 1) < g k + g (k + 2))
    {p₀ p : ℕ} (hp₀p : p₀ ≤ p) (hpN : p < N) (hp₀1 : 1 ≤ p₀)
    (hinc : g (p₀ - 1) ≤ g p₀) : g p₀ ≤ g p := by
  have hstep : ∀ d, p₀ + d < N → g (p₀ + d - 1) ≤ g (p₀ + d) ∧ g p₀ ≤ g (p₀ + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hinc
    | succ d ih =>
        intro hd
        have ⟨ih1, ih2⟩ := ih (by omega)
        have hc := hconv (p₀ + d - 1) (by omega)
        have e1 : p₀ + d - 1 + 1 = p₀ + d := by omega
        have e2 : p₀ + d - 1 + 2 = p₀ + d + 1 := by omega
        rw [e1, e2] at hc
        have e3 : p₀ + (d + 1) - 1 = p₀ + d := by omega
        have e4 : p₀ + (d + 1) = p₀ + d + 1 := by omega
        rw [e3, e4]
        exact ⟨by linarith, by linarith⟩
  have h := (hstep (p - p₀) (by omega)).2
  rwa [Nat.add_sub_of_le hp₀p] at h

/-- Left and right convexity tail elimination for decoupled even split lower bounds
$L(N, p) = 2 (1/(192 (p+1)^2) + 1/(192 (2(N - p))^2))$. -/
theorem evenStraddleTail_elim {N : ℕ} (_hN : 2 ≤ N) :
    let g : ℕ → ℝ := fun p ↦ 1 / (96 * ((p : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p : ℕ) : ℝ)) ^ 2)
    (∀ p₀ p, p ≤ p₀ → p₀ + 1 < N → g (p₀ + 1) ≤ g p₀ → g p₀ ≤ g p) ∧
    (∀ p₀ p, p₀ ≤ p → p < N → 1 ≤ p₀ → g (p₀ - 1) ≤ g p₀ → g p₀ ≤ g p) := by
  intro g
  let f₁ : ℕ → ℝ := fun k ↦ 1 / (96 * (k : ℝ) ^ 2)
  let f₂ : ℕ → ℝ := fun k ↦ 1 / (96 * (2 * (k : ℝ)) ^ 2)
  have hf₁ : ∀ n, 1 ≤ n → 2 * f₁ (n + 1) < f₁ n + f₁ (n + 2) := fun n hn ↦ by
    have h := strictConvex_inv_sq_left hn
    have e : ∀ k : ℕ, f₁ k = 2 * (1 / (192 * (k : ℝ) ^ 2)) := fun k ↦ by dsimp only [f₁]; ring
    rw [e n, e (n + 1), e (n + 2)]; push_cast; linarith
  have hf₂ : ∀ n, 1 ≤ n → 2 * f₂ (n + 1) < f₂ n + f₂ (n + 2) := fun n hn ↦ by
    have h := strictConvex_inv_sq_right hn
    have e : ∀ k : ℕ, f₂ k = 2 * (1 / (192 * (2 * (k : ℝ)) ^ 2)) := fun k ↦ by
      dsimp only [f₂]; ring
    have hn1 : 2 * ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
    have hn2 : 2 * ((n + 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 4 := by push_cast; ring
    rw [e n, e (n + 1), e (n + 2), hn1, hn2]; linarith
  have hconv := (discrete_sum_strictConvex_and_submodular hf₁ hf₂).1
  have hg_eq : ∀ p, p < N → g p = f₁ (p + 1) + f₂ ((N + 1) - (p + 1)) := fun p hp ↦ by
    have hsub : N + 1 - (p + 1) = N - p := by omega
    rw [hsub]; dsimp only [g, f₁, f₂]; push_cast; rfl
  have hconv_g : ∀ k, k + 2 < N → 2 * g (k + 1) < g k + g (k + 2) := fun k hk ↦ by
    have hc := hconv (N + 1) (k + 2) (by omega) (by omega)
    dsimp only at hc
    have e1 : f₁ (k + 2) + f₂ (N + 1 - (k + 2)) = g (k + 1) := (hg_eq (k + 1) (by omega)).symm
    have e2 : f₁ (k + 2 - 1) + f₂ (N + 1 - (k + 2 - 1)) = g k := by
      simpa using (hg_eq k (by omega)).symm
    have e3 : f₁ (k + 2 + 1) + f₂ (N + 1 - (k + 2 + 1)) = g (k + 2) :=
      (hg_eq (k + 2) (by omega)).symm
    rw [e1, e2, e3] at hc; exact hc
  exact ⟨fun p₀ p hpp₀ hp₀N hdec ↦ tail_left_of_convex (M := N - 1)
      (fun k hk ↦ hconv_g k (by omega)) hpp₀ (by omega) hdec,
    fun p₀ p hp₀p hpN hp₀1 hinc ↦ tail_right_of_convex hconv_g hp₀p hpN hp₀1 hinc⟩

/-- Left and right convexity tail elimination for decoupled odd split lower bounds
$L(N, p) = 2 (1/(192 (p+1)^2) + 1/(192 (2(N - p) + 1)^2))$. -/
theorem oddStraddleTail_elim {N : ℕ} (_hN : 2 ≤ N) :
    let g : ℕ → ℝ := fun p ↦
      1 / (96 * ((p : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p : ℕ) : ℝ) + 1) ^ 2)
    (∀ p₀ p, p ≤ p₀ → p₀ < N → g (p₀ + 1) ≤ g p₀ → g p₀ ≤ g p) ∧
    (∀ p₀ p, p₀ ≤ p → p < N → 1 ≤ p₀ → g (p₀ - 1) ≤ g p₀ → g p₀ ≤ g p) := by
  intro g
  let f₁ : ℕ → ℝ := fun k ↦ 1 / (96 * (k : ℝ) ^ 2)
  let f₂ : ℕ → ℝ := fun k ↦ 1 / (96 * (2 * (k : ℝ) - 1) ^ 2)
  have hf₁ : ∀ n, 1 ≤ n → 2 * f₁ (n + 1) < f₁ n + f₁ (n + 2) := fun n hn ↦ by
    have h := strictConvex_inv_sq_left hn
    have e : ∀ k : ℕ, f₁ k = 2 * (1 / (192 * (k : ℝ) ^ 2)) := fun k ↦ by dsimp only [f₁]; ring
    rw [e n, e (n + 1), e (n + 2)]; push_cast; linarith
  have hf₂ : ∀ n, 1 ≤ n → 2 * f₂ (n + 1) < f₂ n + f₂ (n + 2) := fun n hn ↦ by
    have h := strictConvex_inv_sq_oddRight hn
    have hne : ∀ k : ℕ, (2 * (k : ℝ) - 1) ^ 2 ≠ 0 := fun k hk ↦ by
      have h0 : 2 * (k : ℝ) - 1 = 0 := sq_eq_zero_iff.mp hk
      have : 2 * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
      omega
    have e : ∀ k : ℕ, f₂ k = 2 * (1 / (192 * (2 * (k : ℝ) - 1) ^ 2)) := fun k ↦ by
      dsimp only [f₂]; field_simp [hne k]; ring
    rw [e n, e (n + 1), e (n + 2)]; linarith
  have hconv := (discrete_sum_strictConvex_and_submodular hf₁ hf₂).1
  have hg_eq : ∀ p, p ≤ N → g p = f₁ (p + 1) + f₂ ((N + 2) - (p + 1)) := fun p hp ↦ by
    have hsub : N + 2 - (p + 1) = (N - p) + 1 := by omega
    rw [hsub]; dsimp only [g, f₁, f₂]
    have hcast : 2 * (((N - p) + 1 : ℕ) : ℝ) - 1 = 2 * ((N - p : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast]; push_cast; rfl
  have hconv_g : ∀ k, k + 1 < N → 2 * g (k + 1) < g k + g (k + 2) := fun k hk ↦ by
    have hc := hconv (N + 2) (k + 2) (by omega) (by omega)
    dsimp only at hc
    have e1 : f₁ (k + 2) + f₂ (N + 2 - (k + 2)) = g (k + 1) := (hg_eq (k + 1) (by omega)).symm
    have e2 : f₁ (k + 2 - 1) + f₂ (N + 2 - (k + 2 - 1)) = g k := by
      simpa using (hg_eq k (by omega)).symm
    have e3 : f₁ (k + 2 + 1) + f₂ (N + 2 - (k + 2 + 1)) = g (k + 2) :=
      (hg_eq (k + 2) (by omega)).symm
    rw [e1, e2, e3] at hc; exact hc
  exact ⟨fun p₀ p hpp₀ hp₀N hdec ↦ tail_left_of_convex hconv_g hpp₀ hp₀N hdec,
    fun p₀ p hp₀p hpN hp₀1 hinc ↦
      tail_right_of_convex (fun k hk ↦ hconv_g k (by omega)) hp₀p hpN hp₀1 hinc⟩

/-! ### Decidable Integer-Cleared Quadratic Root and Remainder Certificates -/

/-- Cleared quadratic coefficient $A(p, D)$ in
$2(2p + 1)^2(D + 1)^2\,\mathrm{straddleQuad}(p, D, c) = A c^2 + B c + C$. -/
@[expose] def quadCoeffAInt (p D : ℕ) : ℤ :=
  16 * (2 * ((D : ℤ) ^ 2 + 2 * (D : ℤ) - 1) * (p : ℤ) * ((p : ℤ) + 1) +
    (D : ℤ) * ((D : ℤ) + 2))

/-- Cleared quadratic linear coefficient $B(p, D)$. -/
@[expose] def quadCoeffBInt (p D : ℕ) : ℤ :=
  -8 * ((4 * (D : ℤ) ^ 2 + 8 * (D : ℤ) - 8) * (p : ℤ) * ((p : ℤ) + 1) +
    (D : ℤ) ^ 2 + 2 * (D : ℤ) - 2)

/-- Cleared quadratic constant coefficient $C(p, D)$. -/
@[expose] def quadCoeffCInt (p D : ℕ) : ℤ :=
  (2 * (D : ℤ) ^ 2 + 4 * (D : ℤ) - 7) * (2 * (p : ℤ) + 1) ^ 2

/-- Cleared quadratic polynomial $A n^2 + B n d + C d^2$ evaluated at rational $n / d$. -/
@[expose] def quadPolyInt (p D : ℕ) (n d : ℤ) : ℤ :=
  quadCoeffAInt p D * n ^ 2 + quadCoeffBInt p D * n * d + quadCoeffCInt p D * d ^ 2

/-- Integer-cleared inequality check for `straddleLinearRem p D (n / d) > numUb / denUb`. -/
@[expose] def remGtInt (p D : ℕ) (n d numUb denUb : ℤ) : Bool :=
  let denRem : ℤ := 48 * (2 * ((D : ℤ) ^ 2 + 2 * (D : ℤ) - 1) * (p : ℤ) * ((p : ℤ) + 1) +
    (D : ℤ) * ((D : ℤ) + 2))
  let numRem : ℤ := (5 * (p : ℤ) ^ 2 + 5 * (p : ℤ) - (D : ℤ) ^ 2 - 2 * (D : ℤ) + 7) * d -
    4 * n * (2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) - (D : ℤ) ^ 2 - 2 * (D : ℤ) + 4)
  (0 < denRem) && (numUb * denRem * d < numRem * denUb)

/-- Integer-cleared inequality check for `straddleLinearRem p D (n / d) < numLb / denLb`. -/
@[expose] def remLtInt (p D : ℕ) (n d numLb denLb : ℤ) : Bool :=
  let denRem : ℤ := 48 * (2 * ((D : ℤ) ^ 2 + 2 * (D : ℤ) - 1) * (p : ℤ) * ((p : ℤ) + 1) +
    (D : ℤ) * ((D : ℤ) + 2))
  let numRem : ℤ := (5 * (p : ℤ) ^ 2 + 5 * (p : ℤ) - (D : ℤ) ^ 2 - 2 * (D : ℤ) + 7) * d -
    4 * n * (2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) - (D : ℤ) ^ 2 - 2 * (D : ℤ) + 4)
  (0 < denRem) && (numRem * denLb < numLb * denRem * d)

/-- Decidable certificate verifying that for `(p, d, lo1, hi1, lo2, hi2)` with
`lo1 < hi1 < lo2 < hi2`, every real root `c` of `straddleQuad p D c = 0` lies in
`(lo1/d, hi1/d) ∪ (lo2/d, hi2/d)`, and `straddleLinearRem p D c > numUb / denUb` holds on
`(lo1/d, hi1/d)` (and on `(lo2/d, hi2/d)` when `checkRight = true`). -/
@[expose] def checkStraddleEntry (p D : ℕ) (d lo1 hi1 lo2 hi2 numUb denUb : ℤ)
    (checkRight : Bool) : Bool :=
  (0 < d) && (0 < denUb) && (0 < quadCoeffAInt p D) &&
  (lo1 < hi1) && (hi1 < lo2) && (lo2 < hi2) &&
  (0 < quadPolyInt p D lo1 d) && (quadPolyInt p D hi1 d < 0) &&
  (quadPolyInt p D lo2 d < 0) && (0 < quadPolyInt p D hi2 d) &&
  remGtInt p D lo1 d numUb denUb && remGtInt p D hi1 d numUb denUb &&
  (!checkRight || (remGtInt p D lo2 d numUb denUb && remGtInt p D hi2 d numUb denUb))

/-- Decidable check guaranteeing existence of a real root `c ∈ (lo/d, hi/d)` of
`straddleQuad p D c = 0` via the Intermediate Value Theorem. -/
@[expose] def checkRootBracket (p D : ℕ) (d lo hi : ℤ) : Bool :=
  (0 < d) && (lo < hi) && (quadPolyInt p D lo d < 0) && (0 < quadPolyInt p D hi d)

/-- Decidable check that `straddleQuad p D c = 0` has negative discriminant and hence no real
roots. -/
@[expose] def checkNoRealRoot (p D : ℕ) : Bool :=
  (0 < quadCoeffAInt p D) &&
    (quadCoeffBInt p D ^ 2 < 4 * quadCoeffAInt p D * quadCoeffCInt p D)

private lemma quad_root_brackets {A B C lo1 hi1 lo2 hi2 c : ℝ} (hA : 0 < A)
    (hl1 : lo1 < hi1) (hl2 : hi1 < lo2) (hl3 : lo2 < hi2)
    (hflo1 : 0 < A * lo1 ^ 2 + B * lo1 + C) (hfhi1 : A * hi1 ^ 2 + B * hi1 + C < 0)
    (hflo2 : A * lo2 ^ 2 + B * lo2 + C < 0) (hfhi2 : 0 < A * hi2 ^ 2 + B * hi2 + C)
    (hfc : A * c ^ 2 + B * c + C = 0) :
    (lo1 < c ∧ c < hi1) ∨ (lo2 < c ∧ c < hi2) := by
  let f : ℝ → ℝ := fun x ↦ A * x ^ 2 + B * x + C
  have hconv : ∀ x y z : ℝ, (z - x) * f y + A * (z - y) * (y - x) * (z - x) =
      (z - y) * f x + (y - x) * f z := fun x y z ↦ by dsimp only [f]; ring
  have hnot1 : ¬ c ≤ lo1 := fun hcle ↦ by
    have h := hconv c lo1 hi1
    have hc0 : f c = 0 := hfc
    have hlo1 : 0 < f lo1 := hflo1
    have hhi1 : f hi1 < 0 := hfhi1
    have hnn1 : 0 ≤ A * (hi1 - lo1) * (lo1 - c) * (hi1 - c) := by
      have : 0 ≤ lo1 - c := sub_nonneg.mpr hcle
      have : 0 < hi1 - lo1 := sub_pos.mpr hl1
      have : 0 < hi1 - c := by linarith
      positivity
    have hposL : 0 < (hi1 - c) * f lo1 + A * (hi1 - lo1) * (lo1 - c) * (hi1 - c) := by
      have : 0 < hi1 - c := by linarith
      nlinarith
    have hleR : (hi1 - lo1) * f c + (lo1 - c) * f hi1 ≤ 0 := by
      have : 0 ≤ lo1 - c := sub_nonneg.mpr hcle
      nlinarith
    linarith
  have hnot2 : ¬ (hi1 ≤ c ∧ c ≤ lo2) := fun ⟨hc1, hc2⟩ ↦ by
    have h := hconv hi1 c lo2
    have hhi1 : f hi1 < 0 := hfhi1
    have hlo2 : f lo2 < 0 := hflo2
    have hc0 : f c = 0 := hfc
    rw [hc0, mul_zero, zero_add] at h
    have hnn : 0 ≤ A * (lo2 - c) * (c - hi1) * (lo2 - hi1) := by
      have : 0 ≤ lo2 - c := sub_nonneg.mpr hc2
      have : 0 ≤ c - hi1 := sub_nonneg.mpr hc1
      have : 0 < lo2 - hi1 := sub_pos.mpr hl2
      positivity
    have hnegR : (lo2 - c) * f hi1 + (c - hi1) * f lo2 < 0 := by
      rcases eq_or_lt_of_le hc1 with rfl | h1
      · have : 0 < lo2 - hi1 := sub_pos.mpr hl2; nlinarith
      · have : 0 ≤ lo2 - c := sub_nonneg.mpr hc2; nlinarith
    linarith
  have hnot3 : ¬ hi2 ≤ c := fun hcge ↦ by
    have h := hconv lo2 hi2 c
    have hlo2 : f lo2 < 0 := hflo2
    have hhi2 : 0 < f hi2 := hfhi2
    have hc0 : f c = 0 := hfc
    have hnn : 0 ≤ A * (c - hi2) * (hi2 - lo2) * (c - lo2) := by
      have : 0 ≤ c - hi2 := sub_nonneg.mpr hcge
      have : 0 < hi2 - lo2 := sub_pos.mpr hl3
      have : 0 < c - lo2 := by linarith
      positivity
    have hnegR : (c - hi2) * f lo2 + (hi2 - lo2) * f c ≤ 0 := by
      have : 0 ≤ c - hi2 := sub_nonneg.mpr hcge; nlinarith
    have hposL : 0 < (c - lo2) * f hi2 := mul_pos (by linarith) hhi2
    linarith
  rcases lt_trichotomy c hi1 with h1 | rfl | h1
  · exact Or.inl ⟨not_le.mp hnot1, h1⟩
  · exact absurd ⟨le_rfl, hl2.le⟩ hnot2
  · rcases lt_trichotomy c lo2 with h2 | rfl | h2
    · exact absurd ⟨h1.le, h2.le⟩ hnot2
    · exact absurd ⟨hl2.le, le_rfl⟩ hnot2
    · exact Or.inr ⟨h2, not_le.mp hnot3⟩

private lemma straddleQuad_eq_coeff (p D : ℕ) (c : ℝ) :
    2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 * straddleQuad p D c =
      (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
        (quadCoeffCInt p D : ℝ) := by
  have h1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (D : ℝ) + 1 ≠ 0 := by positivity
  rw [straddleQuad_def, quadCoeffAInt, quadCoeffBInt, quadCoeffCInt]
  push_cast; field_simp [h1, h2]; ring

private lemma quadPolyInt_eq (p D : ℕ) {n d : ℤ} (hd : d ≠ 0) :
    (quadPolyInt p D n d : ℝ) = ((d : ℝ) ^ 2) *
      ((quadCoeffAInt p D : ℝ) * ((n : ℝ) / (d : ℝ)) ^ 2 +
        (quadCoeffBInt p D : ℝ) * ((n : ℝ) / (d : ℝ)) + (quadCoeffCInt p D : ℝ)) := by
  have hd_r : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [quadPolyInt]; push_cast; field_simp [hd_r]

private lemma rem_gt_of_remGtInt {p D : ℕ} {n d numUb denUb : ℤ}
    (hd : 0 < d) (hdenUb : 0 < denUb) (hcert : remGtInt p D n d numUb denUb = true) :
    (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D ((n : ℝ) / (d : ℝ)) := by
  simp only [remGtInt, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hden_pos, hlt⟩
  have hden_pos_r : (0 : ℝ) < (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) *
      ((p : ℝ) + 1) + (D : ℝ) * ((D : ℝ) + 2))) := by exact_mod_cast hden_pos
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hdenUb_r : (0 : ℝ) < denUb := Int.cast_pos.mpr hdenUb
  have hlt_r : (numUb : ℝ) * (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) *
      ((p : ℝ) + 1) + (D : ℝ) * ((D : ℝ) + 2))) * (d : ℝ) <
      ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) * (d : ℝ) -
        4 * (n : ℝ) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denUb : ℝ) := by exact_mod_cast hlt
  rw [straddleLinearRem_def, div_lt_div_iff₀ hdenUb_r hden_pos_r]
  have hid : ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) -
      4 * ((n : ℝ) / (d : ℝ)) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denUb : ℝ) * (d : ℝ) =
      ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) * (d : ℝ) -
        4 * (n : ℝ) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denUb : ℝ) := by field_simp [hd_r.ne']
  nlinarith

private lemma rem_lt_of_remLtInt {p D : ℕ} {n d numLb denLb : ℤ}
    (hd : 0 < d) (hdenLb : 0 < denLb) (hcert : remLtInt p D n d numLb denLb = true) :
    straddleLinearRem p D ((n : ℝ) / (d : ℝ)) < (numLb : ℝ) / (denLb : ℝ) := by
  simp only [remLtInt, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hden_pos, hlt⟩
  have hden_pos_r : (0 : ℝ) < (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) *
      ((p : ℝ) + 1) + (D : ℝ) * ((D : ℝ) + 2))) := by exact_mod_cast hden_pos
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hdenLb_r : (0 : ℝ) < denLb := Int.cast_pos.mpr hdenLb
  have hlt_r : ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) * (d : ℝ) -
        4 * (n : ℝ) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denLb : ℝ) <
      (numLb : ℝ) * (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) *
      ((p : ℝ) + 1) + (D : ℝ) * ((D : ℝ) + 2))) * (d : ℝ) := by exact_mod_cast hlt
  rw [straddleLinearRem_def, div_lt_div_iff₀ hden_pos_r hdenLb_r]
  have hid : ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) -
      4 * ((n : ℝ) / (d : ℝ)) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denLb : ℝ) * (d : ℝ) =
      ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) * (d : ℝ) -
        4 * (n : ℝ) * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) *
      (denLb : ℝ) := by field_simp [hd_r.ne']
  nlinarith

/-- Soundness of `checkStraddleEntry`: if `checkStraddleEntry` returns `true` and `c` solves
`straddleQuad p D c = 0`, then `c` is bracketed in `(lo1/d, hi1/d) ∪ (lo2/d, hi2/d)`, and
`straddleLinearRem p D c` exceeds `numUb / denUb` on `(lo1/d, hi1/d)` (and on `(lo2/d, hi2/d)` if
`checkRight = true`). -/
theorem straddleQuad_cert_sound {p D : ℕ} {d lo1 hi1 lo2 hi2 numUb denUb : ℤ} {checkRight : Bool}
    (hcert : checkStraddleEntry p D d lo1 hi1 lo2 hi2 numUb denUb checkRight = true) {c : ℝ}
    (hq : straddleQuad p D c = 0) :
    (((lo1 : ℝ) / (d : ℝ) < c ∧ c < (hi1 : ℝ) / (d : ℝ)) ∨
      ((lo2 : ℝ) / (d : ℝ) < c ∧ c < (hi2 : ℝ) / (d : ℝ))) ∧
    ((lo1 : ℝ) / (d : ℝ) < c → c < (hi1 : ℝ) / (d : ℝ) →
      (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D c) ∧
    (checkRight = true → (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D c) := by
  simp only [checkStraddleEntry, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hdenUb⟩, hA⟩, hl1⟩, hl2⟩, hl3⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩,
    hr1⟩, hr2⟩, hrR⟩
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hA_r : (0 : ℝ) < (quadCoeffAInt p D : ℝ) := Int.cast_pos.mpr hA
  have hfc : (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
      (quadCoeffCInt p D : ℝ) = 0 := by
    rw [← straddleQuad_eq_coeff, hq, mul_zero]
  have hq1_r : 0 < (quadCoeffAInt p D : ℝ) * ((lo1 : ℝ) / (d : ℝ)) ^ 2 +
      (quadCoeffBInt p D : ℝ) * ((lo1 : ℝ) / (d : ℝ)) + (quadCoeffCInt p D : ℝ) := by
    have hp : (0 : ℝ) < (quadPolyInt p D lo1 d : ℝ) := Int.cast_pos.mpr hq1
    rw [quadPolyInt_eq p D hd.ne'] at hp; exact (mul_pos_iff_of_pos_left (by positivity)).mp hp
  have hq2_r : (quadCoeffAInt p D : ℝ) * ((hi1 : ℝ) / (d : ℝ)) ^ 2 +
      (quadCoeffBInt p D : ℝ) * ((hi1 : ℝ) / (d : ℝ)) + (quadCoeffCInt p D : ℝ) < 0 := by
    have hp : (quadPolyInt p D hi1 d : ℝ) < 0 := Int.cast_lt_zero.mpr hq2
    rw [quadPolyInt_eq p D hd.ne'] at hp
    nlinarith [show (0 : ℝ) < (d : ℝ) ^ 2 by positivity]
  have hq3_r : (quadCoeffAInt p D : ℝ) * ((lo2 : ℝ) / (d : ℝ)) ^ 2 +
      (quadCoeffBInt p D : ℝ) * ((lo2 : ℝ) / (d : ℝ)) + (quadCoeffCInt p D : ℝ) < 0 := by
    have hp : (quadPolyInt p D lo2 d : ℝ) < 0 := Int.cast_lt_zero.mpr hq3
    rw [quadPolyInt_eq p D hd.ne'] at hp
    nlinarith [show (0 : ℝ) < (d : ℝ) ^ 2 by positivity]
  have hq4_r : 0 < (quadCoeffAInt p D : ℝ) * ((hi2 : ℝ) / (d : ℝ)) ^ 2 +
      (quadCoeffBInt p D : ℝ) * ((hi2 : ℝ) / (d : ℝ)) + (quadCoeffCInt p D : ℝ) := by
    have hp : (0 : ℝ) < (quadPolyInt p D hi2 d : ℝ) := Int.cast_pos.mpr hq4
    rw [quadPolyInt_eq p D hd.ne'] at hp; exact (mul_pos_iff_of_pos_left (by positivity)).mp hp
  have hbr := quad_root_brackets hA_r (div_lt_div_of_pos_right (Int.cast_lt.mpr hl1) hd_r)
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hl2) hd_r)
    (div_lt_div_of_pos_right (Int.cast_lt.mpr hl3) hd_r)
    hq1_r hq2_r hq3_r hq4_r hfc
  have hlin : ∀ {a b : ℝ}, a < c → c < b →
      (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D a →
      (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D b →
      (numUb : ℝ) / (denUb : ℝ) < straddleLinearRem p D c := by
    intro a b hac hcb ha hb
    have hrel : (b - a) * straddleLinearRem p D c =
        (b - c) * straddleLinearRem p D a + (c - a) * straddleLinearRem p D b := by
      simp only [straddleLinearRem_def]; ring
    have hpos : (b - a) * ((numUb : ℝ) / (denUb : ℝ)) < (b - a) * straddleLinearRem p D c := by
      rw [hrel]
      have hbc : 0 < b - c := sub_pos.mpr hcb
      have hca : 0 < c - a := sub_pos.mpr hac
      nlinarith
    exact lt_of_mul_lt_mul_left hpos (by linarith)
  have h1a := rem_gt_of_remGtInt hd hdenUb hr1
  have h1b := rem_gt_of_remGtInt hd hdenUb hr2
  refine ⟨hbr, fun h1 h2 ↦ hlin h1 h2 h1a h1b, fun hcr ↦ ?_⟩
  simp only [hcr, Bool.true_eq_false, false_or] at hrR
  rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hlin h1 h2 h1a h1b
  · exact hlin h1 h2 (rem_gt_of_remGtInt hd hdenUb hrR.1) (rem_gt_of_remGtInt hd hdenUb hrR.2)

/-- Soundness of `linearRem_lt_of_interval`: convexity/linearity upper bound from endpoint checks
`remLtInt`. -/
theorem linearRem_lt_of_interval {p D : ℕ} {d lo hi numLb denLb : ℤ} (hd : 0 < d)
    (hdenLb : 0 < denLb)
    (hlo : remLtInt p D lo d numLb denLb = true)
    (hhi : remLtInt p D hi d numLb denLb = true) {c : ℝ}
    (hclo : (lo : ℝ) / (d : ℝ) < c) (hchi : c < (hi : ℝ) / (d : ℝ)) :
    straddleLinearRem p D c < (numLb : ℝ) / (denLb : ℝ) := by
  have hla := rem_lt_of_remLtInt hd hdenLb hlo
  have hhb := rem_lt_of_remLtInt hd hdenLb hhi
  have hrel : ((hi : ℝ) / (d : ℝ) - (lo : ℝ) / (d : ℝ)) * straddleLinearRem p D c =
      ((hi : ℝ) / (d : ℝ) - c) * straddleLinearRem p D ((lo : ℝ) / (d : ℝ)) +
        (c - (lo : ℝ) / (d : ℝ)) * straddleLinearRem p D ((hi : ℝ) / (d : ℝ)) := by
    simp only [straddleLinearRem_def]; ring
  have hlt : ((hi : ℝ) / (d : ℝ) - (lo : ℝ) / (d : ℝ)) * straddleLinearRem p D c <
      ((hi : ℝ) / (d : ℝ) - (lo : ℝ) / (d : ℝ)) * ((numLb : ℝ) / (denLb : ℝ)) := by
    rw [hrel]
    have h1 : 0 < (hi : ℝ) / (d : ℝ) - c := sub_pos.mpr hchi
    have h2 : 0 < c - (lo : ℝ) / (d : ℝ) := sub_pos.mpr hclo
    nlinarith
  exact lt_of_mul_lt_mul_left hlt (by linarith)

/-- Existence of a real root `c ∈ ((lo : ℝ) / d, (hi : ℝ) / d)` of `straddleQuad p D c = 0` from
`checkRootBracket p D d lo hi = true`. -/
theorem exists_straddleRoot_of_bracket {p D : ℕ} {d lo hi : ℤ}
    (hcert : checkRootBracket p D d lo hi = true) :
    ∃ c : ℝ, (lo : ℝ) / (d : ℝ) < c ∧ c < (hi : ℝ) / (d : ℝ) ∧ straddleQuad p D c = 0 := by
  simp only [checkRootBracket, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hd, hlh⟩, hneg⟩, hpos⟩
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hle : (lo : ℝ) / (d : ℝ) ≤ (hi : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hlh.le) hd_r.le
  let f : ℝ → ℝ := fun c ↦ straddleQuad p D c
  have hcont : ContinuousOn f (Icc ((lo : ℝ) / (d : ℝ)) ((hi : ℝ) / (d : ℝ))) := by
    have heq : f = fun c ↦ ((quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
        (quadCoeffCInt p D : ℝ)) / (2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2) := by
      ext c; dsimp only [f]
      have hne : 2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      rw [eq_div_iff hne, mul_comm, straddleQuad_eq_coeff]
    rw [heq]; fun_prop
  have hf_lo : f ((lo : ℝ) / (d : ℝ)) < 0 := by
    have h1 : (quadPolyInt p D lo d : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    rw [quadPolyInt_eq p D hd.ne', ← straddleQuad_eq_coeff] at h1
    have hfac : 0 < (d : ℝ) ^ 2 * (2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2) := by positivity
    nlinarith
  have hf_hi : 0 < f ((hi : ℝ) / (d : ℝ)) := by
    have h1 : (0 : ℝ) < (quadPolyInt p D hi d : ℝ) := Int.cast_pos.mpr hpos
    rw [quadPolyInt_eq p D hd.ne', ← straddleQuad_eq_coeff] at h1
    have hfac : 0 < (d : ℝ) ^ 2 * (2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2) := by positivity
    nlinarith
  have hmem : (0 : ℝ) ∈ Ioo (f ((lo : ℝ) / (d : ℝ))) (f ((hi : ℝ) / (d : ℝ))) := ⟨hf_lo, hf_hi⟩
  obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Ioo hle hcont hmem
  exact ⟨c, hc_mem.1, hc_mem.2, hc0⟩

/-- Refutation of any real root of `straddleQuad p D c = 0` from `checkNoRealRoot p D = true`. -/
theorem no_straddleQuad_root_of_cert {p D : ℕ} (hcert : checkNoRealRoot p D = true) (c : ℝ) :
    straddleQuad p D c ≠ 0 := by
  simp only [checkNoRealRoot, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hA, hdisc⟩
  have hA_r : (0 : ℝ) < (quadCoeffAInt p D : ℝ) := Int.cast_pos.mpr hA
  have hdisc_r : (quadCoeffBInt p D : ℝ) ^ 2 <
      4 * (quadCoeffAInt p D : ℝ) * (quadCoeffCInt p D : ℝ) := by exact_mod_cast hdisc
  intro hq
  have hfc : (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
      (quadCoeffCInt p D : ℝ) = 0 := by
    rw [← straddleQuad_eq_coeff, hq, mul_zero]
  have hid : 4 * (quadCoeffAInt p D : ℝ) * ((quadCoeffAInt p D : ℝ) * c ^ 2 +
      (quadCoeffBInt p D : ℝ) * c + (quadCoeffCInt p D : ℝ)) =
      (2 * (quadCoeffAInt p D : ℝ) * c + (quadCoeffBInt p D : ℝ)) ^ 2 +
        (4 * (quadCoeffAInt p D : ℝ) * (quadCoeffCInt p D : ℝ) -
          (quadCoeffBInt p D : ℝ) ^ 2) := by ring
  rw [hfc, mul_zero] at hid
  nlinarith [sq_nonneg (2 * (quadCoeffAInt p D : ℝ) * c + (quadCoeffBInt p D : ℝ))]

end Papers.arxiv_2207_14152
