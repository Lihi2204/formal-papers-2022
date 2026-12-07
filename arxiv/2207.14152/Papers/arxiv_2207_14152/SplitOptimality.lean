module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.UniformPartitions

/-!
# Universal Straddling Reduction of Optimal Half-Domain Partitions

This module proves that for every $N \ge 2$, any optimal $N$-partition (even $n = 2N$) or optimal
right-fixed $N$-partition (odd $n = 2N + 1$) of $[0, 3/4]$ has a unique cell $[y_p, y_{p+1}]$
straddling $1/2$, satisfies the universal quadratic critical equation `straddleQuad p D c = 0`,
achieves exact half-domain cost `straddleHalfCost p D u v`, and has exact left centroid count
`(c ≤ 1/2 ? p + 1 : p)`.

## Main declarations

- `minRightFixedPartitionCost_lt_one_div_192`: strict upper bound $< 1/192$ for all $N \ge 2$,
  forcing the rightmost cut $y_N > 1/2$.
- `optimalPartition_even_straddle`: straddling reduction for optimal $N$-partitions of $[0, 3/4]$.
- `optimalRightFixed_odd_straddle`: straddling reduction for optimal right-fixed $N$-partitions of
  $[0, 3/4]$.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Variational reduction supporting Section 4 (Propositions 4.1–4.3, Remark 4.8, and Subsection
    4.9, lines 720–908).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Strict Upper Bound for Right-Fixed $N$-Partitions ($N \ge 2$) -/

private lemma minRightFixedPartitionCost_two_lt :
    minRightFixedPartitionCost 0 (3 / 4) 2 < 1 / 192 := by
  let y : Fin 3 → ℝ := ![0, 1 / 3, 5 / 8]
  have hy_rf : IsRightFixedCuts 0 (3 / 4) 2 y := by
    refine ⟨by simp [y], by simp [y]; norm_num, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢ <;> norm_num at hij ⊢
  have hcost : rightFixedPartitionCost (3 / 4) 2 y < 1 / 192 := by
    rw [rightFixedPartitionCost_def, partitionCost_def, Fin.sum_univ_two]
    change halfIntervalVariance (y 0) (y 1) + halfIntervalVariance (y 1) (y 2) +
      rightFixedCost (3 / 4) (y 2) < 1 / 192
    have hy01 : y 0 = 0 := by simp [y]
    have hy12 : y 1 = 1 / 3 := by simp [y]
    have hy2 : y 2 = 5 / 8 := by simp [y]
    rw [hy01, hy12, hy2,
      halfIntervalVariance_of_le_half le_rfl (by norm_num) (by norm_num),
      rightFixedCost_of_half_le (by norm_num) (by norm_num) le_rfl]
    have hle := halfIntervalVariance_le_integral (u := 1 / 3) (v := 5 / 8)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2)
    rw [integral_sq_sub_mul_halfDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      at hle
    linarith
  exact (minRightFixedPartitionCost_le hy_rf).trans_lt hcost

/-- For every $N \ge 2$, `minRightFixedPartitionCost 0 (3 / 4) N < 1 / 192`. -/
theorem minRightFixedPartitionCost_lt_one_div_192 {N : ℕ} (hN : 2 ≤ N) :
    minRightFixedPartitionCost 0 (3 / 4) N < 1 / 192 := by
  obtain ⟨u, hu⟩ := exists_isOptimalRightFixedPartition (a := 0) (b := 3 / 4)
    le_rfl (by norm_num) le_rfl 2
  let u' : Fin (N + 1) → ℝ := fun j ↦
    if h : j.1 ≤ 2 then u ⟨j.1, by omega⟩ else u (Fin.last 2)
  have hu'_rf : IsRightFixedCuts 0 (3 / 4) N u' := by
    refine ⟨by simp [u', hu.1.1], ?_, fun i j hij ↦ ?_⟩
    · dsimp only [u']; split_ifs with h
      · exact (hu.1.2.2 (Fin.le_last _)).trans hu.1.2.1
      · exact hu.1.2.1
    · dsimp only [u']; split_ifs with hi hj hj
      · exact hu.1.2.2 (Fin.mk_le_mk.mpr hij)
      · exact hu.1.2.2 (Fin.le_last _)
      · omega
      · exact le_rfl
  have hcost : rightFixedPartitionCost (3 / 4) N u' ≤ rightFixedPartitionCost (3 / 4) 2 u := by
    rw [rightFixedPartitionCost_def, rightFixedPartitionCost_def]
    have hlast : u' (Fin.last N) = u (Fin.last 2) := by
      dsimp only [u']; split_ifs with h
      · have hle : N ≤ 2 := by simpa using h
        exact congrArg u (Fin.ext (by simp; omega))
      · rfl
    rw [hlast]
    refine add_le_add ?_ le_rfl
    rw [partitionCost_def, partitionCost_def,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin N ↦ j.1 < 2)]
    have hzero : (∑ j : Fin N with ¬ j.1 < 2,
        halfIntervalVariance (u' j.castSucc) (u' j.succ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hge : 2 ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      have hu1 : u' j.castSucc = u (Fin.last 2) := by
        dsimp only [u']; split_ifs with h
        · have hj_le : j.1 ≤ 2 := by simpa using h
          exact congrArg u (Fin.ext (by simp; omega))
        · rfl
      have hu2 : u' j.succ = u (Fin.last 2) := by
        dsimp only [u']; split_ifs with h
        · have hj1_le : j.1 + 1 ≤ 2 := by simpa using h
          omega
        · rfl
      rw [hu1, hu2, halfIntervalVariance_of_le le_rfl]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun (j : Fin N) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin 2))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun (j : Fin 2) _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩) fun j hj ↦ ?_).le
    have hlt : j.1 < 2 := (Finset.mem_filter.mp hj).2
    have h1 : j.1 ≤ 2 := hlt.le
    have h2 : j.1 + 1 ≤ 2 := hlt
    simp only [u', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
    exact congrArg₂ halfIntervalVariance (congrArg u (Fin.ext rfl)) (congrArg u (Fin.ext rfl))
  exact ((minRightFixedPartitionCost_le hu'_rf).trans hcost).trans_lt
    (hu.2.symm ▸ minRightFixedPartitionCost_two_lt)

/-! ### Prefix/Suffix Decomposition of Optimal Partitions -/

private lemma sum_fin_split_suffix {N m : ℕ} (hm : m ≤ N) (f : Fin N → ℝ) :
    ∑ j : Fin N, f j =
      ∑ i : Fin m, f ⟨i.1, by omega⟩ + ∑ j : Fin (N - m), f ⟨m + j.1, by omega⟩ := by
  have hmN : m + (N - m) = N := Nat.add_sub_of_le hm
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr hmN)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  rfl

private lemma split_cost_suffix {N p : ℕ} (hp : p + 1 ≤ N) (y : Fin (N + 1) → ℝ) :
    partitionCost N y =
      ∑ i : Fin (p + 1), halfIntervalVariance (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩) +
      ∑ j : Fin (N - (p + 1)),
        halfIntervalVariance (y ⟨p + 1 + j.1, by omega⟩) (y ⟨p + 1 + j.1 + 1, by omega⟩) := by
  rw [partitionCost_def]
  exact sum_fin_split_suffix hp fun j : Fin N ↦ halfIntervalVariance (y j.castSucc) (y j.succ)

/-- Decomposition of `partitionCost N y` at a straddling cut index $p < N$. -/
theorem split_cost_at_p {N : ℕ} (p : ℕ) (hp : p < N) (y : Fin (N + 1) → ℝ) :
    partitionCost N y =
      partitionCost p (fun i ↦ y ⟨i.1, by omega⟩) +
        halfIntervalVariance (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) +
        partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) := by
  rw [split_cost_suffix (by omega : p + 1 ≤ N) y, Fin.sum_univ_castSucc,
    partitionCost_def, partitionCost_def]
  rfl

private lemma isOptimalPartition_suffix {a b : ℝ} {N p : ℕ} (hp : p + 1 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy : IsOptimalPartition a b N y) :
    let q := N - (p + 1)
    let v := y ⟨p + 1, by omega⟩
    IsOptimalPartition v b q (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) := by
  intro q v
  let z : Fin (q + 1) → ℝ := fun j ↦ y ⟨p + 1 + j.1, by omega⟩
  have hz_cuts : IsPartitionCuts v b q z :=
    ⟨rfl, by convert hy.1.2.1 using 2; exact Fin.ext (by dsimp [q]; omega),
      fun i j hij ↦ hy.1.2.2 (Fin.mk_le_mk.mpr (by omega))⟩
  refine ⟨hz_cuts, le_antisymm ?_ (minPartitionCost_le hz_cuts)⟩
  rw [minPartitionCost_def]
  refine le_csInf ⟨_, z, hz_cuts, rfl⟩ ?_
  rintro val ⟨w, hw, rfl⟩
  let y' : Fin (N + 1) → ℝ := fun i ↦
    if hi : i.1 ≤ p + 1 then y ⟨i.1, by omega⟩ else w ⟨i.1 - (p + 1), by omega⟩
  have hy'_cuts : IsPartitionCuts a b N y' := by
    refine ⟨by simp [y', hy.1.1], ?_, fun i j hij ↦ ?_⟩
    · dsimp only [y']; split_ifs with h
      · have hnp : N ≤ p + 1 := by simpa using h
        exact (congrArg y (Fin.ext (show N = Fin.last N from rfl))).trans hy.1.2.1
      · convert hw.2.1 using 2; exact Fin.ext (by simp [q])
    · dsimp only [y']; split_ifs with hi hj hj
      · exact hy.1.2.2 (Fin.mk_le_mk.mpr hij)
      · have hle : y ⟨i.1, by omega⟩ ≤ w 0 :=
          (hy.1.2.2 (Fin.mk_le_mk.mpr hi)).trans hw.1.symm.le
        exact hle.trans (hw.2.2 (Fin.zero_le _))
      · omega
      · exact hw.2.2 (Fin.mk_le_mk.mpr (by omega))
  have hle : partitionCost N y ≤ partitionCost N y' := by
    rw [hy.2]; exact minPartitionCost_le hy'_cuts
  have hpre : ∑ j : Fin (p + 1),
        halfIntervalVariance (y' ⟨j.1, by omega⟩) (y' ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin (p + 1),
        halfIntervalVariance (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : j.1 ≤ p + 1 := by omega
    have hj2 : j.1 + 1 ≤ p + 1 := j.2
    simp only [y', hj1, hj2, ↓reduceDIte]
  have hsuf : ∑ j : Fin q,
        halfIntervalVariance (y' ⟨p + 1 + j.1, by omega⟩) (y' ⟨p + 1 + j.1 + 1, by omega⟩) =
      partitionCost q w := by
    rw [partitionCost_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ¬ p + 1 + j.1 + 1 ≤ p + 1 := by omega
    by_cases hj0 : j.1 = 0
    · have h1 : p + 1 + j.1 ≤ p + 1 := by omega
      simp only [y', h1, h2, ↓reduceDIte]
      have e1 : y ⟨p + 1 + j.1, by omega⟩ = w j.castSucc := by
        convert hw.1.symm using 2 <;> [exact Fin.ext (by simp [hj0]); exact Fin.ext (by simp [hj0])]
      have e2 : w ⟨p + 1 + j.1 + 1 - (p + 1), by omega⟩ = w j.succ :=
        congrArg w (Fin.ext (by simp; omega))
      rw [e1, e2]
    · have h1 : ¬ p + 1 + j.1 ≤ p + 1 := by omega
      simp only [y', h1, h2, ↓reduceDIte]
      exact congrArg₂ halfIntervalVariance
        (congrArg w (Fin.ext (by dsimp; omega))) (congrArg w (Fin.ext (by dsimp; omega)))
  have hz_sum : ∑ j : Fin q,
        halfIntervalVariance (y ⟨p + 1 + j.1, by omega⟩) (y ⟨p + 1 + j.1 + 1, by omega⟩) =
      partitionCost q z := by rw [partitionCost_def]; rfl
  rw [split_cost_suffix hp y, split_cost_suffix hp y', hpre, hsuf, hz_sum] at hle
  linarith

private lemma isOptimalRightFixed_suffix {a b : ℝ} {N p : ℕ} (hp : p + 1 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy : IsOptimalRightFixedPartition a b N y) :
    let q := N - (p + 1)
    let v := y ⟨p + 1, by omega⟩
    IsOptimalRightFixedPartition v b q (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) := by
  intro q v
  let z : Fin (q + 1) → ℝ := fun j ↦ y ⟨p + 1 + j.1, by omega⟩
  have hz_rf : IsRightFixedCuts v b q z :=
    ⟨rfl, by convert hy.1.2.1 using 2; exact Fin.ext (by dsimp [q]; omega),
      fun i j hij ↦ hy.1.2.2 (Fin.mk_le_mk.mpr (by omega))⟩
  refine ⟨hz_rf, le_antisymm ?_ (minRightFixedPartitionCost_le hz_rf)⟩
  rw [minRightFixedPartitionCost_def]
  refine le_csInf ⟨_, z, hz_rf, rfl⟩ ?_
  rintro val ⟨w, hw, rfl⟩
  let y' : Fin (N + 1) → ℝ := fun i ↦
    if hi : i.1 ≤ p + 1 then y ⟨i.1, by omega⟩ else w ⟨i.1 - (p + 1), by omega⟩
  have hy'_rf : IsRightFixedCuts a b N y' := by
    refine ⟨by simp [y', hy.1.1], ?_, fun i j hij ↦ ?_⟩
    · dsimp only [y']; split_ifs with h
      · exact hy.1.2.1
      · convert hw.2.1 using 2; exact Fin.ext (by simp [q])
    · dsimp only [y']; split_ifs with hi hj hj
      · exact hy.1.2.2 (Fin.mk_le_mk.mpr hij)
      · exact ((hy.1.2.2 (Fin.mk_le_mk.mpr hi)).trans hw.1.symm.le).trans (hw.2.2 (Fin.zero_le _))
      · omega
      · exact hw.2.2 (Fin.mk_le_mk.mpr (by omega))
  have hle : rightFixedPartitionCost b N y ≤ rightFixedPartitionCost b N y' := by
    rw [hy.2]; exact minRightFixedPartitionCost_le hy'_rf
  have hlast_eq : y' (Fin.last N) = w (Fin.last q) := by
    dsimp only [y']; split_ifs with h
    · have hnp : N ≤ p + 1 := by simpa using h
      have hq0 : q = 0 := by omega
      have h2 : w (Fin.last q) = w 0 := congrArg w (Fin.ext (by simp [hq0]))
      rw [h2, hw.1]; exact congrArg y (Fin.ext (by dsimp; omega))
    · exact congrArg w (Fin.ext (by simp [q]))
  have hz_last : z (Fin.last q) = y (Fin.last N) := congrArg y (Fin.ext (by simp [q]; omega))
  rw [rightFixedPartitionCost_def, rightFixedPartitionCost_def, hlast_eq, ← hz_last] at hle
  have hpre : ∑ j : Fin (p + 1),
        halfIntervalVariance (y' ⟨j.1, by omega⟩) (y' ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin (p + 1),
        halfIntervalVariance (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : j.1 ≤ p + 1 := by omega
    have hj2 : j.1 + 1 ≤ p + 1 := j.2
    simp only [y', hj1, hj2, ↓reduceDIte]
  have hsuf : ∑ j : Fin q,
        halfIntervalVariance (y' ⟨p + 1 + j.1, by omega⟩) (y' ⟨p + 1 + j.1 + 1, by omega⟩) =
      partitionCost q w := by
    rw [partitionCost_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ¬ p + 1 + j.1 + 1 ≤ p + 1 := by omega
    by_cases hj0 : j.1 = 0
    · have h1 : p + 1 + j.1 ≤ p + 1 := by omega
      simp only [y', h1, h2, ↓reduceDIte]
      have e1 : y ⟨p + 1 + j.1, by omega⟩ = w j.castSucc := by
        convert hw.1.symm using 2 <;> [exact Fin.ext (by simp [hj0]); exact Fin.ext (by simp [hj0])]
      have e2 : w ⟨p + 1 + j.1 + 1 - (p + 1), by omega⟩ = w j.succ :=
        congrArg w (Fin.ext (by simp; omega))
      rw [e1, e2]
    · have h1 : ¬ p + 1 + j.1 ≤ p + 1 := by omega
      simp only [y', h1, h2, ↓reduceDIte]
      exact congrArg₂ halfIntervalVariance
        (congrArg w (Fin.ext (by dsimp; omega))) (congrArg w (Fin.ext (by dsimp; omega)))
  have hz_sum : ∑ j : Fin q,
        halfIntervalVariance (y ⟨p + 1 + j.1, by omega⟩) (y ⟨p + 1 + j.1 + 1, by omega⟩) =
      partitionCost q z := by rw [partitionCost_def]; rfl
  rw [split_cost_suffix hp y, split_cost_suffix hp y', hpre, hsuf, hz_sum] at hle
  simp only [rightFixedPartitionCost_def]
  linarith

/-! ### Universal Reduction of Optimal Symmetric Partitions to Straddling Roots -/

/-- **Even-$n$ Straddling Reduction**: every optimal $N$-partition ($N \ge 2$) of $[0, 3/4]$ has a
unique straddling index $p < N$ with $y_p \le 1/2 < y_{p+1}$, satisfies `straddleQuad p (2q) c = 0`,
achieves `minPartitionCost 0 (3 / 4) N = straddleHalfCost p (2q) u v`, and has exact left centroid
count `(c ≤ 1/2 ? p + 1 : p)`. -/
theorem optimalPartition_even_straddle {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy : IsOptimalPartition 0 (3 / 4) N y) :
    ∃ p : ℕ, ∃ hp : p < N,
      let q := N - 1 - p
      let D := 2 * q
      let u := y ⟨p, by omega⟩
      let v := y ⟨p + 1, by omega⟩
      let c := halfIntervalCentroid u v
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 < v ∧ v ≤ 3 / 4 ∧
      (p = 0 → u = 0) ∧ (D = 0 → v = 3 / 4) ∧
      (2 * (p : ℝ) + 1) * u = 2 * (p : ℝ) * c ∧
      ((D : ℝ) + 1) * v = (D : ℝ) * c + 3 / 4 ∧
      straddleQuad p D c = 0 ∧
      minPartitionCost 0 (3 / 4) N = straddleHalfCost p D u v ∧
      (Finset.univ.filter
        fun j : Fin N ↦ halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2).card =
        (if c ≤ 1 / 2 then p + 1 else p) := by
  have hsm := strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl (by omega) hy
  let S := Finset.univ.filter (fun i : Fin N ↦ y i.castSucc ≤ 1 / 2)
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show y (⟨0, by omega⟩ : Fin N).castSucc = y 0 from congrArg y (Fin.ext rfl), hy.1.1]
    norm_num⟩⟩
  let pFin := S.max' hS
  let p := pFin.1
  have hp : p < N := pFin.2
  have hu0 : 0 ≤ y ⟨p, by omega⟩ := hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)
  have hu : y ⟨p, by omega⟩ ≤ 1 / 2 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hv : 1 / 2 < y ⟨p + 1, by omega⟩ := by
    by_cases hp1 : p + 1 = N
    · have heq : y ⟨p + 1, by omega⟩ = 3 / 4 := by
        convert hy.1.2.1 using 2; exact Fin.ext (by simp [hp1])
      rw [heq]; norm_num
    · have hnotin : (⟨p + 1, by omega⟩ : Fin N) ∉ S := fun hm ↦
        not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p) : pFin < ⟨p + 1, by omega⟩)
          (S.le_max' _ hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotin
      exact hnotin
  have hv34 : y ⟨p + 1, by omega⟩ ≤ 3 / 4 :=
    (hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1
  have huv : y ⟨p, by omega⟩ < y ⟨p + 1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p))
  let q := N - 1 - p
  let D := 2 * q
  let u := y ⟨p, by omega⟩
  let v := y ⟨p + 1, by omega⟩
  let c := halfIntervalCentroid u v
  have hpu : (2 * (p : ℝ) + 1) * u = 2 * (p : ℝ) * c := by
    by_cases hp0 : p = 0
    · have hu_eq : u = 0 := by rw [show u = y 0 from congrArg y (Fin.ext hp0)]; exact hy.1.1
      simp [hp0, hu_eq]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hu_pos : 0 < u := hy.1.1 ▸ hsm (Fin.mk_lt_mk.mpr hp1)
      have hpre := isOptimalPartition_prefix (m := p) (by omega) hy
      have hpre_cuts := (minPartitionCost_of_le_half le_rfl hu_pos.le hu hp1).2 hu_pos _ hpre
      have hmid := optimal_partition_midpoint le_rfl (by norm_num) le_rfl (by omega) hy
        (j := ⟨p, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hy_prev : y ⟨p - 1, by omega⟩ = ((p : ℝ) - 1) * u / (p : ℝ) := by
        have h := hpre_cuts ⟨p - 1, by omega⟩
        have e1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
        simpa [e1] using h
      have hcent_prev : halfIntervalCentroid (y ⟨p - 1, by omega⟩) u =
          (2 * (p : ℝ) - 1) * u / (2 * (p : ℝ)) := by
        rw [halfIntervalCentroid_of_le_half (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
          (hsm (Fin.mk_lt_mk.mpr (by omega))) hu, hy_prev]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        field_simp [hp_ne]; ring
      change u = (halfIntervalCentroid (y ⟨p - 1, by omega⟩) u + c) / 2 at hmid
      rw [hcent_prev] at hmid
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      field_simp [hp_ne] at hmid; linarith
  have hDv : ((D : ℝ) + 1) * v = (D : ℝ) * c + 3 / 4 := by
    by_cases hq0 : q = 0
    · have hD0 : D = 0 := by omega
      have hpn : p + 1 = N := by omega
      have hv_eq : v = 3 / 4 := by convert hy.1.2.1 using 2; exact Fin.ext (by simp [hpn])
      simp [hD0, hv_eq]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hv_lt : v < 3 / 4 := by
        have heq := hy.1.2.1
        rw [← heq]; exact hsm (Fin.mk_lt_mk.mpr (by dsimp [q] at hq0; omega))
      have hsuf := isOptimalPartition_suffix (p := p) (by omega) hy
      have hsuf_cuts := (minPartitionCost_of_half_le hv.le hv_lt.le le_rfl
        (by omega : 1 ≤ N - (p + 1))).2 hv_lt _ hsuf
      have hmid := optimal_partition_midpoint le_rfl (by norm_num) le_rfl (by omega) hy
        (j := ⟨p + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hy_next : y ⟨p + 1 + 1, by omega⟩ = v + (3 / 4 - v) / (q : ℝ) := by
        have h := hsuf_cuts ⟨1, by omega⟩
        have hcast : ((N - (p + 1) : ℕ) : ℝ) = (q : ℝ) := by congr 1; omega
        dsimp only at h; simpa [hcast] using h
      have hcent_next : halfIntervalCentroid v (y ⟨p + 1 + 1, by omega⟩) =
          v + (3 / 4 - v) / (2 * (q : ℝ)) := by
        rw [halfIntervalCentroid_of_half_le hv.le (hsm (Fin.mk_lt_mk.mpr (by omega)))
          ((hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1), hy_next]
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
        field_simp [hq_ne]; ring
      change v = (c + halfIntervalCentroid v (y ⟨p + 1 + 1, by omega⟩)) / 2 at hmid
      rw [hcent_next] at hmid
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      dsimp only [D]; push_cast
      field_simp [hq_ne] at hmid; linarith
  have h2p_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hD1_ne : (D : ℝ) + 1 ≠ 0 := by positivity
  have hu_c : u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) := by rw [eq_div_iff h2p_ne, mul_comm, hpu]
  have hv_c : v = ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) := by rw [eq_div_iff hD1_ne, mul_comm, hDv]
  have hstr := halfIntervalVariance_straddle_eq hu0 hu hv.le hv34 huv
  have hquad : straddleQuad p D c = 0 := by
    rw [straddleQuad_def, ← hu_c, ← hv_c]; linarith [hstr.1]
  have hcost : minPartitionCost 0 (3 / 4) N = straddleHalfCost p D u v := by
    rw [← hy.2, split_cost_at_p p hp y, straddleHalfCost_def]
    have hL : partitionCost p (fun i ↦ y ⟨i.1, by omega⟩) =
        if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2) := by
      by_cases hp0 : p = 0
      · simp [hp0, partitionCost_def]
      · simp only [hp0, ↓reduceIte]
        have hpre := isOptimalPartition_prefix (m := p) (by omega) hy
        rw [hpre.2, (minPartitionCost_of_le_half le_rfl hu0 hu (Nat.pos_of_ne_zero hp0)).1]; ring
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) =
        if D = 0 then 0 else (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      by_cases hD0 : D = 0
      · have hq0 : N - (p + 1) = 0 := by omega
        simp [hD0, hq0, partitionCost_def]
      · simp only [hD0, ↓reduceIte]
        have hq1 : 1 ≤ N - (p + 1) := by omega
        have hsuf := isOptimalPartition_suffix (p := p) (by omega) hy
        rw [hsuf.2, (minPartitionCost_of_half_le hv.le hv34 le_rfl hq1).1]
        have hDq : (D : ℝ) = 2 * ((N - (p + 1) : ℕ) : ℝ) := by
          dsimp only [D, q]; exact_mod_cast (by omega : D = 2 * (N - (p + 1)))
        rw [hDq]; ring
    rw [hL, hR]
  have hcount : (Finset.univ.filter fun j : Fin N ↦
        halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2).card =
      if c ≤ 1 / 2 then p + 1 else p := by
    let T := Finset.univ.filter
      (fun j : Fin N ↦ halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2)
    have hlt_p : ∀ j : Fin N, j.1 < p → j ∈ T := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj1 : j.1 + 1 ≤ p := hj
      have hmem := halfIntervalCentroid_mem_Ioo (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
        (hsm (Fin.castSucc_lt_succ (i := j))) ((hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1)
      have hle_u : y j.succ ≤ u := hy.1.2.2 (Fin.mk_le_mk.mpr hj1)
      linarith [hmem.2]
    have hgt_p : ∀ j : Fin N, p < j.1 → j ∉ T := fun j hj hm ↦ by
      have hc_le := (Finset.mem_filter.mp hm).2
      have hp1 : p + 1 ≤ j.1 := hj
      have hmem := halfIntervalCentroid_mem_Ioo (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
        (hsm (Fin.castSucc_lt_succ (i := j))) ((hy.1.2.2 (Fin.le_last _)).trans_eq hy.1.2.1)
      have hv_le : v ≤ y j.castSucc := hy.1.2.2 (Fin.mk_le_mk.mpr hp1)
      linarith [hmem.1]
    change T.card = if c ≤ 1 / 2 then p + 1 else p
    by_cases hc : c ≤ 1 / 2
    · have hT : T = Finset.univ.filter (fun j : Fin N ↦ j.1 < p + 1) := by
        ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; by_contra hge
          exact hgt_p j (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        · intro hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact (Finset.mem_filter.mp (hlt_p j hlt)).2
          · have hjeq : j = ⟨p, hp⟩ := Fin.ext heq; subst hjeq
            convert hc using 2 <;> exact congrArg y (Fin.ext rfl)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), hT]
      exact (Finset.card_bij (s := Finset.univ.filter (fun j : Fin N ↦ j.1 < p + 1))
        (t := (Finset.univ : Finset (Fin (p + 1))))
        (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          Fin.ext rfl⟩)).trans (Finset.card_fin (p + 1))
    · have hT : T = Finset.univ.filter (fun j : Fin N ↦ j.1 < p) := by
        ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; rcases lt_trichotomy j.1 p with h | heq | h
          · exact h
          · have hjeq : j = ⟨p, hp⟩ := Fin.ext heq; subst hjeq
            exfalso; apply hc
            convert hj using 2 <;> exact congrArg y (Fin.ext rfl)
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) (hgt_p j h)
        · exact fun hj ↦ (Finset.mem_filter.mp (hlt_p j hj)).2
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hc), hT]
      exact (Finset.card_bij (s := Finset.univ.filter (fun j : Fin N ↦ j.1 < p))
        (t := (Finset.univ : Finset (Fin p)))
        (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          Fin.ext rfl⟩)).trans (Finset.card_fin p)
  refine ⟨p, hp, hu0, hu, hv, hv34,
    fun hp0 ↦ by convert hy.1.1 using 2; exact Fin.ext hp0,
    fun hD0 ↦ ?_, hpu, hDv, hquad, hcost, hcount⟩
  have hq0 : q = 0 := by omega
  have hpn : p + 1 = N := by omega
  convert hy.1.2.1 using 2; exact Fin.ext (by simp [hpn])

/-- **Odd-$n$ Straddling Reduction**: every optimal right-fixed $N$-partition ($N \ge 2$) of
$[0, 3/4]$ satisfies $1/2 < y_N$, has a unique straddling index $p < N$ with
$y_p \le 1/2 < y_{p+1}$, satisfies `straddleQuad p (2q + 1) c = 0`, achieves
`minRightFixedPartitionCost 0 (3 / 4) N = straddleHalfCost p (2q + 1) u v`, and has exact left
centroid count `(c ≤ 1/2 ? p + 1 : p)`. -/
theorem optimalRightFixed_odd_straddle {N : ℕ} (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ}
    (hy : IsOptimalRightFixedPartition 0 (3 / 4) N y) :
    ∃ p : ℕ, ∃ hp : p < N,
      let q := N - 1 - p
      let D := 2 * q + 1
      let u := y ⟨p, by omega⟩
      let v := y ⟨p + 1, by omega⟩
      let c := halfIntervalCentroid u v
      0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 < v ∧ v < 3 / 4 ∧
      (p = 0 → u = 0) ∧
      (2 * (p : ℝ) + 1) * u = 2 * (p : ℝ) * c ∧
      ((D : ℝ) + 1) * v = (D : ℝ) * c + 3 / 4 ∧
      straddleQuad p D c = 0 ∧
      minRightFixedPartitionCost 0 (3 / 4) N = straddleHalfCost p D u v ∧
      (Finset.univ.filter
        fun j : Fin N ↦ halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2).card =
        (if c ≤ 1 / 2 then p + 1 else p) := by
  obtain ⟨hsm, hlast_lt, hlast_mid⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hy
  have hyN_gt : 1 / 2 < y (Fin.last N) := by
    by_contra hle; push Not at hle
    have h192 : (1 / 192 : ℝ) ≤ rightFixedCost (3 / 4) (y (Fin.last N)) := by
      rw [rightFixedCost_eq_integral hy.1.2.1]
      have hadd := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sq_mul_halfDensity (y (Fin.last N)) (1 / 2) (3 / 4))
        (intervalIntegrable_sq_mul_halfDensity (1 / 2) (3 / 4) (3 / 4))).symm
      rw [hadd]
      have hnn : 0 ≤ ∫ x in (y (Fin.last N))..(1 / 2 : ℝ),
          (x - 3 / 4) ^ 2 * overlapUniformDensity (1 / 2) x :=
        intervalIntegral.integral_nonneg hle fun x _ ↦
          mul_nonneg (sq_nonneg _) (halfDensity_nonneg_le_one x).1
      have hr : ∫ x in (1 / 2 : ℝ)..(3 / 4),
          (x - 3 / 4) ^ 2 * overlapUniformDensity (1 / 2) x = 1 / 192 := by
        have h := rightFixedCost_of_half_le le_rfl (by norm_num) le_rfl
        rw [rightFixedCost_eq_integral (by norm_num)] at h; linarith
      linarith
    have hcost : 1 / 192 ≤ minRightFixedPartitionCost 0 (3 / 4) N := by
      rw [← hy.2, rightFixedPartitionCost_def]; linarith [partitionCost_nonneg N y]
    linarith [minRightFixedPartitionCost_lt_one_div_192 hN]
  let S := Finset.univ.filter (fun i : Fin N ↦ y i.castSucc ≤ 1 / 2)
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show y (⟨0, by omega⟩ : Fin N).castSucc = y 0 from congrArg y (Fin.ext rfl), hy.1.1]
    norm_num⟩⟩
  let pFin := S.max' hS
  let p := pFin.1
  have hp : p < N := pFin.2
  have hu0 : 0 ≤ y ⟨p, by omega⟩ := hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _)
  have hu : y ⟨p, by omega⟩ ≤ 1 / 2 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hv : 1 / 2 < y ⟨p + 1, by omega⟩ := by
    by_cases hp1 : p + 1 = N
    · convert hyN_gt using 2; exact Fin.ext (by simp [hp1])
    · have hnotin : (⟨p + 1, by omega⟩ : Fin N) ∉ S := fun hm ↦
        not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p) : pFin < ⟨p + 1, by omega⟩)
          (S.le_max' _ hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotin
      exact hnotin
  have hv34 : y ⟨p + 1, by omega⟩ < 3 / 4 :=
    (hy.1.2.2 (Fin.mk_le_mk.mpr (by omega : p + 1 ≤ N))).trans_lt hlast_lt
  have huv : y ⟨p, by omega⟩ < y ⟨p + 1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p))
  let q := N - 1 - p
  let D := 2 * q + 1
  let u := y ⟨p, by omega⟩
  let v := y ⟨p + 1, by omega⟩
  let c := halfIntervalCentroid u v
  have hy_opt := isOptimalPartition_of_isOptimalRightFixed hy
  have hpu : (2 * (p : ℝ) + 1) * u = 2 * (p : ℝ) * c := by
    by_cases hp0 : p = 0
    · have hu_eq : u = 0 := by rw [show u = y 0 from congrArg y (Fin.ext hp0)]; exact hy.1.1
      simp [hp0, hu_eq]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hu_pos : 0 < u := hy.1.1 ▸ hsm (Fin.mk_lt_mk.mpr hp1)
      have hpre := isOptimalPartition_prefix (m := p) (by omega) hy_opt
      have hpre_cuts := (minPartitionCost_of_le_half le_rfl hu_pos.le hu hp1).2 hu_pos _ hpre
      have hmid := optimal_partition_midpoint le_rfl (by linarith) hlast_lt.le (by omega) hy_opt
        (j := ⟨p, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hy_prev : y ⟨p - 1, by omega⟩ = ((p : ℝ) - 1) * u / (p : ℝ) := by
        have h := hpre_cuts ⟨p - 1, by omega⟩
        have e1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
        simpa [e1] using h
      have hcent_prev : halfIntervalCentroid (y ⟨p - 1, by omega⟩) u =
          (2 * (p : ℝ) - 1) * u / (2 * (p : ℝ)) := by
        rw [halfIntervalCentroid_of_le_half (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
          (hsm (Fin.mk_lt_mk.mpr (by omega))) hu, hy_prev]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        field_simp [hp_ne]; ring
      change u = (halfIntervalCentroid (y ⟨p - 1, by omega⟩) u + c) / 2 at hmid
      rw [hcent_prev] at hmid
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      field_simp [hp_ne] at hmid; linarith
  have hDv : ((D : ℝ) + 1) * v = (D : ℝ) * c + 3 / 4 := by
    by_cases hq0 : q = 0
    · have hD1 : D = 1 := by omega
      have hpn : p + 1 = N := by omega
      have hv_eq : v = y (Fin.last N) := congrArg y (Fin.ext (by simp [hpn]))
      have hc_eq : c = halfIntervalCentroid (y ⟨N - 1, by omega⟩) (y (Fin.last N)) :=
        congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext (by dsimp; omega)))
          (congrArg y (Fin.ext (by simp [hpn])))
      have hmid' : v = (c + 3 / 4) / 2 := by rw [hv_eq, hlast_mid, ← hc_eq]
      rw [hD1]; norm_num; linarith [hmid']
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hsuf := isOptimalRightFixed_suffix (p := p) (by omega) hy
      have hsuf_cuts := (minRightFixedPartitionCost_of_half_le hv.le hv34.le le_rfl
        (N - (p + 1))).2 hv34 _ hsuf
      have hmid := optimal_partition_midpoint le_rfl (by linarith) hlast_lt.le (by omega) hy_opt
        (j := ⟨p + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      have hy_next : y ⟨p + 1 + 1, by omega⟩ = v + 2 * (3 / 4 - v) / (2 * (q : ℝ) + 1) := by
        have h := hsuf_cuts ⟨1, by omega⟩
        have hcast : ((N - (p + 1) : ℕ) : ℝ) = (q : ℝ) := by congr 1; omega
        dsimp only at h; simpa [hcast] using h
      have hcent_next : halfIntervalCentroid v (y ⟨p + 1 + 1, by omega⟩) =
          v + (3 / 4 - v) / (2 * (q : ℝ) + 1) := by
        rw [halfIntervalCentroid_of_half_le hv.le (hsm (Fin.mk_lt_mk.mpr (by omega)))
          ((hy.1.2.2 (Fin.le_last _)).trans hlast_lt.le), hy_next]
        have hden : 2 * (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      change v = (c + halfIntervalCentroid v (y ⟨p + 1 + 1, by omega⟩)) / 2 at hmid
      rw [hcent_next] at hmid
      have hden : 2 * (q : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [D]; push_cast; field_simp [hden] at hmid; linarith
  have h2p_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have hD1_ne : (D : ℝ) + 1 ≠ 0 := by positivity
  have hu_c : u = 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) := by rw [eq_div_iff h2p_ne, mul_comm, hpu]
  have hv_c : v = ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) := by rw [eq_div_iff hD1_ne, mul_comm, hDv]
  have hstr := halfIntervalVariance_straddle_eq hu0 hu hv.le hv34.le huv
  have hquad : straddleQuad p D c = 0 := by
    rw [straddleQuad_def, ← hu_c, ← hv_c]; linarith [hstr.1]
  have hcost : minRightFixedPartitionCost 0 (3 / 4) N = straddleHalfCost p D u v := by
    have hD_ne : D ≠ 0 := by omega
    rw [← hy.2, rightFixedPartitionCost_def, split_cost_at_p p hp y, straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn hD_ne)]
    have hL : partitionCost p (fun i ↦ y ⟨i.1, by omega⟩) =
        if p = 0 then 0 else u ^ 3 / (24 * (p : ℝ) ^ 2) := by
      by_cases hp0 : p = 0
      · simp [hp0, partitionCost_def]
      · simp only [hp0, ↓reduceIte]
        have hpre := isOptimalPartition_prefix (m := p) (by omega) hy_opt
        rw [hpre.2, (minPartitionCost_of_le_half le_rfl hu0 hu (Nat.pos_of_ne_zero hp0)).1]; ring
    have hR : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) +
          rightFixedCost (3 / 4) (y (Fin.last N)) =
        (3 / 4 - v) ^ 3 / (3 * (D : ℝ) ^ 2) := by
      have hsuf := isOptimalRightFixed_suffix (p := p) (by omega) hy
      have hrf_eq : partitionCost (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) +
            rightFixedCost (3 / 4) (y (Fin.last N)) =
          rightFixedPartitionCost (3 / 4) (N - (p + 1)) (fun j ↦ y ⟨p + 1 + j.1, by omega⟩) := by
        rw [rightFixedPartitionCost_def]
        exact congrArg (_ + ·)
          (congrArg (rightFixedCost (3 / 4)) (congrArg y (Fin.ext (by simp; omega))))
      rw [hrf_eq, hsuf.2, (minRightFixedPartitionCost_of_half_le hv.le hv34.le le_rfl _).1]
      have hDq : (D : ℝ) = 2 * ((N - (p + 1) : ℕ) : ℝ) + 1 := by
        dsimp only [D, q]; exact_mod_cast (by omega : D = 2 * (N - (p + 1)) + 1)
      rw [hDq]
    rw [hL]; linarith
  have hcount : (Finset.univ.filter fun j : Fin N ↦
        halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2).card =
      if c ≤ 1 / 2 then p + 1 else p := by
    let T := Finset.univ.filter (fun j : Fin N ↦
      halfIntervalCentroid (y j.castSucc) (y j.succ) ≤ 1 / 2)
    have hlt_p : ∀ j : Fin N, j.1 < p → j ∈ T := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem := halfIntervalCentroid_mem_Ioo (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
        (hsm (Fin.castSucc_lt_succ (i := j))) ((hy.1.2.2 (Fin.le_last _)).trans hlast_lt.le)
      have hle_u : y j.succ ≤ u := hy.1.2.2 (Fin.mk_le_mk.mpr hj)
      linarith [hmem.2]
    have hgt_p : ∀ j : Fin N, p < j.1 → j ∉ T := fun j hj hm ↦ by
      have hc_le := (Finset.mem_filter.mp hm).2
      have hmem := halfIntervalCentroid_mem_Ioo (hy.1.1 ▸ hy.1.2.2 (Fin.zero_le _))
        (hsm (Fin.castSucc_lt_succ (i := j))) ((hy.1.2.2 (Fin.le_last _)).trans hlast_lt.le)
      have hv_le : v ≤ y j.castSucc := hy.1.2.2 (Fin.mk_le_mk.mpr hj)
      linarith [hmem.1]
    change T.card = if c ≤ 1 / 2 then p + 1 else p
    by_cases hc : c ≤ 1 / 2
    · have hT : T = Finset.univ.filter (fun j : Fin N ↦ j.1 < p + 1) := by
        ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; by_contra hge
          exact hgt_p j (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        · intro hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact (Finset.mem_filter.mp (hlt_p j hlt)).2
          · have hjeq : j = ⟨p, hp⟩ := Fin.ext heq; subst hjeq
            convert hc using 2 <;> exact congrArg y (Fin.ext rfl)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), hT]
      exact (Finset.card_bij (s := Finset.univ.filter (fun j : Fin N ↦ j.1 < p + 1))
        (t := (Finset.univ : Finset (Fin (p + 1))))
        (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          Fin.ext rfl⟩)).trans (Finset.card_fin (p + 1))
    · have hT : T = Finset.univ.filter (fun j : Fin N ↦ j.1 < p) := by
        ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; rcases lt_trichotomy j.1 p with h | heq | h
          · exact h
          · have hjeq : j = ⟨p, hp⟩ := Fin.ext heq; subst hjeq
            exfalso; apply hc
            convert hj using 2 <;> exact congrArg y (Fin.ext rfl)
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) (hgt_p j h)
        · exact fun hj ↦ (Finset.mem_filter.mp (hlt_p j hj)).2
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hc), hT]
      exact (Finset.card_bij (s := Finset.univ.filter (fun j : Fin N ↦ j.1 < p))
        (t := (Finset.univ : Finset (Fin p)))
        (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          Fin.ext rfl⟩)).trans (Finset.card_fin p)
  refine ⟨p, hp, hu0, hu, hv, hv34,
    fun hp0 ↦ by convert hy.1.1 using 2; exact Fin.ext hp0,
    hpu, hDv, hquad, hcost, hcount⟩

end Papers.arxiv_2207_14152
