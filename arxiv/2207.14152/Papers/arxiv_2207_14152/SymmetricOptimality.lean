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

public import Papers.arxiv_2207_14152.SymmetricRealization

/-!
# Symmetric Optimality Bridge to `FEven`, `FOdd`, and Certificate Bounds

This module completes the theoretical bridge between optimal symmetric quantizers
`IsOptimalSymmetricQuantizer` for `overlapUniformMeasure (1 / 2)`, optimal $N$-interval /
right-fixed partitions of $[0, 3/4]$, the distortion functions `FEven` and `FOdd` of Definition
4.6, and decidable root/tail elimination certificates.

## Main declarations

- `two_mul_minPartitionCost_le_FEven`, `two_mul_minRightFixedPartitionCost_le_FOdd`: global lower
  bounds on `FEven k m` and `FOdd k m` for all $k, m \ge 1$ with $k + m = N$.
- `isSymmSplitEven_and_centroidal_of_optimal`, `isSymmSplitOdd_and_centroidal_of_optimal`: every
  optimal symmetric $n$-means ($n \ge 4$ even or $n \ge 5$ odd) realizes a centroidal
  `IsSymmSplitEven` / `IsSymmSplitOdd` codebook achieving `FEven k m` / `FOdd k m`.
- `isOptimalSymmetricQuantizer_even_left_card_eq`,
  `isOptimalSymmetricQuantizer_odd_left_card_eq`: exact left-site count determination from strict
  minimality of `FEven` / `FOdd`.
- `checkNoRootGtHalf`, `lt_FEven_left_tail`, `lt_FEven_right_tail`, `lt_FOdd_left_tail`,
  `lt_FOdd_right_tail`, and certificate/bracket bridges onto `FEven` and `FOdd`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (lines 720–908): symmetric optimality reduction to `F(k, m)`
    and optimality verification of left-interval counts `(k, m)`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Exact `straddleUpperBound` Equality and Global Lower Bounds on `FEven` / `FOdd` -/

/-- At a root `c` of `straddleQuad p D c = 0`, `straddleUpperBound p D u v c` equals
`2 * straddleHalfCost p D u v`. -/
theorem straddleUpperBound_eq_two_mul_straddleHalfCost_of_root {p D : ℕ} {c : ℝ}
    (hu0 : 0 ≤ 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
    (hu12 : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hv34 : ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) ≤ 3 / 4)
    (huv : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) < ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hq : straddleQuad p D c = 0) :
    let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    straddleUpperBound p D u v c = 2 * straddleHalfCost p D u v := by
  intro u v
  have hstr := (halfIntervalVariance_straddle_eq hu0 hu12 hv12 hv34 huv).1
  have hq' : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 := by
    rw [straddleQuad_def] at hq; dsimp only at hq; linarith
  have hden : 4 * (4 * v - 2 * u - 1) ≠ 0 := by linarith
  have hcent : halfIntervalCentroid u v = c := mul_right_cancel₀ hden (by linarith)
  have hvar : halfIntervalVariance u v =
      (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
        2 * c * ((1 / 4 - u ^ 2) / 4 + (v ^ 2 - 1 / 4) / 2) +
        c ^ 2 * ((1 / 2 - u) / 2 + (v - 1 / 2)) := by
    rw [← integral_sq_sub_mul_halfDensity hu0 hu12 hv12 hv34]
    exact (halfIntervalVariance_eq_integral_iff hu0 huv hv34 c).mpr hcent.symm
  rw [straddleUpperBound_def, straddleHalfCost_def, hvar]

/-- Global even lower bound: for all positive $k, m$ with $k + m = N$,
`2 * minPartitionCost 0 (3 / 4) N ≤ FEven k m`. -/
theorem two_mul_minPartitionCost_le_FEven {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : k + m = N) :
    (2 * minPartitionCost 0 (3 / 4) N : WithTop ℝ) ≤ FEven k m := by
  rw [FEven_def]
  refine le_min (le_optSetVal_of_forall fun d hd ↦ ?_) (le_optSetVal_of_forall fun d hd ↦ ?_)
  · obtain ⟨c, _, _, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ := mem_V1EvenSet_to_straddle hk hm hd
    have hkN : k < N := by omega
    have hm_sub : N - 1 - k = m - 1 := by omega
    have hub := two_mul_minPartitionCost_le_straddleUpperBound hkN hu0 hu12 hv12 hv34 huv
      (fun h ↦ absurd h (by omega)) (fun h ↦ by rw [hm_sub] at h; simp [h]) c
    rw [hm_sub] at hub
    exact hub.trans_eq (straddleUpperBound_eq_two_mul_straddleHalfCost_of_root
      hu0 hu12 hv12 hv34 huv hq)
  · obtain ⟨hk2, c, _, _, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ :=
      mem_V2EvenSet_to_straddle hk hm hd
    have hpN : k - 1 < N := by omega
    have hm_sub : N - 1 - (k - 1) = m := by omega
    have hub := two_mul_minPartitionCost_le_straddleUpperBound hpN hu0 hu12 hv12 hv34 huv
      (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega)) c
    rw [hm_sub] at hub
    exact hub.trans_eq (straddleUpperBound_eq_two_mul_straddleHalfCost_of_root
      hu0 hu12 hv12 hv34 huv hq)

/-- Global odd lower bound: for all positive $k, m$ with $k + m = N$,
`2 * minRightFixedPartitionCost 0 (3 / 4) N ≤ FOdd k m`. -/
theorem two_mul_minRightFixedPartitionCost_le_FOdd {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : k + m = N) :
    (2 * minRightFixedPartitionCost 0 (3 / 4) N : WithTop ℝ) ≤ FOdd k m := by
  rw [FOdd_def]
  refine le_min (le_optSetVal_of_forall fun d hd ↦ ?_) (le_optSetVal_of_forall fun d hd ↦ ?_)
  · obtain ⟨c, _, _, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ := mem_V1OddSet_to_straddle hk hm hd
    have hkN : k < N := by omega
    have hm_sub : N - 1 - k = m - 1 := by omega
    have hub := two_mul_minRightFixedPartitionCost_le_straddleUpperBound hkN hu0 hu12 hv12 hv34 huv
      (fun h ↦ absurd h (by omega)) c
    rw [hm_sub] at hub
    exact hub.trans_eq (straddleUpperBound_eq_two_mul_straddleHalfCost_of_root
      hu0 hu12 hv12 hv34 huv hq)
  · obtain ⟨hk2, c, _, _, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ :=
      mem_V2OddSet_to_straddle hk hm hd
    have hpN : k - 1 < N := by omega
    have hm_sub : N - 1 - (k - 1) = m := by omega
    have hub := two_mul_minRightFixedPartitionCost_le_straddleUpperBound hpN hu0 hu12 hv12 hv34 huv
      (fun h ↦ absurd h (by omega)) c
    rw [hm_sub] at hub
    exact hub.trans_eq (straddleUpperBound_eq_two_mul_straddleHalfCost_of_root
      hu0 hu12 hv12 hv34 huv hq)

/-! ### Reduction of Optimal Symmetric Quantizers to `IsSymmSplit` and `FEven`/`FOdd` -/

private lemma card_split_from_centroids {N p : ℕ} (hp : p < N) {y : Fin (N + 1) → ℝ}
    (hy0 : y 0 = 0) (hy34 : y (Fin.last N) ≤ 3 / 4) (hsm : StrictMono y)
    (hu12 : y ⟨p, by omega⟩ ≤ 1 / 2) (hv12 : 1 / 2 < y ⟨p + 1, by omega⟩)
    {α : Finset ℝ} {L : Finset ℝ} (hL_def : L = α.filter (· < (3 / 4 : ℝ)))
    (hcard : L.card = N) {c : Fin N → ℝ} (hc_def : c = L.orderEmbOfFin hcard)
    (hc_cent : ∀ j : Fin N, c j = halfIntervalCentroid (y j.castSucc) (y j.succ))
    (hc_Ioo : ∀ j : Fin N, c j ∈ Ioo (0 : ℝ) (3 / 4)) :
    let K := if c ⟨p, hp⟩ ≤ 1 / 2 then p + 1 else p
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = K ∧
    (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = N - K ∧
    (∀ j : Fin N, j.1 < K ↔ c j ≤ 1 / 2) := by
  intro K
  have hc_lt_p : ∀ j : Fin N, j.1 < p → c j < 1 / 2 := fun j hj ↦ by
    rw [hc_cent j]
    have h0 : 0 ≤ y j.castSucc := hy0 ▸ hsm.monotone (Fin.zero_le _)
    have hmem := halfIntervalCentroid_mem_Ioo h0 (hsm (Fin.castSucc_lt_succ (i := j)))
      ((hsm.monotone (Fin.le_last _)).trans hy34)
    have hle_u : y j.succ ≤ y ⟨p, by omega⟩ := hsm.monotone (Fin.mk_le_mk.mpr hj)
    linarith [hmem.2]
  have hc_gt_p : ∀ j : Fin N, p < j.1 → 1 / 2 < c j := fun j hj ↦ by
    rw [hc_cent j]
    have h0 : 0 ≤ y j.castSucc := hy0 ▸ hsm.monotone (Fin.zero_le _)
    have hmem := halfIntervalCentroid_mem_Ioo h0 (hsm (Fin.castSucc_lt_succ (i := j)))
      ((hsm.monotone (Fin.le_last _)).trans hy34)
    have hv_le : y ⟨p + 1, by omega⟩ ≤ y j.castSucc := hsm.monotone (Fin.mk_le_mk.mpr hj)
    linarith [hmem.1]
  have hK_iff : ∀ j : Fin N, j.1 < K ↔ c j ≤ 1 / 2 := fun j ↦ by
    dsimp only [K]
    split_ifs with hcp
    · constructor
      · intro hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (hc_lt_p j hlt).le
        · have hjp : j = ⟨p, hp⟩ := Fin.ext heq; exact hjp ▸ hcp
      · intro hcj; by_contra hge
        exact absurd hcj (not_le.mpr (hc_gt_p j (by omega)))
    · constructor
      · intro hj; exact (hc_lt_p j hj).le
      · intro hcj
        rcases lt_trichotomy j.1 p with hlt | heq | hgt
        · exact hlt
        · have hjp : j = ⟨p, hp⟩ := Fin.ext heq; exact absurd (hjp ▸ hcj) hcp
        · exact absurd hcj (not_le.mpr (hc_gt_p j hgt))
  have hc_mem : ∀ j : Fin N, c j ∈ α := fun j ↦ by
    have hm : c j ∈ L := by rw [hc_def]; exact Finset.orderEmbOfFin_mem L hcard j
    rw [hL_def] at hm
    exact (Finset.mem_filter.mp hm).1
  have hL_range : ∀ x ∈ L, x ∈ Set.range c := fun x hx ↦ by
    rw [hc_def, Finset.range_orderEmbOfFin]; exact hx
  have hc_inj : Function.Injective c := by
    rw [hc_def]; exact (L.orderEmbOfFin hcard).injective
  have hleft_card : (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = K := by
    have hKN : K ≤ N := by dsimp only [K]; split_ifs <;> omega
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin K)))
      (t := α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2))
      (fun i _ ↦ c ⟨i.1, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨hc_mem _, (hc_Ioo _).1.le,
        (hK_iff ⟨i.1, by omega⟩).mp i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (hc_inj h)))
      (fun x hx ↦ ?_)).symm.trans (Finset.card_fin K)
    have hx' := Finset.mem_filter.mp hx
    have hxL : x ∈ L := hL_def ▸ Finset.mem_filter.mpr ⟨hx'.1, by linarith [hx'.2.2]⟩
    obtain ⟨j, rfl⟩ := hL_range x hxL
    have hjK : j.1 < K := (hK_iff j).mpr hx'.2.2
    exact ⟨⟨j.1, hjK⟩, Finset.mem_univ _, rfl⟩
  have hright_card : (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = N - K := by
    have hKN : K ≤ N := by dsimp only [K]; split_ifs <;> omega
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (N - K))))
      (t := α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4))
      (fun j _ ↦ c ⟨K + j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨hc_mem _,
        not_le.mp fun hle ↦ by have := (hK_iff ⟨K + j.1, by omega⟩).mpr hle; dsimp at this; omega,
        (hc_Ioo _).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj (hc_inj h); omega))
      (fun x hx ↦ ?_)).symm.trans (Finset.card_fin (N - K))
    have hx' := Finset.mem_filter.mp hx
    have hxL : x ∈ L := hL_def ▸ Finset.mem_filter.mpr ⟨hx'.1, hx'.2.2⟩
    obtain ⟨j, rfl⟩ := hL_range x hxL
    have hjK : ¬ j.1 < K := fun h ↦ absurd ((hK_iff j).mp h) (not_le.mpr hx'.2.1)
    exact ⟨⟨j.1 - K, by omega⟩, Finset.mem_univ _, congrArg c (Fin.ext (by dsimp; omega))⟩
  exact ⟨hleft_card, hright_card, hK_iff⟩

/-- Every optimal symmetric $2N$-means ($N \ge 2$) for `overlapUniformMeasure (1 / 2)` is a
centroidal `IsSymmSplitEven` codebook achieving `FEven k m` with $k + m = N$ and $1 \le k, m$. -/
theorem isSymmSplitEven_and_centroidal_of_optimal {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
    (∃ (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (a : Fin k → ℝ) (b : Fin m → ℝ),
      IsSymmSplitEven α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
      ((a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2 →
        distortionError (overlapUniformMeasure (1 / 2)) α ∈ V1EvenSet k m) ∧
      (1 / 2 ≤ (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 →
        distortionError (overlapUniformMeasure (1 / 2)) α ∈ V2EvenSet k m)) ∧
    FEven k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
  intro k m
  obtain ⟨h34, hcard, y, hy, hc_eq⟩ := optimalSymmetric_even_partition hN hopt
  let L := α.filter (· < (3 / 4 : ℝ))
  let c : Fin N → ℝ := L.orderEmbOfFin hcard
  have hsm := strictMono_of_isOptimalPartition le_rfl (by norm_num) le_rfl (by omega) hy
  have hc_cent : ∀ j : Fin N, c j = halfIntervalCentroid (y j.castSucc) (y j.succ) := hc_eq
  have hy_mid : ∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
      y j = (c ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + c ⟨j.1, hjN⟩) / 2 := by
    intro j hj0 hjN
    have hm := optimal_partition_midpoint le_rfl (by norm_num) le_rfl (by omega) hy hj0 hjN
    rw [hc_cent ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩, hc_cent ⟨j.1, hjN⟩]
    exact hm.trans (congrArg (· / 2) (congrArg₂ (· + ·)
      (congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext rfl))
        (congrArg y (Fin.ext (by dsimp; omega))))
      (congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext rfl))
        (congrArg y (Fin.ext rfl)))))
  have hc_in : ∀ j : Fin N, c j ∈ α := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L hcard j)).1
  have hall_le : ∀ x ∈ α, x ≤ 3 / 4 → x ∈ Set.range c := fun x hx hx34 ↦ by
    have hxlt : x < 3 / 4 := lt_of_le_of_ne hx34 fun h ↦ h34 (h ▸ hx)
    change x ∈ Set.range (L.orderEmbOfFin hcard)
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨hx, hxlt⟩
  obtain ⟨hcent_α, hc_sm, hc_Ioo⟩ := symmetric_codebook_isCentroidal_of_cuts hN hy.1.1 hsm
    hy.1.2.1.le hc_cent hy_mid hopt.1 hc_in (Or.inl ⟨hy.1.2.1, hall_le⟩)
  obtain ⟨p, hp, hu0, hu, hv, hv34, _, _, hpu, hDv, hquad, _, _⟩ :=
    optimalPartition_even_straddle hN hy
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    exact no_straddleQuad_root_zero_left (by omega : 2 ≤ 2 * (N - 1 - 0)) _ hquad
  have hcp_eq : c ⟨p, hp⟩ = halfIntervalCentroid (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) :=
    hc_cent ⟨p, hp⟩
  have hq1_of_le : c ⟨p, hp⟩ ≤ 1 / 2 → 1 ≤ N - 1 - p := fun hcle ↦ by
    rw [hcp_eq] at hcle
    by_contra hq0
    have hqz : N - 1 - p = 0 := by omega
    have hD1 : 2 * (N - 1 - p) ≤ 1 := by omega
    have hv12 : 1 / 2 ≤ ((2 * (N - 1 - p) : ℕ) *
        halfIntervalCentroid (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) + 3 / 4) /
        ((2 * (N - 1 - p) : ℕ) + 1) := by rw [hqz]; norm_num
    exact (straddleQuad_q0_neg_of_le_half hp1 hD1 hv12 hcle).ne hquad
  obtain ⟨hk_eq, hm_eq, hK_iff⟩ := card_split_from_centroids hp hy.1.1 hy.1.2.1.le hsm
    hu hv rfl hcard rfl hc_cent hc_Ioo
  have hk1 : 1 ≤ k := by
    change 1 ≤ {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card; rw [hk_eq]; split_ifs <;> omega
  have hm1 : 1 ≤ m := by
    change 1 ≤ {x ∈ α | 1 / 2 < x ∧ x < 3 / 4}.card; rw [hm_eq]
    split_ifs with hcp
    · have := hq1_of_le hcp; omega
    · omega
  have hkm : k + m = N := by
    change {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card + {x ∈ α | 1 / 2 < x ∧ x < 3 / 4}.card = N
    rw [hk_eq, hm_eq]; split_ifs <;> omega
  have hK_iff_k : ∀ j : Fin N, j.1 < k ↔ c j ≤ 1 / 2 := fun j ↦ by
    change j.1 < {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card ↔
      ({x ∈ α | x < 3 / 4}.orderEmbOfFin hcard) j ≤ 1 / 2
    rw [hk_eq]; exact hK_iff j
  let a : Fin k → ℝ := fun i ↦ c ⟨i.1, by omega⟩
  let b : Fin m → ℝ := fun j ↦ c ⟨k + j.1, by omega⟩
  have hsym_α : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α := fun x ↦ by
    have h_img : ∀ z ∈ α, 3 / 2 - z ∈ α := fun z hz ↦ by
      rw [← (isSymmetricCodebook_iff α).mp hopt.1]; exact Finset.mem_image_of_mem _ hz
    exact ⟨h_img x, fun hx ↦ by
      have h1 := h_img (3 / 2 - x) hx
      rwa [show (3 / 2 : ℝ) - (3 / 2 - x) = x by ring] at h1⟩
  have hIoo_α : ∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2) := fun x hx ↦ by
    by_cases hx34 : x ≤ 3 / 4
    · obtain ⟨j, rfl⟩ := hall_le x hx hx34
      exact ⟨(hc_Ioo j).1, (hc_Ioo j).2.trans (by norm_num)⟩
    · obtain ⟨j, hj⟩ := hall_le (3 / 2 - x) ((hsym_α x).mp hx) (by linarith)
      have hj_mem := hc_Ioo j
      rw [hj] at hj_mem
      exact ⟨by linarith [hj_mem.2], by linarith [hj_mem.1]⟩
  have hsplit : IsSymmSplitEven α a b := by
    refine ⟨hsym_α, hIoo_α,
      fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
      fun i ↦ ⟨(hc_Ioo _).1, (hK_iff_k ⟨i.1, by omega⟩).mp i.2⟩,
      fun i ↦ hc_in _,
      fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
      fun j ↦ ⟨not_le.mp fun hle ↦ by
        have hlt := (hK_iff_k ⟨k + j.1, by omega⟩).mpr hle
        dsimp at hlt; omega, (hc_Ioo _).2⟩,
      fun j ↦ hc_in _,
      fun x hx hx34 ↦ ?_⟩
    obtain ⟨j, rfl⟩ := hall_le x hx hx34
    by_cases hjk : j.1 < k
    · exact Or.inl ⟨⟨j.1, hjk⟩, rfl⟩
    · exact Or.inr ⟨⟨j.1 - k, by omega⟩, congrArg c (Fin.ext (by dsimp; omega))⟩
  have hV1_mem : (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2 →
      distortionError (overlapUniformMeasure (1 / 2)) α ∈ V1EvenSet k m := fun hV1 ↦
    (mem_V1EvenSet_iff k m _).mpr ⟨hk1, hm1, α, a, b, hsplit, hcent_α, hV1, rfl⟩
  have hV2_mem : 1 / 2 ≤ (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 →
      distortionError (overlapUniformMeasure (1 / 2)) α ∈ V2EvenSet k m := fun hV2 ↦
    (mem_V2EvenSet_iff k m _).mpr ⟨hk1, hm1, α, a, b, hsplit, hcent_α, hV2, rfl⟩
  have hFEven : FEven k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
    have hle_F : FEven k m ≤ (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      rw [FEven_def]
      by_cases hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2
      · exact min_le_of_left_le (optSetVal_le_of_mem (hV1_mem hV1) (V1EvenSet_bddBelow k m))
      · exact min_le_of_right_le
          (optSetVal_le_of_mem (hV2_mem (not_le.mp hV1).le) (V2EvenSet_bddBelow k m))
    have hF_le : (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ≤ FEven k m := by
      rw [distortionError_optimalSymmetric_even_eq hN hopt]
      exact two_mul_minPartitionCost_le_FEven hk1 hm1 hkm
    exact le_antisymm hle_F hF_le
  exact ⟨hk1, hm1, hkm, ⟨hk1, hm1, a, b, hsplit, hcent_α, hV1_mem, hV2_mem⟩, hFEven⟩

/-- Every optimal symmetric $(2N + 1)$-means ($N \ge 2$) for `overlapUniformMeasure (1 / 2)` is a
centroidal `IsSymmSplitOdd` codebook achieving `FOdd k m` with $k + m = N$ and $1 \le k, m$. -/
theorem isSymmSplitOdd_and_centroidal_of_optimal {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
    (∃ (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (a : Fin k → ℝ) (b : Fin m → ℝ),
      IsSymmSplitOdd α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
      ((a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2 →
        distortionError (overlapUniformMeasure (1 / 2)) α ∈ V1OddSet k m) ∧
      (1 / 2 ≤ (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 →
        distortionError (overlapUniformMeasure (1 / 2)) α ∈ V2OddSet k m)) ∧
    FOdd k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
  intro k m
  obtain ⟨h34, hcard, y, hy, hc_eq⟩ := optimalSymmetric_odd_partition hN hopt
  let L := α.filter (· < (3 / 4 : ℝ))
  let c : Fin N → ℝ := L.orderEmbOfFin hcard
  obtain ⟨hsm, hlast_lt, hlast_mid⟩ :=
    strictMono_and_last_lt_of_isOptimalRightFixed le_rfl (by norm_num) le_rfl (by omega) hy
  have hy_opt := isOptimalPartition_of_isOptimalRightFixed hy
  have hc_cent : ∀ j : Fin N, c j = halfIntervalCentroid (y j.castSucc) (y j.succ) := hc_eq
  have hy_mid' : ∀ (j : Fin (N + 1)), 0 < j.1 → (hjN : j.1 < N) →
      y j = (c ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩ + c ⟨j.1, hjN⟩) / 2 := by
    intro j hj0 hjN
    have hlast_pos : 0 < y (Fin.last N) := hy.1.1 ▸ hsm (Fin.mk_lt_mk.mpr (by simp; omega))
    have hm := optimal_partition_midpoint le_rfl hlast_pos hlast_lt.le (by omega) hy_opt hj0 hjN
    rw [hc_cent ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjN⟩, hc_cent ⟨j.1, hjN⟩]
    exact hm.trans (congrArg (· / 2) (congrArg₂ (· + ·)
      (congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext rfl))
        (congrArg y (Fin.ext (by dsimp; omega))))
      (congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext rfl))
        (congrArg y (Fin.ext rfl)))))
  have hc_in : ∀ j : Fin N, c j ∈ α := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L hcard j)).1
  have hall_lt : ∀ x ∈ α, x < 3 / 4 → x ∈ Set.range c := fun x hx hx34 ↦ by
    change x ∈ Set.range (L.orderEmbOfFin hcard)
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨hx, hx34⟩
  have hmid_last : y (Fin.last N) = (c ⟨N - 1, by omega⟩ + 3 / 4) / 2 := by
    rw [hc_cent ⟨N - 1, by omega⟩]
    exact hlast_mid.trans (congrArg (· / 2) (congrArg (· + 3 / 4)
      (congrArg₂ halfIntervalCentroid (congrArg y (Fin.ext rfl))
        (congrArg y (Fin.ext (by dsimp; omega))))))
  obtain ⟨hcent_α, hc_sm, hc_Ioo⟩ := symmetric_codebook_isCentroidal_of_cuts hN hy.1.1 hsm
    hlast_lt.le hc_cent hy_mid' hopt.1 hc_in (Or.inr ⟨hlast_lt, hmid_last, h34, hall_lt⟩)
  obtain ⟨p, hp, hu0, hu, hv, hv34, _, _, hDv, hquad, _, _⟩ :=
    optimalRightFixed_odd_straddle hN hy
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    exact no_straddleQuad_root_zero_left (by omega : 2 ≤ 2 * (N - 1 - 0) + 1) _ hquad
  have hcp_eq : c ⟨p, hp⟩ = halfIntervalCentroid (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) :=
    hc_cent ⟨p, hp⟩
  have hq1_of_le : c ⟨p, hp⟩ ≤ 1 / 2 → 1 ≤ N - 1 - p := fun hcle ↦ by
    rw [hcp_eq] at hcle
    by_contra hq0
    have hD1 : 2 * (N - 1 - p) + 1 ≤ 1 := by omega
    have hv12 : 1 / 2 ≤ ((2 * (N - 1 - p) + 1 : ℕ) *
        halfIntervalCentroid (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) + 3 / 4) /
        ((2 * (N - 1 - p) + 1 : ℕ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hDv' : (((2 * (N - 1 - p) + 1 : ℕ) : ℝ) + 1) * y ⟨p + 1, by omega⟩ =
          ((2 * (N - 1 - p) + 1 : ℕ) : ℝ) *
            halfIntervalCentroid (y ⟨p, by omega⟩) (y ⟨p + 1, by omega⟩) + 3 / 4 := by
        simpa using hDv
      nlinarith [hv]
    exact (straddleQuad_q0_neg_of_le_half hp1 hD1 hv12 hcle).ne hquad
  obtain ⟨hk_eq, hm_eq, hK_iff⟩ := card_split_from_centroids hp hy.1.1 hlast_lt.le hsm
    hu hv rfl hcard rfl hc_cent hc_Ioo
  have hk1 : 1 ≤ k := by
    change 1 ≤ {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card; rw [hk_eq]; split_ifs <;> omega
  have hm1 : 1 ≤ m := by
    change 1 ≤ {x ∈ α | 1 / 2 < x ∧ x < 3 / 4}.card; rw [hm_eq]
    split_ifs with hcp
    · have := hq1_of_le hcp; omega
    · omega
  have hkm : k + m = N := by
    change {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card + {x ∈ α | 1 / 2 < x ∧ x < 3 / 4}.card = N
    rw [hk_eq, hm_eq]; split_ifs <;> omega
  have hK_iff_k : ∀ j : Fin N, j.1 < k ↔ c j ≤ 1 / 2 := fun j ↦ by
    change j.1 < {x ∈ α | 0 ≤ x ∧ x ≤ 1 / 2}.card ↔
      ({x ∈ α | x < 3 / 4}.orderEmbOfFin hcard) j ≤ 1 / 2
    rw [hk_eq]; exact hK_iff j
  let a : Fin k → ℝ := fun i ↦ c ⟨i.1, by omega⟩
  let b : Fin m → ℝ := fun j ↦ c ⟨k + j.1, by omega⟩
  have hsym_α : ∀ x, x ∈ α ↔ 3 / 2 - x ∈ α := fun x ↦ by
    have h_img : ∀ z ∈ α, 3 / 2 - z ∈ α := fun z hz ↦ by
      rw [← (isSymmetricCodebook_iff α).mp hopt.1]; exact Finset.mem_image_of_mem _ hz
    exact ⟨h_img x, fun hx ↦ by
      have h1 := h_img (3 / 2 - x) hx
      rwa [show (3 / 2 : ℝ) - (3 / 2 - x) = x by ring] at h1⟩
  have hIoo_α : ∀ x ∈ α, x ∈ Ioo (0 : ℝ) (3 / 2) := fun x hx ↦ by
    rcases lt_trichotomy x (3 / 4) with hlt | rfl | hgt
    · obtain ⟨j, rfl⟩ := hall_lt x hx hlt
      exact ⟨(hc_Ioo j).1, (hc_Ioo j).2.trans (by norm_num)⟩
    · norm_num
    · obtain ⟨j, hj⟩ := hall_lt (3 / 2 - x) ((hsym_α x).mp hx) (by linarith)
      have hj_mem := hc_Ioo j
      rw [hj] at hj_mem
      exact ⟨by linarith [hj_mem.2], by linarith [hj_mem.1]⟩
  have hsplit : IsSymmSplitOdd α a b := by
    refine ⟨hsym_α, hIoo_α, h34,
      fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr hij),
      fun i ↦ ⟨(hc_Ioo _).1, (hK_iff_k ⟨i.1, by omega⟩).mp i.2⟩,
      fun i ↦ hc_in _,
      fun i j hij ↦ hc_sm (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega)),
      fun j ↦ ⟨not_le.mp fun hle ↦ by
        have hlt := (hK_iff_k ⟨k + j.1, by omega⟩).mpr hle
        dsimp at hlt; omega, (hc_Ioo _).2⟩,
      fun j ↦ hc_in _,
      fun x hx hx34 ↦ ?_⟩
    obtain ⟨j, rfl⟩ := hall_lt x hx hx34
    by_cases hjk : j.1 < k
    · exact Or.inl ⟨⟨j.1, hjk⟩, rfl⟩
    · exact Or.inr ⟨⟨j.1 - k, by omega⟩, congrArg c (Fin.ext (by dsimp; omega))⟩
  have hV1_mem : (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2 →
      distortionError (overlapUniformMeasure (1 / 2)) α ∈ V1OddSet k m := fun hV1 ↦
    (mem_V1OddSet_iff k m _).mpr ⟨hk1, hm1, α, a, b, hsplit, hcent_α, hV1, rfl⟩
  have hV2_mem : 1 / 2 ≤ (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 →
      distortionError (overlapUniformMeasure (1 / 2)) α ∈ V2OddSet k m := fun hV2 ↦
    (mem_V2OddSet_iff k m _).mpr ⟨hk1, hm1, α, a, b, hsplit, hcent_α, hV2, rfl⟩
  have hFOdd : FOdd k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
    have hle_F : FOdd k m ≤ (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
      rw [FOdd_def]
      by_cases hV1 : (a ⟨k - 1, by omega⟩ + b ⟨0, hm1⟩) / 2 ≤ 1 / 2
      · exact min_le_of_left_le (optSetVal_le_of_mem (hV1_mem hV1) (V1OddSet_bddBelow k m))
      · exact min_le_of_right_le
          (optSetVal_le_of_mem (hV2_mem (not_le.mp hV1).le) (V2OddSet_bddBelow k m))
    have hF_le : (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ≤ FOdd k m := by
      rw [distortionError_optimalSymmetric_odd_eq hN hopt]
      exact two_mul_minRightFixedPartitionCost_le_FOdd hk1 hm1 hkm
    exact le_antisymm hle_F hF_le
  exact ⟨hk1, hm1, hkm, ⟨hk1, hm1, a, b, hsplit, hcent_α, hV1_mem, hV2_mem⟩, hFOdd⟩

/-- If `FEven k₀ (N - k₀)` is strictly smaller than `FEven k (N - k)` for all `k ≠ k₀`
($1 \le k < N$), every optimal symmetric $(2N)$-means has exact left count `k₀` and middle-left
count `N - k₀`. -/
theorem isOptimalSymmetricQuantizer_even_left_card_eq {N k₀ : ℕ} (hN : 2 ≤ N)
    (hk₀1 : 1 ≤ k₀) (hk₀N : k₀ < N)
    (hmin : ∀ k, 1 ≤ k → k < N → k ≠ k₀ → FEven k₀ (N - k₀) < FEven k (N - k))
    {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = k₀ ∧
    (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = N - k₀ := by
  obtain ⟨hk1, hm1, hkm, -, hFEven⟩ := isSymmSplitEven_and_centroidal_of_optimal hN hopt
  have hcost := distortionError_optimalSymmetric_even_eq hN hopt
  have hle0 := two_mul_minPartitionCost_le_FEven (N := N) hk₀1 (by omega : 1 ≤ N - k₀) (by omega)
  set k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
  set m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
  have hm_eq : m = N - k := by omega
  have hle_k : FEven k (N - k) ≤ FEven k₀ (N - k₀) := by
    rw [← hm_eq, hFEven, hcost]; exact hle0
  have hkk₀ : k = k₀ := by
    by_contra hne
    exact absurd (hmin k hk1 (by omega) hne) (not_lt.mpr hle_k)
  exact ⟨hkk₀, by omega⟩

/-- If `FOdd k₀ (N - k₀)` is strictly smaller than `FOdd k (N - k)` for all `k ≠ k₀`
($1 \le k < N$), every optimal symmetric $(2N + 1)$-means has exact left count `k₀` and
middle-left count `N - k₀`. -/
theorem isOptimalSymmetricQuantizer_odd_left_card_eq {N k₀ : ℕ} (hN : 2 ≤ N)
    (hk₀1 : 1 ≤ k₀) (hk₀N : k₀ < N)
    (hmin : ∀ k, 1 ≤ k → k < N → k ≠ k₀ → FOdd k₀ (N - k₀) < FOdd k (N - k))
    {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = k₀ ∧
    (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = N - k₀ := by
  obtain ⟨hk1, hm1, hkm, -, hFOdd⟩ := isSymmSplitOdd_and_centroidal_of_optimal hN hopt
  have hcost := distortionError_optimalSymmetric_odd_eq hN hopt
  have hle0 := two_mul_minRightFixedPartitionCost_le_FOdd (N := N)
    hk₀1 (by omega : 1 ≤ N - k₀) (by omega)
  set k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
  set m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
  have hm_eq : m = N - k := by omega
  have hle_k : FOdd k (N - k) ≤ FOdd k₀ (N - k₀) := by
    rw [← hm_eq, hFOdd, hcost]; exact hle0
  have hkk₀ : k = k₀ := by
    by_contra hne
    exact absurd (hmin k hk1 (by omega) hne) (not_lt.mpr hle_k)
  exact ⟨hkk₀, by omega⟩

/-! ### Quadratic Root Refutation, Two-Root `WithTop` Lower Bounds, and Tail Elimination -/

/-- Decidable check guaranteeing `straddleQuad p D c = 0` has no roots in `(1 / 2, ∞)`. -/
@[expose] def checkNoRootGtHalf (p D : ℕ) : Bool :=
  (0 < quadCoeffAInt p D) && (0 < quadPolyInt p D 1 2) &&
    (0 < quadCoeffAInt p D + quadCoeffBInt p D)

private lemma quadCoeffAInt_eq (p D : ℕ) :
    quadCoeffAInt p D =
      16 * (2 * ((D : ℤ) ^ 2 + 2 * (D : ℤ) - 1) * (p : ℤ) * ((p : ℤ) + 1) +
        (D : ℤ) * ((D : ℤ) + 2)) := rfl

private lemma quadCoeffBInt_eq (p D : ℕ) :
    quadCoeffBInt p D =
      -8 * ((4 * (D : ℤ) ^ 2 + 8 * (D : ℤ) - 8) * (p : ℤ) * ((p : ℤ) + 1) +
        (D : ℤ) ^ 2 + 2 * (D : ℤ) - 2) := rfl

private lemma quadCoeffCInt_eq (p D : ℕ) :
    quadCoeffCInt p D = (2 * (D : ℤ) ^ 2 + 4 * (D : ℤ) - 7) * (2 * (p : ℤ) + 1) ^ 2 := rfl

private lemma quadPolyInt_eq' (p D : ℕ) (n d : ℤ) :
    quadPolyInt p D n d =
      quadCoeffAInt p D * n ^ 2 + quadCoeffBInt p D * n * d + quadCoeffCInt p D * d ^ 2 := rfl

private lemma straddleQuad_eq_coeff' (p D : ℕ) (c : ℝ) :
    2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 * straddleQuad p D c =
      (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
        (quadCoeffCInt p D : ℝ) := by
  have h1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (D : ℝ) + 1 ≠ 0 := by positivity
  rw [straddleQuad_def, quadCoeffAInt_eq, quadCoeffBInt_eq, quadCoeffCInt_eq]
  push_cast; field_simp [h1, h2]; ring

private lemma quadCoeffAInt_ne_zero {p D : ℕ} (hp : 1 ≤ p) :
    (quadCoeffAInt p D : ℝ) ≠ 0 := by
  rw [quadCoeffAInt_eq]
  have hp_r : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · push_cast; nlinarith
  · have hD_r : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
    push_cast
    have h2 : 2 ≤ (D : ℝ) ^ 2 + 2 * (D : ℝ) - 1 := by nlinarith
    have hpos : 0 < 2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) +
        (D : ℝ) * ((D : ℝ) + 2) := by positivity
    linarith

/-- Soundness of `checkNoRootGtHalf`: if `checkNoRootGtHalf p D = true` and `1 / 2 < c`, then
`straddleQuad p D c ≠ 0`. -/
theorem no_straddleQuad_root_gt_half_of_cert {p D : ℕ} (hcert : checkNoRootGtHalf p D = true)
    {c : ℝ} (hc : 1 / 2 < c) : straddleQuad p D c ≠ 0 := by
  simp only [checkNoRootGtHalf, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hA, hhalf⟩, hAB⟩
  have hA_r : (0 : ℝ) < quadCoeffAInt p D := Int.cast_pos.mpr hA
  have hhalf_r : (0 : ℝ) < quadPolyInt p D 1 2 := Int.cast_pos.mpr hhalf
  have hAB_r : (0 : ℝ) < (quadCoeffAInt p D : ℝ) + (quadCoeffBInt p D : ℝ) := by
    exact_mod_cast hAB
  rw [quadPolyInt_eq'] at hhalf_r
  push_cast at hhalf_r
  have hf_half : 0 < (quadCoeffAInt p D : ℝ) * (1 / 2) ^ 2 +
      (quadCoeffBInt p D : ℝ) * (1 / 2) + (quadCoeffCInt p D : ℝ) := by linarith
  have ht : 0 < c - 1 / 2 := sub_pos.mpr hc
  have hid : (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
      (quadCoeffCInt p D : ℝ) =
      (quadCoeffAInt p D : ℝ) * (c - 1 / 2) ^ 2 +
        ((quadCoeffAInt p D : ℝ) + (quadCoeffBInt p D : ℝ)) * (c - 1 / 2) +
        ((quadCoeffAInt p D : ℝ) * (1 / 2) ^ 2 + (quadCoeffBInt p D : ℝ) * (1 / 2) +
          (quadCoeffCInt p D : ℝ)) := by ring
  intro hq
  have h0 : (quadCoeffAInt p D : ℝ) * c ^ 2 + (quadCoeffBInt p D : ℝ) * c +
      (quadCoeffCInt p D : ℝ) = 0 := by
    rw [← straddleQuad_eq_coeff', hq, mul_zero]
  nlinarith [sq_nonneg (c - 1 / 2)]

private lemma straddleQuad_roots_pair {p D : ℕ} (hp : 1 ≤ p) {c : ℝ} (hq : straddleQuad p D c = 0) :
    let A : ℝ := quadCoeffAInt p D
    let B : ℝ := quadCoeffBInt p D
    let C : ℝ := quadCoeffCInt p D
    let disc : ℝ := B ^ 2 - 4 * A * C
    c = (-B - Real.sqrt disc) / (2 * A) ∨ c = (-B + Real.sqrt disc) / (2 * A) := by
  intro A B C disc
  have hA : A ≠ 0 := quadCoeffAInt_ne_zero hp
  have hfc : A * c ^ 2 + B * c + C = 0 := by rw [← straddleQuad_eq_coeff', hq, mul_zero]
  have hsq : (2 * A * c + B) ^ 2 = disc := by dsimp only [disc]; linear_combination 4 * A * hfc
  have hnn : 0 ≤ disc := hsq ▸ sq_nonneg _
  have hdiff : (2 * A * c + B - Real.sqrt disc) * (2 * A * c + B + Real.sqrt disc) = 0 := by
    nlinarith [Real.mul_self_sqrt hnn]
  rcases mul_eq_zero.mp hdiff with h | h
  · exact Or.inr (by field_simp [hA]; linarith)
  · exact Or.inl (by field_simp [hA]; linarith)

private lemma lt_optSetVal_of_subset_pair {S : Set ℝ} {r₁ r₂ lb : ℝ}
    (hsub : ∀ d ∈ S, d = r₁ ∨ d = r₂) (hlt : ∀ d ∈ S, lb < d) :
    (lb : WithTop ℝ) < optSetVal S := by
  by_cases hS : S.Nonempty
  · by_cases h1 : r₁ ∈ S <;> by_cases h2 : r₂ ∈ S
    · exact lt_optSetVal_of_forall_le (lt_min (hlt r₁ h1) (hlt r₂ h2)) fun d hd ↦
        (hsub d hd).elim (fun e ↦ e ▸ min_le_left _ _) (fun e ↦ e ▸ min_le_right _ _)
    · exact lt_optSetVal_of_forall_le (hlt r₁ h1) fun d hd ↦
        (hsub d hd).elim (fun e ↦ e.symm.le) (fun e ↦ absurd (e ▸ hd) h2)
    · exact lt_optSetVal_of_forall_le (hlt r₂ h2) fun d hd ↦
        (hsub d hd).elim (fun e ↦ absurd (e ▸ hd) h1) (fun e ↦ e.symm.le)
    · exfalso; obtain ⟨d, hd⟩ := hS
      exact (hsub d hd).elim (fun e ↦ h1 (e ▸ hd)) (fun e ↦ h2 (e ▸ hd))
  · rw [optSetVal_of_empty (Set.not_nonempty_iff_eq_empty.mp hS)]
    exact WithTop.coe_lt_top lb

/-- Strict `WithTop` lower bound on `optSetVal (V1EvenSet k m)` from a pointwise lower bound on
all valid straddling roots `c ∈ (1/2, 3/4)` of `straddleQuad k (2*(m-1)) c = 0`. -/
theorem lt_optSetVal_V1Even_of_forall_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {lb : ℝ}
    (hlt : ∀ c : ℝ, 1 / 2 < c → c < 3 / 4 →
      let D := 2 * (m - 1)
      let u := 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad k D c = 0 →
      lb < 2 * straddleHalfCost k D u v) :
    (lb : WithTop ℝ) < optSetVal (V1EvenSet k m) := by
  let D := 2 * (m - 1)
  let A : ℝ := quadCoeffAInt k D
  let B : ℝ := quadCoeffBInt k D
  let C : ℝ := quadCoeffCInt k D
  let disc : ℝ := B ^ 2 - 4 * A * C
  let f : ℝ → ℝ := fun c ↦ 2 * straddleHalfCost k D
    (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1)) (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
  let r₁ := f ((-B - Real.sqrt disc) / (2 * A))
  let r₂ := f ((-B + Real.sqrt disc) / (2 * A))
  refine lt_optSetVal_of_subset_pair (r₁ := r₁) (r₂ := r₂) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨c, _, _, _, _, _, _, _, hq, rfl⟩ := mem_V1EvenSet_to_straddle hk hm hd
    exact (straddleQuad_roots_pair hk hq).imp (fun e ↦ congrArg f e) (fun e ↦ congrArg f e)
  · obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ := mem_V1EvenSet_to_straddle hk hm hd
    exact hlt c hc1 hc2 hu12 hv12 hq

/-- Strict `WithTop` lower bound on `optSetVal (V2EvenSet k m)` from a pointwise lower bound on
all valid straddling roots `c ∈ (0, 1/2]` of `straddleQuad (k-1) (2*m) c = 0`. -/
theorem lt_optSetVal_V2Even_of_forall_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {lb : ℝ}
    (hlt : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      let p := k - 1
      let D := 2 * m
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad p D c = 0 →
      lb < 2 * straddleHalfCost p D u v) :
    (lb : WithTop ℝ) < optSetVal (V2EvenSet k m) := by
  by_cases hk1 : k = 1
  · subst hk1; rw [V2EvenSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top lb
  have hk2 : 2 ≤ k := by omega
  let p := k - 1
  let D := 2 * m
  let A : ℝ := quadCoeffAInt p D
  let B : ℝ := quadCoeffBInt p D
  let C : ℝ := quadCoeffCInt p D
  let disc : ℝ := B ^ 2 - 4 * A * C
  let f : ℝ → ℝ := fun c ↦ 2 * straddleHalfCost p D
    (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)) (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
  let r₁ := f ((-B - Real.sqrt disc) / (2 * A))
  let r₂ := f ((-B + Real.sqrt disc) / (2 * A))
  refine lt_optSetVal_of_subset_pair (r₁ := r₁) (r₂ := r₂) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨_, c, _, _, _, _, _, _, _, hq, rfl⟩ := mem_V2EvenSet_to_straddle hk hm hd
    exact (straddleQuad_roots_pair (by omega : 1 ≤ p) hq).imp
      (fun e ↦ congrArg f e) (fun e ↦ congrArg f e)
  · obtain ⟨_, c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ := mem_V2EvenSet_to_straddle hk hm hd
    exact hlt c hc1 hc2 hu12 hv12 hq

/-- Strict `WithTop` lower bound on `optSetVal (V1OddSet k m)` from a pointwise lower bound on
all valid straddling roots `c ∈ (1/2, 3/4)` of `straddleQuad k (2*(m-1)+1) c = 0`. -/
theorem lt_optSetVal_V1Odd_of_forall_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {lb : ℝ}
    (hlt : ∀ c : ℝ, 1 / 2 < c → c < 3 / 4 →
      let D := 2 * (m - 1) + 1
      let u := 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad k D c = 0 →
      lb < 2 * straddleHalfCost k D u v) :
    (lb : WithTop ℝ) < optSetVal (V1OddSet k m) := by
  let D := 2 * (m - 1) + 1
  let A : ℝ := quadCoeffAInt k D
  let B : ℝ := quadCoeffBInt k D
  let C : ℝ := quadCoeffCInt k D
  let disc : ℝ := B ^ 2 - 4 * A * C
  let f : ℝ → ℝ := fun c ↦ 2 * straddleHalfCost k D
    (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1)) (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
  let r₁ := f ((-B - Real.sqrt disc) / (2 * A))
  let r₂ := f ((-B + Real.sqrt disc) / (2 * A))
  refine lt_optSetVal_of_subset_pair (r₁ := r₁) (r₂ := r₂) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨c, _, _, _, _, _, _, _, hq, rfl⟩ := mem_V1OddSet_to_straddle hk hm hd
    exact (straddleQuad_roots_pair hk hq).imp (fun e ↦ congrArg f e) (fun e ↦ congrArg f e)
  · obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ := mem_V1OddSet_to_straddle hk hm hd
    exact hlt c hc1 hc2 hu12 hv12 hq

/-- Strict `WithTop` lower bound on `optSetVal (V2OddSet k m)` from a pointwise lower bound on
all valid straddling roots `c ∈ (0, 1/2]` of `straddleQuad (k-1) (2*m+1) c = 0`. -/
theorem lt_optSetVal_V2Odd_of_forall_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {lb : ℝ}
    (hlt : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 →
      let p := k - 1
      let D := 2 * m + 1
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad p D c = 0 →
      lb < 2 * straddleHalfCost p D u v) :
    (lb : WithTop ℝ) < optSetVal (V2OddSet k m) := by
  by_cases hk1 : k = 1
  · subst hk1; rw [V2OddSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top lb
  have hk2 : 2 ≤ k := by omega
  let p := k - 1
  let D := 2 * m + 1
  let A : ℝ := quadCoeffAInt p D
  let B : ℝ := quadCoeffBInt p D
  let C : ℝ := quadCoeffCInt p D
  let disc : ℝ := B ^ 2 - 4 * A * C
  let f : ℝ → ℝ := fun c ↦ 2 * straddleHalfCost p D
    (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)) (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
  let r₁ := f ((-B - Real.sqrt disc) / (2 * A))
  let r₂ := f ((-B + Real.sqrt disc) / (2 * A))
  refine lt_optSetVal_of_subset_pair (r₁ := r₁) (r₂ := r₂) (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨_, c, _, _, _, _, _, _, _, hq, rfl⟩ := mem_V2OddSet_to_straddle hk hm hd
    exact (straddleQuad_roots_pair (by omega : 1 ≤ p) hq).imp
      (fun e ↦ congrArg f e) (fun e ↦ congrArg f e)
  · obtain ⟨_, c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ := mem_V2OddSet_to_straddle hk hm hd
    exact hlt c hc1 hc2 hu12 hv12 hq

/-- Empty-branch lemma for `V1EvenSet k m` when no root exists in `(1/2, 3/4)`. -/
theorem V1EvenSet_eq_empty_of_noRoot {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ c : ℝ, 1 / 2 < c → c < 3 / 4 → straddleQuad k (2 * (m - 1)) c ≠ 0) :
    V1EvenSet k m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨c, hc1, hc2, _, _, _, _, _, hq, _⟩ := mem_V1EvenSet_to_straddle hk hm hd
  exact hno c hc1 hc2 hq

/-- Empty-branch lemma for `V1OddSet k m` when no root exists in `(1/2, 3/4)`. -/
theorem V1OddSet_eq_empty_of_noRoot {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ c : ℝ, 1 / 2 < c → c < 3 / 4 → straddleQuad k (2 * (m - 1) + 1) c ≠ 0) :
    V1OddSet k m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨c, hc1, hc2, _, _, _, _, _, hq, _⟩ := mem_V1OddSet_to_straddle hk hm hd
  exact hno c hc1 hc2 hq

/-- Empty-branch lemma for `V2EvenSet k m` when no root exists in `(0, 1/2]`. -/
theorem V2EvenSet_eq_empty_of_noRoot {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → straddleQuad (k - 1) (2 * m) c ≠ 0) :
    V2EvenSet k m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨_, c, hc1, hc2, _, _, _, _, _, hq, _⟩ := mem_V2EvenSet_to_straddle hk hm hd
  exact hno c hc1 hc2 hq

/-- Empty-branch lemma for `V2OddSet k m` when no root exists in `(0, 1/2]`. -/
theorem V2OddSet_eq_empty_of_noRoot {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → straddleQuad (k - 1) (2 * m + 1) c ≠ 0) :
    V2OddSet k m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨_, c, hc1, hc2, _, _, _, _, _, hq, _⟩ := mem_V2OddSet_to_straddle hk hm hd
  exact hno c hc1 hc2 hq

private lemma split_even_of_V1 {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {d : ℝ}
    (hd : d ∈ V1EvenSet k (N - k)) :
    1 / (96 * ((k : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - k : ℕ) : ℝ)) ^ 2) ≤ d := by
  obtain ⟨c, _, _, hu0, hu12, hv12, hv34, _, _, rfl⟩ :=
    mem_V1EvenSet_to_straddle hk (by omega : 1 ≤ N - k) hd
  let D := 2 * (N - k - 1)
  have hge := straddleHalfCost_ge_split k D hu0 hu12 hv12 hv34
    (fun h ↦ absurd h (by omega)) (fun hD0 ↦ by simp [D] at hD0 ⊢; simp [hD0])
  have hD2 : (D : ℝ) + 2 = 2 * ((N - k : ℕ) : ℝ) := by
    dsimp only [D]; exact_mod_cast (by omega : 2 * (N - k - 1) + 2 = 2 * (N - k))
  rw [hD2] at hge
  have h2x : 2 * (1 / (192 * ((k : ℝ) + 1) ^ 2) + 1 / (192 * (2 * ((N - k : ℕ) : ℝ)) ^ 2)) =
      1 / (96 * ((k : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - k : ℕ) : ℝ)) ^ 2) := by
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hk_ne, hNk_pos.ne']; ring
  linarith

private lemma split_even_of_V2 {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {d : ℝ}
    (hd : d ∈ V2EvenSet k (N - k)) :
    1 / (96 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
      1 / (96 * (2 * ((N - (k - 1) : ℕ) : ℝ)) ^ 2) ≤ d := by
  obtain ⟨hk2, c, _, _, hu0, hu12, hv12, hv34, _, _, rfl⟩ :=
    mem_V2EvenSet_to_straddle hk (by omega : 1 ≤ N - k) hd
  let D := 2 * (N - k)
  have hge := straddleHalfCost_ge_split (k - 1) D hu0 hu12 hv12 hv34
    (fun h ↦ absurd h (by omega)) (fun hD0 ↦ by dsimp only [D] at hD0; omega)
  have hD2 : (D : ℝ) + 2 = 2 * ((N - (k - 1) : ℕ) : ℝ) := by
    dsimp only [D]; exact_mod_cast (by omega : 2 * (N - k) + 2 = 2 * (N - (k - 1)))
  rw [hD2] at hge
  have h2x : 2 * (1 / (192 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (192 * (2 * ((N - (k - 1) : ℕ) : ℝ)) ^ 2)) =
      1 / (96 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - (k - 1) : ℕ) : ℝ)) ^ 2) := by
    have hk_ne : ((k - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hNk_pos : (0 : ℝ) < ((N - (k - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hk_ne, hNk_pos.ne']; ring
  linarith

private lemma split_odd_of_V1 {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {d : ℝ}
    (hd : d ∈ V1OddSet k (N - k)) :
    1 / (96 * ((k : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2) ≤ d := by
  obtain ⟨c, _, _, hu0, hu12, hv12, hv34, _, _, rfl⟩ :=
    mem_V1OddSet_to_straddle hk (by omega : 1 ≤ N - k) hd
  let D := 2 * (N - k - 1) + 1
  have hge := straddleHalfCost_ge_split k D hu0 hu12 hv12 hv34
    (fun h ↦ absurd h (by omega)) (fun hD0 ↦ by dsimp only [D] at hD0; omega)
  have hD2 : (D : ℝ) + 2 = 2 * ((N - k : ℕ) : ℝ) + 1 := by
    dsimp only [D]; exact_mod_cast (by omega : 2 * (N - k - 1) + 1 + 2 = 2 * (N - k) + 1)
  rw [hD2] at hge
  have h2x : 2 * (1 / (192 * ((k : ℝ) + 1) ^ 2) +
        1 / (192 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2)) =
      1 / (96 * ((k : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - k : ℕ) : ℝ) + 1) ^ 2) := by
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hNk_ne : 2 * ((N - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne, hNk_ne]; ring
  linarith

private lemma split_odd_of_V2 {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {d : ℝ}
    (hd : d ∈ V2OddSet k (N - k)) :
    1 / (96 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
      1 / (96 * (2 * ((N - (k - 1) : ℕ) : ℝ) + 1) ^ 2) ≤ d := by
  obtain ⟨hk2, c, _, _, hu0, hu12, hv12, hv34, _, _, rfl⟩ :=
    mem_V2OddSet_to_straddle hk (by omega : 1 ≤ N - k) hd
  let D := 2 * (N - k) + 1
  have hge := straddleHalfCost_ge_split (k - 1) D hu0 hu12 hv12 hv34
    (fun h ↦ absurd h (by omega)) (fun hD0 ↦ by dsimp only [D] at hD0; omega)
  have hD2 : (D : ℝ) + 2 = 2 * ((N - (k - 1) : ℕ) : ℝ) + 1 := by
    dsimp only [D]; exact_mod_cast (by omega : 2 * (N - k) + 1 + 2 = 2 * (N - (k - 1)) + 1)
  rw [hD2] at hge
  have h2x : 2 * (1 / (192 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (192 * (2 * ((N - (k - 1) : ℕ) : ℝ) + 1) ^ 2)) =
      1 / (96 * (((k - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - (k - 1) : ℕ) : ℝ) + 1) ^ 2) := by
    have hk_ne : ((k - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hNk_ne : 2 * ((N - (k - 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne, hNk_ne]; ring
  linarith

private lemma mem_V1EvenSet_of_root {N k : ℕ} (hN : 2 ≤ N) (hkN : k < N) {c : ℝ}
    (hc1 : 1 / 2 < c) (hc2 : c < 3 / 4)
    (hu12 : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - k - 1) : ℕ) * c + 3 / 4) / ((2 * (N - k - 1) : ℕ) + 1))
    (hq : straddleQuad k (2 * (N - k - 1)) c = 0) :
    2 * straddleHalfCost k (2 * (N - k - 1))
        (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1))
        (((2 * (N - k - 1) : ℕ) * c + 3 / 4) / ((2 * (N - k - 1) : ℕ) + 1)) ∈
      V1EvenSet k (N - k) := by
  have h := exists_symmSplitEven_of_straddleRoot hN hkN (by linarith) hc2 hu12
    (by simpa [show N - 1 - k = N - k - 1 by omega] using hv12)
    (by simpa [show N - 1 - k = N - k - 1 by omega] using hq)
  have h1 := h.2.1 hc1
  simp only [show N - 1 - k = N - k - 1 by omega, show N - k - 1 + 1 = N - k by omega] at h1
  exact h1

private lemma mem_V2EvenSet_of_root {N k : ℕ} (hN : 2 ≤ N) (hk2 : 2 ≤ k) (hkN : k < N) {c : ℝ}
    (hc1 : 0 < c) (hc2 : c ≤ 1 / 2)
    (hu12 : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - k) : ℕ) * c + 3 / 4) / ((2 * (N - k) : ℕ) + 1))
    (hq : straddleQuad (k - 1) (2 * (N - k)) c = 0) :
    2 * straddleHalfCost (k - 1) (2 * (N - k))
        (2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1))
        (((2 * (N - k) : ℕ) * c + 3 / 4) / ((2 * (N - k) : ℕ) + 1)) ∈
      V2EvenSet k (N - k) := by
  have h := exists_symmSplitEven_of_straddleRoot hN (by omega : k - 1 < N) hc1 (by linarith) hu12
    (by simpa [show N - 1 - (k - 1) = N - k by omega] using hv12)
    (by simpa [show N - 1 - (k - 1) = N - k by omega] using hq)
  have h2 := (h.2.2 hc2).2
  simp only [show k - 1 + 1 = k by omega, show N - 1 - (k - 1) = N - k by omega] at h2
  exact h2

private lemma mem_V1OddSet_of_root {N k : ℕ} (hN : 2 ≤ N) (hkN : k < N) {c : ℝ}
    (hc1 : 1 / 2 < c) (hc2 : c < 3 / 4)
    (hu12 : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - k - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (N - k - 1) + 1 : ℕ) + 1))
    (hq : straddleQuad k (2 * (N - k - 1) + 1) c = 0) :
    2 * straddleHalfCost k (2 * (N - k - 1) + 1)
        (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1))
        (((2 * (N - k - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (N - k - 1) + 1 : ℕ) + 1)) ∈
      V1OddSet k (N - k) := by
  have h := exists_symmSplitOdd_of_straddleRoot hN hkN (by linarith) hc2 hu12
    (by simpa [show N - 1 - k = N - k - 1 by omega] using hv12)
    (by simpa [show N - 1 - k = N - k - 1 by omega] using hq)
  have h1 := h.2.1 hc1
  simp only [show N - 1 - k = N - k - 1 by omega, show N - k - 1 + 1 = N - k by omega] at h1
  exact h1

private lemma mem_V2OddSet_of_root {N k : ℕ} (hN : 2 ≤ N) (hk2 : 2 ≤ k) (hkN : k < N) {c : ℝ}
    (hc1 : 0 < c) (hc2 : c ≤ 1 / 2)
    (hu12 : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((2 * (N - k) + 1 : ℕ) * c + 3 / 4) / ((2 * (N - k) + 1 : ℕ) + 1))
    (hq : straddleQuad (k - 1) (2 * (N - k) + 1) c = 0) :
    2 * straddleHalfCost (k - 1) (2 * (N - k) + 1)
        (2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1))
        (((2 * (N - k) + 1 : ℕ) * c + 3 / 4) / ((2 * (N - k) + 1 : ℕ) + 1)) ∈
      V2OddSet k (N - k) := by
  have h := exists_symmSplitOdd_of_straddleRoot hN (by omega : k - 1 < N) hc1 (by linarith) hu12
    (by simpa [show N - 1 - (k - 1) = N - k by omega] using hv12)
    (by simpa [show N - 1 - (k - 1) = N - k by omega] using hq)
  have h2 := (h.2.2 hc2).2
  simp only [show k - 1 + 1 = k by omega, show N - 1 - (k - 1) = N - k by omega] at h2
  exact h2

/-- Left convexity tail elimination for `FEven`: eliminates all `1 ≤ k ≤ p₀` at once. -/
theorem lt_FEven_left_tail {N p₀ : ℕ} (hN : 2 ≤ N) (hp₀ : p₀ + 1 < N) {ub : ℝ}
    (hdec : 1 / (96 * ((p₀ : ℝ) + 2) ^ 2) + 1 / (96 * (2 * ((N - (p₀ + 1) : ℕ) : ℝ)) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ)) ^ 2))
    (hub : ub < 1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ)) ^ 2)) :
    ∀ k, 1 ≤ k → k ≤ p₀ → (ub : WithTop ℝ) < FEven k (N - k) := by
  intro k hk hkp
  have htail := (evenStraddleTail_elim hN).1 p₀
  have hdec' :
      1 / (96 * (((p₀ + 1 : ℕ) : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - (p₀ + 1) : ℕ) : ℝ)) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ)) ^ 2) := by
    push_cast; rw [show (p₀ : ℝ) + 1 + 1 = (p₀ : ℝ) + 2 by ring]; exact hdec
  rw [FEven_def]
  refine lt_min ?_ ?_
  · refine lt_optSetVal_V1Even_of_forall_lt hk (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_even_of_V1 hk (by omega : k < N)
      (mem_V1EvenSet_of_root hN (by omega) hc1 hc2 hu12 hv12 hq)
    have hg := htail k hkp hp₀ hdec'
    linarith
  · by_cases hk1 : k = 1
    · subst hk1; rw [V2EvenSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top ub
    · refine lt_optSetVal_V2Even_of_forall_lt hk (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
      have hge := split_even_of_V2 hk (by omega : k < N)
        (mem_V2EvenSet_of_root hN (by omega) (by omega) hc1 hc2 hu12 hv12 hq)
      have hg := htail (k - 1) (by omega) hp₀ hdec'
      linarith

/-- Right convexity tail elimination for `FEven`: eliminates all `p₀ + 1 ≤ k < N` at once. -/
theorem lt_FEven_right_tail {N p₀ : ℕ} (hN : 2 ≤ N) (hp₀1 : 1 ≤ p₀) {ub : ℝ}
    (hinc : 1 / (96 * (((p₀ - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - (p₀ - 1) : ℕ) : ℝ)) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ)) ^ 2))
    (hub : ub < 1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ)) ^ 2)) :
    ∀ k, p₀ + 1 ≤ k → k < N → (ub : WithTop ℝ) < FEven k (N - k) := by
  intro k hpk hkN
  have htail := (evenStraddleTail_elim hN).2 p₀
  rw [FEven_def]
  refine lt_min ?_ ?_
  · refine lt_optSetVal_V1Even_of_forall_lt (by omega) (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_even_of_V1 (by omega) hkN
      (mem_V1EvenSet_of_root hN hkN hc1 hc2 hu12 hv12 hq)
    have hg := htail k (by omega) hkN hp₀1 hinc
    linarith
  · refine lt_optSetVal_V2Even_of_forall_lt (by omega) (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_even_of_V2 (by omega) hkN
      (mem_V2EvenSet_of_root hN (by omega) hkN hc1 hc2 hu12 hv12 hq)
    have hg := htail (k - 1) (by omega) (by omega) hp₀1 hinc
    linarith

/-- Left convexity tail elimination for `FOdd`: eliminates all `1 ≤ k ≤ p₀` at once. -/
theorem lt_FOdd_left_tail {N p₀ : ℕ} (hN : 2 ≤ N) (hp₀ : p₀ < N) {ub : ℝ}
    (hdec : 1 / (96 * ((p₀ : ℝ) + 2) ^ 2) +
        1 / (96 * (2 * ((N - (p₀ + 1) : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ) + 1) ^ 2))
    (hub : ub < 1 / (96 * ((p₀ : ℝ) + 1) ^ 2) +
      1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ) + 1) ^ 2)) :
    ∀ k, 1 ≤ k → k ≤ p₀ → (ub : WithTop ℝ) < FOdd k (N - k) := by
  intro k hk hkp
  have htail := (oddStraddleTail_elim hN).1 p₀
  have hdec' :
      1 / (96 * (((p₀ + 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - (p₀ + 1) : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ) + 1) ^ 2) := by
    push_cast; rw [show (p₀ : ℝ) + 1 + 1 = (p₀ : ℝ) + 2 by ring]; exact hdec
  rw [FOdd_def]
  refine lt_min ?_ ?_
  · refine lt_optSetVal_V1Odd_of_forall_lt hk (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_odd_of_V1 hk (by omega : k < N)
      (mem_V1OddSet_of_root hN (by omega) hc1 hc2 hu12 hv12 hq)
    have hg := htail k hkp hp₀ hdec'
    linarith
  · by_cases hk1 : k = 1
    · subst hk1; rw [V2OddSet_one_eq_empty, optSetVal_of_empty rfl]; exact WithTop.coe_lt_top ub
    · refine lt_optSetVal_V2Odd_of_forall_lt hk (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
      have hge := split_odd_of_V2 hk (by omega : k < N)
        (mem_V2OddSet_of_root hN (by omega) (by omega) hc1 hc2 hu12 hv12 hq)
      have hg := htail (k - 1) (by omega) hp₀ hdec'
      linarith

/-- Right convexity tail elimination for `FOdd`: eliminates all `p₀ + 1 ≤ k < N` at once. -/
theorem lt_FOdd_right_tail {N p₀ : ℕ} (hN : 2 ≤ N) (hp₀1 : 1 ≤ p₀) {ub : ℝ}
    (hinc : 1 / (96 * (((p₀ - 1 : ℕ) : ℝ) + 1) ^ 2) +
        1 / (96 * (2 * ((N - (p₀ - 1) : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / (96 * ((p₀ : ℝ) + 1) ^ 2) + 1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ) + 1) ^ 2))
    (hub : ub < 1 / (96 * ((p₀ : ℝ) + 1) ^ 2) +
      1 / (96 * (2 * ((N - p₀ : ℕ) : ℝ) + 1) ^ 2)) :
    ∀ k, p₀ + 1 ≤ k → k < N → (ub : WithTop ℝ) < FOdd k (N - k) := by
  intro k hpk hkN
  have htail := (oddStraddleTail_elim hN).2 p₀
  rw [FOdd_def]
  refine lt_min ?_ ?_
  · refine lt_optSetVal_V1Odd_of_forall_lt (by omega) (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_odd_of_V1 (by omega) hkN
      (mem_V1OddSet_of_root hN hkN hc1 hc2 hu12 hv12 hq)
    have hg := htail k (by omega) hkN hp₀1 hinc
    linarith
  · refine lt_optSetVal_V2Odd_of_forall_lt (by omega) (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
    have hge := split_odd_of_V2 (by omega) hkN
      (mem_V2OddSet_of_root hN (by omega) hkN hc1 hc2 hu12 hv12 hq)
    have hg := htail (k - 1) (by omega) (by omega) hp₀1 hinc
    linarith

/-! ### Decidable `checkStraddleEntry` and `checkRootBracket` Bridges onto `FEven` / `FOdd` -/

private lemma half_div_pos_of_gt {c : ℝ} (hc : 1 / 2 < c) (D : ℕ) :
    1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) := by
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hD1]; nlinarith [show (0 : ℝ) ≤ D by positivity]

private lemma left_cut_le_half_of_le {c : ℝ} (hc : c ≤ 1 / 2) (p : ℕ) :
    2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2 := by
  have hp1 : (0 : ℝ) < 2 * (p : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hp1]; nlinarith [show (0 : ℝ) ≤ p by positivity]

/-- Soundness of `checkStraddleEntry` for lower-bounding `optSetVal (V1EvenSet k m)` (`2 ≤ m`). -/
theorem lt_optSetVal_V1Even_of_cert {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {d lo1 hi1 lo2 hi2 numUb denUb : ℤ}
    (hcert : checkStraddleEntry k (2 * (m - 1)) d lo1 hi1 lo2 hi2 numUb denUb true = true) :
    ((numUb : ℝ) / (denUb : ℝ) : WithTop ℝ) < optSetVal (V1EvenSet k m) := by
  refine lt_optSetVal_V1Even_of_forall_lt hk (by omega) fun c hc1 hc2 hu12 hv12 hq ↦ ?_
  have hD : 1 ≤ 2 * (m - 1) := by omega
  have hu0 : 0 ≤ 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) := by positivity
  have hv34 : ((2 * (m - 1) : ℕ) * c + 3 / 4) / ((2 * (m - 1) : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) : ℕ) by positivity]
  have huv : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) <
      ((2 * (m - 1) : ℕ) * c + 3 / 4) / ((2 * (m - 1) : ℕ) + 1) := hu12.trans_lt (by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) : ℕ) by positivity])
  rw [straddleCost_eq_linearRem hk hD hu0 hu12 hv12 hv34 huv hq]
  exact (straddleQuad_cert_sound hcert hq).2.2 rfl

/-- Soundness of `checkStraddleEntry` for lower-bounding `optSetVal (V2EvenSet k m)`. -/
theorem lt_optSetVal_V2Even_of_cert {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {d lo1 hi1 lo2 hi2 numUb denUb : ℤ} {checkRight : Bool} (hd : 0 < d)
    (hcert : checkStraddleEntry (k - 1) (2 * m) d lo1 hi1 lo2 hi2 numUb denUb checkRight = true)
    (hsplit : checkRight = false → d ≤ 2 * lo2) :
    ((numUb : ℝ) / (denUb : ℝ) : WithTop ℝ) < optSetVal (V2EvenSet k m) := by
  refine lt_optSetVal_V2Even_of_forall_lt (by omega : 1 ≤ k) hm
    fun c hc1 hc2 hu12 hv12 hq ↦ ?_
  have hp : 1 ≤ k - 1 := by omega
  have hD : 1 ≤ 2 * m := by omega
  have hu0 : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) := by positivity
  have hv34 : ((2 * m : ℕ) * c + 3 / 4) / ((2 * m : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ (2 * m : ℕ) by positivity]
  have huv : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) <
      ((2 * m : ℕ) * c + 3 / 4) / ((2 * m : ℕ) + 1) := by
    have huc : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) < c := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hcv : c < ((2 * m : ℕ) * c + 3 / 4) / ((2 * m : ℕ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact huc.trans hcv
  rw [straddleCost_eq_linearRem hp hD hu0 hu12 hv12 hv34 huv hq]
  have hs := straddleQuad_cert_sound hcert hq
  cases checkRight
  · rcases hs.1 with ⟨h1a, h1b⟩ | ⟨h2a, _⟩
    · exact hs.2.1 h1a h1b
    · exfalso
      have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
      have hlo : (1 / 2 : ℝ) ≤ (lo2 : ℝ) / (d : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hd_r]
        have : (d : ℝ) ≤ 2 * (lo2 : ℝ) := by exact_mod_cast hsplit rfl
        linarith
      linarith
  · exact hs.2.2 rfl

/-- Soundness of `checkStraddleEntry` for lower-bounding `optSetVal (V1OddSet k m)`. -/
theorem lt_optSetVal_V1Odd_of_cert {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {d lo1 hi1 lo2 hi2 numUb denUb : ℤ}
    (hcert : checkStraddleEntry k (2 * (m - 1) + 1) d lo1 hi1 lo2 hi2 numUb denUb true = true) :
    ((numUb : ℝ) / (denUb : ℝ) : WithTop ℝ) < optSetVal (V1OddSet k m) := by
  refine lt_optSetVal_V1Odd_of_forall_lt hk hm fun c hc1 hc2 hu12 hv12 hq ↦ ?_
  have hD : 1 ≤ 2 * (m - 1) + 1 := by omega
  have hu0 : 0 ≤ 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) := by positivity
  have hv34 : ((2 * (m - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (m - 1) + 1 : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) + 1 : ℕ) by positivity]
  have huv : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) <
      ((2 * (m - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (m - 1) + 1 : ℕ) + 1) :=
    hu12.trans_lt (by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) + 1 : ℕ) by positivity])
  rw [straddleCost_eq_linearRem hk hD hu0 hu12 hv12 hv34 huv hq]
  exact (straddleQuad_cert_sound hcert hq).2.2 rfl

/-- Soundness of `checkStraddleEntry` for lower-bounding `optSetVal (V2OddSet k m)`. -/
theorem lt_optSetVal_V2Odd_of_cert {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {d lo1 hi1 lo2 hi2 numUb denUb : ℤ} {checkRight : Bool} (hd : 0 < d)
    (hcert : checkStraddleEntry (k - 1) (2 * m + 1) d lo1 hi1 lo2 hi2 numUb denUb checkRight = true)
    (hsplit : checkRight = false → d ≤ 2 * lo2) :
    ((numUb : ℝ) / (denUb : ℝ) : WithTop ℝ) < optSetVal (V2OddSet k m) := by
  refine lt_optSetVal_V2Odd_of_forall_lt (by omega : 1 ≤ k) hm
    fun c hc1 hc2 hu12 hv12 hq ↦ ?_
  have hp : 1 ≤ k - 1 := by omega
  have hD : 1 ≤ 2 * m + 1 := by omega
  have hu0 : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) := by positivity
  have hv34 : ((2 * m + 1 : ℕ) * c + 3 / 4) / ((2 * m + 1 : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ (2 * m + 1 : ℕ) by positivity]
  have huv : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) <
      ((2 * m + 1 : ℕ) * c + 3 / 4) / ((2 * m + 1 : ℕ) + 1) := by
    have huc : 2 * ((k - 1 : ℕ) : ℝ) * c / (2 * ((k - 1 : ℕ) : ℝ) + 1) < c := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hcv : c < ((2 * m + 1 : ℕ) * c + 3 / 4) / ((2 * m + 1 : ℕ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact huc.trans hcv
  rw [straddleCost_eq_linearRem hp hD hu0 hu12 hv12 hv34 huv hq]
  have hs := straddleQuad_cert_sound hcert hq
  cases checkRight
  · rcases hs.1 with ⟨h1a, h1b⟩ | ⟨h2a, _⟩
    · exact hs.2.1 h1a h1b
    · exfalso
      have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
      have hlo : (1 / 2 : ℝ) ≤ (lo2 : ℝ) / (d : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hd_r]
        have : (d : ℝ) ≤ 2 * (lo2 : ℝ) := by exact_mod_cast hsplit rfl
        linarith
      linarith
  · exact hs.2.2 rfl

/-- Upper bound on `FEven k m` (`2 ≤ m`) from a `V1` root bracket and `remLtInt`. -/
theorem FEven_lt_of_V1_bracket {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {d lo hi numLb denLb : ℤ} (hd : 0 < d) (hdenLb : 0 < denLb)
    (hlo_gt : d < 2 * lo) (hhi_lt : 4 * (k : ℤ) * hi ≤ (2 * (k : ℤ) + 1) * d)
    (hbr : checkRootBracket k (2 * (m - 1)) d lo hi = true)
    (hr1 : remLtInt k (2 * (m - 1)) lo d numLb denLb = true)
    (hr2 : remLtInt k (2 * (m - 1)) hi d numLb denLb = true) :
    FEven k m < ((numLb : ℝ) / (denLb : ℝ) : WithTop ℝ) := by
  obtain ⟨c, hclo, hchi, hq⟩ := exists_straddleRoot_of_bracket hbr
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hc12 : 1 / 2 < c := by
    have : (1 / 2 : ℝ) < (lo : ℝ) / (d : ℝ) := by
      have hlo_r : (d : ℝ) < 2 * (lo : ℝ) := by exact_mod_cast hlo_gt
      rw [div_lt_div_iff₀ (by norm_num) hd_r]; linarith
    exact this.trans hclo
  have hc_hi : c < (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) := by
    have : (hi : ℝ) / (d : ℝ) ≤ (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) := by
      have hhi_r : 4 * (k : ℝ) * (hi : ℝ) ≤ (2 * (k : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hhi_lt
      rw [div_le_div_iff₀ hd_r (by positivity)]; linarith
    exact hchi.trans_le this
  have hc34 : c < 3 / 4 := by
    have : (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    exact hc_hi.trans_le this
  have hu12 : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (k : ℝ) * c < 2 * (k : ℝ) + 1 := by
      have := hc_hi; rw [lt_div_iff₀ (by positivity)] at this; linarith
    linarith
  have hv12 := half_div_pos_of_gt hc12 (2 * (m - 1))
  have hreal := exists_symmSplitEven_of_straddleRoot (N := k + m) (by omega) (by omega)
    (by linarith) hc34 hu12
    (by simpa [show k + m - 1 - k = m - 1 by omega] using hv12)
    (by simpa [show k + m - 1 - k = m - 1 by omega] using hq)
  have hmem : 2 * straddleHalfCost k (2 * (m - 1))
      (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1))
      (((2 * (m - 1) : ℕ) * c + 3 / 4) / ((2 * (m - 1) : ℕ) + 1)) ∈ V1EvenSet k m := by
    simpa [show k + m - 1 - k = m - 1 by omega, show m - 1 + 1 = m by omega] using hreal.2.1 hc12
  have hu0 : 0 ≤ 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) := by positivity
  have hv34 : ((2 * (m - 1) : ℕ) * c + 3 / 4) / ((2 * (m - 1) : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) : ℕ) by positivity]
  have huv : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) <
      ((2 * (m - 1) : ℕ) * c + 3 / 4) / ((2 * (m - 1) : ℕ) + 1) :=
    hu12.trans_lt (by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) : ℕ) by positivity])
  have hrem := straddleCost_eq_linearRem hk (by omega : 1 ≤ 2 * (m - 1))
    hu0 hu12 hv12 hv34 huv hq
  have hlt := linearRem_lt_of_interval hd hdenLb hr1 hr2 hclo hchi
  rw [FEven_def]
  exact min_le_left _ _ |>.trans_lt
    (optSetVal_lt_of_mem_lt hmem (V1EvenSet_bddBelow k m) (hrem ▸ hlt))

/-- Upper bound on `FOdd k m` (`1 ≤ m`) from a `V1` root bracket and `remLtInt`. -/
theorem FOdd_lt_of_V1_bracket {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {d lo hi numLb denLb : ℤ} (hd : 0 < d) (hdenLb : 0 < denLb)
    (hlo_gt : d < 2 * lo) (hhi_lt : 4 * (k : ℤ) * hi ≤ (2 * (k : ℤ) + 1) * d)
    (hbr : checkRootBracket k (2 * (m - 1) + 1) d lo hi = true)
    (hr1 : remLtInt k (2 * (m - 1) + 1) lo d numLb denLb = true)
    (hr2 : remLtInt k (2 * (m - 1) + 1) hi d numLb denLb = true) :
    FOdd k m < ((numLb : ℝ) / (denLb : ℝ) : WithTop ℝ) := by
  obtain ⟨c, hclo, hchi, hq⟩ := exists_straddleRoot_of_bracket hbr
  have hd_r : (0 : ℝ) < d := Int.cast_pos.mpr hd
  have hc12 : 1 / 2 < c := by
    have : (1 / 2 : ℝ) < (lo : ℝ) / (d : ℝ) := by
      have hlo_r : (d : ℝ) < 2 * (lo : ℝ) := by exact_mod_cast hlo_gt
      rw [div_lt_div_iff₀ (by norm_num) hd_r]; linarith
    exact this.trans hclo
  have hc_hi : c < (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) := by
    have : (hi : ℝ) / (d : ℝ) ≤ (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) := by
      have hhi_r : 4 * (k : ℝ) * (hi : ℝ) ≤ (2 * (k : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hhi_lt
      rw [div_le_div_iff₀ hd_r (by positivity)]; linarith
    exact hchi.trans_le this
  have hc34 : c < 3 / 4 := by
    have : (2 * (k : ℝ) + 1) / (4 * (k : ℝ)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    exact hc_hi.trans_le this
  have hu12 : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (k : ℝ) * c < 2 * (k : ℝ) + 1 := by
      have := hc_hi; rw [lt_div_iff₀ (by positivity)] at this; linarith
    linarith
  have hv12 := half_div_pos_of_gt hc12 (2 * (m - 1) + 1)
  have hreal := exists_symmSplitOdd_of_straddleRoot (N := k + m) (by omega) (by omega)
    (by linarith) hc34 hu12
    (by simpa [show k + m - 1 - k = m - 1 by omega] using hv12)
    (by simpa [show k + m - 1 - k = m - 1 by omega] using hq)
  have hmem : 2 * straddleHalfCost k (2 * (m - 1) + 1)
      (2 * (k : ℝ) * c / (2 * (k : ℝ) + 1))
      (((2 * (m - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (m - 1) + 1 : ℕ) + 1)) ∈ V1OddSet k m := by
    simpa [show k + m - 1 - k = m - 1 by omega, show m - 1 + 1 = m by omega] using hreal.2.1 hc12
  have hu0 : 0 ≤ 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) := by positivity
  have hv34 : ((2 * (m - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (m - 1) + 1 : ℕ) + 1) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) + 1 : ℕ) by positivity]
  have huv : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) <
      ((2 * (m - 1) + 1 : ℕ) * c + 3 / 4) / ((2 * (m - 1) + 1 : ℕ) + 1) :=
    hu12.trans_lt (by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (2 * (m - 1) + 1 : ℕ) by positivity])
  have hrem := straddleCost_eq_linearRem hk (by omega : 1 ≤ 2 * (m - 1) + 1)
    hu0 hu12 hv12 hv34 huv hq
  have hlt := linearRem_lt_of_interval hd hdenLb hr1 hr2 hclo hchi
  rw [FOdd_def]
  exact min_le_left _ _ |>.trans_lt
    (optSetVal_lt_of_mem_lt hmem (V1OddSet_bddBelow k m) (hrem ▸ hlt))

end Papers.arxiv_2207_14152
