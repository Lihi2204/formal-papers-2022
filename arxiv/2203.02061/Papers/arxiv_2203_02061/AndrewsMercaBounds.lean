module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02061.Defs
public import Papers.arxiv_2203_02061.TruncatedPentagonalSeries

/-!
# Positivity, Monotonicity, and Threshold Bounds for $C_m(n)$, $M_k(n)$, and $\widetilde{P}_k(n)$

This module establishes the combinatorial sign, monotonicity, and exact threshold properties of
the Andrews–Garvan crank counts $C_m(n)$, the Andrews–Merca partition counts $M_k(n)$, and the
Xia–Zhao partition counts $\widetilde{P}_k(n)$ needed to deduce the linear inequalities and
strict-positivity characterizations in Cristina Ballantine and Mircea Merca, *Dyson's crank and
unimodal compositions* (`arXiv:2203.02061v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.crankCount_zero_nonneg`, `crankCount_one_nonneg`,
  `crankCount_two_nonneg_of_ne_one`, `crankCount_zero_pos`, `crankCount_one_pos_of_ne_one`,
  `crankCount_two_two`, `crankCount_two_pos`: non-negativity, boundary values, and strict
  positivity of $C_0(j)$, $C_1(j)$, and $C_2(j)$.
* `Papers.arxiv_2203_02061.andrewsMercaCount_mono`, `andrewsMercaCount_mono_le`,
  `xiaZhaoCount_mono`, `xiaZhaoCount_mono_le`: monotonicity $M_k(n - 1) \le M_k(n)$ and
  $\widetilde{P}_k(n - 1) \le \widetilde{P}_k(n)$ via explicit partition injections.
* `Papers.arxiv_2203_02061.andrewsMercaCount_eq_zero_of_lt`, `andrewsMercaCount_threshold`,
  `andrewsMercaCount_threshold_add_one`, `andrewsMercaCount_pos_of_le`,
  `two_le_andrewsMercaCount_of_add_two_le`: exact vanishing below $N_k = k(3k+1)/2$, threshold
  values $M_k(N_k) = M_k(N_k + 1) = 1$, and lower bound $M_k(r) \ge 2$ for $r \ge N_k + 2$.
* `Papers.arxiv_2203_02061.convCrankAM_nonneg`, `convCrankXZ_nonneg`,
  `convCrankAM_zero_threshold`, `convCrankAM_two_threshold_add_one`, `convCrankAM_pos_iff`:
  non-negativity of the Cauchy convolutions $\sum_{j=0}^n C_m(j) M_k(n - j)$ and
  $\sum_{j=0}^n C_m(j) \widetilde{P}_k(n - j)$ for $m \in \{0, 1, 2\}$, boundary vanishing at
  $(m, n) = (0, N_k)$ and $(m, n) = (2, N_k + 1)$, and the exact strict-positivity equivalence
  above $N_k$.

## Source correspondence

* `main.tex` lines 196–215 (Definition 2 & crank sign properties): `crankCount_zero_nonneg`,
  `crankCount_one_nonneg`, `crankCount_two_nonneg_of_ne_one`, `crankCount_zero_pos`,
  `crankCount_one_pos_of_ne_one`, `crankCount_two_two`, `crankCount_two_pos`.
* `main.tex` lines 232–238 (Corollary 1.3 non-strict and strict convolution bounds):
  `andrewsMercaCount_mono`, `andrewsMercaCount_eq_zero_of_lt`, `andrewsMercaCount_threshold`,
  `andrewsMercaCount_threshold_add_one`, `andrewsMercaCount_pos_of_le`,
  `two_le_andrewsMercaCount_of_add_two_le`, `convCrankAM_nonneg`, `convCrankAM_pos_iff`.
* `main.tex` lines 274–280 (Corollary 1.5 convolution bound): `xiaZhaoCount_mono`,
  `convCrankXZ_nonneg`.

## Formalization Notes

* In `main.tex` line 237 (Corollary 1.3, `arXiv:2203.02061v1`), strict inequality is stated for
  all $n \ge k(3k+1)/2$ and $m \in \{0, 1, 2\}$. Because $C_0(0) = 0$, $C_2(1) = -1$, and
  $M_k(N_k) = M_k(N_k + 1) = 1$ at $N_k = k(3k+1)/2$, the convolution $\sum_{j=0}^n C_m(j)
  M_k(n - j)$ vanishes at $(m, n) = (0, N_k)$ (`convCrankAM_zero_threshold`) and at
  $(m, n) = (2, N_k + 1)$ (`convCrankAM_two_threshold_add_one`), and is strictly positive for
  $n \ge N_k$ if and only if $(m = 0 \to N_k < n) \land (m = 2 \to n \ne N_k + 1)$
  (`convCrankAM_pos_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Positivity and Sign Structure of $C_m(j)$ (`crankCount`) -/

/-- For every $j \ge 0$, the positive-crank count $C_0(j)$ is non-negative. -/
theorem crankCount_zero_nonneg (j : ℕ) : 0 ≤ crankCount 0 j := by
  by_cases hj : j = 1
  · subst hj; simp
  · rw [crankCount_zero_of_ne_one hj]; exact Nat.cast_nonneg _

/-- For every $j \ge 0$, the non-negative-crank count $C_1(j)$ is non-negative. -/
theorem crankCount_one_nonneg (j : ℕ) : 0 ≤ crankCount 1 j := by
  by_cases hj : j = 1
  · subst hj; simp
  · rw [crankCount_one_of_ne_one hj]; exact Nat.cast_nonneg _

/-- For every $j \ne 1$, the zero-crank count $C_2(j)$ is non-negative. -/
theorem crankCount_two_nonneg_of_ne_one {j : ℕ} (hj : j ≠ 1) : 0 ≤ crankCount 2 j := by
  rw [crankCount_two_of_ne_one hj]; exact Nat.cast_nonneg _

private theorem partitionCrank_indiscrete {j : ℕ} (hj : 2 ≤ j) :
    partitionCrank (Nat.Partition.indiscrete j) = (j : ℤ) := by
  have hw : onesCount (Nat.Partition.indiscrete j) = 0 := by
    rw [onesCount_def, Nat.Partition.indiscrete_parts (by omega), Multiset.count_singleton]
    simp [show 1 ≠ j by omega]
  rw [partitionCrank_of_onesCount_eq_zero hw, Nat.Partition.largestPart_indiscrete]

/-- For every $j \ge 1$, the positive-crank count $C_0(j)$ is strictly positive. -/
theorem crankCount_zero_pos {j : ℕ} (hj : 1 ≤ j) : 0 < crankCount 0 j := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp
  · rw [crankCount_zero_of_ne_one (by omega), Nat.cast_pos, Finset.card_pos]
    refine ⟨Nat.Partition.indiscrete j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [partitionCrank_indiscrete hj2]; omega

/-- For every $j \ne 1$, the non-negative-crank count $C_1(j)$ is strictly positive. -/
theorem crankCount_one_pos_of_ne_one {j : ℕ} (hj : j ≠ 1) : 0 < crankCount 1 j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have h0 : 0 < crankCount 0 j := crankCount_zero_pos (by omega)
    have h2 : 0 ≤ crankCount 2 j := crankCount_two_nonneg_of_ne_one hj
    have hsub := crankCount_two_eq_sub j
    omega

/-- No partition of $2$ has Andrews–Garvan crank equal to $0$: $(2)$ has crank $2$ and $(1, 1)$
has crank $-2$, so $C_2(2) = 0$. -/
@[simp]
theorem crankCount_two_two : crankCount 2 2 = 0 := by
  rw [crankCount_two_of_ne_one (by decide), Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _
  rcases Nat.eq_zero_or_pos (onesCount p) with hw0 | hwpos
  · rw [partitionCrank_of_onesCount_eq_zero hw0]
    have hpos : 0 < p.largestPart := Nat.Partition.largestPart_pos (by decide) p
    omega
  · have h1 : 1 ∈ p.parts := Multiset.count_pos.mp (onesCount_def p ▸ hwpos)
    have hcons : 1 ::ₘ p.parts.erase 1 = p.parts := Multiset.cons_erase h1
    have hsum : (p.parts.erase 1).sum = 1 := by
      have hs := congrArg Multiset.sum hcons
      rw [Multiset.sum_cons, p.parts_sum] at hs; omega
    have hall : ∀ z ∈ p.parts, z ≤ 1 := by
      intro z hz
      rw [← hcons, Multiset.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_rfl
      · have hle := Multiset.le_sum_of_mem hz'; omega
    have hmu : partsGtOnesCount p = 0 := by
      rw [partsGtOnesCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz; have := hall z hz; omega
    rw [partitionCrank_of_onesCount_pos hwpos, hmu]; omega

/-- For every $j \ge 3$, the two-row hook partition $(j - 1, 1)$ has crank $0$, so
$C_2(j) > 0$. -/
theorem crankCount_two_pos {j : ℕ} (hj : 3 ≤ j) : 0 < crankCount 2 j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  rw [crankCount_two_of_ne_one (by omega), Nat.cast_pos, Finset.card_pos]
  let p : (m + 3).Partition := TauCeti.Nat.Partition.singletonSecondRow (m + 1)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hp_parts : p.parts = {m + 2, 1} :=
    TauCeti.Nat.Partition.singletonSecondRow_parts (m + 1)
  have hw : onesCount p = 1 := by
    rw [onesCount_def, hp_parts, Multiset.insert_eq_cons, Multiset.count_cons_of_ne (by omega),
      Multiset.count_singleton_self]
  have hmu : partsGtOnesCount p = 1 := by
    rw [partsGtOnesCount_def, hw, hp_parts, Multiset.insert_eq_cons,
      Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_singleton]
    simp
  rw [partitionCrank_of_onesCount_pos (by omega), hw, hmu]; rfl

/-! ### Section 2: Monotonicity of $M_k(n)$ and $\widetilde{P}_k(n)$ -/

private def incLargestPart {m : ℕ} (p : m.Partition) : (m + 1).Partition where
  parts := (p.largestPart + 1) ::ₘ p.parts.erase p.largestPart
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Nat.succ_pos _
    · exact p.parts_pos (Multiset.mem_of_mem_erase hx')
  parts_sum := by
    rw [Multiset.sum_cons]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.Partition.largestPart_zero, Nat.Partition.partition_zero_parts p]
      rfl
    · have hcons := congrArg Multiset.sum
        (Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hm p))
      rw [Multiset.sum_cons, p.parts_sum] at hcons
      omega

private theorem largestPart_incLargestPart {m : ℕ} (p : m.Partition) :
    (incLargestPart p).largestPart = p.largestPart + 1 := by
  rw [Nat.Partition.largestPart_eq_iff (Nat.succ_pos _)]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · exact (Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase ha')).trans
      (Nat.le_succ _)

private theorem incLargestPart_injective (m : ℕ) :
    Function.Injective (incLargestPart (m := m)) := by
  intro p₁ p₂ heq
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim p₁ p₂
  · have hL : p₁.largestPart = p₂.largestPart := by
      have h := congrArg Nat.Partition.largestPart heq
      rw [largestPart_incLargestPart, largestPart_incLargestPart] at h
      exact Nat.succ.inj h
    have hparts := congrArg Nat.Partition.parts heq
    dsimp [incLargestPart] at hparts
    rw [hL, Multiset.cons_inj_right] at hparts
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hm p₁), hL, hparts,
      Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hm p₂)]

/-- **Monotonicity of $M_k(n)$**: for $k \ge 1$ and $n \ge 1$, incrementing a copy of the largest
part injects `andrewsMercaSet k (n - 1)` into `andrewsMercaSet k n`, so
$M_k(n - 1) \le M_k(n)$. -/
theorem andrewsMercaCount_mono {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    andrewsMercaCount k (n - 1) ≤ andrewsMercaCount k n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, andrewsMercaCount_def, andrewsMercaCount_def]
  refine Finset.card_le_card_of_injOn incLargestPart (fun p hp ↦ ?_)
    (incLargestPart_injective m).injOn
  rw [Finset.mem_coe, mem_andrewsMercaSet_iff, isAndrewsMercaPartition_iff] at hp ⊢
  obtain ⟨hall, hnk, hcard⟩ := hp
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨hx_mem, hkx⟩ := Multiset.mem_filter.mp hx
  have hm_pos : 0 < m :=
    (Nat.zero_lt_of_lt (lt_of_le_of_lt hk hkx)).trans_le (p.le_of_mem_parts hx_mem)
  have hL_mem : p.largestPart ∈ p.parts := Nat.Partition.largestPart_mem_parts hm_pos p
  have hkL : k < p.largestPart := hkx.trans_le (Nat.Partition.le_largestPart_of_mem hx_mem)
  have hcons : p.largestPart ::ₘ p.parts.erase p.largestPart = p.parts :=
    Multiset.cons_erase hL_mem
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hik
    exact Multiset.mem_cons_of_mem
      ((Multiset.mem_erase_of_ne (by omega : i ≠ p.largestPart)).mpr (hall i hi1 hik))
  · intro hk_mem
    rcases Multiset.mem_cons.mp hk_mem with heq | hk_er
    · omega
    · exact hnk (Multiset.mem_of_mem_erase hk_er)
  · have hlt_eq :
        ((incLargestPart p).parts.filter (· < k)).card = (p.parts.filter (· < k)).card := by
      dsimp [incLargestPart]
      conv_rhs => rw [← hcons]
      rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
    have hgt_eq :
        ((incLargestPart p).parts.filter (k < ·)).card = (p.parts.filter (k < ·)).card := by
      dsimp [incLargestPart]
      conv_rhs => rw [← hcons]
      rw [Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ hkL,
        Multiset.card_cons, Multiset.card_cons]
    rw [hlt_eq, hgt_eq]
    exact hcard

/-- Multi-step monotonicity of $M_k$: for $k \ge 1$ and $a \le b$, $M_k(a) \le M_k(b)$. -/
theorem andrewsMercaCount_mono_le {k a b : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) :
    andrewsMercaCount k a ≤ andrewsMercaCount k b := by
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih => exact ih.trans (by simpa using andrewsMercaCount_mono hk (Nat.succ_pos b))

private def insertOnePart {m : ℕ} (p : m.Partition) : (m + 1).Partition where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Nat.one_pos
    · exact p.parts_pos hx'
  parts_sum := by
    rw [Multiset.sum_cons, p.parts_sum, Nat.add_comm]

private theorem insertOnePart_injective (m : ℕ) :
    Function.Injective (insertOnePart (m := m)) := by
  intro p₁ p₂ heq
  have hparts := congrArg Nat.Partition.parts heq
  dsimp [insertOnePart] at hparts
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hparts)

/-- **Monotonicity of $\widetilde{P}_k(n)$**: for $k \ge 1$ and $n \ge 1$, inserting a part equal
to $1$ injects `xiaZhaoSet k (n - 1)` into `xiaZhaoSet k n`, so
$\widetilde{P}_k(n - 1) \le \widetilde{P}_k(n)$. -/
theorem xiaZhaoCount_mono {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    xiaZhaoCount k (n - 1) ≤ xiaZhaoCount k n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, xiaZhaoCount_def, xiaZhaoCount_def]
  refine Finset.card_le_card_of_injOn insertOnePart (fun p hp ↦ ?_)
    (insertOnePart_injective m).injOn
  rw [Finset.mem_coe, mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff] at hp ⊢
  obtain ⟨hall, y, hy, hky, hmin, hcnt⟩ := hp
  refine ⟨fun i hi1 hik ↦ Multiset.mem_cons_of_mem (hall i hi1 hik),
    y, Multiset.mem_cons_of_mem hy, hky, ?_, ?_⟩
  · intro z hz hkz
    rcases Multiset.mem_cons.mp hz with rfl | hz'
    · omega
    · exact hmin z hz' hkz
  · dsimp [insertOnePart]
    rwa [Multiset.count_cons_of_ne (by omega)]

/-- Multi-step monotonicity of $\widetilde{P}_k$: for $k \ge 1$ and $a \le b$,
$\widetilde{P}_k(a) \le \widetilde{P}_k(b)$. -/
theorem xiaZhaoCount_mono_le {k a b : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) :
    xiaZhaoCount k a ≤ xiaZhaoCount k b := by
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih => exact ih.trans (by simpa using xiaZhaoCount_mono hk (Nat.succ_pos b))

/-! ### Section 3: Exact Threshold Values of $M_k(r)$ at $k(3k+1)/2$ -/

private theorem choose_two_add_mul_eq_threshold {k : ℕ} (hk : 1 ≤ k) :
    k.choose 2 + (k + 1) * k = k * (3 * k + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have hmul : (m + 1) * m = 2 * t := by rw [Nat.mul_comm]; linarith
  have h1 : (m + 1) * m / 2 = t := by rw [hmul]; omega
  have h2 : (m + 1) * (3 * (m + 1) + 1) = 2 * (t + (m + 1 + 1) * (m + 1)) := by linarith
  rw [h1, h2]
  omega

private theorem exp_andrewsMercaSeries {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    k.choose 2 + (k + 1) * (k + s) = k * (3 * k + 1) / 2 + (k + 1) * s := by
  rw [Nat.mul_add, ← Nat.add_assoc, choose_two_add_mul_eq_threshold hk]

private theorem hasSum_coeff_andrewsMercaSeries {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    HasSum (fun s : ℕ ↦ PowerSeries.coeff r
        ((PowerSeries.X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2 + (k + 1) * s) *
          (Ring.inverse (finiteQPoch (k + s)) *
            QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (k + s - 1) (k - 1))))
      (andrewsMercaCount k r : ℤ) := by
  have hs := hasSum_andrewsMercaSeries hk
  rw [WithPiTopology.hasSum_iff_hasSum_coeff] at hs
  have hsr := hs r
  rw [coeff_andrewsMercaSeries] at hsr
  refine hsr.congr_fun fun s ↦ ?_
  rw [exp_andrewsMercaSeries hk s, mul_assoc]

/-- Below the pentagonal threshold $N_k = k(3k+1)/2$, no Andrews–Merca partition exists:
$M_k(r) = 0$ for all $k \ge 1$ and $r < k(3k+1)/2$. -/
theorem andrewsMercaCount_eq_zero_of_lt {k r : ℕ} (hk : 1 ≤ k) (hr : r < k * (3 * k + 1) / 2) :
    andrewsMercaCount k r = 0 := by
  have hs := hasSum_coeff_andrewsMercaSeries hk r
  have h0 : HasSum (fun _ : ℕ ↦ (0 : ℤ)) 0 := hasSum_zero
  have heq : (andrewsMercaCount k r : ℤ) = 0 := by
    refine hs.unique (h0.congr_fun fun s ↦ ?_)
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ k * (3 * k + 1) / 2 + (k + 1) * s ≤ r by omega]
  exact Nat.cast_eq_zero.mp heq

private theorem andrewsMercaCount_threshold_add {k d : ℕ} (hk : 1 ≤ k) (hd : d < k + 1) :
    andrewsMercaCount k (k * (3 * k + 1) / 2 + d) = #(Nat.Partition.restricted d (· ≤ k)) := by
  have hs := hasSum_coeff_andrewsMercaSeries hk (k * (3 * k + 1) / 2 + d)
  have hsingle := hasSum_single (0 : ℕ) (f := fun s : ℕ ↦ PowerSeries.coeff
      (k * (3 * k + 1) / 2 + d)
      ((PowerSeries.X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2 + (k + 1) * s) *
        (Ring.inverse (finiteQPoch (k + s)) *
          QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (k + s - 1) (k - 1)))) fun s hs0 ↦ by
    rw [PowerSeries.coeff_X_pow_mul']
    have hmul : k + 1 ≤ (k + 1) * s := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hs0)
    simp [show ¬ k * (3 * k + 1) / 2 + (k + 1) * s ≤ k * (3 * k + 1) / 2 + d by omega]
  have heq := hs.unique hsingle
  simp only [Nat.mul_zero, Nat.add_zero, QAnalogue.qBinom_self, mul_one,
    PowerSeries.coeff_X_pow_mul', Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
    coeff_ringInverse_finiteQPoch] at heq
  exact Nat.cast_injective heq

/-- At the exact pentagonal threshold $N_k = k(3k+1)/2$, $M_k(N_k) = 1$ for every $k \ge 1$. -/
theorem andrewsMercaCount_threshold {k : ℕ} (hk : 1 ≤ k) :
    andrewsMercaCount k (k * (3 * k + 1) / 2) = 1 := by
  simpa [Nat.Partition.restricted] using andrewsMercaCount_threshold_add hk (Nat.succ_pos k)

/-- One step above the pentagonal threshold $N_k = k(3k+1)/2$, $M_k(N_k + 1) = 1$ for every
$k \ge 1$. -/
theorem andrewsMercaCount_threshold_add_one {k : ℕ} (hk : 1 ≤ k) :
    andrewsMercaCount k (k * (3 * k + 1) / 2 + 1) = 1 := by
  rw [andrewsMercaCount_threshold_add hk (by omega : 1 < k + 1)]
  have huniv : Nat.Partition.restricted 1 (· ≤ k) = Finset.univ := by
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x hx
    rw [Nat.Partition.partition_one_parts p, Multiset.mem_singleton] at hx
    omega
  rw [huniv, Finset.card_univ]
  exact Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 1, fun p ↦ Nat.Partition.ext
    (by rw [Nat.Partition.partition_one_parts p, Nat.Partition.indiscrete_parts (by decide)])⟩

/-- For every $k \ge 1$ and $r \ge k(3k+1)/2$, $M_k(r) \ge 1$. -/
theorem andrewsMercaCount_pos_of_le {k r : ℕ} (hk : 1 ≤ k) (hr : k * (3 * k + 1) / 2 ≤ r) :
    1 ≤ andrewsMercaCount k r := by
  calc 1 = andrewsMercaCount k (k * (3 * k + 1) / 2) := (andrewsMercaCount_threshold hk).symm
    _ ≤ andrewsMercaCount k r := andrewsMercaCount_mono_le hk hr

/-- Two or more steps above the pentagonal threshold $N_k = k(3k+1)/2$, $M_k(r) \ge 2$ for every
$k \ge 1$ and $r \ge N_k + 2$. -/
theorem two_le_andrewsMercaCount_of_add_two_le {k r : ℕ} (hk : 1 ≤ k)
    (hr : k * (3 * k + 1) / 2 + 2 ≤ r) :
    2 ≤ andrewsMercaCount k r := by
  refine le_trans ?_ (andrewsMercaCount_mono_le hk hr)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · change 2 ≤ andrewsMercaCount 1 4
    rw [andrewsMercaCount_def]
    let p₁ : (4 : ℕ).Partition := ⟨{4}, by decide, by decide⟩
    let p₂ : (4 : ℕ).Partition := ⟨{2, 2}, by decide, by decide⟩
    have hp₁ : p₁ ∈ andrewsMercaSet 1 4 := by
      rw [mem_andrewsMercaSet_iff, isAndrewsMercaPartition_iff]
      exact ⟨fun _ h1 h2 ↦ by omega, by decide, by decide⟩
    have hp₂ : p₂ ∈ andrewsMercaSet 1 4 := by
      rw [mem_andrewsMercaSet_iff, isAndrewsMercaPartition_iff]
      exact ⟨fun _ h1 h2 ↦ by omega, by decide, by decide⟩
    have hne : p₁ ≠ p₂ := fun h ↦ absurd (congrArg (fun p ↦ p.parts.card) h) (by decide)
    exact Finset.one_lt_card_iff.mpr ⟨p₁, p₂, hp₁, hp₂, hne⟩
  · rw [andrewsMercaCount_threshold_add hk (by omega : 2 < k + 1)]
    let q₁ : (2 : ℕ).Partition := ⟨{2}, by decide, by decide⟩
    let q₂ : (2 : ℕ).Partition := ⟨{1, 1}, by decide, by decide⟩
    have hq₁ : q₁ ∈ Nat.Partition.restricted 2 (· ≤ k) := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      have hx2 : x = 2 := by simpa [q₁] using hx
      omega
    have hq₂ : q₂ ∈ Nat.Partition.restricted 2 (· ≤ k) := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      have hx1 : x = 1 := by simpa [q₂] using hx
      omega
    have hne : q₁ ≠ q₂ := fun h ↦ absurd (congrArg (fun p ↦ p.parts.card) h) (by decide)
    exact Finset.one_lt_card_iff.mpr ⟨q₁, q₂, hq₁, hq₂, hne⟩

/-! ### Section 4: Convolution Non-Negativity and Exact Strict-Positivity Equivalence -/

private theorem sum_crankCount_two_split (A : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), crankCount 2 j * (A (n - j) : ℤ) =
      ((A n : ℤ) - (A (n - 1) : ℤ)) +
        ∑ j ∈ Finset.range (n - 1), crankCount 2 (j + 2) * (A (n - (j + 2)) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, crankCount_two_zero, one_mul, Nat.zero_add, Nat.add_sub_cancel_right,
    crankCount_two_one, neg_one_mul]
  ring

private theorem convCrank_nonneg_of_mono (A : ℕ → ℕ) (hmono : ∀ r, 1 ≤ r → A (r - 1) ≤ A r)
    {m n : ℕ} (hn : 1 ≤ n) (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 ≤ ∑ j ∈ Finset.range (n + 1), crankCount m j * (A (n - j) : ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (crankCount_zero_nonneg j) (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (crankCount_one_nonneg j) (Nat.cast_nonneg _)
  · rw [sum_crankCount_two_split A hn]
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (crankCount_two_nonneg_of_ne_one (by omega)) (Nat.cast_nonneg _))
    have hle := hmono n hn
    omega

/-- **Non-negativity of the Andrews–Merca crank convolution**: for $k \ge 1$, $n \ge 1$, and
$m \in \{0, 1, 2\}$, $\sum_{j=0}^n C_m(j) M_k(n - j) \ge 0$. -/
theorem convCrankAM_nonneg {m k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 ≤ ∑ j ∈ Finset.range (n + 1), crankCount m j * (andrewsMercaCount k (n - j) : ℤ) :=
  convCrank_nonneg_of_mono (andrewsMercaCount k) (fun _ ↦ andrewsMercaCount_mono hk) hn hm

/-- **Non-negativity of the Xia–Zhao crank convolution**: for $k \ge 1$, $n \ge 1$, and
$m \in \{0, 1, 2\}$, $\sum_{j=0}^n C_m(j) \widetilde{P}_k(n - j) \ge 0$. -/
theorem convCrankXZ_nonneg {m k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 ≤ ∑ j ∈ Finset.range (n + 1), crankCount m j * (xiaZhaoCount k (n - j) : ℤ) :=
  convCrank_nonneg_of_mono (xiaZhaoCount k) (fun _ ↦ xiaZhaoCount_mono hk) hn hm

private theorem two_le_threshold {k : ℕ} (hk : 1 ≤ k) : 2 ≤ k * (3 * k + 1) / 2 := by
  have h4 : 4 ≤ k * (3 * k + 1) := by nlinarith
  omega

/-- At $(m, n) = (0, k(3k+1)/2)$, the convolution $\sum_{j=0}^{N_k} C_0(j) M_k(N_k - j)$ vanishes
for every $k \ge 1$. -/
theorem convCrankAM_zero_threshold {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k * (3 * k + 1) / 2 + 1),
      crankCount 0 j * (andrewsMercaCount k (k * (3 * k + 1) / 2 - j) : ℤ) = 0 := by
  have hN : 2 ≤ k * (3 * k + 1) / 2 := two_le_threshold hk
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [andrewsMercaCount_eq_zero_of_lt hk (by omega)]; simp

/-- At $(m, n) = (2, k(3k+1)/2 + 1)$, the convolution
$\sum_{j=0}^{N_k + 1} C_2(j) M_k(N_k + 1 - j)$ vanishes for every $k \ge 1$. -/
theorem convCrankAM_two_threshold_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k * (3 * k + 1) / 2 + 2),
      crankCount 2 j * (andrewsMercaCount k (k * (3 * k + 1) / 2 + 1 - j) : ℤ) = 0 := by
  have hN : 2 ≤ k * (3 * k + 1) / 2 := two_le_threshold hk
  rw [show k * (3 * k + 1) / 2 + 2 = (k * (3 * k + 1) / 2 + 1) + 1 by omega,
    sum_crankCount_two_split (andrewsMercaCount k) (by omega), Nat.add_sub_cancel,
    andrewsMercaCount_threshold_add_one hk, andrewsMercaCount_threshold hk, sub_self, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [andrewsMercaCount_eq_zero_of_lt hk (by omega)]; simp

/-- **Exact strict-positivity characterization of the Andrews–Merca crank convolution** above the
pentagonal threshold $N_k = k(3k+1)/2$: for $k \ge 1$, $n \ge N_k$, and $m \in \{0, 1, 2\}$,
$\sum_{j=0}^n C_m(j) M_k(n - j) > 0$ holds if and only if $(m = 0 \to N_k < n)$ and
$(m = 2 \to n \ne N_k + 1)$. -/
theorem convCrankAM_pos_iff {m k n : ℕ} (hk : 1 ≤ k) (hn : k * (3 * k + 1) / 2 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 < (∑ j ∈ Finset.range (n + 1), crankCount m j * (andrewsMercaCount k (n - j) : ℤ)) ↔
      (m = 0 → k * (3 * k + 1) / 2 < n) ∧ (m = 2 → n ≠ k * (3 * k + 1) / 2 + 1) := by
  set N := k * (3 * k + 1) / 2
  have hN : 2 ≤ N := two_le_threshold hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · simp only [true_implies, reduceCtorEq, false_implies, and_true]
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra! hle
      obtain rfl : n = N := le_antisymm hle hn
      rw [convCrankAM_zero_threshold hk] at hpos
      exact lt_irrefl 0 hpos
    · refine Finset.sum_pos'
        (fun j _ ↦ mul_nonneg (crankCount_zero_nonneg j) (Nat.cast_nonneg _))
        ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      have hM : 1 ≤ andrewsMercaCount k (n - 1) := andrewsMercaCount_pos_of_le hk (by omega)
      rw [crankCount_zero_one, one_mul]; omega
  · simp only [Nat.one_ne_zero, false_implies, Nat.reduceEqDiff, and_self, iff_true]
    refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (crankCount_one_nonneg j) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    have hM : 1 ≤ andrewsMercaCount k n := andrewsMercaCount_pos_of_le hk hn
    rw [crankCount_one_zero, one_mul, Nat.sub_zero]; omega
  · simp only [OfNat.ofNat_ne_zero, false_implies, true_implies, true_and]
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro hpos rfl
      rw [show N + 1 + 1 = N + 2 by rfl, convCrankAM_two_threshold_add_one hk] at hpos
      exact lt_irrefl 0 hpos
    · rw [sum_crankCount_two_split (andrewsMercaCount k) (by omega)]
      have htail_nonneg : 0 ≤ ∑ j ∈ Finset.range (n - 1),
          crankCount 2 (j + 2) * (andrewsMercaCount k (n - (j + 2)) : ℤ) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (crankCount_two_nonneg_of_ne_one (by omega)) (Nat.cast_nonneg _)
      rcases eq_or_lt_of_le hn with rfl | hgt1
      · rw [andrewsMercaCount_threshold hk, andrewsMercaCount_eq_zero_of_lt hk (by omega)]; omega
      · rcases eq_or_lt_of_le (by omega : N + 2 ≤ n) with rfl | hgt3
        · have h2 : 2 ≤ andrewsMercaCount k (N + 2) :=
            two_le_andrewsMercaCount_of_add_two_le hk le_rfl
          have h1 : andrewsMercaCount k (N + 2 - 1) = 1 := by
            simpa using andrewsMercaCount_threshold_add_one hk
          rw [h1]; omega
        · have hdiff : 0 ≤ (andrewsMercaCount k n : ℤ) - (andrewsMercaCount k (n - 1) : ℤ) := by
            have := andrewsMercaCount_mono hk (by omega : 1 ≤ n); omega
          have htail_pos : 0 < ∑ j ∈ Finset.range (n - 1),
              crankCount 2 (j + 2) * (andrewsMercaCount k (n - (j + 2)) : ℤ) := by
            refine Finset.sum_pos'
              (fun j _ ↦ mul_nonneg (crankCount_two_nonneg_of_ne_one (by omega))
                (Nat.cast_nonneg _))
              ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
            exact mul_pos (crankCount_two_pos (by decide))
              (Nat.cast_pos.mpr (andrewsMercaCount_pos_of_le hk (by omega)))
          omega

end Papers.arxiv_2203_02061
