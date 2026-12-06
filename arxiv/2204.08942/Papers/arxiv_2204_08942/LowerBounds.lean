/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.BlockBalance
public import Papers.arxiv_2204_08942.WeightObstruction

/-!
# Lower Bounds on the Binary Rank of Complement Circulant Block Diagonal Matrices

Lower bounds separating the binary rank from the linear rank for complements of
`(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block diagonal matrices
(`Papers.arxiv_2204_08942.circulantBlockDiag`) and single-block circulant matrices `D_{n, k}`
(`Papers.arxiv_2204_08942.circulantZeros`), via rectangle balance, rational block-weight
obstructions, and prime-regularity counting, together with machine-checked disproofs of two
boundary omissions in the source text.

## Main declarations

- `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_eq_add_gcd`,
  `Papers.arxiv_2204_08942.erratum_thm_ni_eq_ki_add_di_counterexample`,
  `Papers.arxiv_2204_08942.rank_add_one_le_or_exists_rect_weight_lt`,
  `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_dvd`.
- `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank`,
  `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_gcd_eq`,
  `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_circulantZeros`,
  `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_of_prime_sub`,
  `Papers.arxiv_2204_08942.erratum_thm_prime_counterexample`,
  `Papers.arxiv_2204_08942.lowerBounds_multiBlock_rat_witness`.

## Source correspondence

- `circulant_block.tex` (Section 4, `circulant_block.tex:802-928`, `arXiv:2204.08942v2`):
  - Theorem 4.6 (`circulant_block.tex:807-823`):
    `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_eq_add_gcd`,
    `Papers.arxiv_2204_08942.erratum_thm_ni_eq_ki_add_di_counterexample`.
  - Lemma 4.7 (`circulant_block.tex:827-853`):
    `Papers.arxiv_2204_08942.rank_add_one_le_or_exists_rect_weight_lt`.
  - Theorem 1.6 (`circulant_block.tex:273-278, 858-873`):
    `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_dvd`.
  - Theorem 4.8 (`circulant_block.tex:877-891`):
    `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank`.
  - Theorem 4.9 (`circulant_block.tex:895-906`):
    `Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_gcd_eq`.
  - Theorem 1.7 (`circulant_block.tex:282-284, 910-915`):
    `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_circulantZeros`.
  - Theorem 4.10 (`circulant_block.tex:919-928`):
    `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_of_prime_sub`,
    `Papers.arxiv_2204_08942.erratum_thm_prime_counterexample`.

## Formalization notes

- Theorem 4.6 (`circulant_block.tex:807-823`) omits `k_j > 0` on block `j` with
  `n_j = k_j + gcd(n_j, k_j)` and `gcd(n_j, k_j) > 1`: at `m = 1, k_1 = 0, n_1 = 2`, the
  complement is all-ones with `binaryRank = rank = 1`
  (`Papers.arxiv_2204_08942.erratum_thm_ni_eq_ki_add_di_counterexample`), repaired by `0 < k j`
  (`Papers.arxiv_2204_08942.rank_add_one_le_binaryRank_of_eq_add_gcd`).
- Theorem 4.10 (`circulant_block.tex:919-928`) omits `k = 1 ∨ ∀ i, k < n i`: at
  `m = 2, k = 2, n = (2, 2)`, `n - k = 2` is prime and `min(rank + 1, n) = 3 > 2 = binaryRank`
  (`Papers.arxiv_2204_08942.erratum_thm_prime_counterexample`), repaired in
  `Papers.arxiv_2204_08942.min_rank_add_one_le_binaryRank_of_prime_sub`.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators Fin.NatCast

/-! ### Binary rank versus linear rank for circulant block diagonal complements -/

section MainLowerBounds

private lemma ncard_pos_of_nonempty {α : Type*} [Finite α] {S : Set α} (h : S.Nonempty) :
    0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr h

private lemma exists_ne_of_one_lt_ncard {α : Type*} [Finite α] {S : Set α} (h : 1 < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  classical
  rw [Set.ncard_eq_toFinset_card S, Finset.one_lt_card_iff] at h; obtain ⟨x, y, hx, hy, hne⟩ := h
  exact ⟨x, (Set.Finite.mem_toFinset _).mp hx, y, (Set.Finite.mem_toFinset _).mp hy, hne⟩

private lemma nonempty_of_isOnesRectPartition_binaryRank
    {R α β : Type*} [Fintype α] [Fintype β] [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix α β R} {A : Fin M.binaryRank → Set α} {B : Fin M.binaryRank → Set β}
    (hP : M.IsOnesRectPartition M.binaryRank A B) (l : Fin M.binaryRank) :
    (A l).Nonempty ∧ (B l).Nonempty := by
  let emb : Fin 1 ↪ Fin M.binaryRank := ⟨fun _ ↦ l, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hpeel := hP.binaryRank_sub_sum_rectMatrix_add_le emb; rw [Fin.sum_univ_one] at hpeel
  change (M - rectMatrix (A l) (B l)).binaryRank + 1 ≤ M.binaryRank at hpeel
  refine ⟨Set.nonempty_iff_ne_empty.mpr fun hA0 ↦ ?_, Set.nonempty_iff_ne_empty.mpr fun hB0 ↦ ?_⟩
  · rw [show rectMatrix (R := R) (A l) (B l) = 0 from ext fun _ _ ↦ rectMatrix_apply_of_not_mem
      fun h ↦ by rw [hA0] at h; exact h.1, sub_zero] at hpeel; omega
  · rw [show rectMatrix (R := R) (A l) (B l) = 0 from ext fun _ _ ↦ rectMatrix_apply_of_not_mem
      fun h ↦ by rw [hB0] at h; exact h.2, sub_zero] at hpeel; omega

private lemma not_exists_int_mul_of_pos_of_lt {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {S N : R} (hS : 0 < S) (hSN : S < N) :
    ¬ ∃ z : ℤ, S = (z : R) * N := by
  rintro ⟨z, hz⟩; have hN := hS.trans hSN
  rcases le_or_gt z 0 with hz0 | hz1
  · exact (hz.trans_le (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hz0) hN.le)).not_gt hS
  · have hz_ge1 : (1 : R) ≤ (z : R) := by exact_mod_cast Int.add_one_le_iff.mpr hz1
    have hge_N : N ≤ (z : R) * N := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hz_ge1 hN.le
    exact hSN.not_ge (hge_N.trans hz.symm.le)

private lemma circulantBlockDiag_ne_allOnes_of_lt {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {m : ℕ} {k n : Fin m → ℕ} {i : Fin m} (hlt : k i < n i) :
    circulantBlockDiag R k n ≠ Matrix.of fun _ _ ↦ 1 := fun hones ↦ by
  have : NeZero (n i) := ⟨((Nat.zero_le _).trans_lt hlt).ne'⟩
  have hentry := congrFun (congrFun hones ⟨i, 0⟩) ⟨i, ⟨k i, hlt⟩⟩
  rw [circulantBlockDiag_apply_eq, of_apply, circulantZeros_sub_apply R hlt.le, sub_zero,
    ite_eq_right (Nat.lt_irrefl (k i))] at hentry
  exact zero_ne_one hentry

private lemma row_eq_of_ones_eq {R α β : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix α β R} (hM : M.IsZeroOne) {i₁ i₂ : α}
    (hset : {j : β | M i₁ j = 1} = {j : β | M i₂ j = 1}) : M.row i₁ = M.row i₂ := by
  ext j; simp only [row_apply]
  rcases hM i₁ j with h0 | h1
  · exact h0.trans ((hM.eq_zero_iff_ne_one i₂ j).mpr fun h1' ↦
      one_ne_zero (((Set.ext_iff.mp hset j).mpr h1').symm.trans h0)).symm
  · rw [h1, (Set.ext_iff.mp hset j).mp h1]

private lemma ncard_right_eq_one_of_ncard_left_eq_reg {R α β : Type*} [Finite α] [Finite β]
    [Zero R] [One R] [NeZero (1 : R)] {M : Matrix α β R} {q : ℕ} (hreg : M.IsZeroOneRegular q)
    (hcol_inj : Function.Injective M.col) {A : Set α} {B : Set β}
    (hmono : ∀ x ∈ A, ∀ y ∈ B, M x y = 1) (hB : B.Nonempty) (hA : A.ncard = q) :
    B.ncard = 1 := by
  have hB_pos := ncard_pos_of_nonempty hB; by_contra hne1
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < B.ncard)
  have hcs : ∀ y ∈ B, A = {x | M x y = 1} := fun y hy ↦
    Set.eq_of_subset_of_ncard_le (fun x hx ↦ hmono x hx y hy) (by rw [hreg.ncard_col y, hA])
  exact hy_ne (hcol_inj (row_eq_of_ones_eq hreg.isZeroOne.transpose
    ((hcs y₁ hy₁).symm.trans (hcs y₂ hy₂))))

/-- Over a field `K` of characteristic zero, if `k i ≤ n i` for all `i` and some block `j`
satisfies `0 < k j`, `n j = k j + Nat.gcd (n j) (k j)`, and `1 < Nat.gcd (n j) (k j)`, then the
binary rank of `(circulantBlockDiag K k n).zoComplement` exceeds its linear rank. -/
theorem rank_add_one_le_binaryRank_of_eq_add_gcd
    {K : Type*} [Field K] [CharZero K] {m : ℕ} {k n : Fin m → ℕ} (hkn : ∀ i, k i ≤ n i)
    {j : Fin m} (hkj : 0 < k j) (hnj : n j = k j + Nat.gcd (n j) (k j))
    (hdj : 1 < Nat.gcd (n j) (k j)) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤
      (circulantBlockDiag K k n).zoComplement.binaryRank := by
  let M := (circulantBlockDiag K k n).zoComplement
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  set d := Nat.gcd (n j) (k j); have hlt_nj : k j < n j := by omega
  have : NeZero (n j) := ⟨(hkj.trans hlt_nj).ne'⟩
  have h1_entry : M ⟨j, 0⟩ ⟨j, ⟨k j, hlt_nj⟩⟩ = 1 := by
    change (circulantBlockDiag K k n).zoComplement ⟨j, 0⟩ ⟨j, ⟨k j, hlt_nj⟩⟩ = 1
    rw [zoComplement_apply, circulantBlockDiag_apply_eq, circulantZeros_sub_apply K (hkn j),
      sub_zero, ite_eq_right (Nat.lt_irrefl (k j)), sub_zero]
  obtain ⟨l, hr₀, hc₀⟩ := hP.exists_mem h1_entry
  refine rank_add_one_le_of_not_balancedInBlock hkn hP (l := l) (h := j) ?_
  by_contra hbal; push Not at hbal; rcases hbal with ⟨hrow, hcol⟩
  let A_j : Set (Fin (n j)) := {r : Fin (n j) | (⟨j, r⟩ : Σ i, Fin (n i)) ∈ A l}
  let B_j : Set (Fin (n j)) := {c : Fin (n j) | (⟨j, c⟩ : Σ i, Fin (n i)) ∈ B l}
  have hd_le_A : d ≤ A_j.ncard := Nat.le_of_dvd (ncard_pos_of_nonempty ⟨0, hr₀⟩) hrow.gcd_dvd_ncard
  have hd_le_B : d ≤ B_j.ncard :=
    Nat.le_of_dvd (ncard_pos_of_nonempty ⟨⟨k j, hlt_nj⟩, hc₀⟩) hcol.gcd_dvd_ncard
  let D_comp := (circulantZeros K (n j) (n j - k j)).zoComplement
  have hD_reg : D_comp.IsZeroOneRegular d := by
    have hreg := (isZeroOneRegular_circulantZeros_sub (R := K) (hkn j)).zoComplement
    rw [Fintype.card_fin] at hreg; exact (show n j - k j = d by omega) ▸ hreg
  have hmono : ∀ r ∈ A_j, ∀ c ∈ B_j, D_comp r c = 1 := fun r hr c hc ↦ by
    simpa [D_comp, M, zoComplement_apply, circulantBlockDiag_apply_eq] using hP.apply_eq_one hr hc
  have hBj_eq : B_j.ncard = d := le_antisymm (hD_reg.ncard_row 0 ▸
    Set.ncard_le_ncard (fun c hc ↦ hmono 0 hr₀ c hc) (Set.toFinite _)) hd_le_B
  have hAj_one := ncard_right_eq_one_of_ncard_left_eq_reg hD_reg.transpose
    (row_zoComplement_circulantZeros_sub_injective hkj hlt_nj)
    (fun c hc r hr ↦ hmono r hr c hc) ⟨0, hr₀⟩ hBj_eq
  omega

/-- Counterexample refuting the unguarded `k_j = 0` boundary case: for `m = 1`, `k = (0)`, and
`n = (2)`, `n 0 = k 0 + gcd(n 0, k 0)` and `1 < gcd(n 0, k 0)`, yet
`(circulantBlockDiag K k n).zoComplement` is the `2 × 2` all-ones matrix with `rank = 1` and
`binaryRank = 1`. -/
theorem erratum_thm_ni_eq_ki_add_di_counterexample {K : Type*} [Field K] :
    let k : Fin 1 → ℕ := fun _ ↦ 0
    let n : Fin 1 → ℕ := fun _ ↦ 2
    (∀ i, k i ≤ n i) ∧ n 0 = k 0 + Nat.gcd (n 0) (k 0) ∧ 1 < Nat.gcd (n 0) (k 0) ∧
      ¬ ((circulantBlockDiag K k n).zoComplement.rank + 1 ≤
        (circulantBlockDiag K k n).zoComplement.binaryRank) := by
  intro k n; refine ⟨fun _ ↦ by decide, by decide, by decide, ?_⟩
  have hM_ones : (circulantBlockDiag K k n).zoComplement = Matrix.of fun _ _ ↦ 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [zoComplement_apply, circulantBlockDiag_apply_eq]; dsimp only [k, n] at r c ⊢; simp
  have : Nonempty (Σ _ : Fin 1, Fin 2) := ⟨⟨0, 0⟩⟩
  have hbin : (circulantBlockDiag K k n).zoComplement.binaryRank = 1 := by
    rw [hM_ones]; exact binaryRank_allOnes
  have hrank_pos : 0 < (circulantBlockDiag K k n).zoComplement.rank := by
    classical
    let p₀ : Σ i : Fin 1, Fin (n i) := ⟨0, 0⟩
    have : Nontrivial (LinearMap.range (circulantBlockDiag K k n).zoComplement.mulVecLin) :=
      ⟨0, ⟨(circulantBlockDiag K k n).zoComplement *ᵥ Pi.single p₀ 1, ⟨Pi.single p₀ 1, rfl⟩⟩,
        fun h0 ↦ by
          have hp := congrFun (congrArg Subtype.val h0.symm) p₀
          rw [hM_ones] at hp; simp [mulVec, dotProduct, Pi.single_apply] at hp⟩
    exact Module.finrank_pos
  omega

/-- Over a field `K` of characteristic zero, if `0 < k i ≤ n i` and `k i ∣ n i` for all `i`, and
some block satisfies `1 < k i < n i`, then every `p`-rectangle partition of
`(circulantBlockDiag K k n).zoComplement` either satisfies `rank + 1 ≤ p` or contains a rectangle
whose normalized weight product is strictly less than `(∑ i, n_i / k_i) - 1`. -/
theorem rank_add_one_le_or_exists_rect_weight_lt
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ}
    (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) (hdvd : ∀ i, k i ∣ n i)
    (hex : ∃ i, 1 < k i ∧ k i < n i) {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p ∨
      ∃ l : Fin p,
        (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A l}.ncard : ℚ) / (k i : ℚ))) *
          (∑ i : Fin m,
            (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B l}.ncard : ℚ) / (k i : ℚ))) <
        (∑ i : Fin m, ((n i : ℚ) / (k i : ℚ))) - 1 := by
  let M := (circulantBlockDiag K k n).zoComplement
  by_cases hp_ge : M.rank + 1 ≤ p; · exact Or.inl hp_ge
  right; obtain ⟨i₀, hki₀_gt, hkni₀_lt⟩ := hex
  have hrank_eq : M.rank = ∑ i : Fin m, (n i - k i + 1) := by
    rw [rank_zoComplement_circulantBlockDiag hk0 hkn (circulantBlockDiag_ne_allOnes_of_lt hkni₀_lt)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.gcd_eq_right (hdvd i)]
  have hp_eq_rank : p = M.rank := le_antisymm (by omega)
    ((isZeroOne_circulantBlockDiag K k n).zoComplement.rank_le_binaryRank.trans hP.binaryRank_le)
  let a_card : Fin p → Fin m → ℕ :=
    fun l i ↦ {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ A l}.ncard
  let b_card : Fin p → Fin m → ℕ :=
    fun l j ↦ {c : Fin (n j) | (⟨j, c⟩ : Σ h, Fin (n h)) ∈ B l}.ncard
  have hblock_ones : ∀ i j : Fin m,
      (∑ l : Fin p, (a_card l i : ℚ) * (b_card l j : ℚ)) / ((k i : ℚ) * (k j : ℚ)) =
        ((n i : ℚ) / (k i : ℚ)) * ((n j : ℚ) / (k j : ℚ)) -
          if i = j then (n j : ℚ) / (k j : ℚ) else 0 := fun i j ↦ by
    have hP_ij : (M.submatrix (Sigma.mk i) (Sigma.mk j)).IsOnesRectPartition p
        (fun l ↦ {r : Fin (n i) | (⟨i, r⟩ : Σ h, Fin (n h)) ∈ A l})
        (fun l ↦ {c : Fin (n j) | (⟨j, c⟩ : Σ h, Fin (n h)) ∈ B l}) :=
      (isOnesRectPartition_def _ _ _ _).mpr ⟨fun _ _ _ hr hc ↦ hP.apply_eq_one hr hc,
        fun _ _ _ _ hr₁ hc₁ hr₂ hc₂ ↦ hP.eq_of_mem hr₁ hc₁ hr₂ hc₂, fun _ _ h1 ↦ hP.exists_mem h1⟩
    rw [show ∑ l : Fin p, (a_card l i : ℚ) * (b_card l j : ℚ) =
        (({q : Fin (n i) × Fin (n j) |
          M.submatrix (Sigma.mk i) (Sigma.mk j) q.1 q.2 = 1}.ncard : ℕ) : ℚ) by
      exact_mod_cast hP_ij.sum_ncard_mul_ncard]
    have hki_ne : (k i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hk0 i).ne'
    by_cases hij : i = j
    · subst hij
      have hreg := (isZeroOneRegular_circulantZeros_sub (R := K) (hkn i)).zoComplement
      rw [Fintype.card_fin] at hreg
      rw [show M.submatrix (Sigma.mk i) (Sigma.mk i) =
          (circulantZeros K (n i) (n i - k i)).zoComplement by
        ext r c; simp [M, zoComplement_apply, circulantBlockDiag_apply_eq],
        hreg.ncard_ones, Fintype.card_fin, ite_eq_left rfl, Nat.cast_mul, Nat.cast_sub (hkn i)]
      field_simp [hki_ne]
    · rw [ite_eq_right hij, sub_zero, show {q : Fin (n i) × Fin (n j) |
          M.submatrix (Sigma.mk i) (Sigma.mk j) q.1 q.2 = 1} = Set.univ by
        ext ⟨r, c⟩; simp [M, zoComplement_apply, circulantBlockDiag_apply_ne r c hij],
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_mul, div_mul_div_comm]
  let g : Fin p → ℚ := fun l ↦
    (∑ i : Fin m, (a_card l i : ℚ) / (k i : ℚ)) * (∑ j : Fin m, (b_card l j : ℚ) / (k j : ℚ))
  set Q_sum : ℚ := ∑ i : Fin m, (n i : ℚ) / (k i : ℚ)
  have hsum_g : ∑ l : Fin p, g l = Q_sum * (Q_sum - 1) := by
    simp_rw [show ∀ l : Fin p, g l = ∑ i : Fin m, ∑ j : Fin m,
        ((a_card l i : ℚ) * (b_card l j : ℚ)) / ((k i : ℚ) * (k j : ℚ)) from fun l ↦ by
      dsimp only [g]; rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ div_mul_div_comm _ _ _ _]
    rw [Finset.sum_comm, show ∑ i : Fin m, ∑ l : Fin p, ∑ j : Fin m,
          ((a_card l i : ℚ) * (b_card l j : ℚ)) / ((k i : ℚ) * (k j : ℚ)) =
        ∑ i : Fin m, ∑ j : Fin m,
          (∑ l : Fin p, (a_card l i : ℚ) * (b_card l j : ℚ)) / ((k i : ℚ) * (k j : ℚ)) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]]
    have hdiag : ∀ i : Fin m, (∑ j : Fin m, if i = j then (n j : ℚ) / (k j : ℚ) else 0) =
        (n i : ℚ) / (k i : ℚ) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · exact fun j _ hji ↦ ite_eq_right hji.symm
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    simp_rw [hblock_ones, Finset.sum_sub_distrib, hdiag, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [Q_sum]; ring
  let q : Fin m → ℕ := fun i ↦ n i / k i
  have hq_mul : ∀ i : Fin m, q i * k i = n i := fun i ↦ Nat.div_mul_cancel (hdvd i)
  have hQ_eq : Q_sum = ∑ i : Fin m, (q i : ℚ) := Finset.sum_congr rfl fun i _ ↦ by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (hk0 i).ne')]; exact_mod_cast (hq_mul i).symm
  have hq_pos : ∀ i : Fin m, 1 ≤ q i := fun i ↦ Nat.div_pos (hkn i) (hk0 i)
  have hqi₀_ge2 : 2 ≤ q i₀ := by
    by_contra hlt2; have hq1 : q i₀ = 1 := by have := hq_pos i₀; omega
    have := hq_mul i₀; rw [hq1, one_mul] at this; omega
  have hQ_gt1 : 0 < Q_sum - 1 := by
    have hge : (q i₀ : ℚ) ≤ Q_sum := hQ_eq ▸
      Finset.single_le_sum (f := fun i ↦ (q i : ℚ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_univ i₀)
    have h2 : (2 : ℚ) ≤ (q i₀ : ℚ) := by exact_mod_cast hqi₀_ge2
    linarith
  have hq_le : ∀ i : Fin m, q i ≤ n i - k i + 1 := fun i ↦ by
    have := Nat.mul_le_mul_left (q i - 1) (hk0 i)
    have : (q i - 1) * k i = n i - k i := by rw [Nat.sub_mul, one_mul, hq_mul i]
    have := hq_pos i; omega
  have hqi₀_lt : q i₀ < n i₀ - k i₀ + 1 := by
    have := Nat.mul_lt_mul_of_pos_left hki₀_gt (by omega : 0 < q i₀ - 1)
    have : (q i₀ - 1) * k i₀ = n i₀ - k i₀ := by rw [Nat.sub_mul, one_mul, hq_mul i₀]
    omega
  have hQ_lt_p : Q_sum < (p : ℚ) := by
    rw [hQ_eq, ← Nat.cast_sum, hp_eq_rank, hrank_eq]
    exact_mod_cast Finset.sum_lt_sum (fun i _ ↦ hq_le i) ⟨i₀, Finset.mem_univ i₀, hqi₀_lt⟩
  have havg_lt : ∑ l : Fin p, g l < ∑ _l : Fin p, (Q_sum - 1) := by
    rw [hsum_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_right hQ_lt_p hQ_gt1
  by_contra! hge_all; exact havg_lt.not_ge (Finset.sum_le_sum fun l _ ↦ hge_all l)

/-- Over a field `K` of characteristic zero, if `0 < k i ≤ n i` and `k i ∣ n i` for all `i`, and
some block satisfies `1 < k i < n i`, then the binary rank of
`(circulantBlockDiag K k n).zoComplement` is at least `rank + 1`. -/
theorem rank_add_one_le_binaryRank_of_dvd
    {K : Type*} [Field K] [CharZero K] {m : ℕ} {k n : Fin m → ℕ}
    (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) (hdvd : ∀ i, k i ∣ n i)
    (hex : ∃ i, 1 < k i ∧ k i < n i) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤
      (circulantBlockDiag K k n).zoComplement.binaryRank := by
  let M := (circulantBlockDiag K k n).zoComplement
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  rcases rank_add_one_le_or_exists_rect_weight_lt hk0 hkn hdvd hex hP with hle | ⟨l, hlt⟩
  · exact hle
  obtain ⟨⟨⟨i₁, r₁⟩, hr₁⟩, ⟨⟨i₂, c₂⟩, hc₂⟩⟩ := nonempty_of_isOnesRectPartition_binaryRank hP l
  have hpos_sum : ∀ (S : Set (Σ i : Fin m, Fin (n i))) (i₀ : Fin m) (r₀ : Fin (n i₀)),
      ⟨i₀, r₀⟩ ∈ S →
      0 < ∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S}.ncard : ℚ) / (k i : ℚ)) :=
    fun S i₀ r₀ hr₀ ↦ (div_pos (Nat.cast_pos.mpr (ncard_pos_of_nonempty ⟨r₀, hr₀⟩))
      (Nat.cast_pos.mpr (hk0 i₀))).trans_le (Finset.single_le_sum
        (f := fun i : Fin m ↦
          (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S}.ncard : ℚ) / (k i : ℚ)))
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i₀))
  exact rank_add_one_le_of_rect_weight_not_int_mul hk0 hkn hdvd hP l
    (not_exists_int_mul_of_pos_of_lt
      (mul_pos (hpos_sum (A l) i₁ r₁ hr₁) (hpos_sum (B l) i₂ c₂ hc₂)) hlt)

/-- Over a field `K` of characteristic zero, for a `(k ; n₁, ..., nₘ)` circulant block diagonal
matrix (`0 < k ≤ n i`), if `1 < d` divides `Nat.gcd (n i) k` for all `i` and
`((∑ i, n i : ℕ) : ℝ) / d < rank`, then `rank + 1 ≤ binaryRank` for its all-ones complement. -/
theorem rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank
    {K : Type*} [Field K] [CharZero K] {m k d : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hd1 : 1 < d) (hdvd : ∀ i, d ∣ Nat.gcd (n i) k)
    (hrank : ((∑ i : Fin m, n i : ℕ) : ℝ) / (d : ℝ) <
      ((circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank : ℝ)) :
    (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank + 1 ≤
      (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.binaryRank := by
  set M := (circulantBlockDiag K (fun _ ↦ k) n).zoComplement
  set N_tot : ℕ := ∑ i : Fin m, n i
  have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans hd1)
  have hN_lt_bin : N_tot < M.binaryRank * d := by
    have h1 : (N_tot : ℝ) < (M.rank : ℝ) * (d : ℝ) := (div_lt_iff₀ hd_pos_R).mp hrank
    have h2 : (M.rank : ℝ) * (d : ℝ) ≤ (M.binaryRank : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (isZeroOne_circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank_le_binaryRank) hd_pos_R.le
    exact_mod_cast h1.trans_le h2
  have hM_reg : M.IsZeroOneRegular (N_tot - k) := by
    simpa [N_tot] using (isZeroOneRegular_circulantBlockDiag_const (R := K) hkn).zoComplement
  have hk_lt_N : k < N_tot := by
    by_contra! hle
    have hreg0 : M.IsZeroOneRegular 0 := (Nat.sub_eq_zero_of_le hle) ▸ hM_reg
    have hM0 : M = 0 := ext fun p q ↦ (hreg0.isZeroOne.eq_zero_iff_ne_one p q).mpr fun h1 ↦
      (ncard_pos_of_nonempty (S := {c | M p c = 1}) ⟨q, h1⟩).ne' (hreg0.ncard_row p)
    rw [hM0, rank_zero, Nat.cast_zero] at hrank
    have : (0 : ℝ) ≤ (N_tot : ℝ) / (d : ℝ) := by positivity
    linarith
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  have hsum_lt : ∑ l : Fin M.binaryRank, (A l).ncard * (B l).ncard <
      ∑ _l : Fin M.binaryRank, d * (N_tot - k) := by
    rw [hP.sum_ncard_mul_ncard, hM_reg.ncard_ones, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    simpa [N_tot] using Nat.mul_lt_mul_of_pos_right hN_lt_bin (Nat.sub_pos_of_lt hk_lt_N)
  have hex_lt : ∃ l : Fin M.binaryRank, (A l).ncard * (B l).ncard < d * (N_tot - k) := by
    by_contra! hge; exact hsum_lt.not_ge (Finset.sum_le_sum fun l _ ↦ hge l)
  obtain ⟨l, hl_lt⟩ := hex_lt
  obtain ⟨hAl_ne, hBl_ne⟩ := nonempty_of_isOnesRectPartition_binaryRank hP l
  refine rank_add_one_le_of_ncard_mul_ne hk0 hkn hP l ?_
  rintro ⟨e, he⟩
  obtain ⟨z, hz⟩ : (d : ℤ) ∣ ∑ i : Fin m, e i * (Nat.gcd (n i) k : ℤ) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hdvd i)) _
  rw [hz, ← Int.ofNat_sub hk_lt_N.le] at he
  exact not_exists_int_mul_of_pos_of_lt
    (show (0 : ℤ) < (((A l).ncard * (B l).ncard : ℕ) : ℤ) by
      exact_mod_cast Nat.mul_pos (ncard_pos_of_nonempty hAl_ne) (ncard_pos_of_nonempty hBl_ne))
    (show (((A l).ncard * (B l).ncard : ℕ) : ℤ) < ((d * (N_tot - k) : ℕ) : ℤ) by
      exact_mod_cast hl_lt)
    ⟨z, by rw [he]; push_cast; ring⟩

/-- Over a field `K` of characteristic zero, for a `(k ; n₁, ..., nₘ)` circulant block diagonal
matrix (`0 < k ≤ n i`), if some `1 < d` satisfies `d = Nat.gcd (n i) k` for all `i` and `d < n i`
for at least one block `i`, then `rank + 1 ≤ binaryRank` for its all-ones complement. -/
theorem rank_add_one_le_binaryRank_of_gcd_eq
    {K : Type*} [Field K] [CharZero K] {m k d : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hd1 : 1 < d)
    (hd : ∀ i, d = Nat.gcd (n i) k) (hex : ∃ i, d < n i) :
    (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank + 1 ≤
      (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.binaryRank := by
  obtain ⟨i₀, hdi₀⟩ := hex
  have hne_ones : circulantBlockDiag K (fun _ ↦ k) n ≠ Matrix.of fun _ _ ↦ 1 := by
    rcases eq_or_lt_of_le (hkn i₀) with hki₀_eq | hki₀_lt
    · exfalso; have := hd i₀; rw [← hki₀_eq, Nat.gcd_self] at this; omega
    · exact circulantBlockDiag_ne_allOnes_of_lt hki₀_lt
  have hrank_eq : (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank =
      ∑ i : Fin m, (n i - d + 1) := by
    rw [rank_zoComplement_circulantBlockDiag (fun _ ↦ hk0) hkn hne_ones]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hd i]
  have hd_le_n : ∀ i : Fin m, d ≤ n i := fun i ↦ by
    rw [hd i]; exact (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right (n i) k)).trans (hkn i)
  have hsum_add : (∑ i : Fin m, (n i - d + 1)) + m * (d - 1) = ∑ i : Fin m, n i := by
    rw [show m * (d - 1) = ∑ _i : Fin m, (d - 1) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hd_le_n i; omega
  have hmd_lt : m * d < ∑ i : Fin m, n i := by
    rw [show m * d = ∑ _i : Fin m, d by simp]
    exact Finset.sum_lt_sum (fun i _ ↦ hd_le_n i) ⟨i₀, Finset.mem_univ i₀, hdi₀⟩
  have hN_lt_rd : ∑ i : Fin m, n i <
      (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank * d := by
    rw [hrank_eq]
    set R := ∑ i : Fin m, (n i - d + 1); set N_tot := ∑ i : Fin m, n i
    have hmul_d : R * d + m * d * (d - 1) = N_tot * d := by rw [← hsum_add]; ring
    have hlt_sub := Nat.mul_lt_mul_of_pos_right hmd_lt (by omega : 0 < d - 1)
    have hNd_split : N_tot * d = N_tot + N_tot * (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega]
      rw [mul_add, mul_one]
    omega
  refine rank_add_one_le_binaryRank_of_dvd_gcd_of_lt_rank hk0 hkn hd1 (fun i ↦ (hd i) ▸ dvd_rfl) ?_
  rw [div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans hd1) : (0 : ℝ) < (d : ℝ))]
  exact_mod_cast hN_lt_rd

/-- Over a field `K` of characteristic zero, every circulant `{0, 1}`-matrix `circulantZeros K n k`
with `0 < k < n` satisfies `min (rank + 1) n ≤ binaryRank`. -/
theorem min_rank_add_one_le_binaryRank_circulantZeros
    {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    min ((circulantZeros K n k).rank + 1) n ≤ (circulantZeros K n k).binaryRank := by
  have hd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk0
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hd_pos.ne') with hd1 | hd_gt1
  · have hrank_n : (circulantZeros K n k).rank = n := by
      rw [rank_circulantZeros (K := K) hkn, ← hd1]; omega
    exact (min_le_right _ n).trans
      (hrank_n.symm.trans_le (isZeroOne_circulantZeros K n k).rank_le_binaryRank)
  · let n_vec : Fin 1 → ℕ := fun _ ↦ n
    let e : Fin n ≃ Σ _ : Fin 1, Fin n := ⟨fun r ↦ ⟨0, r⟩, fun p ↦ p.2, fun _ ↦ rfl,
      fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim _ _) HEq.rfl⟩
    have hbin_eq : (circulantBlockDiag K (fun _ ↦ k) n_vec).zoComplement.binaryRank =
        (circulantZeros K n k).binaryRank := by
      rw [← binaryRank_submatrix_equiv _ e e, show
        (circulantBlockDiag K (fun _ ↦ k) n_vec).zoComplement.submatrix e e =
          (circulantZeros K n (n - k)).zoComplement by
        ext r c; simp [e, n_vec, zoComplement_apply, circulantBlockDiag_apply_eq],
        binaryRank_zoComplement_circulantZeros_sub hkn]
    have hrank_eq : (circulantBlockDiag K (fun _ ↦ k) n_vec).zoComplement.rank =
        (circulantZeros K n k).rank := by
      rw [rank_zoComplement_circulantBlockDiag (fun _ ↦ hk0) (fun _ ↦ hkn.le)
          (circulantBlockDiag_ne_allOnes_of_lt (i := 0) hkn),
        Fin.sum_univ_one, rank_circulantZeros (K := K) hkn]
    have hthm := rank_add_one_le_binaryRank_of_gcd_eq (K := K) (n := n_vec) hk0 (fun _ ↦ hkn.le)
      hd_gt1 (fun _ ↦ rfl) ⟨0, (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right n k)).trans_lt hkn⟩
    rw [hrank_eq, hbin_eq] at hthm; exact (min_le_left _ _).trans hthm

/-- Over a field `K` of characteristic zero, for a `(k ; n₁, ..., nₘ)` circulant block diagonal
matrix with `0 < k ≤ n i` for all `i`, `k = 1 ∨ ∀ i, k < n i`, and `(∑ i, n i) - k` prime, the
all-ones complement satisfies `min (rank + 1) (∑ i, n i) ≤ binaryRank`. -/
theorem min_rank_add_one_le_binaryRank_of_prime_sub
    {K : Type*} [Field K] [CharZero K] {m k : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hdist : k = 1 ∨ ∀ i, k < n i)
    (hprime : Nat.Prime ((∑ i : Fin m, n i) - k)) :
    min ((circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank + 1) (∑ i : Fin m, n i) ≤
      (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.binaryRank := by
  let M := (circulantBlockDiag K (fun _ ↦ k) n).zoComplement
  set N_tot := ∑ i : Fin m, n i; set q := N_tot - k
  have hq_ge2 : 2 ≤ q := hprime.two_le; have hk_lt_N : k < N_tot := by omega
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  by_cases hdvd_all : ∀ l : Fin M.binaryRank, q ∣ (A l).ncard * (B l).ncard
  · have hM_reg : M.IsZeroOneRegular q := by
      simpa [q, N_tot] using (isZeroOneRegular_circulantBlockDiag_const (R := K) hkn).zoComplement
    have hrow_inj := row_zoComplement_circulantBlockDiag_const_injective (R := K) hk0 hkn hdist
    have hcol_inj := col_zoComplement_circulantBlockDiag_const_injective (R := K) hk0 hkn hdist
    have hrect_eq_q : ∀ l : Fin M.binaryRank, (A l).ncard * (B l).ncard = q := fun l ↦ by
      obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := nonempty_of_isOnesRectPartition_binaryRank hP l
      have hA_le_q : (A l).ncard ≤ q := hM_reg.ncard_col y₀ ▸
        Set.ncard_le_ncard (fun x hx ↦ hP.apply_eq_one hx hy₀) (Set.toFinite _)
      have hB_le_q : (B l).ncard ≤ q := hM_reg.ncard_row x₀ ▸
        Set.ncard_le_ncard (fun y hy ↦ hP.apply_eq_one hx₀ hy) (Set.toFinite _)
      rcases hprime.dvd_mul.mp (hdvd_all l) with hqA | hqB
      · have hA_eq := le_antisymm hA_le_q (Nat.le_of_dvd (ncard_pos_of_nonempty ⟨x₀, hx₀⟩) hqA)
        rw [hA_eq, ncard_right_eq_one_of_ncard_left_eq_reg hM_reg hcol_inj
          (fun _ hx _ hy ↦ hP.apply_eq_one hx hy) ⟨y₀, hy₀⟩ hA_eq, mul_one]
      · have hB_eq := le_antisymm hB_le_q (Nat.le_of_dvd (ncard_pos_of_nonempty ⟨y₀, hy₀⟩) hqB)
        rw [ncard_right_eq_one_of_ncard_left_eq_reg hM_reg.transpose hrow_inj
          (fun _ hy _ hx ↦ hP.apply_eq_one hx hy) ⟨x₀, hx₀⟩ hB_eq, hB_eq, one_mul]
    have hsum_ones : M.binaryRank * q = N_tot * q := by
      calc M.binaryRank * q
          = ∑ l : Fin M.binaryRank, (A l).ncard * (B l).ncard := by
            simp_rw [hrect_eq_q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = {z : (Σ i, Fin (n i)) × (Σ i, Fin (n i)) | M z.1 z.2 = 1}.ncard :=
            hP.sum_ncard_mul_ncard
        _ = N_tot * q := by rw [hM_reg.ncard_ones]; simp [N_tot]
    exact (min_le_right _ _).trans (Nat.eq_of_mul_eq_mul_right (by omega) hsum_ones).symm.le
  · push Not at hdvd_all; obtain ⟨l, hnot_dvd⟩ := hdvd_all
    refine (min_le_left _ _).trans (rank_add_one_le_of_ncard_mul_ne hk0 hkn hP l ?_)
    rintro ⟨e, he⟩; rw [← Int.ofNat_sub hk_lt_N.le] at he
    exact hnot_dvd (Int.ofNat_dvd.mp ⟨∑ i : Fin m, e i * (Nat.gcd (n i) k : ℤ),
      by rw [he, mul_comm]⟩)

/-- Counterexample refuting the unguarded `k = n_i ≥ 2` boundary case: for `m = 2`, `k = 2`, and
`n = (2, 2)`, `(∑ i, n i) - k = 2` is prime and
`(circulantBlockDiag K (fun _ ↦ 2) n).zoComplement` has linear rank `2` (`min (2 + 1) 4 = 3`),
whereas its binary rank is `2` via the two off-diagonal `2 × 2` blocks. -/
theorem erratum_thm_prime_counterexample {K : Type*} [Field K] [CharZero K] :
    let k := 2
    let n : Fin 2 → ℕ := fun _ ↦ 2
    0 < k ∧ (∀ i, k ≤ n i) ∧ Nat.Prime ((∑ i : Fin 2, n i) - k) ∧
      ¬ (min ((circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank + 1) (∑ i : Fin 2, n i) ≤
        (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.binaryRank) := by
  intro k n; have hsum : ∑ i : Fin 2, n i = 4 := by decide
  refine ⟨by decide, fun _ ↦ le_rfl, by rw [hsum]; decide, ?_⟩
  set M := (circulantBlockDiag K (fun _ ↦ k) n).zoComplement
  obtain ⟨hrank_eq, hrank_val⟩ := rank_circulantBlockDiag_two (K := K) (n := n) (fun _ ↦ le_rfl)
    (by rw [hsum]; exact fun h ↦ absurd h.1 (by decide))
  have hev : (Finset.univ.filter fun i : Fin 2 ↦ Even (n i)).card = 2 := by decide
  have hM_rank : M.rank = 2 := by rw [← hrank_eq, hrank_val, hsum, hev]
  have hM_bin_le : M.binaryRank ≤ 2 := by
    rw [binaryRank_le_iff_exists_isOnesRectPartition]
    refine ⟨fun l ↦ {p | p.1 = l}, fun l ↦ {q | q.1 ≠ l}, (isOnesRectPartition_def _ _ _ _).mpr ?_⟩
    refine ⟨?_, fun _ _ _ _ hp₁ _ hp₂ _ ↦ hp₁.symm.trans hp₂, ?_⟩
    · rintro l ⟨i, r⟩ ⟨j, c⟩ rfl hj_ne
      change (circulantBlockDiag K (fun _ ↦ k) n).zoComplement ⟨i, r⟩ ⟨j, c⟩ = 1
      rw [zoComplement_apply, circulantBlockDiag_apply_ne r c (Ne.symm hj_ne), sub_zero]
    · rintro ⟨i, r⟩ ⟨j, c⟩ h1; by_cases hij : i = j
      · subst hij; exfalso
        change (circulantBlockDiag K (fun _ ↦ k) n).zoComplement ⟨i, r⟩ ⟨i, c⟩ = 1 at h1
        rw [zoComplement_apply, circulantBlockDiag_apply_eq] at h1; dsimp only [k, n] at r c h1
        rw [Nat.sub_self, circulantZeros_zero, of_apply, sub_self] at h1; exact zero_ne_one h1
      · exact ⟨i, rfl, Ne.symm hij⟩
  rw [hM_rank, hsum]; omega

end MainLowerBounds

/-! ### Joint non-vacuity verification on multi-block examples -/

section NonVacuity

/-- Concrete non-vacuity witness over `ℚ` instantiating every main lower-bound theorem on genuine
multi-block circulant block diagonal matrices `(2 ; 4, 6)`, `(4 ; 6, 5)`, `(4 ; 6, 10)`, and
`(2 ; 4, 3)` (`7 - 2 = 5` prime) together with `circulantZeros ℚ 6 2`. -/
theorem lowerBounds_multiBlock_rat_witness :
    let M₁ := (circulantBlockDiag ℚ (fun _ ↦ 2)
      (fun i : Fin 2 ↦ if i = 0 then 4 else 6)).zoComplement
    let M₂ := (circulantBlockDiag ℚ (fun _ ↦ 4)
      (fun i : Fin 2 ↦ if i = 0 then 6 else 5)).zoComplement
    let M₃ := (circulantBlockDiag ℚ (fun _ ↦ 4)
      (fun i : Fin 2 ↦ if i = 0 then 6 else 10)).zoComplement
    let M₄ := (circulantBlockDiag ℚ (fun _ ↦ 2)
      (fun i : Fin 2 ↦ if i = 0 then 4 else 3)).zoComplement
    M₁.rank + 1 ≤ M₁.binaryRank ∧ M₂.rank + 1 ≤ M₂.binaryRank ∧ M₃.rank + 1 ≤ M₃.binaryRank ∧
      M₄.rank = 6 ∧ M₄.binaryRank = 7 ∧
      (circulantZeros ℚ 6 2).rank = 5 ∧ (circulantZeros ℚ 6 2).binaryRank = 6 := by
  intro M₁ M₂ M₃ M₄
  have h1 := rank_add_one_le_binaryRank_of_dvd (K := ℚ) (k := fun _ ↦ 2)
    (n := fun i : Fin 2 ↦ if i = 0 then 4 else 6) (fun _ ↦ by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    ⟨0, by decide, by decide⟩
  have h2 := rank_add_one_le_binaryRank_of_eq_add_gcd (K := ℚ) (k := fun _ ↦ 4)
    (n := fun i : Fin 2 ↦ if i = 0 then 6 else 5) (fun i ↦ by fin_cases i <;> decide)
    (j := 0) (by decide) (by decide) (by decide)
  have h3 := rank_add_one_le_binaryRank_of_gcd_eq (K := ℚ) (k := 4) (d := 2)
    (n := fun i : Fin 2 ↦ if i = 0 then 6 else 10) (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) (fun i ↦ by fin_cases i <;> decide) ⟨0, by decide⟩
  let n₄ : Fin 2 → ℕ := fun i ↦ if i = 0 then 4 else 3
  have hn₄_le : ∀ i : Fin 2, 2 ≤ n₄ i := fun i ↦ by fin_cases i <;> decide
  have hsum₄ : ∑ i : Fin 2, n₄ i = 7 := by decide
  obtain ⟨hrank₄_eq, hrank₄_val⟩ := rank_circulantBlockDiag_two (K := ℚ) hn₄_le
    (by rw [hsum₄]; exact fun h ↦ absurd h.1 (by decide))
  have hev₄ : (Finset.univ.filter fun i : Fin 2 ↦ Even (n₄ i)).card = 1 := by decide
  have hM₄_rank : M₄.rank = 6 := by rw [← hrank₄_eq, hrank₄_val, hsum₄, hev₄]
  have hM₄_lb := min_rank_add_one_le_binaryRank_of_prime_sub (K := ℚ) (k := 2) (n := n₄)
    (by decide) hn₄_le (Or.inr fun i ↦ by fin_cases i <;> decide) (by rw [hsum₄]; decide)
  have hM₄_ub : M₄.binaryRank ≤ 7 := by simpa [n₄, hsum₄] using binaryRank_le_card_left M₄
  have hD_rank : (circulantZeros ℚ 6 2).rank = 5 := by
    simpa using rank_circulantZeros (K := ℚ) (n := 6) (k := 2) (by decide)
  have hD_lb := min_rank_add_one_le_binaryRank_circulantZeros (K := ℚ) (n := 6) (k := 2)
    (by decide) (by decide)
  have hD_ub : (circulantZeros ℚ 6 2).binaryRank ≤ 6 := by
    simpa using binaryRank_le_card_left (circulantZeros ℚ 6 2)
  refine ⟨h1, h2, h3, hM₄_rank, ?_, hD_rank, ?_⟩
  · change min (M₄.rank + 1) (∑ i : Fin 2, n₄ i) ≤ M₄.binaryRank at hM₄_lb
    rw [hM₄_rank, hsum₄] at hM₄_lb; omega
  · rw [hD_rank] at hD_lb; omega

end NonVacuity

end Papers.arxiv_2204_08942
