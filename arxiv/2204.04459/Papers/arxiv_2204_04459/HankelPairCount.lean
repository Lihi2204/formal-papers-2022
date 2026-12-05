module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.HankelEnumeration

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous Strict `(ρ, π)`-Pair Counts (`N_{n, m, h}(ρ₂, ρ₁)`)

Formalization under standard Lean axioms of the simultaneous strict `(ρ, π)`-characteristic pair
count `N_{n, m, h}(ρ₂, ρ₁)` and all seven subcase evaluations (Case 1.1–1.3 and Case 2.1–2.4) from
Section 4 of Yiasemides (`arXiv:2204.04459v1`).

## Main declarations

* `Papers.arxiv_2204_04459.hankelPairSeqFinset`, `Papers.arxiv_2204_04459.hankelPairCount`.
* `Papers.arxiv_2204_04459.hankelPairCount_eq`: unified closed-form evaluation of
  `hankelPairCount F n m h ρ₂ ρ₁` for all `m < n`, `h ≤ 2 * n`, and `ρ₂, ρ₁ : ℕ`.
* `Papers.arxiv_2204_04459.hankelPairCount_case1_subcase1`,
  `Papers.arxiv_2204_04459.hankelPairCount_case1_subcase2`,
  `Papers.arxiv_2204_04459.hankelPairCount_case1_subcase3`.
* `Papers.arxiv_2204_04459.hankelPairCount_case2_subcase1`,
  `Papers.arxiv_2204_04459.hankelPairCount_case2_subcase2`,
  `Papers.arxiv_2204_04459.hankelPairCount_case2_subcase3`,
  `Papers.arxiv_2204_04459.hankelPairCount_case2_subcase4`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 4, Lemma 2, lines 1676–2278
    (`\label{lemma, main theorem N_m,n,h (rho_1 , rho_2) evaluation}`):
    `hankelPairSeqFinset`, `hankelPairCount`, `hankelPairCount_eq`, and
    `hankelPairCount_case1_subcase1` through `hankelPairCount_case2_subcase4`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_04459

/-! ### Exact Evaluation of `N_{n, m, h}(ρ₂, ρ₁)` (Section 4) -/

section HankelPairCount

/-- Finite set of sequences `α ∈ ℒ_{2n}^h` whose associated `(m + 1) × (m + 1)` and
`(n + 1) × (n + 1)` Hankel matrices have strict `ρ`-characteristics `ρ₂` and `ρ₁` and strict
`π`-characteristics in `{0, 1}` (`≤ 1`). -/
noncomputable def hankelPairSeqFinset (F : Type*) [Field F] [Fintype F]
    (n m h ρ₂ ρ₁ : ℕ) : Finset (Fin (2 * n + 1) → F) := by
  classical
  exact (zeroPrefixSeqFinset F (2 * n) h).filter fun α ↦
    strictHankelRho (seqHankel (m + 1) (m + 1) α) = ρ₂ ∧
      strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1 ∧
      strictHankelRho (seqHankel (n + 1) (n + 1) α) = ρ₁ ∧
      strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1

@[simp, grind =]
theorem mem_hankelPairSeqFinset {F : Type*} [Field F] [Fintype F]
    {n m h ρ₂ ρ₁ : ℕ} {α : Fin (2 * n + 1) → F} :
    α ∈ hankelPairSeqFinset F n m h ρ₂ ρ₁ ↔
      α ∈ zeroPrefixSeqFinset F (2 * n) h ∧
        strictHankelRho (seqHankel (m + 1) (m + 1) α) = ρ₂ ∧
        strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1 ∧
        strictHankelRho (seqHankel (n + 1) (n + 1) α) = ρ₁ ∧
        strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1 := by
  classical
  simp [hankelPairSeqFinset]

/-- Simultaneous strict `(ρ, π)`-pair count `N_{n, m, h}(ρ₂, ρ₁) := |hankelPairSeqFinset|`. -/
noncomputable def hankelPairCount (F : Type*) [Field F] [Fintype F]
    (n m h ρ₂ ρ₁ : ℕ) : ℕ :=
  (hankelPairSeqFinset F n m h ρ₂ ρ₁).card

theorem hankelPairCount_def (F : Type*) [Field F] [Fintype F] (n m h ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ = (hankelPairSeqFinset F n m h ρ₂ ρ₁).card := by
  unfold hankelPairCount
  rfl

/-! #### 3.1 Prefix-rank and submatrix invariants of `(ρ, π)`-partitions -/

/-- Largest prefix sum of a positive block list `L` that does not exceed `m` (`0` if none). -/
private def maxPrefixSumLe : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, m => if b ≤ m then b + maxPrefixSumLe bs (m - b) else 0

/-- Rank of the leading `k × k` submatrix of a block-diagonal product of lower skew-triangular
Hankel blocks of sizes `L` (padded on the bottom-right by zeros beyond `L.sum`). -/
private def blocksPrefixRank : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, k => if k ≤ b then 2 * k - b else b + blocksPrefixRank bs (k - b)

private theorem maxPrefixSumLe_append_singleton (L : List ℕ) (hL : ∀ p ∈ L, 1 ≤ p)
    (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    maxPrefixSumLe (L ++ [b]) m =
      if m < L.sum then maxPrefixSumLe L m
      else if m < L.sum + b then L.sum
      else L.sum + b := by
  induction L generalizing m with
  | nil =>
    rw [List.nil_append, List.sum_nil]
    dsimp [maxPrefixSumLe]
    split_ifs <;> omega
  | cons a as ih =>
    have ha : 1 ≤ a := hL a (by simp)
    have has : ∀ p ∈ as, 1 ≤ p := fun p hp ↦ hL p (by simp [hp])
    rw [List.cons_append, List.sum_cons]
    dsimp [maxPrefixSumLe]
    split_ifs
    · rw [ih has (m - a)]; split_ifs <;> omega
    · rw [ih has (m - a)]; split_ifs <;> omega
    · rw [ih has (m - a)]; split_ifs <;> omega
    · omega
    · omega
    · omega

private theorem blocksPrefixRank_append_singleton (L : List ℕ) (hL : ∀ p ∈ L, 1 ≤ p)
    (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    blocksPrefixRank (L ++ [b]) k =
      if k ≤ L.sum then blocksPrefixRank L k
      else if k ≤ L.sum + b then L.sum + (2 * (k - L.sum) - b)
      else L.sum + b := by
  induction L generalizing k with
  | nil =>
    rw [List.nil_append, List.sum_nil]
    dsimp [blocksPrefixRank]
    split_ifs <;> omega
  | cons a as ih =>
    have ha : 1 ≤ a := hL a (by simp)
    have has : ∀ p ∈ as, 1 ≤ p := fun p hp ↦ hL p (by simp [hp])
    rw [List.cons_append, List.sum_cons]
    dsimp [blocksPrefixRank]
    split_ifs
    · omega
    · omega
    · omega
    · rw [ih has (k - a)]; split_ifs <;> omega
    · rw [ih has (k - a)]; split_ifs <;> omega
    · rw [ih has (k - a)]; split_ifs <;> omega

private theorem rank_leadingPrincipalSubmatrix_of_isLowerSkewTriangularHankel {F : Type*} [Field F]
    {b k : ℕ} (hk : k ≤ b) {B : Matrix (Fin b) (Fin b) F}
    (hB : IsLowerSkewTriangularHankel B) :
    (B.leadingPrincipalSubmatrix hk).rank = 2 * k - b := by
  rcases le_or_gt (2 * k) b with hle | hgt
  · have hzero : B.leadingPrincipalSubmatrix hk = 0 := by
      ext i j
      rw [Matrix.leadingPrincipalSubmatrix_apply]
      exact hB.eq_zero_of_lt (by simp; omega)
    have hsub : 2 * k - b = 0 := by omega
    rw [hzero, Matrix.rank_zero, hsub]
  · let d := 2 * k - b
    have hd_pos : 0 < d := by omega
    have hdk : d ≤ k := by omega
    let Bsub := bottomRightSubmatrix d hdk (B.leadingPrincipalSubmatrix hk)
    have hBsub_skew : IsLowerSkewTriangularHankel Bsub := by
      rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry]
      refine ⟨hd_pos, isHankelMatrix_bottomRightSubmatrix hdk
        (isHankelMatrix_leadingPrincipalSubmatrix hk hB.isHankel), fun u v huv ↦ ?_, ?_⟩
      · simp only [Bsub, bottomRightSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
        exact hB.eq_zero_of_lt (by simp; omega)
      · rw [mainSkewDiagEntry_of_pos hd_pos]
        simp only [Bsub, bottomRightSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
        have hidx : (k - d + 0) + (k - d + (d - 1)) = b - 1 := by omega
        rw [isHankelMatrix_apply_eq_mainSkewDiagEntry hB.isHankel (by simpa using hidx)]
        exact hB.mainSkewDiagEntry_ne_zero
    have hblock : B.leadingPrincipalSubmatrix hk =
        finBlockDiag2 (Nat.sub_add_cancel hdk)
          (0 : Matrix (Fin (k - d)) (Fin (k - d)) F) Bsub := by
      ext i j
      rw [finBlockDiag2_apply]
      by_cases hi : i.1 < k - d
      · rw [dite_eq_left hi]
        split_ifs
        · rw [Matrix.leadingPrincipalSubmatrix_apply]
          exact hB.eq_zero_of_lt (by simp; omega)
        · rw [Matrix.leadingPrincipalSubmatrix_apply]
          exact hB.eq_zero_of_lt (by simp; omega)
      · rw [dite_eq_right hi]
        by_cases hj : j.1 < k - d
        · rw [dite_eq_left hj, Matrix.leadingPrincipalSubmatrix_apply]
          exact hB.eq_zero_of_lt (by simp; omega)
        · rw [dite_eq_right hj]
          simp only [Bsub, bottomRightSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
          congr 1 <;> apply Fin.ext <;> simp <;> omega
    rw [hblock, rank_finBlockDiag2, Matrix.rank_zero, zero_add, hBsub_skew.rank_eq]

private theorem isLowerSkew_finBlockDiag2_zero_left {F : Type*} [Field F] {z p n : ℕ}
    (hzp : z + p = n) (hz : z = 0) (Z : Matrix (Fin z) (Fin z) F)
    {B : Matrix (Fin p) (Fin p) F} (hB : IsLowerSkewTriangularHankel B) :
    IsLowerSkewTriangularHankel (finBlockDiag2 hzp Z B) := by
  subst hz
  have hp : p = n := by omega
  subst hp
  have heq : finBlockDiag2 hzp Z B = B := by
    ext i j
    have hi : ¬ i.1 < 0 := Nat.not_lt_zero _
    have hj : ¬ j.1 < 0 := Nat.not_lt_zero _
    rw [finBlockDiag2_apply, dite_eq_right hi, dite_eq_right hj]
    rfl
  rwa [heq]

private theorem hasZeroSkewDiags_of_mem_hankelPartitionFinset {F : Type*} [Field F] [Fintype F] :
    ∀ {N : ℕ}, 1 ≤ N → ∀ {P : HankelPartition N} {H : Matrix (Fin N) (Fin N) F},
      H ∈ hankelPartitionFinset (F := F) P →
      (P.tailBlocks = [] → ∀ (h : ℕ), P.piParam ≤ 1 → h + 2 ≤ 2 * N → HasZeroSkewDiags h H) ∧
      (∀ (hne : P.tailBlocks ≠ []) (h : ℕ),
        HasZeroSkewDiags h H ↔ h + 1 ≤ P.tailBlocks.head hne)
  | N, hN, P, H, hmem => by
    obtain ⟨hH, hredP⟩ := mem_hankelPartitionFinset.mp hmem
    have hinv := hredP.invariants
    have hrhoH : strictHankelRho H = P.rhoParam := by
      have hc := strictHankelRho_mul_mul_transpose
        (isUpperUnitriangular_transpose_hankelElim H) H
      rw [← hankelRed_def] at hc
      omega
    have hpiH : strictHankelPi H = P.piParam := by
      have hc := strictHankelPi_mul_mul_transpose
        (isUpperUnitriangular_transpose_hankelElim H) H
      rw [← hankelRed_def] at hc
      omega
    refine ⟨fun hnil h hpi hh ↦ ?_, fun hne h ↦ ?_⟩
    · have hrho0 : strictHankelRho H = 0 := by
        rw [hrhoH, HankelPartition.rhoParam_def, hnil, List.sum_nil]
      rcases eq_or_ne (strictHankelPi H) 0 with hpi0 | hpi_ne
      · rw [(strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero hrho0).mp hpi0]
        exact hasZeroSkewDiags_zero_right h
      · have hpi1 : strictHankelPi H = 1 := by omega
        have hzd := (structure_of_strictHankelRho_eq_zero hN hH hrho0 (by omega)).1
        exact hzd.mono (by omega)
    · let last := P.tailBlocks.getLast hne
      have h1 : 1 ≤ last := P.tail_pos _ (List.getLast_mem hne)
      have hsplit : P.tailBlocks.dropLast ++ [last] = P.tailBlocks :=
        List.dropLast_append_getLast hne
      have hrho_pos : 0 < P.rhoParam := by
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + last := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        rw [HankelPartition.rhoParam_def]; omega
      have hrho_lt : P.rhoParam < N := P.rhoParam_lt
      let A := H.leadingPrincipalSubmatrix hrho_lt.le
      have hA_unit : IsUnit A := by
        have hu := isUnit_leadingPrincipalSubmatrix_strictHankelRho (H := H) (hrhoH ▸ hrho_pos)
        have haux : ∀ {r : ℕ} (hr : r ≤ N), r = P.rhoParam →
            IsUnit (H.leadingPrincipalSubmatrix hr) → IsUnit A := by
          intro r hr heq; subst heq; exact id
        exact haux (strictHankelRho_le H) hrhoH hu
      have hA_not_zd : ¬ HasZeroSkewDiags P.rhoParam A := by
        intro hzd
        have hdet0 : A.det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero ⟨0, hrho_pos⟩ fun j ↦ hzd _ _ (by simp)
        exact not_isUnit_zero (hdet0 ▸ (Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
      have hA_mem : A ∈ hankelPartitionFinset (F := F) (P.peelTail hne) := by
        rw [mem_hankelPartitionFinset]
        refine ⟨isHankelMatrix_leadingPrincipalSubmatrix hrho_lt.le hH, ?_⟩
        rw [hankelRed_leadingPrincipalSubmatrix hrho_lt.le hH]
        rw [hasHankelPartition_cons_iff hne] at hredP
        obtain ⟨Mtop, H1', htop, _, hMeq⟩ := hredP
        have hlead : (hankelRed H).leadingPrincipalSubmatrix hrho_lt.le = Mtop := by
          rw [hMeq, leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl,
            Matrix.leadingPrincipalSubmatrix_self]
        rwa [hlead]
      by_cases hnil' : (P.peelTail hne).tailBlocks = []
      · have hdl_nil : P.tailBlocks.dropLast = [] := hnil'
        have hsingle : P.tailBlocks = [last] := by
          rw [← hsplit, hdl_nil, List.nil_append]
        have hhead_eq : P.tailBlocks.head hne = P.rhoParam := by
          have h1' : P.tailBlocks.head hne = last := by
            have haux : ∀ (xs : List ℕ) (hxs : xs ≠ []), xs = [last] → xs.head hxs = last := by
              intro xs hxs heq; subst heq; rfl
            exact haux P.tailBlocks hne hsingle
          have h2' : P.rhoParam = last := by
            rw [HankelPartition.rhoParam_def, hsingle, List.sum_singleton]
          exact h1'.trans h2'.symm
        have hA_redP := (mem_hankelPartitionFinset.mp hA_mem).2
        have hA_rho0 : strictHankelRho A = 0 := by
          have hc := strictHankelRho_mul_mul_transpose
            (isUpperUnitriangular_transpose_hankelElim A) A
          rw [← hankelRed_def, hA_redP.invariants.1,
            HankelPartition.rhoParam_def, hnil', List.sum_nil] at hc
          exact hc.symm
        have hA_eq_red : hankelRed A = A :=
          hankelRed_of_strictHankelRho_eq_zero hA_rho0
        rw [hA_eq_red, hasHankelPartition_nil_iff hnil'] at hA_redP
        obtain ⟨H1', hH1', hA_block⟩ := hA_redP
        have hpi_eq : (P.peelTail hne).piParam = P.rhoParam := by
          have hs := (P.peelTail hne).sum_eq
          rw [hnil', List.sum_nil, HankelPartition.peelTail_zeroPad] at hs
          omega
        have hzp0 : (P.peelTail hne).zeroPad = 0 := P.peelTail_zeroPad hne
        have hskew_H1 : IsLowerSkewTriangularHankel H1' := hH1'.resolve_left (by omega)
        have hA_skew : IsLowerSkewTriangularHankel A := by
          rw [hA_block]
          exact isLowerSkew_finBlockDiag2_zero_left _ hzp0 0 hskew_H1
        rw [hhead_eq]
        refine ⟨fun hzd ↦ ?_, fun hle i j hij ↦ ?_⟩
        · by_contra hgt
          have hlt : P.rhoParam - 1 < h := by omega
          have h0 : A ⟨0, hrho_pos⟩ ⟨P.rhoParam - 1, by omega⟩ = 0 :=
            hzd ⟨0, by omega⟩ ⟨P.rhoParam - 1, by omega⟩ (by simp; omega)
          have hmain : mainSkewDiagEntry A = 0 := by
            rw [mainSkewDiagEntry_of_pos hrho_pos]
            exact h0
          exact hA_skew.mainSkewDiagEntry_ne_zero hmain
        · have hi : i.1 < P.rhoParam := by omega
          have hj : j.1 < P.rhoParam := by omega
          have hAij : A ⟨i.1, hi⟩ ⟨j.1, hj⟩ = 0 := hA_skew.eq_zero_of_lt (by dsimp; omega)
          exact hAij
      · have ih := (hasZeroSkewDiags_of_mem_hankelPartitionFinset hrho_pos hA_mem).2 hnil' h
        have hhead_eq : (P.peelTail hne).tailBlocks.head hnil' = P.tailBlocks.head hne := by
          have hdl : P.tailBlocks.dropLast ≠ [] := hnil'
          cases hlist : P.tailBlocks.dropLast with
          | nil => exact absurd hlist hdl
          | cons a as =>
            have hP : P.tailBlocks = a :: (as ++ [last]) := by
              rw [← hsplit, hlist, List.cons_append]
            have h1' : (P.peelTail hne).tailBlocks.head hnil' = a := by
              have haux : ∀ (xs : List ℕ) (hxs : xs ≠ []), xs = a :: as → xs.head hxs = a := by
                intro xs hxs heq; subst heq; rfl
              exact haux (P.peelTail hne).tailBlocks hnil' hlist
            have h2' : P.tailBlocks.head hne = a := by
              have haux : ∀ (xs : List ℕ) (hxs : xs ≠ []),
                  xs = a :: (as ++ [last]) → xs.head hxs = a := by
                intro xs hxs heq; subst heq; rfl
              exact haux P.tailBlocks hne hP
            exact h1'.trans h2'.symm
        rw [hhead_eq] at ih
        have hhead_le : P.tailBlocks.head hne ≤ P.rhoParam := by
          rw [HankelPartition.rhoParam_def]
          exact List.le_sum_of_mem (List.head_mem hne)
        refine ⟨fun hzd ↦ ?_, fun hle ↦ ?_⟩
        · rcases le_or_gt h P.rhoParam with hhρ | hρh
          · exact ih.mp fun i j hij ↦ hzd _ _ hij
          · exfalso
            exact hA_not_zd fun i j hij ↦ hzd _ _ (lt_trans hij hρh)
        · have hAzd := ih.mpr hle
          intro i j hij
          have hi : i.1 < P.rhoParam := by omega
          have hj : j.1 < P.rhoParam := by omega
          exact hAzd ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
termination_by N => N
decreasing_by
  exact hrho_lt

private theorem leadingPrincipalSubmatrix_rho_and_rank_of_hasHankelPartition {F : Type*} [Field F] :
    ∀ {N : ℕ} {P : HankelPartition N} {M : Matrix (Fin N) (Fin N) F},
      HasHankelPartition M P →
      ∀ {k : ℕ}, 1 ≤ k → k ≤ P.rhoParam + P.zeroPad → ∀ (hkN : k ≤ N),
        strictHankelRho (M.leadingPrincipalSubmatrix hkN) = maxPrefixSumLe P.tailBlocks (k - 1) ∧
          (M.leadingPrincipalSubmatrix hkN).rank = blocksPrefixRank P.tailBlocks k
  | N, P, M, hM, k, hk1, hk_pad, hkN => by
    by_cases hnil : P.tailBlocks = []
    · have hrho0 : P.rhoParam = 0 := by
        rw [HankelPartition.rhoParam_def, hnil, List.sum_nil]
      have hk_zp : k ≤ P.zeroPad := by omega
      rw [hasHankelPartition_nil_iff hnil] at hM
      obtain ⟨H1', _, rfl⟩ := hM
      have hlead0 : (finBlockDiag2
          (by have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega)
          (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1').leadingPrincipalSubmatrix hkN =
          0 := by
        rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le _ hk_zp, leadingPrincipalSubmatrix_zero]
      rw [hlead0, hnil]
      simp [maxPrefixSumLe, blocksPrefixRank]
    · let L := P.tailBlocks.dropLast
      let b := P.tailBlocks.getLast hnil
      have hsplit : L ++ [b] = P.tailBlocks := List.dropLast_append_getLast hnil
      have hb_pos : 1 ≤ b := P.tail_pos b (List.getLast_mem hnil)
      have hL_pos : ∀ p ∈ L, 1 ≤ p := fun p hp ↦ P.tail_pos p (List.dropLast_subset _ hp)
      have hrho_sum : P.rhoParam = L.sum + b := by
        rw [HankelPartition.rhoParam_def, ← hsplit, List.sum_append, List.sum_singleton]
      have hrho_pos : 0 < P.rhoParam := by omega
      have hrho_lt : P.rhoParam < N := P.rhoParam_lt
      rw [← hsplit, maxPrefixSumLe_append_singleton L hL_pos b hb_pos (k - 1),
        blocksPrefixRank_append_singleton L hL_pos b hb_pos k]
      rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, _, rfl⟩ := hM
      have hsum_full : P.rhoParam + (P.zeroPad + P.piParam) = N := by
        have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
      have hMtop_unit : IsUnit Mtop :=
        isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop
          (P.peelTail_zeroPad hnil)
      rcases le_or_gt k L.sum with hkL | hLk
      · have hk1_lt : k - 1 < L.sum := by omega
        rw [ite_eq_left hk1_lt, ite_eq_left hkL]
        have hk_rho : k ≤ P.rhoParam := by omega
        have hk_peel_pad : k ≤ (P.peelTail hnil).rhoParam + (P.peelTail hnil).zeroPad := by
          rw [HankelPartition.rhoParam_def, HankelPartition.peelTail_tailBlocks,
            HankelPartition.peelTail_zeroPad]
          exact le_trans hkL (Nat.le_add_right _ _)
        have ih := leadingPrincipalSubmatrix_rho_and_rank_of_hasHankelPartition htop hk1
          hk_peel_pad hk_rho
        rw [HankelPartition.peelTail_tailBlocks] at ih
        rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le hsum_full hk_rho]
        exact ih
      · have hk1_ge : ¬ k - 1 < L.sum := by omega
        have hkL_not : ¬ k ≤ L.sum := by omega
        rw [ite_eq_right hk1_ge, ite_eq_right hkL_not]
        rcases le_or_gt k (L.sum + b) with hkρ | hρk
        · have hk1_lt_ρ : k - 1 < L.sum + b := by omega
          rw [ite_eq_left hk1_lt_ρ, ite_eq_left hkρ]
          have hk_rho : k ≤ P.rhoParam := by omega
          rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le hsum_full hk_rho]
          by_cases hLnil : L = []
          · have hpeel_nil : (P.peelTail hnil).tailBlocks = [] := hLnil
            have hLsum0 : L.sum = 0 := by simp [hLnil]
            rw [hLsum0, Nat.sub_zero, zero_add]
            have htop' := htop
            rw [hasHankelPartition_nil_iff hpeel_nil] at htop'
            obtain ⟨Hb, hHb, hMtop_eq⟩ := htop'
            have hzb0 : (P.peelTail hnil).zeroPad = 0 := P.peelTail_zeroPad hnil
            have hpib : (P.peelTail hnil).piParam = b := rfl
            have hHb_skew : IsLowerSkewTriangularHankel Hb := hHb.resolve_left (by omega)
            have hMtop_skew : IsLowerSkewTriangularHankel Mtop := by
              rw [hMtop_eq]
              exact isLowerSkew_finBlockDiag2_zero_left _ hzb0 0 hHb_skew
            have hb_eq : P.rhoParam = b := by omega
            refine ⟨?_, ?_⟩
            · rw [strictHankelRho_eq_zero_iff]
              intro j hjk hj1
              rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix]
              exact hMtop_skew.not_isUnit_leadingPrincipalSubmatrix hj1 (lt_of_lt_of_le hjk hk_rho)
            · have hrk :=
                rank_leadingPrincipalSubmatrix_of_isLowerSkewTriangularHankel hk_rho hMtop_skew
              omega
          · have hpeel_ne : (P.peelTail hnil).tailBlocks ≠ [] := hLnil
            have hLsum_pos : 1 ≤ L.sum := by
              cases hL_eq : L with
              | nil => exact absurd hL_eq hLnil
              | cons a as =>
                have ha : 1 ≤ a := hL_pos a (by simp [hL_eq])
                rw [List.sum_cons]; omega
            have htop' := htop
            rw [hasHankelPartition_cons_iff hpeel_ne] at htop'
            obtain ⟨Mtop2, Hb, htop2, hHb, hMtop_eq⟩ := htop'
            have hMtop2_unit : IsUnit Mtop2 :=
              isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop2
                ((P.peelTail hnil).peelTail_zeroPad hpeel_ne)
            have hpeel_rho : (P.peelTail hnil).rhoParam = L.sum := by
              rw [HankelPartition.rhoParam_def, HankelPartition.peelTail_tailBlocks]
            have hzb0 : (P.peelTail hnil).zeroPad = 0 := P.peelTail_zeroPad hnil
            have hpib : (P.peelTail hnil).piParam = b := rfl
            have hHb_skew : IsLowerSkewTriangularHankel Hb := hHb.resolve_left (by omega)
            let tailB := finBlockDiag2
              (rfl : (P.peelTail hnil).zeroPad + (P.peelTail hnil).piParam =
                (P.peelTail hnil).zeroPad + (P.peelTail hnil).piParam)
              (0 : Matrix (Fin (P.peelTail hnil).zeroPad) (Fin (P.peelTail hnil).zeroPad) F) Hb
            have htailB_skew : IsLowerSkewTriangularHankel tailB :=
              isLowerSkew_finBlockDiag2_zero_left rfl hzb0 0 hHb_skew
            have hlead_split : Mtop.leadingPrincipalSubmatrix hk_rho =
                finBlockDiag2 (by omega :
                  (P.peelTail hnil).rhoParam + (k - (P.peelTail hnil).rhoParam) = k)
                  Mtop2 (tailB.leadingPrincipalSubmatrix
                    (p := k - (P.peelTail hnil).rhoParam) (by omega)) := by
              rw [hMtop_eq]
              exact leadingPrincipalSubmatrix_finBlockDiag2_of_ge _ (by omega) hk_rho Mtop2 tailB
            rw [hlead_split]
            refine ⟨?_, ?_⟩
            · rw [strictHankelRho_eq_iff hLsum_pos hLk]
              refine ⟨?_, fun j hjk hj_gt ↦ ?_⟩
              · have hle_p : L.sum ≤ (P.peelTail hnil).rhoParam := by omega
                rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le _ hle_p]
                have hcast_u : ∀ {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (heq : r₁ = r₂)
                    (X : Matrix (Fin r₂) (Fin r₂) F),
                    IsUnit X → IsUnit (X.leadingPrincipalSubmatrix hr) := by
                  intro r₁ r₂ hr heq X hX; subst heq; simpa using hX
                exact hcast_u _ hpeel_rho.symm Mtop2 hMtop2_unit
              · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_ge _ (by omega) hjk.le,
                  Matrix.isUnit_iff_isUnit_det, det_finBlockDiag2, IsUnit.mul_iff]
                rintro ⟨_, hsub⟩
                rw [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix] at hsub
                exact htailB_skew.not_isUnit_leadingPrincipalSubmatrix (by omega) (by omega)
                  ((Matrix.isUnit_iff_isUnit_det _).mpr hsub)
            · rw [rank_finBlockDiag2, Matrix.rank_of_isUnit _ hMtop2_unit, Fintype.card_fin,
                rank_leadingPrincipalSubmatrix_of_isLowerSkewTriangularHankel _ htailB_skew]
              rw [hpeel_rho, hzb0, hpib, zero_add]
        · have hk1_ge_ρ : ¬ k - 1 < L.sum + b := by omega
          have hkρ_not : ¬ k ≤ L.sum + b := by omega
          rw [ite_eq_right hk1_ge_ρ, ite_eq_right hkρ_not]
          have hρ_le_k : P.rhoParam ≤ k := by omega
          have hk_sub_zp : k - P.rhoParam ≤ P.zeroPad := by omega
          rw [leadingPrincipalSubmatrix_finBlockDiag2_of_ge hsum_full hρ_le_k hkN,
            leadingPrincipalSubmatrix_finBlockDiag2_of_le rfl hk_sub_zp,
            leadingPrincipalSubmatrix_zero]
          refine ⟨?_, ?_⟩
          · rw [← hrho_sum, strictHankelRho_eq_iff hrho_pos (by omega)]
            refine ⟨?_, fun j hjk hj_gt ↦ ?_⟩
            · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl,
                Matrix.leadingPrincipalSubmatrix_self]
              exact hMtop_unit
            · rw [leadingPrincipalSubmatrix_finBlockDiag2_of_ge _ hj_gt.le hjk.le,
                leadingPrincipalSubmatrix_zero, Matrix.isUnit_iff_isUnit_det,
                det_finBlockDiag2, IsUnit.mul_iff]
              rintro ⟨_, h0⟩
              let _ : Nonempty (Fin (j - P.rhoParam)) := ⟨⟨0, by omega⟩⟩
              rw [Matrix.det_zero] at h0
              exact not_isUnit_zero h0
          · rw [rank_finBlockDiag2, Matrix.rank_of_isUnit _ hMtop_unit,
              Matrix.rank_zero, Fintype.card_fin, add_zero, hrho_sum]
termination_by N => N
decreasing_by
  exact hrho_lt

/-! #### 3.2 Shifted composition generating sums and admissible block lists -/

/-- Finite set of ordered positive-integer compositions summing to `s`. -/
private def posListsWithSum : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 =>
    (Finset.Icc 1 (s + 1)).attach.biUnion fun a ↦
      have _ha : 1 ≤ a.1 := (Finset.mem_Icc.mp a.2).1
      (posListsWithSum (s + 1 - a.1)).map ⟨fun L ↦ a.1 :: L, List.cons_injective⟩
termination_by s => s
decreasing_by
  omega

private theorem mem_posListsWithSum :
    ∀ {s : ℕ} {L : List ℕ}, L ∈ posListsWithSum s ↔ (∀ p ∈ L, 1 ≤ p) ∧ L.sum = s
  | 0, L => by
    rw [posListsWithSum, Finset.mem_singleton]
    refine ⟨?_, fun ⟨hpos, hsum⟩ ↦ ?_⟩
    · rintro rfl; simp
    · cases L with
      | nil => rfl
      | cons a as =>
        have ha : 1 ≤ a := hpos a (by simp)
        rw [List.sum_cons] at hsum; omega
  | s + 1, L => by
    rw [posListsWithSum, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨hpos, hsum⟩ ↦ ?_⟩
    · rintro ⟨⟨a, ha_mem⟩, _, hmap⟩
      obtain ⟨ha1, has1⟩ := Finset.mem_Icc.mp ha_mem
      rw [Finset.mem_map] at hmap
      obtain ⟨L', hL', rfl⟩ := hmap
      obtain ⟨hL'_pos, hL'_sum⟩ := mem_posListsWithSum.mp hL'
      dsimp at hL'_sum
      refine ⟨fun p hp ↦ ?_, by dsimp; omega⟩
      dsimp at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ha1
      · exact hL'_pos p hp'
    · cases L with
      | nil => simp at hsum
      | cons a as =>
        have ha1 : 1 ≤ a := hpos a (by simp)
        rw [List.sum_cons] at hsum
        have ha_mem : a ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨ha1, by omega⟩
        refine ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, Finset.mem_map.mpr ⟨as, ?_, rfl⟩⟩
        exact mem_posListsWithSum.mpr
          ⟨fun p hp ↦ hpos p (by simp [hp]), by change as.sum = s + 1 - a; omega⟩
termination_by s => s
decreasing_by
  all_goals dsimp; omega

private theorem geom_telescoping {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    1 + ∑ j ∈ Finset.range d, (q - 1) * q ^ j = q ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    calc
      q ^ m + (q - 1) * q ^ m = (1 + (q - 1)) * q ^ m := by ring
      _ = q * q ^ m := by rw [Nat.add_sub_cancel' hq]
      _ = q ^ m * q := mul_comm _ _

private theorem sum_posListsWithSum_pow {q : ℕ} (hq : 1 ≤ q) :
    ∀ {s : ℕ}, 1 ≤ s →
      ∑ L ∈ posListsWithSum s, (q - 1) ^ L.length = (q - 1) * q ^ (s - 1)
  | 0, hs => by omega
  | d + 1, _ => by
    rw [posListsWithSum, Finset.sum_biUnion]
    · rw [Finset.sum_attach (Finset.Icc 1 (d + 1)) fun a ↦
        ∑ L ∈ (posListsWithSum (d + 1 - a)).map ⟨fun L ↦ a :: L, List.cons_injective⟩,
          (q - 1) ^ L.length]
      have hsplit_Icc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_mem : d + 1 ∉ Finset.Icc 1 d := by simp
      rw [hsplit_Icc, Finset.sum_insert hnot_mem]
      have htop : ∑ L ∈ (posListsWithSum (d + 1 - (d + 1))).map
          ⟨fun L ↦ (d + 1) :: L, List.cons_injective⟩, (q - 1) ^ L.length = q - 1 := by
        rw [Nat.sub_self, posListsWithSum]; simp
      have hrest : ∑ a ∈ Finset.Icc 1 d,
          ∑ L ∈ (posListsWithSum (d + 1 - a)).map ⟨fun L ↦ a :: L, List.cons_injective⟩,
            (q - 1) ^ L.length =
          (q - 1) * ∑ j ∈ Finset.range d, (q - 1) * q ^ j := by
        have hterm : ∀ a ∈ Finset.Icc 1 d,
            ∑ L ∈ (posListsWithSum (d + 1 - a)).map ⟨fun L ↦ a :: L, List.cons_injective⟩,
              (q - 1) ^ L.length =
            (q - 1) * ((q - 1) * q ^ (d - a)) := by
          intro a ha
          obtain ⟨ha1, had⟩ := Finset.mem_Icc.mp ha
          rw [Finset.sum_map]
          have hpow : ∀ L : List ℕ, (q - 1) ^ (a :: L).length = (q - 1) * (q - 1) ^ L.length :=
            fun L ↦ by rw [List.length_cons, pow_succ']
          simp_rw [Function.Embedding.coeFn_mk, hpow, ← Finset.mul_sum]
          congr 1
          have ih := sum_posListsWithSum_pow hq (s := d + 1 - a) (by omega)
          rwa [show d + 1 - a - 1 = d - a by omega] at ih
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun a _ ↦ d - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        · obtain ⟨ha1, had⟩ := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
        · obtain ⟨_, h1⟩ := Finset.mem_Icc.mp ha₁
          obtain ⟨_, h2⟩ := Finset.mem_Icc.mp ha₂; omega
        · have hjd : j < d := Finset.mem_range.mp hj
          exact ⟨d - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [htop, hrest]
      have hfactor : (q - 1) + (q - 1) * ∑ j ∈ Finset.range d, (q - 1) * q ^ j =
          (q - 1) * (1 + ∑ j ∈ Finset.range d, (q - 1) * q ^ j) := by ring
      rw [hfactor, geom_telescoping hq d, Nat.add_sub_cancel]
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro L h1 h2
      rw [Finset.mem_map] at h1 h2
      obtain ⟨L₁, _, rfl⟩ := h1
      obtain ⟨L₂, _, heq⟩ := h2
      exact hne (Subtype.ext (List.cons.inj heq).1.symm)
termination_by s => s
decreasing_by
  dsimp; omega

/-- Finite set of compositions of `s` whose first element is at least `K + 1`. -/
private def shiftedHeadLists (K s : ℕ) : Finset (List ℕ) :=
  (posListsWithSum s).filter fun L ↦ ∃ hne : L ≠ [], K + 1 ≤ L.head hne

private theorem mem_shiftedHeadLists {K s : ℕ} {L : List ℕ} :
    L ∈ shiftedHeadLists K s ↔
      (∀ p ∈ L, 1 ≤ p) ∧ L.sum = s ∧ ∃ hne : L ≠ [], K + 1 ≤ L.head hne := by
  rw [shiftedHeadLists, Finset.mem_filter, mem_posListsWithSum, and_assoc]

private theorem shiftedHeadLists_eq_empty_of_le {K s : ℕ} (hs : s ≤ K) :
    shiftedHeadLists K s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨_, hsum, hne, hhead⟩ := mem_shiftedHeadLists.mp hL
  have hle : L.head hne ≤ L.sum := List.le_sum_of_mem (List.head_mem hne)
  omega

private theorem sum_shiftedHeadLists_pow {q K s : ℕ} (hq : 1 ≤ q) :
    ∑ L ∈ shiftedHeadLists K s, (q - 1) ^ L.length =
      if K + 1 ≤ s then (q - 1) * q ^ (s - K - 1) else 0 := by
  by_cases hKs : K + 1 ≤ s
  · rw [ite_eq_left hKs]
    let shiftMap : List ℕ → List ℕ
      | [] => []
      | c :: cs => (c + K) :: cs
    have hbij : ∑ L ∈ shiftedHeadLists K s, (q - 1) ^ L.length =
        ∑ L' ∈ posListsWithSum (s - K), (q - 1) ^ L'.length := by
      symm
      refine Finset.sum_bij (fun L' _ ↦ shiftMap L') (fun L' hL' ↦ ?_)
        (fun L₁ hL₁ L₂ hL₂ heq ↦ ?_) (fun L hL ↦ ?_) (fun L' hL' ↦ ?_)
      · obtain ⟨hpos', hsum'⟩ := mem_posListsWithSum.mp hL'
        cases L' with
        | nil => simp at hsum'; omega
        | cons c cs =>
          have hc1 : 1 ≤ c := hpos' c (by simp)
          rw [List.sum_cons] at hsum'
          refine mem_shiftedHeadLists.mpr ⟨fun p hp ↦ ?_,
            by change (c + K) + cs.sum = s; omega,
            ⟨by simp [shiftMap], by simp [shiftMap]; omega⟩⟩
          dsimp [shiftMap] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · exact hpos' p (by simp [hp'])
      · obtain ⟨_, hs1⟩ := mem_posListsWithSum.mp hL₁
        obtain ⟨_, hs2⟩ := mem_posListsWithSum.mp hL₂
        cases L₁ with
        | nil => simp at hs1; omega
        | cons c₁ cs₁ =>
          cases L₂ with
          | nil => simp at hs2; omega
          | cons c₂ cs₂ =>
            dsimp [shiftMap] at heq
            obtain ⟨hc, hcs⟩ := List.cons.inj heq
            subst hcs; congr 1; omega
      · obtain ⟨hpos, hsum, hne, hhead⟩ := mem_shiftedHeadLists.mp hL
        cases L with
        | nil => exact absurd rfl hne
        | cons b bs =>
          dsimp at hhead; rw [List.sum_cons] at hsum
          refine ⟨(b - K) :: bs, mem_posListsWithSum.mpr ⟨fun p hp ↦ ?_, ?_⟩, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · omega
            · exact hpos p (by simp [hp'])
          · rw [List.sum_cons]; omega
          · dsimp [shiftMap]; congr 1; omega
      · obtain ⟨_, hs'⟩ := mem_posListsWithSum.mp hL'
        cases L' with
        | nil => simp at hs'; omega
        | cons c cs => rfl
    rw [hbij, sum_posListsWithSum_pow hq (by omega)]
  · rw [ite_eq_right hKs, shiftedHeadLists_eq_empty_of_le (by omega), Finset.sum_empty]

private theorem maxPrefixSumLe_le_bound (L : List ℕ) (m : ℕ) : maxPrefixSumLe L m ≤ m := by
  induction L generalizing m with
  | nil => simp [maxPrefixSumLe]
  | cons b bs ih =>
    dsimp [maxPrefixSumLe]
    split_ifs with hbm
    · have := ih (m - b); omega
    · omega

private theorem maxPrefixSumLe_le_sum (L : List ℕ) (m : ℕ) : maxPrefixSumLe L m ≤ L.sum := by
  induction L generalizing m with
  | nil => simp [maxPrefixSumLe]
  | cons b bs ih =>
    rw [List.sum_cons]; dsimp [maxPrefixSumLe]
    split_ifs with hbm
    · have := ih (m - b); omega
    · omega

private theorem maxPrefixSumLe_and_rank_of_sum_le (L : List ℕ) (hL : ∀ p ∈ L, 1 ≤ p)
    {m : ℕ} (hle : L.sum ≤ m) :
    maxPrefixSumLe L m = L.sum ∧ blocksPrefixRank L (m + 1) = L.sum := by
  induction L generalizing m with
  | nil => simp [maxPrefixSumLe, blocksPrefixRank]
  | cons b bs ih =>
    have hb : 1 ≤ b := hL b (by simp)
    have hbs : ∀ p ∈ bs, 1 ≤ p := fun p hp ↦ hL p (by simp [hp])
    rw [List.sum_cons] at hle ⊢
    have hbm : b ≤ m := by omega
    have hnot : ¬ m + 1 ≤ b := by omega
    have hsub : m + 1 - b = (m - b) + 1 := by omega
    dsimp [maxPrefixSumLe, blocksPrefixRank]
    rw [ite_eq_left hbm, ite_eq_right hnot, hsub]
    have hm_sub : bs.sum ≤ m - b := by omega
    obtain ⟨ih1, ih2⟩ := ih hbs hm_sub
    rw [ih1, ih2]; exact ⟨rfl, rfl⟩

private theorem append_inj_of_pos_sum_eq :
    ∀ {L₁ L₁' L₂ L₂' : List ℕ},
      (∀ p ∈ L₁, 1 ≤ p) → (∀ p ∈ L₁', 1 ≤ p) →
      L₁.sum = L₁'.sum → L₁ ++ L₂ = L₁' ++ L₂' → L₁ = L₁' ∧ L₂ = L₂'
  | [], [], L₂, L₂', _, _, _, heq => ⟨rfl, heq⟩
  | [], b :: bs, _, _, _, hpos', hsum, _ => by
    have hb : 1 ≤ b := hpos' b (by simp)
    simp [List.sum_cons] at hsum; omega
  | a :: as, [], _, _, hpos, _, hsum, _ => by
    have ha : 1 ≤ a := hpos a (by simp)
    simp [List.sum_cons] at hsum; omega
  | a :: as, b :: bs, L₂, L₂', hpos, hpos', hsum, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, htail⟩ := heq
    simp only [List.sum_cons] at hsum
    obtain ⟨h1, h2⟩ := append_inj_of_pos_sum_eq
      (fun p hp ↦ hpos p (by simp [hp])) (fun p hp ↦ hpos' p (by simp [hp])) (by omega) htail
    exact ⟨congrArg (a :: ·) h1, h2⟩

/-- Characterization of positive block lists splitting across cut `m` (`0 < ρ₂ < L.sum`,
`ρ₂ ≤ m`). -/
private theorem prefix_split_iff (L : List ℕ) :
    (∀ p ∈ L, 1 ≤ p) → ∀ (m ρ₂ : ℕ), 0 < ρ₂ → ρ₂ ≤ m → ρ₂ < L.sum →
      ((maxPrefixSumLe L m = ρ₂ ∧ blocksPrefixRank L (m + 1) - maxPrefixSumLe L m ≤ 1) ↔
        ∃ L₁ L₂ : List ℕ, L = L₁ ++ L₂ ∧ L₁.sum = ρ₂ ∧
          ∃ hne₂ : L₂ ≠ [], 2 * m + 1 - 2 * ρ₂ ≤ L₂.head hne₂) := by
  induction L with
  | nil =>
    intro _ _ _ _ _ hlt
    simp at hlt
  | cons b bs ih =>
    intro hL m ρ₂ hρ2_pos hρ2_le hρ2_lt
    have hb : 1 ≤ b := hL b (by simp)
    have hbs : ∀ p ∈ bs, 1 ≤ p := fun p hp ↦ hL p (by simp [hp])
    rw [List.sum_cons] at hρ2_lt
    dsimp [maxPrefixSumLe, blocksPrefixRank]
    rcases lt_trichotomy b ρ₂ with hb_lt | rfl | hb_gt
    · have hbm : b ≤ m := by omega
      have hnot : ¬ m + 1 ≤ b := by omega
      have hsub_m1 : m + 1 - b = (m - b) + 1 := by omega
      have hbound_eq : 2 * (m - b) + 1 - 2 * (ρ₂ - b) = 2 * m + 1 - 2 * ρ₂ := by omega
      have h_pos' : 0 < ρ₂ - b := by omega
      have h_le' : ρ₂ - b ≤ m - b := by omega
      have h_lt' : ρ₂ - b < bs.sum := by omega
      rw [ite_eq_left hbm, ite_eq_right hnot, hsub_m1, Nat.add_sub_add_left]
      have h_eq : (b + maxPrefixSumLe bs (m - b) = ρ₂) ↔ maxPrefixSumLe bs (m - b) = ρ₂ - b := by
        omega
      rw [h_eq, ih hbs (m - b) (ρ₂ - b) h_pos' h_le' h_lt']
      simp_rw [hbound_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨L₁', L₂, rfl, hsum1, hL₂⟩
        exact ⟨b :: L₁', L₂, rfl, Nat.add_sub_of_le hb_lt.le ▸ congrArg (b + ·) hsum1, hL₂⟩
      · rintro ⟨L₁, L₂, heq, hsum1, hL₂⟩
        cases L₁ with
        | nil => simp at hsum1; omega
        | cons a L₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [List.sum_cons] at hsum1
          exact ⟨L₁', L₂, rfl, by clear hL₂; omega, hL₂⟩
    · have hbm : b ≤ m := hρ2_le
      have hnot : ¬ m + 1 ≤ b := by omega
      have hsub_m1 : m + 1 - b = (m - b) + 1 := by omega
      rw [ite_eq_left hbm, ite_eq_right hnot, hsub_m1, Nat.add_sub_add_left]
      refine ⟨fun ⟨hmax, hpi⟩ ↦ ?_, ?_⟩
      · have hmax0 : maxPrefixSumLe bs (m - b) = 0 := by omega
        rw [hmax0, Nat.sub_zero] at hpi
        cases bs with
        | nil => simp at hρ2_lt
        | cons b₂ bs₂ =>
          have hb₂_gt : m - b < b₂ := by
            by_contra hle
            have hb₂_pos : 1 ≤ b₂ := hbs b₂ (by simp)
            dsimp [maxPrefixSumLe] at hmax0
            rw [ite_eq_left (Nat.le_of_not_lt hle)] at hmax0; omega
          have hb₂_le : (m - b) + 1 ≤ b₂ := by omega
          dsimp [blocksPrefixRank] at hpi
          rw [ite_eq_left hb₂_le] at hpi
          refine ⟨[b], b₂ :: bs₂, rfl, by simp, ⟨by simp, by dsimp; omega⟩⟩
      · rintro ⟨L₁, L₂, heq, hsum1, hne₂, hhead₂⟩
        have hL₁_eq : L₁ = [b] ∧ L₂ = bs := by
          cases L₁ with
          | nil => simp at hsum1; omega
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, htail⟩ := heq
            rw [List.sum_cons] at hsum1
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c cs =>
                have hc : 1 ≤ c := hbs c (by rw [htail]; simp)
                rw [List.sum_cons] at hsum1; clear hhead₂; omega
            subst has0; exact ⟨rfl, htail.symm⟩
        obtain ⟨rfl, rfl⟩ := hL₁_eq
        cases L₂ with
        | nil => exact absurd rfl hne₂
        | cons b₂ bs₂ =>
          dsimp at hhead₂
          have hb₂_gt : ¬ b₂ ≤ m - b := by omega
          have hb₂_ge : (m - b) + 1 ≤ b₂ := by omega
          dsimp [maxPrefixSumLe, blocksPrefixRank]
          rw [ite_eq_right hb₂_gt, ite_eq_left hb₂_ge]
          exact ⟨by omega, by omega⟩
    · refine ⟨fun ⟨hmax, _⟩ ↦ ?_, ?_⟩
      · by_cases hbm : b ≤ m
        · rw [ite_eq_left hbm] at hmax; omega
        · rw [ite_eq_right hbm] at hmax; omega
      · rintro ⟨L₁, L₂, heq, hsum1, hL₂⟩
        clear hL₂
        cases L₁ with
        | nil => simp at hsum1; omega
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          rw [List.sum_cons] at hsum1; omega

/-! #### 3.3 Partition decomposition of `hankelPairCount` and master closed form -/

/-- Finite set of admissible `tailBlocks` lists for `(m, h, ρ₂, ρ₁)`. -/
private noncomputable def admissibleBlocksFinset (m h ρ₂ ρ₁ : ℕ) : Finset (List ℕ) := by
  classical
  exact (posListsWithSum ρ₁).filter fun L ↦
    (∀ hne : L ≠ [], h + 1 ≤ L.head hne) ∧
      maxPrefixSumLe L m = ρ₂ ∧
      blocksPrefixRank L (m + 1) - maxPrefixSumLe L m ≤ 1

private theorem mem_admissibleBlocksFinset {m h ρ₂ ρ₁ : ℕ} {L : List ℕ} :
    L ∈ admissibleBlocksFinset m h ρ₂ ρ₁ ↔
      (∀ p ∈ L, 1 ≤ p) ∧ L.sum = ρ₁ ∧
        (∀ hne : L ≠ [], h + 1 ≤ L.head hne) ∧
        maxPrefixSumLe L m = ρ₂ ∧
        blocksPrefixRank L (m + 1) - maxPrefixSumLe L m ≤ 1 := by
  classical
  rw [admissibleBlocksFinset, Finset.mem_filter, mem_posListsWithSum, and_assoc]

/-- Decomposition of `hankelPairCount F n m h ρ₂ ρ₁` into `admissibleBlocksFinset` when `m < n`,
`h ≤ 2 * n`, and `ρ₁ ≤ n`. -/
private theorem hankelPairCount_eq_sum_admissibleBlocks {F : Type*} [Field F] [Fintype F]
    {n m h ρ₂ ρ₁ : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) (hρ1n : ρ₁ ≤ n) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      (∑ L ∈ admissibleBlocksFinset m h ρ₂ ρ₁, (Fintype.card F - 1) ^ L.length) *
        Fintype.card F ^ (ρ₁ + 1) := by
  classical
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hm_le : m + 1 ≤ n + 1 := by omega
  let matTarget : Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
    (hankelZeroSkewSet F (n + 1) (n + 1) h).filter fun H ↦
      strictHankelRho (H.leadingPrincipalSubmatrix hm_le) = ρ₂ ∧
        strictHankelPi (H.leadingPrincipalSubmatrix hm_le) ≤ 1 ∧
        strictHankelRho H = ρ₁ ∧ strictHankelPi H ≤ 1
  have hcard_eq : hankelPairCount F n m h ρ₂ ρ₁ = matTarget.card := by
    rw [hankelPairCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun α ↦ ⟨seqHankel (n + 1) (n + 1) α.1, ?_⟩
        invFun := fun H ↦ ⟨((zeroPrefixSeqEquivHankelZeroSkew F n h).symm
          ⟨H.1, (Finset.mem_filter.mp H.2).1⟩).1, ?_⟩
        left_inv := fun α ↦ Subtype.ext <| by
          have hmem := (mem_hankelPairSeqFinset.mp α.2).1
          have hprop : seqHankel (n + 1) (n + 1) α.1 ∈
              hankelZeroSkewSet F (n + 1) (n + 1) h := by
            rw [← zeroPrefixSeqEquivHankelZeroSkew_apply ⟨α.1, hmem⟩]
            exact (zeroPrefixSeqEquivHankelZeroSkew F n h ⟨α.1, hmem⟩).2
          have hsub : (⟨seqHankel (n + 1) (n + 1) α.1, hprop⟩ :
              ↥(hankelZeroSkewSet F (n + 1) (n + 1) h)) =
              zeroPrefixSeqEquivHankelZeroSkew F n h ⟨α.1, hmem⟩ :=
            Subtype.ext (zeroPrefixSeqEquivHankelZeroSkew_apply ⟨α.1, hmem⟩).symm
          have hl := congrArg Subtype.val
            ((zeroPrefixSeqEquivHankelZeroSkew F n h).left_inv ⟨α.1, hmem⟩)
          change ((zeroPrefixSeqEquivHankelZeroSkew F n h).symm _).1 = α.1
          rw [hsub]; exact hl
        right_inv := fun H ↦ Subtype.ext <| by
          have hr := congrArg Subtype.val
            ((zeroPrefixSeqEquivHankelZeroSkew F n h).right_inv
              ⟨H.1, (Finset.mem_filter.mp H.2).1⟩)
          change seqHankel (n + 1) (n + 1)
            ((zeroPrefixSeqEquivHankelZeroSkew F n h).symm ⟨H.1, _⟩).1 = H.1
          rw [← zeroPrefixSeqEquivHankelZeroSkew_apply]; exact hr }
    · obtain ⟨hα0, h1, h2, h3, h4⟩ := mem_hankelPairSeqFinset.mp α.2
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [← zeroPrefixSeqEquivHankelZeroSkew_apply ⟨α.1, hα0⟩]
        exact (zeroPrefixSeqEquivHankelZeroSkew F n h ⟨α.1, hα0⟩).2
      · rw [seqHankel_leadingPrincipalSubmatrix]
        exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨hHzd, h1, h2, h3, h4⟩ := Finset.mem_filter.mp H.2
      let αsub := (zeroPrefixSeqEquivHankelZeroSkew F n h).symm ⟨H.1, hHzd⟩
      have hseq : seqHankel (n + 1) (n + 1) αsub.1 = H.1 := by
        rw [← zeroPrefixSeqEquivHankelZeroSkew_apply αsub]
        exact congrArg Subtype.val ((zeroPrefixSeqEquivHankelZeroSkew F n h).right_inv ⟨H.1, hHzd⟩)
      rw [mem_hankelPairSeqFinset]
      refine ⟨αsub.2, ?_⟩
      rw [← seqHankel_leadingPrincipalSubmatrix hm_le αsub.1, hseq]
      exact ⟨h1, h2, h3, h4⟩
  let mkP0 : ∀ L ∈ admissibleBlocksFinset m h ρ₂ ρ₁, HankelPartition (n + 1) :=
    fun L hL ↦
      have hpos := (mem_admissibleBlocksFinset.mp hL).1
      have hsum := (mem_admissibleBlocksFinset.mp hL).2.1
      ⟨0, n + 1 - ρ₁, L, hpos, by omega, by omega⟩
  let mkP1 : ∀ L ∈ admissibleBlocksFinset m h ρ₂ ρ₁, HankelPartition (n + 1) :=
    fun L hL ↦
      have hpos := (mem_admissibleBlocksFinset.mp hL).1
      have hsum := (mem_admissibleBlocksFinset.mp hL).2.1
      ⟨1, n - ρ₁, L, hpos, by omega, by omega⟩
  let fiber : {L // L ∈ admissibleBlocksFinset m h ρ₂ ρ₁} →
      Finset (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
    fun L ↦ hankelPartitionFinset (F := F) (mkP0 L.1 L.2) ∪
      hankelPartitionFinset (F := F) (mkP1 L.1 L.2)
  have hmat_union : matTarget = (admissibleBlocksFinset m h ρ₂ ρ₁).attach.biUnion fiber := by
    ext H
    simp only [matTarget, fiber, Finset.mem_filter, mem_hankelZeroSkewSet, Finset.mem_biUnion,
      Finset.mem_attach, true_and, Finset.mem_union, mem_hankelPartitionFinset]
    refine ⟨fun ⟨⟨hH, hzd⟩, hρ2H, hπ2H, hρ1H, hπ1H⟩ ↦ ?_, ?_⟩
    · let P := hankelPartition (Nat.succ_pos n) H hH
      have hredP : HasHankelPartition (hankelRed H) P :=
        hasHankelPartition_hankelRed (Nat.succ_pos n) hH
      have hP_rho : P.rhoParam = ρ₁ :=
        (strictHankelRho_hankelPartition (Nat.succ_pos n) hH).trans hρ1H
      have hP_pi : P.piParam ≤ 1 :=
        (strictHankelPi_hankelPartition (Nat.succ_pos n) hH) ▸ hπ1H
      have hmemP : H ∈ hankelPartitionFinset (F := F) P :=
        mem_hankelPartitionFinset.mpr ⟨hH, hredP⟩
      have hzd_iff := hasZeroSkewDiags_of_mem_hankelPartitionFinset (Nat.succ_pos n) hmemP
      have hhead : ∀ hne : P.tailBlocks ≠ [], h + 1 ≤ P.tailBlocks.head hne :=
        fun hne ↦ (hzd_iff.2 hne h).mp hzd
      have hpad : m + 1 ≤ P.rhoParam + P.zeroPad := by
        have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
      have hsub_inv := leadingPrincipalSubmatrix_rho_and_rank_of_hasHankelPartition hredP
        (Nat.succ_pos m) hpad hm_le
      have hsub_red := hankelRed_leadingPrincipalSubmatrix hm_le hH
      have hsub_rho : strictHankelRho (H.leadingPrincipalSubmatrix hm_le) =
          maxPrefixSumLe P.tailBlocks m := by
        have hc := strictHankelRho_mul_mul_transpose
          (isUpperUnitriangular_transpose_hankelElim (H.leadingPrincipalSubmatrix hm_le))
          (H.leadingPrincipalSubmatrix hm_le)
        rw [← hankelRed_def, hsub_red] at hc
        exact hc.symm.trans hsub_inv.1
      have hsub_rk : (H.leadingPrincipalSubmatrix hm_le).rank =
          blocksPrefixRank P.tailBlocks (m + 1) := by
        have hc := rank_mul_mul_transpose
          (isUpperUnitriangular_transpose_hankelElim (H.leadingPrincipalSubmatrix hm_le))
          (H.leadingPrincipalSubmatrix hm_le)
        rw [← hankelRed_def, hsub_red] at hc
        exact hc.symm.trans hsub_inv.2
      have hadm : P.tailBlocks ∈ admissibleBlocksFinset m h ρ₂ ρ₁ := by
        rw [mem_admissibleBlocksFinset]
        refine ⟨P.tail_pos, hP_rho, hhead, hsub_rho.symm.trans hρ2H, ?_⟩
        rw [← hsub_rk, ← hsub_rho, ← strictHankelPi_def]
        exact hπ2H
      refine ⟨⟨P.tailBlocks, hadm⟩, ?_⟩
      have hPrho_sum : P.tailBlocks.sum = ρ₁ := by
        rw [← HankelPartition.rhoParam_def]; exact hP_rho
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP_pi with hpi0 | hpi1
      · left
        refine ⟨hH, ?_⟩
        have hPeq : P = mkP0 P.tailBlocks hadm := by
          apply HankelPartition.ext
          · exact hpi0
          · have := P.sum_eq; dsimp [mkP0]; omega
          · rfl
        rwa [← hPeq]
      · right
        refine ⟨hH, ?_⟩
        have hPeq : P = mkP1 P.tailBlocks hadm := by
          apply HankelPartition.ext
          · exact hpi1
          · have := P.sum_eq; dsimp [mkP1]; omega
          · rfl
        rwa [← hPeq]
    · rintro ⟨⟨L, hL⟩, hcase⟩
      obtain ⟨hpos, hsum, hhead, hmax, hpi_sub⟩ := mem_admissibleBlocksFinset.mp hL
      have hcommon : ∀ (P : HankelPartition (n + 1)),
          P.tailBlocks = L → P.piParam ≤ 1 → H.IsHankelMatrix →
          HasHankelPartition (hankelRed H) P →
          (H.IsHankelMatrix ∧ HasZeroSkewDiags h H) ∧
            strictHankelRho (H.leadingPrincipalSubmatrix hm_le) = ρ₂ ∧
            strictHankelPi (H.leadingPrincipalSubmatrix hm_le) ≤ 1 ∧
            strictHankelRho H = ρ₁ ∧ strictHankelPi H ≤ 1 := by
        intro P hPL hPpi hH hredP
        have hmemP : H ∈ hankelPartitionFinset (F := F) P :=
          mem_hankelPartitionFinset.mpr ⟨hH, hredP⟩
        have hzd_both := hasZeroSkewDiags_of_mem_hankelPartitionFinset (Nat.succ_pos n) hmemP
        have hzd : HasZeroSkewDiags h H := by
          by_cases hnil : P.tailBlocks = []
          · exact hzd_both.1 hnil h hPpi (by omega)
          · refine (hzd_both.2 hnil h).mpr ?_
            have hLne : L ≠ [] := hPL ▸ hnil
            have h1 := hhead hLne
            have heq_hd : P.tailBlocks.head hnil = L.head hLne := by subst hPL; rfl
            omega
        have hpad : m + 1 ≤ P.rhoParam + P.zeroPad := by
          have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
        have hsub_inv := leadingPrincipalSubmatrix_rho_and_rank_of_hasHankelPartition hredP
          (Nat.succ_pos m) hpad hm_le
        have hsub_red := hankelRed_leadingPrincipalSubmatrix hm_le hH
        have hsub_rho : strictHankelRho (H.leadingPrincipalSubmatrix hm_le) = ρ₂ := by
          have hc := strictHankelRho_mul_mul_transpose
            (isUpperUnitriangular_transpose_hankelElim (H.leadingPrincipalSubmatrix hm_le))
            (H.leadingPrincipalSubmatrix hm_le)
          rw [← hankelRed_def, hsub_red, hsub_inv.1, hPL] at hc
          exact hc.symm.trans hmax
        have hsub_rk : (H.leadingPrincipalSubmatrix hm_le).rank = blocksPrefixRank L (m + 1) := by
          have hc := rank_mul_mul_transpose
            (isUpperUnitriangular_transpose_hankelElim (H.leadingPrincipalSubmatrix hm_le))
            (H.leadingPrincipalSubmatrix hm_le)
          rw [← hankelRed_def, hsub_red, hsub_inv.2, hPL] at hc
          exact hc.symm
        have hρ1H : strictHankelRho H = ρ₁ := by
          have hc := strictHankelRho_mul_mul_transpose
            (isUpperUnitriangular_transpose_hankelElim H) H
          rw [← hankelRed_def, hredP.invariants.1,
            HankelPartition.rhoParam_def, hPL] at hc
          exact hc.symm.trans hsum
        have hπ1H : strictHankelPi H ≤ 1 := by
          have hc := strictHankelPi_mul_mul_transpose
            (isUpperUnitriangular_transpose_hankelElim H) H
          rw [← hankelRed_def, hredP.invariants.2.1] at hc
          omega
        refine ⟨⟨hH, hzd⟩, hsub_rho, ?_, hρ1H, hπ1H⟩
        rw [strictHankelPi_def, hsub_rk, hsub_rho, ← hmax]
        exact hpi_sub
      rcases hcase with ⟨hH, hP0⟩ | ⟨hH, hP1⟩
      · exact hcommon (mkP0 L hL) rfl (by dsimp [mkP0]; omega) hH hP0
      · exact hcommon (mkP1 L hL) rfl (by dsimp [mkP1]; exact le_rfl) hH hP1
  have hpair_disj : Set.PairwiseDisjoint
      ((admissibleBlocksFinset m h ρ₂ ρ₁).attach :
        Set {L // L ∈ admissibleBlocksFinset m h ρ₂ ρ₁}) fiber := by
    intro L₁ _ L₂ _ hne
    change Disjoint (fiber L₁) (fiber L₂)
    rw [Finset.disjoint_left]
    intro H h1 h2
    have hP1 : ∃ P₁ : HankelPartition (n + 1),
        P₁.tailBlocks = L₁.1 ∧ HasHankelPartition (hankelRed H) P₁ := by
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · exact ⟨mkP0 L₁.1 L₁.2, rfl, (mem_hankelPartitionFinset.mp h0).2⟩
      · exact ⟨mkP1 L₁.1 L₁.2, rfl, (mem_hankelPartitionFinset.mp h1').2⟩
    have hP2 : ∃ P₂ : HankelPartition (n + 1),
        P₂.tailBlocks = L₂.1 ∧ HasHankelPartition (hankelRed H) P₂ := by
      rcases Finset.mem_union.mp h2 with h0 | h1'
      · exact ⟨mkP0 L₂.1 L₂.2, rfl, (mem_hankelPartitionFinset.mp h0).2⟩
      · exact ⟨mkP1 L₂.1 L₂.2, rfl, (mem_hankelPartitionFinset.mp h1').2⟩
    obtain ⟨P₁, ht1, hp1⟩ := hP1
    obtain ⟨P₂, ht2, hp2⟩ := hP2
    have hPeq := hp1.unique hp2
    exact hne (Subtype.ext (ht1.symm.trans
      ((congrArg HankelPartition.tailBlocks hPeq).trans ht2)))
  have hfiber_card : ∀ L : {L // L ∈ admissibleBlocksFinset m h ρ₂ ρ₁},
      (fiber L).card = (q - 1) ^ L.1.length * q ^ (ρ₁ + 1) := by
    intro L
    have hdisj01 : Disjoint
        (hankelPartitionFinset (F := F) (mkP0 L.1 L.2))
        (hankelPartitionFinset (F := F) (mkP1 L.1 L.2)) := by
      rw [Finset.disjoint_left]
      intro H h0 h1
      have heq := (mem_hankelPartitionFinset.mp h0).2.unique
        (mem_hankelPartitionFinset.mp h1).2
      have hpi_eq := congrArg HankelPartition.piParam heq
      dsimp [mkP0, mkP1] at hpi_eq
      omega
    rw [Finset.card_union_of_disjoint hdisj01,
      card_hankelPartitionFinset (Nat.succ_pos n) (mkP0 L.1 L.2),
      card_hankelPartitionFinset (Nat.succ_pos n) (mkP1 L.1 L.2)]
    have hsumL := (mem_admissibleBlocksFinset.mp L.2).2.1
    have h0_not : ¬ 1 ≤ (mkP0 L.1 L.2).piParam := by dsimp [mkP0]; omega
    have h1_yes : 1 ≤ (mkP1 L.1 L.2).piParam := by dsimp [mkP1]; exact le_rfl
    rw [ite_eq_right h0_not, ite_eq_left h1_yes]
    have hbc0 : (mkP0 L.1 L.2).blockCount - 1 = L.1.length := by
      simp [mkP0, HankelPartition.blockCount_def]
    have hrk0 : (mkP0 L.1 L.2).rankParam = ρ₁ := by
      simp [mkP0, HankelPartition.rankParam_def, hsumL]
    have hbc1 : (mkP1 L.1 L.2).blockCount = L.1.length + 1 := by
      simp [mkP1, HankelPartition.blockCount_def, add_comm]
    have hrk1 : (mkP1 L.1 L.2).rankParam - 1 = ρ₁ := by
      simp [mkP1, HankelPartition.rankParam_def, hsumL]
    rw [hbc0, hrk0, hbc1, hrk1, pow_succ]
    calc
      (q - 1) ^ L.1.length * q ^ ρ₁ + (q - 1) ^ L.1.length * (q - 1) * q ^ ρ₁ =
          (q - 1) ^ L.1.length * ((1 + (q - 1)) * q ^ ρ₁) := by ring
      _ = (q - 1) ^ L.1.length * (q * q ^ ρ₁) := by rw [Nat.add_sub_cancel' hq1]
      _ = (q - 1) ^ L.1.length * q ^ (ρ₁ + 1) := by rw [pow_succ']
  rw [hcard_eq, hmat_union, Finset.card_biUnion hpair_disj,
    Finset.sum_congr rfl fun L _ ↦ hfiber_card L,
    Finset.sum_attach (admissibleBlocksFinset m h ρ₂ ρ₁)
      (fun L ↦ (q - 1) ^ L.length * q ^ (ρ₁ + 1)),
    ← Finset.sum_mul]

/-- **Master closed-form evaluation of `N_{n, m, h}(ρ₂, ρ₁)`**: for every finite field `F`,
`m < n`, `h ≤ 2 * n`, and all `ρ₂, ρ₁ : ℕ`:
* `(ρ₂, ρ₁) = (0, 0)` contributes `q`;
* `ρ₂ = 0` and `max (h + 1) (2 * m + 1) ≤ ρ₁ ≤ n` gives
  `(q - 1) * q ^ (2 * ρ₁ - max h (2 * m))`;
* `h + 1 ≤ ρ₂ ≤ m` and `ρ₁ = ρ₂` gives `(q - 1) * q ^ (2 * ρ₂ - h)`;
* `h + 1 ≤ ρ₂ ≤ m` and `2 * m + 1 - ρ₂ ≤ ρ₁ ≤ n` (`ρ₁ ≠ ρ₂`) contributes
  `(q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1)`;
* all other `(ρ₂, ρ₁)` give `0`. -/
theorem hankelPairCount_eq {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 then
        if ρ₁ = 0 then Fintype.card F
        else if max (h + 1) (2 * m + 1) ≤ ρ₁ ∧ ρ₁ ≤ n then
          (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₁ - max h (2 * m))
        else 0
      else if ρ₁ = ρ₂ then
        if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m then
          (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₂ - h)
        else 0
      else
        if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n then
          (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1)
        else 0 := by
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  rcases lt_or_ge n ρ₁ with hρ1_gt | hρ1n
  · have hempty : hankelPairSeqFinset F n m h ρ₂ ρ₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      have h3 := (mem_hankelPairSeqFinset.mp hα).2.2.2.1
      have hlt := strictHankelRho_lt (Nat.succ_pos n) (seqHankel (n + 1) (n + 1) α)
      omega
    rw [hankelPairCount_def, hempty, Finset.card_empty]
    split_ifs <;> omega
  · rw [hankelPairCount_eq_sum_admissibleBlocks hmn hh hρ1n]
    change (∑ L ∈ admissibleBlocksFinset m h ρ₂ ρ₁, (q - 1) ^ L.length) * q ^ (ρ₁ + 1) = _
    by_cases hρ2_0 : ρ₂ = 0
    · subst hρ2_0
      rw [ite_eq_left rfl]
      by_cases hρ1_0 : ρ₁ = 0
      · subst hρ1_0
        rw [ite_eq_left rfl]
        have hadm0 : admissibleBlocksFinset m h 0 0 = {[]} := by
          ext L
          rw [mem_admissibleBlocksFinset, Finset.mem_singleton]
          refine ⟨fun ⟨hpos, hsum, _⟩ ↦ ?_, ?_⟩
          · cases L with
            | nil => rfl
            | cons a as => have := hpos a (by simp); rw [List.sum_cons] at hsum; omega
          · rintro rfl; simp [maxPrefixSumLe, blocksPrefixRank]
        rw [hadm0]; simp [q]
      · rw [ite_eq_right hρ1_0]
        have hadm_eq : admissibleBlocksFinset m h 0 ρ₁ =
            shiftedHeadLists (max h (2 * m)) ρ₁ := by
          ext L
          rw [mem_admissibleBlocksFinset, mem_shiftedHeadLists]
          refine ⟨fun ⟨hpos, hsum, hhd, hmax, hpi⟩ ↦ ⟨hpos, hsum, ?_⟩,
            fun ⟨hpos, hsum, hne, hhd⟩ ↦ ⟨hpos, hsum, ?_, ?_, ?_⟩⟩
          · cases L with
            | nil => simp at hsum; omega
            | cons b bs =>
              have hb1 : 1 ≤ b := hpos b (by simp)
              have hbm_not : ¬ b ≤ m := by
                intro hbm; dsimp [maxPrefixSumLe] at hmax; rw [ite_eq_left hbm] at hmax; omega
              have hm1_b : m + 1 ≤ b := by omega
              dsimp [blocksPrefixRank] at hpi
              rw [hmax, Nat.sub_zero, ite_eq_left hm1_b] at hpi
              have hbh : h + 1 ≤ b := hhd (by simp)
              exact ⟨by simp, by dsimp; omega⟩
          · intro hne'
            have heq_hd : L.head hne' = L.head hne := rfl
            omega
          · cases L with
            | nil => exact absurd rfl hne
            | cons b bs =>
              dsimp at hhd
              have hbm_not : ¬ b ≤ m := by omega
              dsimp [maxPrefixSumLe]; rw [ite_eq_right hbm_not]
          · cases L with
            | nil => exact absurd rfl hne
            | cons b bs =>
              dsimp at hhd
              have hbm_not : ¬ b ≤ m := by omega
              have hm1_b : m + 1 ≤ b := by omega
              dsimp [maxPrefixSumLe, blocksPrefixRank]
              rw [ite_eq_right hbm_not, ite_eq_left hm1_b]; omega
        rw [hadm_eq, sum_shiftedHeadLists_pow hq1]
        have hmax_eq : max h (2 * m) + 1 = max (h + 1) (2 * m + 1) := by omega
        rw [hmax_eq]
        by_cases hcond : max (h + 1) (2 * m + 1) ≤ ρ₁
        · have hboth : max (h + 1) (2 * m + 1) ≤ ρ₁ ∧ ρ₁ ≤ n := ⟨hcond, hρ1n⟩
          rw [ite_eq_left hcond, ite_eq_left hboth, mul_assoc, ← pow_add]
          congr 2; omega
        · have hnot : ¬ (max (h + 1) (2 * m + 1) ≤ ρ₁ ∧ ρ₁ ≤ n) := fun hc ↦ hcond hc.1
          rw [ite_eq_right hcond, ite_eq_right hnot, zero_mul]
    · rw [ite_eq_right hρ2_0]
      have hρ2_pos : 0 < ρ₂ := Nat.pos_of_ne_zero hρ2_0
      by_cases hρ12 : ρ₁ = ρ₂
      · subst hρ12
        rw [ite_eq_left rfl]
        by_cases hρ2_m : ρ₁ ≤ m
        · have hadm_eq : admissibleBlocksFinset m h ρ₁ ρ₁ = shiftedHeadLists h ρ₁ := by
            ext L
            rw [mem_admissibleBlocksFinset, mem_shiftedHeadLists]
            refine ⟨fun ⟨hpos, hsum, hhd, _⟩ ↦ ⟨hpos, hsum, ?_⟩,
              fun ⟨hpos, hsum, hne, hhd⟩ ↦ ⟨hpos, hsum, ?_, ?_⟩⟩
            · have hne : L ≠ [] := by rintro rfl; simp at hsum; omega
              exact ⟨hne, hhd hne⟩
            · intro hne'; exact hhd
            · obtain ⟨hm1, hr1⟩ := maxPrefixSumLe_and_rank_of_sum_le L hpos (hsum ▸ hρ2_m)
              rw [hm1, hr1, hsum, Nat.sub_self]; exact ⟨rfl, Nat.zero_le 1⟩
          rw [hadm_eq, sum_shiftedHeadLists_pow hq1]
          by_cases hh_ρ : h + 1 ≤ ρ₁
          · have hboth : h + 1 ≤ ρ₁ ∧ ρ₁ ≤ m := ⟨hh_ρ, hρ2_m⟩
            rw [ite_eq_left hh_ρ, ite_eq_left hboth, mul_assoc, ← pow_add]
            congr 2; omega
          · have hnot : ¬ (h + 1 ≤ ρ₁ ∧ ρ₁ ≤ m) := fun hc ↦ hh_ρ hc.1
            rw [ite_eq_right hh_ρ, ite_eq_right hnot, zero_mul]
        · have hempty : admissibleBlocksFinset m h ρ₁ ρ₁ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro L hL
            have hmax := (mem_admissibleBlocksFinset.mp hL).2.2.2.1
            have hle := maxPrefixSumLe_le_bound L m
            omega
          have hnot : ¬ (h + 1 ≤ ρ₁ ∧ ρ₁ ≤ m) := fun hc ↦ hρ2_m hc.2
          rw [hempty, Finset.sum_empty, zero_mul, ite_eq_right hnot]
      · rw [ite_eq_right hρ12]
        by_cases hrange : ρ₂ ≤ m ∧ ρ₂ < ρ₁
        · obtain ⟨hρ2_m, hρ2_lt⟩ := hrange
          let S₁ := shiftedHeadLists h ρ₂
          let S₂ := shiftedHeadLists (2 * m - 2 * ρ₂) (ρ₁ - ρ₂)
          have hinj_app : ∀ p₁ ∈ S₁ ×ˢ S₂, ∀ p₂ ∈ S₁ ×ˢ S₂,
              p₁.1 ++ p₁.2 = p₂.1 ++ p₂.2 → p₁ = p₂ := by
            intro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
            obtain ⟨hA₁, _⟩ := Finset.mem_product.mp hp₁
            obtain ⟨hA₂, _⟩ := Finset.mem_product.mp hp₂
            obtain ⟨hpA₁, hsA₁, _⟩ := mem_shiftedHeadLists.mp hA₁
            obtain ⟨hpA₂, hsA₂, _⟩ := mem_shiftedHeadLists.mp hA₂
            obtain ⟨rfl, rfl⟩ := append_inj_of_pos_sum_eq hpA₁ hpA₂ (hsA₁.trans hsA₂.symm) heq
            rfl
          have hadm_im : admissibleBlocksFinset m h ρ₂ ρ₁ =
              (S₁ ×ˢ S₂).image (fun p ↦ p.1 ++ p.2) := by
            ext L
            rw [mem_admissibleBlocksFinset, Finset.mem_image]
            refine ⟨fun ⟨hpos, hsum, hhd, hmax, hpi⟩ ↦ ?_, ?_⟩
            · have hρ2_sum : ρ₂ < L.sum := hsum ▸ hρ2_lt
              obtain ⟨L₁, L₂, rfl, hsum1, hne₂, hhd₂⟩ :=
                (prefix_split_iff L hpos m ρ₂ hρ2_pos hρ2_m hρ2_sum).mp ⟨hmax, hpi⟩
              have hne₁ : L₁ ≠ [] := by rintro rfl; simp at hsum1; omega
              have hpos₁ : ∀ p ∈ L₁, 1 ≤ p := fun p hp ↦ hpos p (List.mem_append_left _ hp)
              have hpos₂ : ∀ p ∈ L₂, 1 ≤ p := fun p hp ↦ hpos p (List.mem_append_right _ hp)
              have hhd₁ : h + 1 ≤ L₁.head hne₁ := by
                have hne_app : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ L₂
                have hhd_app := hhd hne_app
                have heq_h : (L₁ ++ L₂).head hne_app = L₁.head hne₁ := by
                  cases L₁ with
                  | nil => exact absurd rfl hne₁
                  | cons a as => rfl
                omega
              rw [List.sum_append] at hsum
              have hsum₂ : L₂.sum = ρ₁ - ρ₂ := by clear hhd₂; omega
              refine ⟨(L₁, L₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
              · exact mem_shiftedHeadLists.mpr ⟨hpos₁, hsum1, hne₁, hhd₁⟩
              · exact mem_shiftedHeadLists.mpr ⟨hpos₂, hsum₂, hne₂,
                  by change (2 * m - 2 * ρ₂) + 1 ≤ L₂.head hne₂; omega⟩
            · rintro ⟨⟨L₁, L₂⟩, hmem, rfl⟩
              obtain ⟨hL₁, hL₂⟩ := Finset.mem_product.mp hmem
              obtain ⟨hpos₁, hsum₁, hne₁, hhd₁⟩ := mem_shiftedHeadLists.mp hL₁
              obtain ⟨hpos₂, hsum₂, hne₂, hhd₂⟩ := mem_shiftedHeadLists.mp hL₂
              have hpos : ∀ p ∈ L₁ ++ L₂, 1 ≤ p := fun p hp ↦ by
                rcases List.mem_append.mp hp with hp1 | hp2
                · exact hpos₁ p hp1
                · exact hpos₂ p hp2
              have hsum : (L₁ ++ L₂).sum = ρ₁ := by
                rw [List.sum_append, hsum₁, hsum₂]; omega
              have hhd : ∀ hne : L₁ ++ L₂ ≠ [], h + 1 ≤ (L₁ ++ L₂).head hne := fun hne ↦ by
                cases L₁ with
                | nil => exact absurd rfl hne₁
                | cons a as => exact hhd₁
              have hρ2_lt_app : ρ₂ < (L₁ ++ L₂).sum := by rw [hsum]; exact hρ2_lt
              have hhd₂_bound : 2 * m + 1 - 2 * ρ₂ ≤ L₂.head hne₂ := by
                dsimp at hhd₂; omega
              obtain ⟨hmax, hpi⟩ := (prefix_split_iff (L₁ ++ L₂) hpos m ρ₂ hρ2_pos hρ2_m
                hρ2_lt_app).mpr ⟨L₁, L₂, rfl, hsum₁, hne₂, hhd₂_bound⟩
              exact ⟨hpos, hsum, hhd, hmax, hpi⟩
          rw [hadm_im, Finset.sum_image hinj_app]
          have hprod_sum : (∑ p ∈ S₁ ×ˢ S₂, (q - 1) ^ (p.1 ++ p.2).length) =
              (∑ L₁ ∈ S₁, (q - 1) ^ L₁.length) * (∑ L₂ ∈ S₂, (q - 1) ^ L₂.length) := by
            rw [Finset.sum_product]
            simp_rw [List.length_append, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hprod_sum, sum_shiftedHeadLists_pow hq1, sum_shiftedHeadLists_pow hq1]
          by_cases hc1 : h + 1 ≤ ρ₂
          · by_cases hc2 : 2 * m - 2 * ρ₂ + 1 ≤ ρ₁ - ρ₂
            · have hfull : h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n :=
                ⟨hc1, hρ2_m, by omega, hρ1n⟩
              rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hfull]
              calc
                (q - 1) * q ^ (ρ₂ - h - 1) * ((q - 1) * q ^ (ρ₁ - ρ₂ - (2 * m - 2 * ρ₂) - 1)) *
                    q ^ (ρ₁ + 1) =
                  (q - 1) ^ 2 * (q ^ (ρ₂ - h - 1) * q ^ (ρ₁ - ρ₂ - (2 * m - 2 * ρ₂) - 1) *
                    q ^ (ρ₁ + 1)) := by ring
                _ = (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) := by
                  rw [← pow_add, ← pow_add]; congr 2; omega
            · have hnot : ¬ (h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n) := by omega
              rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hnot, mul_zero, zero_mul]
          · have hnot : ¬ (h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n) :=
              fun hc ↦ hc1 hc.1
            rw [ite_eq_right hc1, ite_eq_right hnot, zero_mul, zero_mul]
        · have hempty : admissibleBlocksFinset m h ρ₂ ρ₁ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro L hL
            obtain ⟨_, hsum, _, hmax, _⟩ := mem_admissibleBlocksFinset.mp hL
            have h1 := maxPrefixSumLe_le_bound L m
            have h2 := maxPrefixSumLe_le_sum L m
            omega
          have hnot : ¬ (h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n) := by omega
          rw [hempty, Finset.sum_empty, zero_mul, ite_eq_right hnot]

/-! #### 3.4 Explicit subcase evaluations (Case 1.1–1.3 and Case 2.1–2.4) -/

/-- Case 1, Subcase 1.1 (`m + 1 ≤ n ≤ 2 * m` and `m ≤ h ≤ 2 * n`):
`N_{n, m, h}(0, 0) = q` and `N_{n, m, h}(ρ₂, ρ₁) = 0` for all `(ρ₂, ρ₁) ≠ (0, 0)`. -/
theorem hankelPairCount_case1_subcase1 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n ≤ 2 * m) (hh1 : m ≤ h) (hh2 : h ≤ 2 * n) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F else 0 := by
  rw [hankelPairCount_eq (by omega) hh2]
  split_ifs <;> omega

/-- Case 1, Subcase 1.2 (`m + 1 ≤ n ≤ 2 * m` and `2 * m - n ≤ h < m`). -/
theorem hankelPairCount_case1_subcase2 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n ≤ 2 * m) (hh1 : 2 * m - n ≤ h) (hh2 : h < m) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F
      else if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ ρ₁ = ρ₂ then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₂ - h)
      else if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1)
      else 0 := by
  rw [hankelPairCount_eq (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

/-- Case 1, Subcase 1.3 (`m + 1 ≤ n < 2 * m` and `h < 2 * m - n`). -/
theorem hankelPairCount_case1_subcase3 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n < 2 * m) (hh : h < 2 * m - n) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F
      else if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ ρ₁ = ρ₂ then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₂ - h)
      else if 2 * m + 1 - n ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1)
      else 0 := by
  rw [hankelPairCount_eq (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

/-- Case 2, Subcase 2.1 (`2 * m + 1 ≤ n` and `n ≤ h ≤ 2 * n`). -/
theorem hankelPairCount_case2_subcase1 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : n ≤ h) (hh2 : h ≤ 2 * n) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F else 0 := by
  rw [hankelPairCount_eq (by omega) hh2]
  split_ifs <;> omega

/-- Case 2, Subcase 2.2 (`2 * m + 1 ≤ n` and `2 * m ≤ h < n`). -/
theorem hankelPairCount_case2_subcase2 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : 2 * m ≤ h) (hh2 : h < n) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F
      else if ρ₂ = 0 ∧ h + 1 ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₁ - h)
      else 0 := by
  rw [hankelPairCount_eq (by omega) (by omega)]
  have hmax : max h (2 * m) = h := Nat.max_eq_left hh1
  rw [hmax]
  split_ifs <;> first | rfl | omega

/-- Case 2, Subcase 2.3 (`2 * m + 1 ≤ n` and `m ≤ h < 2 * m`). -/
theorem hankelPairCount_case2_subcase3 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : m ≤ h) (hh2 : h < 2 * m) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F
      else if ρ₂ = 0 ∧ 2 * m + 1 ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₁ - 2 * m)
      else 0 := by
  rw [hankelPairCount_eq (by omega) (by omega)]
  have hmax : max h (2 * m) = 2 * m := Nat.max_eq_right hh2.le
  rw [hmax]
  split_ifs <;> first | rfl | omega

/-- Case 2, Subcase 2.4 (`2 * m + 1 ≤ n` and `h < m`). -/
theorem hankelPairCount_case2_subcase4 {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh : h < m) (ρ₂ ρ₁ : ℕ) :
    hankelPairCount F n m h ρ₂ ρ₁ =
      if ρ₂ = 0 ∧ ρ₁ = 0 then Fintype.card F
      else if ρ₂ = 0 ∧ 2 * m + 1 ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₁ - 2 * m)
      else if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ ρ₁ = ρ₂ then
        (Fintype.card F - 1) * Fintype.card F ^ (2 * ρ₁ - h)
      else if h + 1 ≤ ρ₂ ∧ ρ₂ ≤ m ∧ 2 * m + 1 - ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ n then
        (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1)
      else 0 := by
  rw [hankelPairCount_eq (by omega) (by omega)]
  have hmax : max h (2 * m) = 2 * m := Nat.max_eq_right (by omega)
  rw [hmax]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first | rfl | omega | (subst_vars; rfl)

end HankelPairCount

end Papers.arxiv_2204_04459
