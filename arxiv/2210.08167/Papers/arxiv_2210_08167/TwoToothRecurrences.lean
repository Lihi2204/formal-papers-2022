module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Counting
public import Papers.arxiv_2210_08167.TilingRecurrences

import Mathlib.Tactic.Ring

/-!
# Two-Tooth Comb Recurrences (`arXiv:2210.08167`)

Formalizes the $(1, l)$-bonacci sequence, Theorem 4.2 (`T:2r>=q`) giving the finite-metatile
recurrences for $B_n$ and $B_{n,k}$ when $\mathcal{Q} = \{1, \dots, l - 1\} \cup
\{q - r + 1, \dots, q\}$ with $l \ge 1$, $2r \ge q$, and $q + 1 \ge l + r$, and the general
finite-metatile remark when $\max(\mathbb{N}_q \setminus \mathcal{Q}) = q - r$ and $2r \ge q$.

## Main declarations and source correspondence (`Comb_01.tex`, Section 4)

- **$(1, l)$-bonacci & omino blocks** (lines 424–453): `oneLBonacciNat`, `oneLBonacci`,
  `oneLBonacci_recurrence`, `oneLBonacci_eq_boardTilingCount`, `oneLBonacci_eq_sum_choose`,
  `oneLBonacci_one`, `ominoMetatileEquiv`, `tilingCount_omino_eq_oneLBonacci`,
  `tilingKCount_omino_eq_choose`.
- **Theorem 4.2 (`T:2r>=q`)** (lines 424–453): `Q_twoTooth`, `Q_twoTooth_nonempty`,
  `Q_twoTooth_pos`, `maxSep_Q_twoTooth`, `combOfSet_Q_twoTooth_eq_omino`,
  `combOfSet_Q_twoTooth_eq_cons`, `twoToothComb`, `twoToothMiddleMetatile`,
  `twoToothMetatileEquiv`, `twoTooth_tilingCount_eq`, `twoTooth_tilingKCount_eq`,
  `twoTooth_tilingCount_eq_boardTilingCount`, `twoTooth_sepFreeCount_eq_tilingCount`,
  `twoTooth_sepFreeKCount_eq_tilingKCount`.
- **Finite-metatile remark** (lines 455–461): `lastTooth_combOfSet_of_max'_allowedDiffs`,
  `nonempty_fintype_metatile_of_max'_allowedDiffs`,
  `finite_metatile_recurrences_of_max'_allowedDiffs`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### The $(1, l)$-bonacci Sequence -/

section OneLBonacci

/-- Natural-number `(1, l)`-bonacci sequence `f^{(l)}_j`, equal to `1` at `j = 0` and satisfying
`f^{(l)}_{j+1} = f^{(l)}_j + f^{(l)}_{j+1-l}` for `1 ≤ l` (with `f^{(l)}_{< 0} = 0`). -/
def oneLBonacciNat (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if 1 ≤ l then
      oneLBonacciNat l j + if l ≤ j + 1 then oneLBonacciNat l (j + 1 - l) else 0
    else 0
termination_by j => j
decreasing_by all_goals omega

@[simp] theorem oneLBonacciNat_zero (l : ℕ) : oneLBonacciNat l 0 = 1 := by rw [oneLBonacciNat]

/-- Step recurrence for `oneLBonacciNat l (j + 1)` when `1 ≤ l`. -/
theorem oneLBonacciNat_succ {l : ℕ} (hl : 1 ≤ l) (j : ℕ) : oneLBonacciNat l (j + 1) =
    oneLBonacciNat l j + if l ≤ j + 1 then oneLBonacciNat l (j + 1 - l) else 0 := by
  rw [oneLBonacciNat, ite_eq_left_iff.mpr (fun h ↦ (h hl).elim)]

/-- Integer-indexed `(1, l)`-bonacci sequence `f^{(l)}_j`, extended by `0` for `j < 0`. -/
def oneLBonacci (l : ℕ) (j : ℤ) : ℕ := if 0 ≤ j then oneLBonacciNat l j.toNat else 0

/-- Definitional unfolding of `oneLBonacci`. -/
theorem oneLBonacci_def (l : ℕ) (j : ℤ) :
    oneLBonacci l j = if 0 ≤ j then oneLBonacciNat l j.toNat else 0 := by rfl

@[simp, grind =] theorem oneLBonacci_ofNat (l j : ℕ) :
    oneLBonacci l j = oneLBonacciNat l j := by simp [oneLBonacci]

@[simp] theorem oneLBonacci_zero (l : ℕ) : oneLBonacci l 0 = 1 := by simp [oneLBonacci]

/-- `oneLBonacci l j` vanishes for `j < 0`. -/
theorem oneLBonacci_of_neg {l : ℕ} {j : ℤ} (hj : j < 0) : oneLBonacci l j = 0 := by
  simp [oneLBonacci, not_le.mpr hj]

/-- Integer recurrence $f^{(l)}_j = f^{(l)}_{j-1} + f^{(l)}_{j-l} + \delta_{j,0}$ for `1 ≤ l`. -/
theorem oneLBonacci_recurrence {l : ℕ} (hl : 1 ≤ l) (j : ℤ) :
    oneLBonacci l j =
      oneLBonacci l (j - 1) + oneLBonacci l (j - l) + if j = 0 then 1 else 0 := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · simp [oneLBonacci_of_neg hj, oneLBonacci_of_neg (by omega : j - 1 < 0),
      oneLBonacci_of_neg (by omega : j - l < 0), ne_of_lt hj]
  · simp [oneLBonacci_of_neg (by omega : (-1 : ℤ) < 0),
      oneLBonacci_of_neg (by omega : -(l : ℤ) < 0)]
  · lift j to ℕ using hj.le
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    rw [oneLBonacci_ofNat, oneLBonacciNat_succ hl]
    have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
    simp only [show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, add_zero, h1, oneLBonacci_ofNat]
    congr 1; split_ifs with hlm
    · rw [show ((m + 1 : ℕ) : ℤ) - l = ((m + 1 - l : ℕ) : ℤ) by omega, oneLBonacci_ofNat]
    · rw [oneLBonacci_of_neg (by omega)]

/-- For `l = 1`, `oneLBonacci 1 j = 2 ^ j` for all `j : ℕ`. -/
theorem oneLBonacci_one (j : ℕ) : oneLBonacci 1 j = 2 ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [oneLBonacci_ofNat, oneLBonacciNat_succ le_rfl]
    simp [← oneLBonacci_ofNat, ih, pow_succ, mul_two]

/-- For `2 ≤ l`, `oneLBonacci l j` equals the `{1, l}`-board tiling count. -/
theorem oneLBonacci_eq_boardTilingCount {l : ℕ} (hl : 2 ≤ l) (j : ℤ) :
    oneLBonacci l j = Finpartition.boardTilingCount ({1, l} : Set ℕ) j := by
  by_cases hj : j < 0
  · rw [oneLBonacci_of_neg hj, Finpartition.boardTilingCount_of_neg hj]
  · lift j to ℕ using (not_lt.mp hj); clear hj
    induction j using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | k
      · simp
      · have hfin := Finpartition.boardTilingCount_finset_eq_sum (S := ({1, l} : Finset ℕ))
          (by simp; omega) (by omega : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
        simp only [Finset.coe_insert, Finset.coe_singleton,
          Finset.sum_pair (by omega : (1 : ℕ) ≠ l), Nat.cast_one] at hfin
        rw [oneLBonacci_recurrence (by omega) ((k + 1 : ℕ) : ℤ),
          ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero, hfin,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by omega, ih k (Nat.lt_succ_self k)]
        congr 1; by_cases hlk : l ≤ k + 1
        · exact (show ((k + 1 : ℕ) : ℤ) - l = ((k + 1 - l : ℕ) : ℤ) by omega) ▸
            ih (k + 1 - l) (by omega)
        · rw [oneLBonacci_of_neg (by omega), Finpartition.boardTilingCount_of_neg (by omega)]

end OneLBonacci

/-! ### Omino Metatiles, Binomial Formula, and Block Sums -/

section OminoBlocks

/-- Classification of the two metatiles of an omino `Comb.omino w hw` (`squareMetatile` and
`combAllSquaresMetatile`). -/
def ominoMetatileEquiv (w : ℕ) (hw : 0 < w) : Metatile (Comb.omino w hw) ≃ Unit ⊕ Unit where
  toFun M := if M.2.1.combStarts = ∅ then Sum.inl () else Sum.inr ()
  invFun
    | Sum.inl () => ⟨1, squareMetatile _, isMetatile_squareMetatile _⟩
    | Sum.inr () =>
      ⟨(Comb.omino w hw).length, combAllSquaresMetatile _, isMetatile_combAllSquaresMetatile _⟩
  left_inv M := by
    rcases metatile_eq_of_gaps_nil (Comb.omino_gaps w hw) M with hM | hM <;> rw [hM] <;> simp
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> simp

private lemma sum_ominoMetatile {w : ℕ} (hw : 0 < w) [Fintype (Metatile (Comb.omino w hw))]
    (f : Metatile (Comb.omino w hw) → ℕ) :
    (∑ M : Metatile (Comb.omino w hw), f M) =
      f ⟨1, squareMetatile _, isMetatile_squareMetatile _⟩ +
        f ⟨(Comb.omino w hw).length, combAllSquaresMetatile _,
          isMetatile_combAllSquaresMetatile _⟩ := by
  rw [Fintype.sum_equiv (ominoMetatileEquiv w hw) _
      (fun x ↦ f ((ominoMetatileEquiv w hw).symm x)) (fun _ ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fintype.sum_subsingleton _ ()]; rfl

private lemma tilingCount_omino_recurrence {l : ℕ} (hl : 1 ≤ l) (n : ℤ) :
    tilingCount (Comb.omino l hl) n = (if n = 0 then 1 else 0) +
      tilingCount (Comb.omino l hl) (n - 1) + tilingCount (Comb.omino l hl) (n - l) := by
  let _hft := Fintype.ofEquiv _ (ominoMetatileEquiv l hl).symm
  rw [tilingCount_eq_ite_add_sum_finite_metatiles _ n, sum_ominoMetatile hl]
  simp [Comb.omino_length, add_assoc]

/-- Total `l`-omino tiling count `tilingCount (Comb.omino l hl) n` equals `oneLBonacci l n`. -/
theorem tilingCount_omino_eq_oneLBonacci {l : ℕ} (hl : 1 ≤ l) (n : ℤ) :
    tilingCount (Comb.omino l hl) n = oneLBonacci l n := by
  by_cases hn : n < 0
  · rw [tilingCount_of_neg hn, oneLBonacci_of_neg hn]
  · lift n to ℕ using (not_lt.mp hn); clear hn
    induction n using Nat.strongRecOn with
    | ind m ih =>
      rw [tilingCount_omino_recurrence hl m, oneLBonacci_recurrence hl m]
      rcases m with _ | k
      · rw [tilingCount_of_neg (by omega), tilingCount_of_neg (by omega),
          oneLBonacci_of_neg (by omega), oneLBonacci_of_neg (by omega)]; simp
      · simp only [show ((k + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, zero_add, add_zero,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by omega, ih k (Nat.lt_succ_self k)]
        congr 1; by_cases hlk : l ≤ k + 1
        · exact (show ((k + 1 : ℕ) : ℤ) - l = ((k + 1 - l : ℕ) : ℤ) by omega) ▸
            ih (k + 1 - l) (by omega)
        · rw [tilingCount_of_neg (by omega), oneLBonacci_of_neg (by omega)]

private lemma tilingKCount_omino_recurrence {l : ℕ} (hl : 1 ≤ l) (n k : ℤ) :
    tilingKCount (Comb.omino l hl) n k = (if n = 0 ∧ k = 0 then 1 else 0) +
      tilingKCount (Comb.omino l hl) (n - 1) k +
        tilingKCount (Comb.omino l hl) (n - l) (k - 1) := by
  let _hft := Fintype.ofEquiv _ (ominoMetatileEquiv l hl).symm
  rw [tilingKCount_eq_ite_add_sum_finite_metatiles _ n k, sum_ominoMetatile hl]
  dsimp only; rw [numCombs_squareMetatile, numCombs_combAllSquaresMetatile, Comb.omino_length]
  simp [add_assoc]

/-- Number of `l`-omino tilings of `{1, ..., j}` with `i` copies of `Comb.omino l hl`. -/
theorem tilingKCount_omino_eq_choose {l : ℕ} (hl : 1 ≤ l) (j i : ℕ) :
    tilingKCount (Comb.omino l hl) j i = (j - (l - 1) * i).choose i := by
  induction j using Nat.strongRecOn generalizing i with
  | ind m ih =>
    rcases m with _ | m'
    · rw [Nat.cast_zero, tilingKCount_omino_recurrence hl 0 i,
        tilingKCount_of_neg_left (by omega : (0 : ℤ) - 1 < 0),
        tilingKCount_of_neg_left (by omega : (0 : ℤ) - l < 0), Nat.zero_sub]
      cases i <;> [simp; (rw [ite_eq_right_iff.mpr (fun _ ↦ by omega)]; simp)]
    · rcases i with _ | i'
      · simp [tilingKCount_zero_right _ (by omega : (0 : ℤ) ≤ ↑m' + 1)]
      · rw [tilingKCount_omino_recurrence hl ((m' + 1 : ℕ) : ℤ) ((i' + 1 : ℕ) : ℤ),
          ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add,
          show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℕ) by omega,
          show ((i' + 1 : ℕ) : ℤ) - 1 = (i' : ℕ) by omega, ih m' (Nat.lt_succ_self m') (i' + 1)]
        by_cases hlm : l ≤ m' + 1
        · rw [show ((m' + 1 : ℕ) : ℤ) - l = ((m' + 1 - l : ℕ) : ℤ) by omega,
            ih (m' + 1 - l) (by omega) i']
          by_cases hfit : (l - 1) * (i' + 1) ≤ m'
          · rw [show m' + 1 - (l - 1) * (i' + 1) = (m' - (l - 1) * (i' + 1)) + 1 by omega,
              show m' + 1 - l - (l - 1) * i' = m' - (l - 1) * (i' + 1) by
                rw [Nat.mul_add_one]; omega, Nat.choose_succ_succ, add_comm]
          · rcases eq_or_ne i' 0 with rfl | _
            · simp at hfit; omega
            · rw [Nat.mul_add_one] at hfit ⊢
              rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
                Nat.choose_eq_zero_of_lt (by omega)]
        · rw [tilingKCount_of_neg_left (by omega), add_zero]
          have := Nat.le_mul_of_pos_right (l - 1) (by omega : 0 < i' + 1)
          rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]

private lemma choose_sub_eq_zero_of_div_lt {l j i : ℕ} (hl : 1 ≤ l) (h : j / l < i) :
    (j - (l - 1) * i).choose i = 0 := by
  have hlt : j < l * i := (Nat.lt_mul_div_succ j hl).trans_le (Nat.mul_le_mul_left l h)
  have hmul : (l - 1) * i + i = l * i := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hl]
  rcases le_or_gt ((l - 1) * i) j with hle | hgt
  · exact Nat.choose_eq_zero_of_lt (Nat.sub_lt_left_of_lt_add hle (hmul.symm ▸ hlt))
  · rw [Nat.sub_eq_zero_of_le hgt.le]
    exact Nat.choose_eq_zero_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)

/-- Explicit binomial sum formula for `oneLBonacci l j` (`1 ≤ l`, `j : ℕ`). -/
theorem oneLBonacci_eq_sum_choose {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    oneLBonacci l j = ∑ i ∈ Finset.Icc 0 (j / l), (j - (l - 1) * i).choose i := by
  rw [← tilingCount_omino_eq_oneLBonacci hl j, tilingCount_eq_sum_tilingKCount]
  simp_rw [tilingKCount_omino_eq_choose hl j]; symm
  exact Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans (Nat.div_le_self j l))))
    fun i _ hnot ↦ choose_sub_eq_zero_of_div_lt hl
      (not_le.mp fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hle⟩))

private lemma sum_validCombStarts_omino_const {l : ℕ} (hl : 1 ≤ l) (m c : ℕ) :
    (∑ _K : validCombStarts (Comb.omino l hl) m, c) = oneLBonacci l m * c := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_congr (restrictedOverlapTilingEquivValidCombStarts (Comb.omino l hl) m).symm,
    ← card_tilingsOfBoard, ← tilingCount_ofNat, tilingCount_omino_eq_oneLBonacci hl m]

private lemma sum_validCombStarts_omino_eq {l : ℕ} (hl : 1 ≤ l) (m : ℕ) (g : ℕ → ℕ) :
    (∑ K : validCombStarts (Comb.omino l hl) m, g (#K.1)) =
      ∑ i ∈ Finset.Icc 0 (m / l), (m - (l - 1) * i).choose i * g i := by
  let U : Finset (RestrictedOverlapTiling (Comb.omino l hl) m) := Finset.univ
  rw [Fintype.sum_equiv (restrictedOverlapTilingEquivValidCombStarts (Comb.omino l hl) m).symm
      (fun K ↦ g (#K.1)) (fun T ↦ g T.numCombs)
      (fun _ ↦ by simp [RestrictedOverlapTiling.numCombs_def]),
    ← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.range (m + 1))
      (g := RestrictedOverlapTiling.numCombs)
      (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le T.numCombs_le)) (fun T ↦ g T.numCombs)]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (∑ T ∈ U with T.numCombs = i, g T.numCombs) = (m - (l - 1) * i).choose i * g i :=
    fun i _ ↦ by
      rw [Finset.sum_congr (s₂ := tilingsOfBoardWithCombs (Comb.omino l hl) m i)
        (by ext T; simp [U]) fun T hT ↦ by rw [mem_tilingsOfBoardWithCombs.mp hT],
        Finset.sum_const, smul_eq_mul, ← tilingKCount_ofNat, tilingKCount_omino_eq_choose hl]
  rw [Finset.sum_congr rfl hterm]; symm
  exact Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans (Nat.div_le_self m l))))
    fun i _ hnot ↦ by rw [choose_sub_eq_zero_of_div_lt hl (not_le.mp fun hle ↦
      hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hle⟩)), zero_mul]

end OminoBlocks

/-! ### Theorem 4.2 (`T:2r>=q`): Two-Tooth Comb Classification and Recurrences -/

section TwoToothTheorem

/-- Disallowed separation set `{1, ..., l - 1} ∪ {q - r + 1, ..., q}` of Theorem 4.2. -/
def Q_twoTooth (l r q : ℕ) : Finset ℕ := Finset.Icc 1 (l - 1) ∪ Finset.Icc (q - r + 1) q

/-- Definitional unfolding of `Q_twoTooth`. -/
theorem Q_twoTooth_def (l r q : ℕ) :
    Q_twoTooth l r q = Finset.Icc 1 (l - 1) ∪ Finset.Icc (q - r + 1) q := by rfl

@[simp, grind =] theorem mem_Q_twoTooth {l r q x : ℕ} :
    x ∈ Q_twoTooth l r q ↔ (1 ≤ x ∧ x ≤ l - 1) ∨ (q - r + 1 ≤ x ∧ x ≤ q) := by simp [Q_twoTooth]

@[simp] theorem Q_twoTooth_one_left (r q : ℕ) :
    Q_twoTooth 1 r q = Finset.Icc (q - r + 1) q := by simp [Q_twoTooth]

/-- Nonemptiness of `Q_twoTooth l r q` under `1 ≤ q` and `q ≤ 2 * r`. -/
theorem Q_twoTooth_nonempty (l : ℕ) {r q : ℕ} (hq : 1 ≤ q) (h2r : q ≤ 2 * r) :
    (Q_twoTooth l r q).Nonempty := ⟨q, mem_Q_twoTooth.mpr (Or.inr ⟨by omega, le_rfl⟩)⟩

/-- Positivity of every element in `Q_twoTooth l r q`. -/
theorem Q_twoTooth_pos (l r q : ℕ) : ∀ x ∈ Q_twoTooth l r q, 1 ≤ x := fun x hx ↦ by
  rcases mem_Q_twoTooth.mp hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The maximum disallowed separation of `Q_twoTooth l r q` is `q`. -/
@[simp] theorem maxSep_Q_twoTooth {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlr : l + r ≤ q + 1) : maxSep (Q_twoTooth l r q) = q :=
  le_antisymm (Finset.sup_le fun x hx ↦ by
    change x ≤ q; rcases mem_Q_twoTooth.mp hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (le_maxSep_of_mem (mem_Q_twoTooth.mpr (Or.inr ⟨by omega, le_rfl⟩)))

/-- The `(l, q + 1 - l - r, r)`-comb when `1 ≤ l`, `q ≤ 2 * r`, and `l + r < q + 1`. -/
abbrev twoToothComb {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r) (hlt : l + r < q + 1) : Comb :=
  Comb.cons l (q + 1 - l - r) hl (by omega) (Comb.omino r (by omega))

/-- When `q + 1 = l + r`, `combOfSet (Q_twoTooth l r q)` is the gapless `(q + 1)`-omino. -/
theorem combOfSet_Q_twoTooth_eq_omino {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (heq : q + 1 = l + r) :
    combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r) (Q_twoTooth_pos l r q) =
      Comb.omino (q + 1) (Nat.succ_pos q) := by
  apply Comb.cells_injective; rw [cells_combOfSet, combCells_def, Comb.cells_omino]
  ext x; simp only [Finset.mem_insert, mem_Q_twoTooth, Finset.mem_range]; omega

/-- When `l + r < q + 1`, `combOfSet (Q_twoTooth l r q)` is the `(l, q + 1 - l - r, r)`-comb. -/
theorem combOfSet_Q_twoTooth_eq_cons {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) :
    combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r) (Q_twoTooth_pos l r q) =
      twoToothComb hl h2r hlt := by
  apply Comb.cells_injective
  rw [cells_combOfSet, combCells_def, Comb.cells_cons, Comb.cells_omino]
  ext x; simp only [Finset.mem_insert, mem_Q_twoTooth, Finset.mem_union, Finset.mem_range,
    Finset.mem_image]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | (⟨_, _⟩ | ⟨_, _⟩) <;> [exact Or.inl hl; exact Or.inl (by omega);
      exact Or.inr ⟨x - (l + (q + 1 - l - r)), by omega, by omega⟩]
  · rcases h with _ | ⟨_, _, rfl⟩
    · by_cases hx0 : x = 0 <;> [exact Or.inl hx0; exact Or.inr (Or.inl ⟨by omega, by omega⟩)]
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private lemma mem_validCombStarts_omino_iff {l : ℕ} (hl : 0 < l) {j : ℕ} {K : Finset ℕ} :
    K ∈ validCombStarts (Comb.omino l hl) j ↔ K ⊆ Finset.Icc 1 j ∧
      (∀ a ∈ K, a + l - 1 ≤ j) ∧ ∀ a ∈ K, ∀ b ∈ K, a < b → l ≤ b - a := by
  rw [mem_validCombStarts, Comb.omino_length, isSepFree_iff_forall_lt]
  simp_rw [mem_setOfComb, Comb.cells_omino, Finset.mem_range]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by omega

private lemma one_mem_combStarts_of_isMetatile {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (hne : T.combStarts.Nonempty) :
    1 ∈ T.combStarts := by
  let x₀ := T.combStarts.min' hne; have hx₀ := Finset.min'_mem _ hne
  rcases eq_or_ne x₀ 1 with hx1 | _
  · exact hx1 ▸ hx₀
  · have := (T.combStarts_subset x₀ hx₀).1; have := (T.combStarts_subset x₀ hx₀).2
    have := C.length_pos
    exact ((isMetatile_iff.mp hT).2 (x₀ - 1) (by omega) (by omega) (hasCut_iff.mpr ⟨by omega,
      by omega, fun x hx ↦ Or.inr (by have := Finset.min'_le _ x hx; omega)⟩)).elim

private lemma length_one_of_combStarts_empty {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (h0 : T.combStarts = ∅) : n = 1 := by
  by_contra; have hn2 : 1 < n := by have := (isMetatile_iff.mp hT).1; omega
  exact (isMetatile_iff.mp hT).2 1 le_rfl hn2 (hasCut_iff.mpr ⟨le_rfl, hn2, by simp [h0]⟩)

private lemma twoToothComb_length {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) : (twoToothComb hl h2r hlt).length = q + 1 := by
  simp only [Comb.cons_length, Comb.omino_length]; omega

private lemma twoToothComb_setOfComb {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) : setOfComb (twoToothComb hl h2r hlt) = Q_twoTooth l r q := by
  rw [← combOfSet_Q_twoTooth_eq_cons (by omega) hl h2r hlt, setOfComb_combOfSet]

private lemma twoTooth_combStarts_le {l r q n : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) {T : RestrictedOverlapTiling (twoToothComb hl h2r hlt) n}
    (hT : IsMetatile T) (hne : T.combStarts.Nonempty) : ∀ x ∈ T.combStarts, x ≤ q + 1 - r := by
  have h1 := one_mem_combStarts_of_isMetatile hT hne
  have hlen := twoToothComb_length hl h2r hlt
  have hset := twoToothComb_setOfComb hl h2r hlt
  have hn_le := length_le_of_isMetatile_of_le_two_mul_lastTooth
    (C := twoToothComb hl h2r hlt) (by simp [Comb.cons_gaps])
    (by rw [hlen, Comb.cons_lastTooth, Comb.omino_lastTooth]; omega) ⟨n, T, hT⟩
  dsimp only at hn_le
  rw [hlen, Comb.cons_lastTooth, Comb.omino_lastTooth] at hn_le
  intro x hx; have hx_sub := T.combStarts_subset x hx; rw [hlen] at hx_sub
  by_contra hgt
  exact isSepFree_iff_forall_lt.mp T.combStarts_sepFree 1 h1 x hx (by omega)
    (hset ▸ mem_Q_twoTooth.mpr (Or.inr ⟨by omega, by omega⟩))

private lemma twoTooth_diff_ge {l r q n : ℕ} {C : Comb}
    (hset : setOfComb C = Q_twoTooth l r q) {T : RestrictedOverlapTiling C n}
    {x y : ℕ} (hx : x ∈ T.combStarts) (hy : y ∈ T.combStarts) (hxy : x < y) : l ≤ y - x := by
  by_contra; exact isSepFree_iff_forall_lt.mp T.combStarts_sepFree x hx y hy hxy
    (hset ▸ mem_Q_twoTooth.mpr (Or.inl ⟨by omega, by omega⟩))

private lemma twoToothMiddle_mem_validCombStarts {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) (j : Fin (q + 1 - l - r))
    (K : validCombStarts (Comb.omino l hl) j.1) :
    insert 1 (insert (l + 1 + j.1) (K.1.image (· + l))) ∈
      validCombStarts (twoToothComb hl h2r hlt) (l + q + 1 + j.1) := by
  rcases (mem_validCombStarts_omino_iff hl).mp K.2 with ⟨hsub, hfit, hsepK⟩
  rw [mem_validCombStarts, isSepFree_iff_forall_lt, twoToothComb_length, twoToothComb_setOfComb]
  have hj := j.2
  have hbnd : ∀ x ∈ insert 1 (insert (l + 1 + j.1) (K.1.image (· + l))),
      1 ≤ x ∧ x ≤ l + 1 + j.1 := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨a, ha, rfl⟩
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨by omega, le_rfl⟩
    · have := Finset.mem_Icc.mp (hsub ha); exact ⟨by omega, by omega⟩
  refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨(hbnd x hx).1, by have := (hbnd x hx).2; omega⟩,
    fun x hx ↦ by have := (hbnd x hx).2; omega, fun x hx y hy hxy hmem ↦ ?_⟩
  rw [mem_Q_twoTooth] at hmem
  have hdiff : l ≤ y - x ∧ y - x ≤ q - r := by
    have hbx := hbnd x hx; have hby := hbnd y hy
    simp only [Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with rfl | rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | rfl | ⟨b, hb, rfl⟩ <;>
      try omega
    · have := hfit b hb; have := (Finset.mem_Icc.mp (hsub hb)).1; omega
    · have := (Finset.mem_Icc.mp (hsub ha)).1; have := hfit a ha; omega
    · have := Finset.mem_Icc.mp (hsub ha); have := Finset.mem_Icc.mp (hsub hb)
      have := hsepK a ha b hb (by omega); omega
  omega

private lemma isMetatile_twoToothMiddle {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) (j : Fin (q + 1 - l - r))
    (K : validCombStarts (Comb.omino l hl) j.1) :
    IsMetatile ((restrictedOverlapTilingEquivValidCombStarts (twoToothComb hl h2r hlt)
        (l + q + 1 + j.1)).symm ⟨_, twoToothMiddle_mem_validCombStarts hl h2r hlt j K⟩) := by
  have hlen := twoToothComb_length hl h2r hlt
  have hcs := restrictedOverlapTilingEquivValidCombStarts_symm_combStarts
    (twoToothComb hl h2r hlt) (l + q + 1 + j.1)
    ⟨_, twoToothMiddle_mem_validCombStarts hl h2r hlt j K⟩
  refine isMetatile_iff.mpr ⟨by omega, fun m hm1 hmn hcut ↦ ?_⟩
  rcases (hasCut_iff.mp hcut).2.2 1 (by rw [hcs]; simp) with hle1 | hge1 <;> [skip; omega]
  rcases (hasCut_iff.mp hcut).2.2 (l + 1 + j.1) (by rw [hcs]; simp) with hle2 | hge2 <;>
    [omega; (have := j.2; rw [hlen] at hle1; omega)]

/-- Explicit metatile of `twoToothComb hl h2r hlt` parameterized by `j : Fin (q + 1 - l - r)`
and `K : validCombStarts (Comb.omino l hl) j.1`, of length `l + q + 1 + j.1` and `2 + #K.1`
combs. -/
def twoToothMiddleMetatile {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r) (hlt : l + r < q + 1)
    (j : Fin (q + 1 - l - r)) (K : validCombStarts (Comb.omino l hl) j.1) :
    Metatile (twoToothComb hl h2r hlt) :=
  ⟨l + q + 1 + j.1,
    (restrictedOverlapTilingEquivValidCombStarts _ (l + q + 1 + j.1)).symm
      ⟨insert 1 (insert (l + 1 + j.1) (K.1.image (· + l))),
        twoToothMiddle_mem_validCombStarts hl h2r hlt j K⟩,
    isMetatile_twoToothMiddle hl h2r hlt j K⟩

@[simp] theorem twoToothMiddleMetatile_fst {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) (j : Fin (q + 1 - l - r))
    (K : validCombStarts (Comb.omino l hl) j.1) :
    (twoToothMiddleMetatile hl h2r hlt j K).1 = l + q + 1 + j.1 := by simp [twoToothMiddleMetatile]

@[simp] theorem twoToothMiddleMetatile_combStarts {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) (j : Fin (q + 1 - l - r))
    (K : validCombStarts (Comb.omino l hl) j.1) :
    (twoToothMiddleMetatile hl h2r hlt j K).2.1.combStarts =
      insert 1 (insert (l + 1 + j.1) (K.1.image (· + l))) := by
  dsimp only [twoToothMiddleMetatile]
  rw [restrictedOverlapTilingEquivValidCombStarts_symm_combStarts]

private lemma twoToothMiddle_notMem {l : ℕ} (hl : 1 ≤ l) (m : ℕ)
    (K : validCombStarts (Comb.omino l hl) m) :
    (1 : ℕ) ∉ insert (l + 1 + m) (K.1.image (· + l)) ∧ l + 1 + m ∉ K.1.image (· + l) := by
  rcases (mem_validCombStarts_omino_iff hl).mp K.2 with ⟨hsub, _, _⟩
  simp only [Finset.mem_insert, Finset.mem_image]
  exact ⟨by rintro (h | ⟨a, ha, h⟩) <;> [omega; (have := (Finset.mem_Icc.mp (hsub ha)).1; omega)],
    fun ⟨a, ha, h⟩ ↦ by have := (Finset.mem_Icc.mp (hsub ha)).2; omega⟩

@[simp] theorem twoToothMiddleMetatile_numCombs {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) (j : Fin (q + 1 - l - r))
    (K : validCombStarts (Comb.omino l hl) j.1) :
    (twoToothMiddleMetatile hl h2r hlt j K).2.1.numCombs = 2 + #K.1 := by
  have hnm := twoToothMiddle_notMem hl j.1 K
  rw [RestrictedOverlapTiling.numCombs_def, twoToothMiddleMetatile_combStarts,
    Finset.card_insert_of_notMem hnm.1, Finset.card_insert_of_notMem hnm.2,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  omega

private lemma validCombStarts_heq_of_eq {l : ℕ} (hl : 0 < l) {a b : ℕ} (hab : a = b)
    (x : validCombStarts (Comb.omino l hl) a) (y : validCombStarts (Comb.omino l hl) b)
    (hxy : x.1 = y.1) : HEq x y := by subst hab; exact heq_of_eq (Subtype.ext hxy)

private lemma metatile_snd_heq {C : Comb} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (T₁ : {T : RestrictedOverlapTiling C n₁ // IsMetatile T})
    (T₂ : {T : RestrictedOverlapTiling C n₂ // IsMetatile T})
    (h : T₁.1.combStarts = T₂.1.combStarts) : HEq T₁ T₂ := by
  subst hn; exact heq_of_eq (Subtype.ext (RestrictedOverlapTiling.ext_combStarts h))

private lemma twoTooth_erase_one_nonempty {S : Finset ℕ} (h0 : S ≠ ∅) (h1 : S ≠ {1}) :
    (S.erase 1).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
  exact h.elim h0 h1

private lemma twoTooth_middle_classify {l r q n : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) {T : RestrictedOverlapTiling (twoToothComb hl h2r hlt) n}
    (hT : IsMetatile T) (h0 : T.combStarts ≠ ∅) (h1 : T.combStarts ≠ {1}) :
    let mmax := (T.combStarts.erase 1).max' (twoTooth_erase_one_nonempty h0 h1)
    l + 1 ≤ mmax ∧ mmax ≤ q + 1 - r ∧
      ((T.combStarts.erase 1).erase mmax).image (· - l) ∈
        validCombStarts (Comb.omino l hl) (mmax - (l + 1)) ∧
      l + q + 1 + (mmax - (l + 1)) = n ∧
      insert 1 (insert (l + 1 + (mmax - (l + 1)))
        ((((T.combStarts.erase 1).erase mmax).image (· - l)).image (· + l))) = T.combStarts := by
  have hlen := twoToothComb_length hl h2r hlt; have hset := twoToothComb_setOfComb hl h2r hlt
  have hne := Finset.nonempty_iff_ne_empty.mpr h0
  have h1_mem := one_mem_combStarts_of_isMetatile hT hne
  let mmax := (T.combStarts.erase 1).max' (twoTooth_erase_one_nonempty h0 h1)
  have hmmax_mem := Finset.max'_mem _ (twoTooth_erase_one_nonempty h0 h1)
  have hmmax_cs : mmax ∈ T.combStarts := Finset.mem_of_mem_erase hmmax_mem
  have hmmax_le := twoTooth_combStarts_le hl h2r hlt hT hne mmax hmmax_cs
  obtain ⟨hm_ge1, hm_len⟩ := T.combStarts_subset mmax hmmax_cs; rw [hlen] at hm_len
  have hmmax_ge : l + 1 ≤ mmax := by
    have := twoTooth_diff_ge hset h1_mem hmmax_cs
      (lt_of_le_of_ne hm_ge1 (Finset.mem_erase.mp hmmax_mem).1.symm); omega
  have hmem : ∀ x ∈ (T.combStarts.erase 1).erase mmax,
      l + 1 ≤ x ∧ x < mmax ∧ x ∈ T.combStarts := fun x hx ↦ by
    have hx₁ := Finset.mem_of_mem_erase hx; have hx_cs := Finset.mem_of_mem_erase hx₁
    have := twoTooth_diff_ge hset h1_mem hx_cs
      (lt_of_le_of_ne (T.combStarts_subset x hx_cs).1 (Finset.mem_erase.mp hx₁).1.symm)
    exact ⟨by omega, lt_of_le_of_ne (Finset.le_max' _ x hx₁) (Finset.mem_erase.mp hx).1, hx_cs⟩
  have hK : ((T.combStarts.erase 1).erase mmax).image (· - l) ∈
      validCombStarts (Comb.omino l hl) (mmax - (l + 1)) := by
    rw [mem_validCombStarts_omino_iff hl]
    refine ⟨?_, ?_, ?_⟩ <;> intro a ha
    · rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      have := hmem x hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; have hp := hmem x hx
      have := twoTooth_diff_ge hset hp.2.2 hmmax_cs hp.2.1; omega
    · intro b hb _; rcases Finset.mem_image.mp ha with ⟨xa, hxa, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨xb, hxb, rfl⟩
      have hpa := hmem xa hxa; have hpb := hmem xb hxb
      have := twoTooth_diff_ge hset hpa.2.2 hpb.2.2 (by omega); omega
  have hn_eq : l + q + 1 + (mmax - (l + 1)) = n := by
    by_contra hne_n; have hcut : l + q + 1 + (mmax - (l + 1)) < n := by omega
    exact (isMetatile_iff.mp hT).2 _ (by omega) hcut (hasCut_iff.mpr ⟨by omega, hcut, fun x hx ↦
      Or.inl (by
        rcases eq_or_ne x 1 with rfl | hx1
        · rw [hlen]; omega
        · have := Finset.le_max' (T.combStarts.erase 1) x (Finset.mem_erase.mpr ⟨hx1, hx⟩)
          change x ≤ mmax at this; rw [hlen]; omega)⟩)
  refine ⟨hmmax_ge, hmmax_le, hK, hn_eq, ?_⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (rfl | hEq | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact h1_mem
    · exact (show x = mmax by omega) ▸ hmmax_cs
    · have hp := hmem y hy; exact (show y = y - l + l by omega) ▸ hp.2.2
  · by_cases hx1 : x = 1; · exact Or.inl hx1
    by_cases hxm : x = mmax; · exact Or.inr (Or.inl (by omega))
    have := twoTooth_diff_ge hset h1_mem hx (lt_of_le_of_ne (T.combStarts_subset x hx).1
      (Ne.symm hx1))
    exact Or.inr (Or.inr ⟨x - l, ⟨x, Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩,
      rfl⟩, by omega⟩)

/-- Classification bijection for all metatiles of `twoToothComb hl h2r hlt`: the two trivial
metatiles `squareMetatile` and `combAllSquaresMetatile`, plus the `twoToothMiddleMetatile`
family. -/
def twoToothMetatileEquiv {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r) (hlt : l + r < q + 1) :
    Metatile (twoToothComb hl h2r hlt) ≃
      Unit ⊕ Unit ⊕ Σ j : Fin (q + 1 - l - r), validCombStarts (Comb.omino l hl) j.1 where
  toFun M :=
    if h0 : M.2.1.combStarts = ∅ then Sum.inl ()
    else if h1 : M.2.1.combStarts = {1} then Sum.inr (Sum.inl ())
    else
      have hspec := twoTooth_middle_classify hl h2r hlt M.2.2 h0 h1
      let mmax := (M.2.1.combStarts.erase 1).max' (twoTooth_erase_one_nonempty h0 h1)
      Sum.inr (Sum.inr ⟨⟨mmax - (l + 1), by have := hspec.1; have := hspec.2.1; omega⟩,
        ⟨((M.2.1.combStarts.erase 1).erase mmax).image (· - l), hspec.2.2.1⟩⟩)
  invFun
    | Sum.inl () => ⟨1, squareMetatile _, isMetatile_squareMetatile _⟩
    | Sum.inr (Sum.inl ()) => ⟨_, combAllSquaresMetatile _, isMetatile_combAllSquaresMetatile _⟩
    | Sum.inr (Sum.inr ⟨j, K⟩) => twoToothMiddleMetatile hl h2r hlt j K
  left_inv M := by
    rcases M with ⟨n, T, hT⟩; dsimp only; have hlen := twoToothComb_length hl h2r hlt
    split_ifs with h0 h1
    · have := length_one_of_combStarts_empty hT h0; subst this
      exact Sigma.ext rfl (metatile_snd_heq rfl _ _ (by simp [h0]))
    · have := (T.combStarts_subset 1 (h1 ▸ Finset.mem_singleton_self 1)).2; rw [hlen] at this
      have hpos := Comb.length_pos (twoToothComb hl h2r hlt)
      have hn : n = (twoToothComb hl h2r hlt).length := by_contra fun _ ↦
        (isMetatile_iff.mp hT).2 _ hpos (by omega) (hasCut_iff.mpr ⟨hpos, by omega, fun x hx ↦
          by rw [h1, Finset.mem_singleton] at hx; subst hx; exact Or.inl (by omega)⟩)
      subst hn; exact Sigma.ext rfl (metatile_snd_heq rfl _ _ (by simp [h1]))
    · obtain ⟨hge, hle, hK, hn_eq, hcs_eq⟩ := twoTooth_middle_classify hl h2r hlt hT h0 h1
      let mmax := (T.combStarts.erase 1).max' (twoTooth_erase_one_nonempty h0 h1)
      have hfst : (twoToothMiddleMetatile hl h2r hlt ⟨mmax - (l + 1), by omega⟩
          ⟨((T.combStarts.erase 1).erase mmax).image (· - l), hK⟩).1 = n := by
        simpa [twoToothMiddleMetatile_fst] using hn_eq
      exact Sigma.ext hfst (metatile_snd_heq hfst _ _
        (by simpa [twoToothMiddleMetatile_combStarts] using hcs_eq))
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | ⟨j, K⟩
    · simp
    · have := twoToothComb_length hl h2r hlt; simp
    · dsimp only
      have hnot0 : (twoToothMiddleMetatile hl h2r hlt j K).2.1.combStarts ≠ ∅ := by
        rw [twoToothMiddleMetatile_combStarts]; exact Finset.insert_ne_empty _ _
      have hnot1 : (twoToothMiddleMetatile hl h2r hlt j K).2.1.combStarts ≠ {1} := fun h ↦ by
        have hm : l + 1 + j.1 ∈ ({1} : Finset ℕ) :=
          h ▸ twoToothMiddleMetatile_combStarts hl h2r hlt j K ▸ by simp
        rw [Finset.mem_singleton] at hm; omega
      rw [dite_eq_right hnot0, dite_eq_right hnot1]
      rcases (mem_validCombStarts_omino_iff hl).mp K.2 with ⟨hsub, _, _⟩
      have hnm := twoToothMiddle_notMem hl j.1 K
      have hS' : (twoToothMiddleMetatile hl h2r hlt j K).2.1.combStarts.erase 1 =
          insert (l + 1 + j.1) (K.1.image (· + l)) := by
        rw [twoToothMiddleMetatile_combStarts, Finset.erase_insert hnm.1]
      have hmax : ∀ hne, ((twoToothMiddleMetatile hl h2r hlt j K).2.1.combStarts.erase 1).max'
          hne = l + 1 + j.1 := fun _ ↦ le_antisymm
        (Finset.max'_le _ _ _ fun y hy ↦ by
          rw [hS', Finset.mem_insert, Finset.mem_image] at hy
          rcases hy with rfl | ⟨a, ha, rfl⟩ <;>
            [exact le_rfl; (have := (Finset.mem_Icc.mp (hsub ha)).2; omega)])
        (Finset.le_max' _ _ (hS' ▸ Finset.mem_insert_self _ _))
      congr 2; refine Sigma.ext (Fin.ext (by dsimp only; rw [hmax]; omega))
        (validCombStarts_heq_of_eq hl (by dsimp only; rw [hmax]; omega) _ K ?_)
      dsimp only; rw [hmax, hS', Finset.erase_insert hnm.2]; ext a; simp

private lemma sum_twoToothMetatile {l r q : ℕ} (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlt : l + r < q + 1) [Fintype (Metatile (twoToothComb hl h2r hlt))]
    (f : Metatile (twoToothComb hl h2r hlt) → ℕ) :
    (∑ M : Metatile (twoToothComb hl h2r hlt), f M) =
      f ⟨1, squareMetatile _, isMetatile_squareMetatile _⟩ +
        f ⟨_, combAllSquaresMetatile _, isMetatile_combAllSquaresMetatile _⟩ +
        ∑ j : Fin (q + 1 - l - r), ∑ K : validCombStarts (Comb.omino l hl) j.1,
          f (twoToothMiddleMetatile hl h2r hlt j K) := by
  rw [Fintype.sum_equiv (twoToothMetatileEquiv hl h2r hlt) _
      (fun x ↦ f ((twoToothMetatileEquiv hl h2r hlt).symm x))
      (fun _ ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_subsingleton _ (), Fintype.sum_sum_type,
    Fintype.sum_subsingleton _ (), Fintype.sum_sigma]
  dsimp only [twoToothMetatileEquiv, Equiv.coe_fn_symm_mk]; rw [← add_assoc]

private lemma sum_fin_eq_sum_Icc {m n : ℕ} (h : m = n + 1) {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) : (∑ j : Fin m, f j.1) = ∑ j ∈ Finset.Icc 0 n, f j := by
  subst h; rw [Fin.sum_univ_eq_sum_range]; congr 1; ext x; simp

/-- Theorem 4.2 (`T:2r>=q`), total tiling count $B_n$ recurrence for
$\mathcal{Q} = \{1, \dots, l-1\} \cup \{q-r+1, \dots, q\}$ with $1 \le l$, $2r \ge q$, and
$q + 1 \ge l + r$. -/
theorem twoTooth_tilingCount_eq {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlr : l + r ≤ q + 1) (n : ℤ) :
    let Q := Q_twoTooth l r q
    let C := combOfSet Q (Q_twoTooth_nonempty l hq h2r) (Q_twoTooth_pos l r q)
    tilingCount C n =
      (if n = 0 then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q - 1) +
        if q + 1 = l + r then 0
        else ∑ j ∈ Finset.Icc 0 (q - l - r),
          oneLBonacci l j * tilingCount C (n - l - q - 1 - j) := by
  intro Q C
  rcases eq_or_lt_of_le hlr with heq | hlt
  · have hC : C = Comb.omino (q + 1) (Nat.succ_pos q) :=
      combOfSet_Q_twoTooth_eq_omino hq hl h2r heq.symm
    rw [hC, ite_eq_left_iff.mpr (fun h ↦ (h heq.symm).elim), add_zero,
      tilingCount_omino_recurrence (Nat.succ_le_succ (Nat.zero_le q)) n,
      show n - ((q + 1 : ℕ) : ℤ) = n - q - 1 by push_cast; ring, add_assoc]
  · let C' := twoToothComb hl h2r hlt
    have hC : C = C' := combOfSet_Q_twoTooth_eq_cons hq hl h2r hlt
    rw [hC, ite_eq_right_iff.mpr (fun (h : q + 1 = l + r) ↦ by omega)]
    let _hft := Fintype.ofEquiv _ (twoToothMetatileEquiv hl h2r hlt).symm
    rw [tilingCount_eq_ite_add_sum_finite_metatiles C' n,
      sum_twoToothMetatile hl h2r hlt (fun M ↦ tilingCount C' (n - M.1))]
    dsimp only; rw [twoToothComb_length]
    simp only [twoToothMiddleMetatile_fst, Nat.cast_add, Nat.cast_one]
    rw [show n - ((q : ℤ) + 1) = n - q - 1 by ring,
      sum_fin_eq_sum_Icc (by omega : q + 1 - l - r = (q - l - r) + 1)
        (fun j ↦ ∑ _K : validCombStarts (Comb.omino l hl) j,
          tilingCount C' (n - (↑l + ↑q + 1 + ↑j)))]
    simp_rw [show ∀ j : ℕ, n - (↑l + ↑q + 1 + ↑j) = n - l - q - 1 - j by intro; ring,
      sum_validCombStarts_omino_const hl, add_assoc]

/-- Theorem 4.2 (`T:2r>=q`), size-refined tiling count $B_{n,k}$ recurrence for
$\mathcal{Q} = \{1, \dots, l-1\} \cup \{q-r+1, \dots, q\}$ with $1 \le l$, $2r \ge q$, and
$q + 1 \ge l + r$. -/
theorem twoTooth_tilingKCount_eq {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l) (h2r : q ≤ 2 * r)
    (hlr : l + r ≤ q + 1) (n k : ℤ) :
    let Q := Q_twoTooth l r q
    let C := combOfSet Q (Q_twoTooth_nonempty l hq h2r) (Q_twoTooth_pos l r q)
    tilingKCount C n k =
      (if n = 0 ∧ k = 0 then 1 else 0) + tilingKCount C (n - 1) k +
        tilingKCount C (n - q - 1) (k - 1) +
        if q + 1 = l + r then 0
        else ∑ j ∈ Finset.Icc 0 (q - l - r), ∑ i ∈ Finset.Icc 0 (j / l),
          (j - (l - 1) * i).choose i * tilingKCount C (n - l - q - 1 - j) (k - 2 - i) := by
  intro Q C
  rcases eq_or_lt_of_le hlr with heq | hlt
  · have hC : C = Comb.omino (q + 1) (Nat.succ_pos q) :=
      combOfSet_Q_twoTooth_eq_omino hq hl h2r heq.symm
    rw [hC, ite_eq_left_iff.mpr (fun h ↦ (h heq.symm).elim), add_zero,
      tilingKCount_omino_recurrence (Nat.succ_le_succ (Nat.zero_le q)) n k,
      show n - ((q + 1 : ℕ) : ℤ) = n - q - 1 by push_cast; ring]
  · let C' := twoToothComb hl h2r hlt
    have hC : C = C' := combOfSet_Q_twoTooth_eq_cons hq hl h2r hlt
    rw [hC, ite_eq_right_iff.mpr (fun (h : q + 1 = l + r) ↦ by omega)]
    let _hft := Fintype.ofEquiv _ (twoToothMetatileEquiv hl h2r hlt).symm
    rw [tilingKCount_eq_ite_add_sum_finite_metatiles C' n k,
      sum_twoToothMetatile hl h2r hlt (fun M ↦ tilingKCount C' (n - M.1) (k - M.2.1.numCombs))]
    dsimp only; rw [numCombs_squareMetatile, numCombs_combAllSquaresMetatile, twoToothComb_length]
    simp only [twoToothMiddleMetatile_fst, twoToothMiddleMetatile_numCombs, Nat.cast_zero,
      Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, sub_zero]
    have hsum : ∀ j : ℕ, (∑ K : validCombStarts (Comb.omino l hl) j,
        tilingKCount C' (n - (↑l + ↑q + 1 + ↑j)) (k - (2 + ↑(#K.1)))) =
      ∑ i ∈ Finset.Icc 0 (j / l), (j - (l - 1) * i).choose i *
        tilingKCount C' (n - l - q - 1 - j) (k - 2 - i) := fun j ↦
      (Finset.sum_congr rfl fun _ _ ↦ by congr 1 <;> omega).trans
        (sum_validCombStarts_omino_eq hl j fun i ↦ tilingKCount C' (n - l - q - 1 - j) (k - 2 - i))
    rw [show n - ((q : ℤ) + 1) = n - q - 1 by ring,
      sum_fin_eq_sum_Icc (by omega : q + 1 - l - r = (q - l - r) + 1)
        (fun j ↦ ∑ K : validCombStarts (Comb.omino l hl) j,
          tilingKCount C' (n - (↑l + ↑q + 1 + ↑j)) (k - (2 + ↑(#K.1))))]
    simp_rw [hsum, add_assoc]

/-- Board-tiling form of Theorem 4.2 (`T:2r>=q`) for `2 ≤ l`, replacing `oneLBonacci l j` with
`Finpartition.boardTilingCount ({1, l} : Set ℕ) j`. -/
theorem twoTooth_tilingCount_eq_boardTilingCount {l r q : ℕ} (hq : 1 ≤ q) (hl : 2 ≤ l)
    (h2r : q ≤ 2 * r) (hlr : l + r ≤ q + 1) (n : ℤ) :
    let Q := Q_twoTooth l r q
    let C := combOfSet Q (Q_twoTooth_nonempty l hq h2r) (Q_twoTooth_pos l r q)
    tilingCount C n =
      (if n = 0 then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q - 1) +
        if q + 1 = l + r then 0
        else ∑ j ∈ Finset.Icc 0 (q - l - r),
          Finpartition.boardTilingCount ({1, l} : Set ℕ) j * tilingCount C (n - l - q - 1 - j) := by
  simpa only [oneLBonacci_eq_boardTilingCount hl] using
    twoTooth_tilingCount_eq hq (by omega : 1 ≤ l) h2r hlr n

/-- Corollary expressing `sepFreeCount (Q_twoTooth l r q) n` via `tilingCount` (`S_n = B_{n+q}`). -/
theorem twoTooth_sepFreeCount_eq_tilingCount {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    (h2r : q ≤ 2 * r) (hlr : l + r ≤ q + 1) (n : ℕ) :
    sepFreeCount (Q_twoTooth l r q) n =
      tilingCount (combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r)
        (Q_twoTooth_pos l r q)) (n + q) := by
  rw [sepFreeCount_eq_tilingCount, maxSep_Q_twoTooth hq hl h2r hlr]

/-- Corollary expressing `sepFreeKCount (Q_twoTooth l r q) n k` via `tilingKCount`. -/
theorem twoTooth_sepFreeKCount_eq_tilingKCount {l r q : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    (h2r : q ≤ 2 * r) (hlr : l + r ≤ q + 1) (n : ℕ) (k : ℤ) :
    sepFreeKCount (Q_twoTooth l r q) n k =
      tilingKCount (combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r)
        (Q_twoTooth_pos l r q)) (n + q) k := by
  rw [sepFreeKCount_eq_tilingKCount, maxSep_Q_twoTooth hq hl h2r hlr]

end TwoToothTheorem

/-! ### Finite-Metatile Remark (`Comb_01.tex:455–461`) -/

section FiniteMetatileRemark

/-- When `allowedDiffs Q` is nonempty with maximum `maxSep Q - r`, the rightmost tooth width of
`combOfSet Q hQ hpos` equals `r`. -/
theorem lastTooth_combOfSet_of_max'_allowedDiffs {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {r : ℕ} (hA : (allowedDiffs Q).Nonempty)
    (hmax : (allowedDiffs Q).max' hA = maxSep Q - r) :
    (combOfSet Q hQ hpos).lastTooth = r := by
  have hm1 : 1 ≤ (allowedDiffs Q).max' hA :=
    (mem_allowedDiffs.mp (Finset.max'_mem (allowedDiffs Q) hA)).1
  rw [lastTooth_combOfSet hQ hpos, dite_eq_left hA, hmax]; omega

/-- General finite-metatile remark (`Comb_01.tex:455–461`): whenever `allowedDiffs Q` is nonempty
with largest element `maxSep Q - r` and `maxSep Q ≤ 2 * r`, `Metatile (combOfSet Q hQ hpos)` is
finite. -/
theorem nonempty_fintype_metatile_of_max'_allowedDiffs {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {r : ℕ} (hA : (allowedDiffs Q).Nonempty)
    (hmax : (allowedDiffs Q).max' hA = maxSep Q - r) (h2r : maxSep Q ≤ 2 * r) :
    Nonempty (Fintype (Metatile (combOfSet Q hQ hpos))) := by
  apply nonempty_fintype_metatile_of_le_two_mul_lastTooth
  rw [length_combOfSet hQ hpos, Nat.add_sub_cancel,
    lastTooth_combOfSet_of_max'_allowedDiffs hQ hpos hA hmax]
  exact h2r

/-- When `allowedDiffs Q` has largest element `maxSep Q - r` and `maxSep Q ≤ 2 * r`, there exists
a `Fintype` structure on `Metatile (combOfSet Q hQ hpos)` and for every `[Fintype (Metatile C)]`
both `tilingCount` and `tilingKCount` satisfy the finite-metatile recurrences of Lemma 4.1. -/
theorem finite_metatile_recurrences_of_max'_allowedDiffs {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {r : ℕ} (hA : (allowedDiffs Q).Nonempty)
    (hmax : (allowedDiffs Q).max' hA = maxSep Q - r) (h2r : maxSep Q ≤ 2 * r) :
    Nonempty (Fintype (Metatile (combOfSet Q hQ hpos))) ∧
      ∀ [Fintype (Metatile (combOfSet Q hQ hpos))],
        (∀ n : ℤ, tilingCount (combOfSet Q hQ hpos) n =
          (if n = 0 then 1 else 0) +
            ∑ M : Metatile (combOfSet Q hQ hpos), tilingCount (combOfSet Q hQ hpos) (n - M.1)) ∧
        (∀ n k : ℤ, tilingKCount (combOfSet Q hQ hpos) n k =
          (if n = 0 ∧ k = 0 then 1 else 0) +
            ∑ M : Metatile (combOfSet Q hQ hpos),
              tilingKCount (combOfSet Q hQ hpos) (n - M.1) (k - M.2.1.numCombs)) :=
  ⟨nonempty_fintype_metatile_of_max'_allowedDiffs hQ hpos hA hmax h2r,
    fun {_} ↦ ⟨tilingCount_eq_ite_add_sum_finite_metatiles _,
      tilingKCount_eq_ite_add_sum_finite_metatiles _⟩⟩

end FiniteMetatileRemark

end Papers.arxiv_2210_08167
