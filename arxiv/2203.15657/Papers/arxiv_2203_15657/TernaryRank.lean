module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Table1Codes

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact Rank of Ternary $\mathbb{Z}_3\mathbb{Z}_9$-Linear Generalized Hadamard Codes

This module proves the exact $\mathbb{F}_3$-rank formula for every ternary non-linear
generalized Hadamard code $H_3^{t_1, t_2}$ (`arXiv:2203.15657v1`, Section 6 and Table 1):

$$r(H_3^{t_1, t_2}) = (t_1 + t_2) + \binom{t_1 + 1}{2} + \binom{t_1 + 2}{3}$$

for all $t_1, t_2 \ge 1$ (`codeRank_ghLinearCode_ternary`). The proof first determines an explicit
basis of `ghLinearCode 3 t₁ 1` of size $(t_1 + 1) + \binom{t_1 + 1}{2} + \binom{t_1 + 2}{3}$
(`codeRank_ghLinearCode_ternary_one`), and then applies `codeRank_ghLinearCode_succ_right` by
induction on $t_2$.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section TernaryRank

private abbrev TernWord (t₁ : ℕ) : Type :=
  Fin (alpha1 3 t₁ 1 + 3 * alpha2 3 t₁ 1) → ZMod 3

private def rightEntryMod (t₁ : ℕ) (_ht₁ : 1 ≤ t₁) (col : Fin (alpha2 3 t₁ 1))
    (i : Fin t₁) : Fin 3 :=
  ⟨(genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val % 3, Nat.mod_lt _ (by decide)⟩

private lemma rightEntryMod_val_zmod3 (t₁ : ℕ) (ht₁ : 1 ≤ t₁)
    (col : Fin (alpha2 3 t₁ 1)) (i : Fin t₁) :
    ((rightEntryMod t₁ ht₁ col i).val : ZMod 3) =
      ((genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val : ZMod 3) := by
  simp only [rightEntryMod]
  rw [← ZMod.val_natCast, ZMod.val_natCast]
  exact ZMod.natCast_mod _ 3

private lemma zmod9_mul_three_cast (x : ZMod 9) :
    (3 : ZMod 9) * x = (((x.val : ZMod 3).val : ZMod 9)) * (3 : ZMod 9) := by
  have hdiv : x.val = 3 * (x.val / 3) + x.val % 3 := (Nat.div_add_mod x.val 3).symm
  have h9 : (x : ZMod 9) = ((3 * (x.val / 3) + x.val % 3 : ℕ) : ZMod 9) := by
    rw [← hdiv, ZMod.natCast_zmod_val]
  calc (3 : ZMod 9) * x
      = (3 : ZMod 9) * ((3 * (x.val / 3) + x.val % 3 : ℕ) : ZMod 9) := by rw [← h9]
    _ = (9 : ZMod 9) * ((x.val / 3 : ℕ) : ZMod 9) +
          ((x.val % 3 : ℕ) : ZMod 9) * (3 : ZMod 9) := by push_cast; ring
    _ = (((x.val : ZMod 3).val : ZMod 9)) * (3 : ZMod 9) := by
        have hself : (9 : ZMod 9) = 0 := by decide
        rw [hself, zero_mul, zero_add, ZMod.val_natCast]

private def vRow (t₁ : ℕ) (_ht₁ : 1 ≤ t₁) (i : Fin t₁) : TernWord t₁ :=
  Coding.mixedGrayMap 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (genRow 3 t₁ 1 ⟨i.val + 1, by omega⟩)

private lemma vRow_mem (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) :
    vRow t₁ ht₁ i ∈ ghLinearCode 3 t₁ 1 := by
  rw [ghLinearCode_def, ghLinearCodeWith_def, ← ghAdditiveCode_def]
  exact ⟨genRow 3 t₁ 1 ⟨i.val + 1, by omega⟩, genRow_mem_ghAdditiveCode 3 t₁ 1 _, rfl⟩

private lemma vRow_inl (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) (col : Fin (alpha1 3 t₁ 1)) :
    vRow t₁ ht₁ i (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col)) =
      genMatrixLeft 3 t₁ 1 ⟨i.val + 1, by omega⟩ col := by
  rw [vRow, Coding.mixedGrayMap_inl, genRow_def, genRowWith_fst, genMatrixLeft_def]

private lemma vRow_inr (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁)
    (col : Fin (alpha2 3 t₁ 1)) (j : Fin 3) :
    vRow t₁ ht₁ i
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j))) =
      (((genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val / 3 : ℕ) : ZMod 3) +
        (j.val : ZMod 3) * ((rightEntryMod t₁ ht₁ col i).val : ZMod 3) := by
  rw [vRow, Coding.mixedGrayMap_inr, Coding.carletGrayMap_apply]
  simp only [genRow_def, genRowWith_snd, genMatrixRight_def, Coding.pAryHigh_def,
    Coding.pAryLow_def, rightEntryMod_val_zmod3]
  rw [← ZMod.val_natCast, ZMod.val_natCast, ZMod.natCast_mod, add_comm]

private def vConst (t₁ : ℕ) (ht₁ : 1 ≤ t₁) : TernWord t₁ :=
  orderPRowComboMap 3 t₁ 1 ht₁ le_rfl (0, fun _ ↦ 1)

private lemma vConst_mem (t₁ : ℕ) (ht₁ : 1 ≤ t₁) :
    vConst t₁ ht₁ ∈ ghLinearCode 3 t₁ 1 := by
  have hmem : vConst t₁ ht₁ ∈ LinearMap.range (orderPRowComboMap 3 t₁ 1 ht₁ le_rfl) :=
    ⟨(0, fun _ ↦ 1), rfl⟩
  have hle := range_orderPRowComboMap_le_zmodCodeKernelSubmodule 3 t₁ 1 ht₁ le_rfl hmem
  exact Coding.zmodCodeKernelSubmodule_subset_self (zero_mem_ghLinearCode 3 t₁ 1) hle

private lemma vConst_eq (t₁ : ℕ) (ht₁ : 1 ≤ t₁) :
    vConst t₁ ht₁ = fun _ ↦ 1 := by
  ext idx
  obtain ⟨s, hs⟩ := (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).surjective idx
  subst hs
  rw [vConst, orderPRowComboMap_apply]
  rcases s with col | ⟨col, j⟩
  · rw [Coding.mixedGrayMap_inl, rowComboHomWith_fst, Fin.sum_univ_one]
    simp only [Pi.zero_apply, liftMulP_zero, ZMod.val_zero, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, Fin.val_zero, ↓reduceIte, one_mul, zero_add]
    exact genMatrixLeftWith_row_zero 3 t₁ 1 (standardGenTuple 3) ht₁ le_rfl ⟨0, by omega⟩ rfl col
  · rw [Coding.mixedGrayMap_inr, rowComboHomWith_snd, Fin.sum_univ_one]
    simp only [Pi.zero_apply, liftMulP_zero, zero_mul, Finset.sum_const_zero, Fin.val_zero,
      ↓reduceIte, ZMod.val_one, Nat.cast_one, one_mul, zero_add]
    rw [genMatrixRightWith_row_zero t₁ 1 (standardGenTuple 3) ht₁ le_rfl ⟨0, by omega⟩ rfl col,
      Coding.carletGrayMap_apply, Coding.pAryHigh_def, Coding.pAryLow_def,
      ZMod.val_natCast_of_lt (by decide : 3 < 9)]
    norm_num

private def vKern (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) : TernWord t₁ :=
  orderPRowComboMap 3 t₁ 1 ht₁ le_rfl (Pi.single i (1 : ZMod 3), 0)

private lemma vKern_mem (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) :
    vKern t₁ ht₁ i ∈ ghLinearCode 3 t₁ 1 := by
  have hmem : vKern t₁ ht₁ i ∈ LinearMap.range (orderPRowComboMap 3 t₁ 1 ht₁ le_rfl) :=
    ⟨(Pi.single i (1 : ZMod 3), 0), rfl⟩
  have hle := range_orderPRowComboMap_le_zmodCodeKernelSubmodule 3 t₁ 1 ht₁ le_rfl hmem
  exact Coding.zmodCodeKernelSubmodule_subset_self (zero_mem_ghLinearCode 3 t₁ 1) hle

private lemma vKern_inl (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) (col : Fin (alpha1 3 t₁ 1)) :
    vKern t₁ ht₁ i (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col)) =
      0 := by
  rw [vKern, orderPRowComboMap_apply, Coding.mixedGrayMap_inl, rowComboHomWith_fst]
  have hzero1 :
      (∑ k : Fin t₁, ((liftMulP 3 ((Pi.single i (1 : ZMod 3) : Fin t₁ → ZMod 3) k)).val : ZMod 3) *
        genMatrixLeftWith 3 t₁ 1 (standardGenTuple 3) ⟨k.val + 1, by omega⟩ col) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ((liftMulP 3 ((Pi.single i (1 : ZMod 3) : Fin t₁ → ZMod 3) k)).val : ZMod 3) = 0 := by
      let y : ZMod (3 ^ 2) := liftMulP 3 ((Pi.single i (1 : ZMod 3) : Fin t₁ → ZMod 3) k)
      have hmod : y.val % 3 = 0 :=
        (mem_mul_p_iff_mod_eq_zero (p := 3) y).mp
          ⟨((Pi.single i (1 : ZMod 3) : Fin t₁ → ZMod 3) k).val, by
            dsimp only [y]; rw [liftMulP_apply]⟩
      change (y.val : ZMod 3) = 0
      rw [← ZMod.natCast_mod y.val 3, hmod, Nat.cast_zero]
    rw [hk, zero_mul]
  rw [hzero1, zero_add]
  simp

private lemma vKern_inr (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁)
    (col : Fin (alpha2 3 t₁ 1)) (j : Fin 3) :
    vKern t₁ ht₁ i
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j))) =
      ((rightEntryMod t₁ ht₁ col i).val : ZMod 3) := by
  rw [vKern, orderPRowComboMap_apply, Coding.mixedGrayMap_inr, rowComboHomWith_snd]
  have hsum :
      (∑ k : Fin t₁, liftMulP 3 ((Pi.single i (1 : ZMod 3) : Fin t₁ → ZMod 3) k) *
        genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨k.val + 1, by omega⟩ col) =
        (3 : ZMod 9) * genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, liftMulP_apply, genMatrixRight_def]
      simp only [ZMod.val_one, Nat.cast_one]
      ring
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [hsum, zmod9_mul_three_cast]
  have hcarlet :
      Coding.carletGrayMap 3
          ((((genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val : ZMod 3).val : ZMod 9) *
            (3 : ZMod 9)) j =
        ((genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val : ZMod 3) :=
    congrFun (carletGrayMap_mul_p_cast
      ((genMatrixRight 3 t₁ 1 ⟨i.val + 1, by omega⟩ col).val : ZMod 3)) j
  rw [hcarlet, rightEntryMod_val_zmod3]

private def xWord (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3) : TernWord t₁ :=
  Coding.mixedGrayMap 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)
    (rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl
      (fun i ↦ ((u i).val : ZMod 9), 0))

private lemma xWord_mem (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3) :
    xWord t₁ ht₁ u ∈ ghLinearCode 3 t₁ 1 := by
  rw [ghLinearCode_def, ghLinearCodeWith_def]
  refine ⟨rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl
    (fun i ↦ ((u i).val : ZMod 9), 0), ?_, rfl⟩
  rw [← range_rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl]
  exact ⟨_, rfl⟩

private lemma xWord_inl (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3)
    (col : Fin (alpha1 3 t₁ 1)) :
    xWord t₁ ht₁ u (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col)) =
      ∑ i : Fin t₁, ((u i).val : ZMod 3) *
        vRow t₁ ht₁ i
          (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col)) := by
  rw [xWord, Coding.mixedGrayMap_inl, rowComboHomWith_fst]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ((u i).val : ZMod 9).val = (u i).val :=
    ZMod.val_natCast_of_lt (lt_trans (u i).isLt (by decide))
  rw [hval, vRow_inl, genMatrixLeft_def]

private lemma xWord_inr (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3)
    (col : Fin (alpha2 3 t₁ 1)) (j : Fin 3) :
    xWord t₁ ht₁ u
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j))) =
      (Nat.choose (∑ i : Fin t₁, (u i).val * (rightEntryMod t₁ ht₁ col i).val) 3 : ZMod 3) +
        ∑ i : Fin t₁, ((u i).val : ZMod 3) *
          vRow t₁ ht₁ i
            (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j))) := by
  rw [xWord, Coding.mixedGrayMap_inr, rowComboHomWith_snd, Coding.carletGrayMap_apply]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Coding.pAryHigh_def, Coding.pAryLow_def]
  let g : Fin t₁ → ZMod 9 :=
    fun i ↦ genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col
  let S : ℕ := ∑ i : Fin t₁, (u i).val * (g i).val
  let S_a : ℕ := ∑ i : Fin t₁, (u i).val * (rightEntryMod t₁ ht₁ col i).val
  let B : ℕ := ∑ i : Fin t₁, (u i).val * ((g i).val / 3)
  have hS_zmod9 :
      (∑ i : Fin t₁, ((u i).val : ZMod 9) * g i) = (S : ZMod 9) := by
    simp only [S, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hS_eq : S = S_a + 3 * B := by
    simp only [S, S_a, B, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiv : (g i).val = (g i).val % 3 + 3 * ((g i).val / 3) := by
      have h := (Nat.div_add_mod (g i).val 3).symm
      omega
    have hmod : (rightEntryMod t₁ ht₁ col i).val = (g i).val % 3 := by
      dsimp only [rightEntryMod, g]
      rw [genMatrixRight_def]
    rw [hmod]
    conv_lhs => rw [hdiv]
    ring
  have hhigh :
      (((∑ i : Fin t₁, ((u i).val : ZMod 9) * g i).val / 3 : ℕ) : ZMod 3) =
        (Nat.choose S_a 3 : ZMod 3) +
          ∑ i : Fin t₁, ((u i).val : ZMod 3) * (((g i).val / 3 : ℕ) : ZMod 3) := by
    rw [hS_zmod9, ZMod.val_natCast, natCast_mod_nine_div_three, hS_eq,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.cast_add, natCast_div_three_eq_choose]
    congr 1
    simp only [B, Nat.cast_sum, Nat.cast_mul]
  have hlow :
      (j.val : ZMod 3) *
          (((∑ i : Fin t₁, ((u i).val : ZMod 9) * g i).val % 3 : ℕ) : ZMod 3) =
        ∑ i : Fin t₁, ((u i).val : ZMod 3) *
          ((j.val : ZMod 3) * ((rightEntryMod t₁ ht₁ col i).val : ZMod 3)) := by
    rw [hS_zmod9, ZMod.val_natCast, Nat.mod_mod_of_dvd S (by decide : 3 ∣ 9), ZMod.natCast_mod S 3]
    simp only [S, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [← genMatrixRight_def, ← rightEntryMod_val_zmod3 t₁ ht₁ col i]
    ring
  have hhigh' :
      (((∑ i : Fin t₁, ((u i).val : ZMod 9) *
          genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col).val / 3 : ℕ) :
          ZMod 3) =
        (Nat.choose S_a 3 : ZMod 3) +
          ∑ i : Fin t₁, ((u i).val : ZMod 3) * (((g i).val / 3 : ℕ) : ZMod 3) := hhigh
  have hlow' :
      (j.val : ZMod 3) *
          (((∑ i : Fin t₁, ((u i).val : ZMod 9) *
              genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col).val % 3 :
              ℕ) : ZMod 3) =
        ∑ i : Fin t₁, ((u i).val : ZMod 3) *
          ((j.val : ZMod 3) * ((rightEntryMod t₁ ht₁ col i).val : ZMod 3)) := hlow
  rw [hhigh', hlow']
  have hvrow_sum :
      (∑ i : Fin t₁, ((u i).val : ZMod 3) *
        vRow t₁ ht₁ i
          (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j)))) =
        (∑ i : Fin t₁, ((u i).val : ZMod 3) * (((g i).val / 3 : ℕ) : ZMod 3)) +
          (∑ i : Fin t₁, ((u i).val : ZMod 3) *
            ((j.val : ZMod 3) * ((rightEntryMod t₁ ht₁ col i).val : ZMod 3))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vRow_inr, genMatrixRight_def, mul_add]
  rw [hvrow_sum]
  ring

private def pureCarryVec (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3) : TernWord t₁ :=
  xWord t₁ ht₁ u - ∑ i : Fin t₁, ((u i).val : ZMod 3) • vRow t₁ ht₁ i

private lemma pureCarryVec_mem_span (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3) :
    pureCarryVec t₁ ht₁ u ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
  refine Submodule.sub_mem _ (Submodule.subset_span (xWord_mem t₁ ht₁ u)) ?_
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (vRow_mem t₁ ht₁ i))

private lemma pureCarryVec_inl (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3)
    (col : Fin (alpha1 3 t₁ 1)) :
    pureCarryVec t₁ ht₁ u
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col)) = 0 := by
  simp only [pureCarryVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [xWord_inl, sub_self]

private lemma pureCarryVec_inr (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3)
    (col : Fin (alpha2 3 t₁ 1)) (j : Fin 3) :
    pureCarryVec t₁ ht₁ u
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, j))) =
      (Nat.choose (∑ i : Fin t₁, (u i).val * (rightEntryMod t₁ ht₁ col i).val) 3 : ZMod 3) := by
  simp only [pureCarryVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [xWord_inr, add_sub_cancel_right]

private def basisSingle (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) : TernWord t₁ :=
  fun idx ↦
    match (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).symm idx with
    | Sum.inl _ => 0
    | Sum.inr (col, _) =>
      (2 : ZMod 3) * ((rightEntryMod t₁ ht₁ col i).val : ZMod 3) ^ 2 +
        ((rightEntryMod t₁ ht₁ col i).val : ZMod 3)

private def basisPair1 (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) : TernWord t₁ :=
  fun idx ↦
    match (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).symm idx with
    | Sum.inl _ => 0
    | Sum.inr (col, _) =>
      ((rightEntryMod t₁ ht₁ col p.1.1).val : ZMod 3) *
        ((rightEntryMod t₁ ht₁ col p.1.2).val : ZMod 3)

private def basisPair2 (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) : TernWord t₁ :=
  fun idx ↦
    match (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).symm idx with
    | Sum.inl _ => 0
    | Sum.inr (col, _) =>
      ((rightEntryMod t₁ ht₁ col p.1.1).val : ZMod 3) ^ 2 *
        ((rightEntryMod t₁ ht₁ col p.1.2).val : ZMod 3)

private def basisPair3 (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) : TernWord t₁ :=
  fun idx ↦
    match (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).symm idx with
    | Sum.inl _ => 0
    | Sum.inr (col, _) =>
      ((rightEntryMod t₁ ht₁ col p.1.1).val : ZMod 3) *
        ((rightEntryMod t₁ ht₁ col p.1.2).val : ZMod 3) ^ 2

private def basisTriple (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (q : FinTriples t₁) : TernWord t₁ :=
  fun idx ↦
    match (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).symm idx with
    | Sum.inl _ => 0
    | Sum.inr (col, _) =>
      ((rightEntryMod t₁ ht₁ col q.1.1).val : ZMod 3) *
        ((rightEntryMod t₁ ht₁ col q.1.2.1).val : ZMod 3) *
        ((rightEntryMod t₁ ht₁ col q.1.2.2).val : ZMod 3)

private def singleCoeff (u : Fin 3) : ZMod 3 :=
  (2 : ZMod 3) * (u.val : ZMod 3) ^ 2 + (u.val : ZMod 3)

private def pairCoeff1 (u₁ u₂ : Fin 3) : ZMod 3 :=
  (2 : ZMod 3) * (u₁.val : ZMod 3) * (u₂.val : ZMod 3)

private def pairCoeff2 (u₁ u₂ : Fin 3) : ZMod 3 :=
  (2 : ZMod 3) * (u₁.val : ZMod 3) ^ 2 * (u₂.val : ZMod 3)

private def pairCoeff3 (u₁ u₂ : Fin 3) : ZMod 3 :=
  (2 : ZMod 3) * (u₁.val : ZMod 3) * (u₂.val : ZMod 3) ^ 2

private def tripleCoeff (u₁ u₂ u₃ : Fin 3) : ZMod 3 :=
  (u₁.val : ZMod 3) * (u₂.val : ZMod 3) * (u₃.val : ZMod 3)

private lemma pureCarryVec_eq (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (u : Fin t₁ → Fin 3) :
    pureCarryVec t₁ ht₁ u =
      (∑ i : Fin t₁, singleCoeff (u i) • basisSingle t₁ ht₁ i) +
        (∑ p : FinPairs t₁,
          (pairCoeff1 (u p.1.1) (u p.1.2) • basisPair1 t₁ ht₁ p +
          pairCoeff2 (u p.1.1) (u p.1.2) • basisPair2 t₁ ht₁ p +
          pairCoeff3 (u p.1.1) (u p.1.2) • basisPair3 t₁ ht₁ p)) +
        (∑ q : FinTriples t₁,
          tripleCoeff (u q.1.1) (u q.1.2.1) (u q.1.2.2) • basisTriple t₁ ht₁ q) := by
  ext idx
  obtain ⟨s, hs⟩ := (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)).surjective idx
  subst hs
  rcases s with col | ⟨col, j⟩
  · rw [pureCarryVec_inl]
    simp [basisSingle, basisPair1, basisPair2, basisPair3, basisTriple]
  · rw [pureCarryVec_inr]
    rw [choose_sum_three_zmod3 t₁ (fun i ↦ (u i).val * (rightEntryMod t₁ ht₁ col i).val)]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basisSingle, basisPair1, basisPair2, basisPair3, basisTriple, Equiv.symm_apply_apply]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [choose_mul_three_zmod3]
        simp only [singleCoeff]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [choose_mul_two_zmod3, choose_mul_two_zmod3]
        simp only [pairCoeff1, pairCoeff2, pairCoeff3, Nat.cast_mul]
        ring
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [tripleCoeff, Nat.cast_mul]
      ring

private lemma singleCoeff_zero : singleCoeff 0 = 0 := by decide
private lemma singleCoeff_one : singleCoeff 1 = 0 := by decide
private lemma singleCoeff_two : singleCoeff 2 = 1 := by decide

private lemma basisSingle_mem_span (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (i : Fin t₁) :
    basisSingle t₁ ht₁ i ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
  let u : Fin t₁ → Fin 3 := Pi.single i 2
  have heq : pureCarryVec t₁ ht₁ u = basisSingle t₁ ht₁ i := by
    rw [pureCarryVec_eq]
    have h1 :
        (∑ k : Fin t₁, singleCoeff (u k) • basisSingle t₁ ht₁ k) = basisSingle t₁ ht₁ i := by
      rw [Finset.sum_eq_single i]
      · simp [u, singleCoeff_two]
      · intro k _ hk; simp [u, Pi.single_eq_of_ne hk, singleCoeff_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 :
        (∑ p : FinPairs t₁,
          (pairCoeff1 (u p.1.1) (u p.1.2) • basisPair1 t₁ ht₁ p +
          pairCoeff2 (u p.1.1) (u p.1.2) • basisPair2 t₁ ht₁ p +
          pairCoeff3 (u p.1.1) (u p.1.2) • basisPair3 t₁ ht₁ p)) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
      by_cases h11 : p.1.1 = i
      · have h12 : p.1.2 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [u, h11, h12, pairCoeff1, pairCoeff2, pairCoeff3]
      · simp [u, h11, pairCoeff1, pairCoeff2, pairCoeff3]
    have h3 :
        (∑ q : FinTriples t₁,
          tripleCoeff (u q.1.1) (u q.1.2.1) (u q.1.2.2) • basisTriple t₁ ht₁ q) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      by_cases h11 : q.1.1 = i
      · have h12 : q.1.2.1 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [u, h11, h12, tripleCoeff]
      · simp [u, h11, tripleCoeff]
    rw [h1, h2, h3, add_zero, add_zero]
  rw [← heq]
  exact pureCarryVec_mem_span t₁ ht₁ _

private lemma pureCarryVec_pair_eval (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) (a b : Fin 3) :
    let u : Fin t₁ → Fin 3 := fun k ↦ if k = p.1.1 then a else if k = p.1.2 then b else 0
    pureCarryVec t₁ ht₁ u -
        (singleCoeff a • basisSingle t₁ ht₁ p.1.1 +
          singleCoeff b • basisSingle t₁ ht₁ p.1.2) =
      pairCoeff1 a b • basisPair1 t₁ ht₁ p +
        pairCoeff2 a b • basisPair2 t₁ ht₁ p +
        pairCoeff3 a b • basisPair3 t₁ ht₁ p := by
  intro u
  have hp_ne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
  have ha_eq : u p.1.1 = a := by simp [u]
  have hb_eq : u p.1.2 = b := by simp [u, hp_ne.symm]
  have hsingle :
      (∑ i : Fin t₁, singleCoeff (u i) • basisSingle t₁ ht₁ i) =
        singleCoeff a • basisSingle t₁ ht₁ p.1.1 + singleCoeff b • basisSingle t₁ ht₁ p.1.2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1)]
    have hmem2 : p.1.2 ∈ Finset.univ.erase p.1.1 :=
      Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest :
        (∑ i ∈ (Finset.univ.erase p.1.1).erase p.1.2,
          singleCoeff (u i) • basisSingle t₁ ht₁ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 : i ≠ p.1.2 := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [u, hi1, hi2, singleCoeff_zero]
    rw [ha_eq, hb_eq, hrest, add_zero]
  have hpair :
      (∑ p' : FinPairs t₁,
        (pairCoeff1 (u p'.1.1) (u p'.1.2) • basisPair1 t₁ ht₁ p' +
        pairCoeff2 (u p'.1.1) (u p'.1.2) • basisPair2 t₁ ht₁ p' +
        pairCoeff3 (u p'.1.1) (u p'.1.2) • basisPair3 t₁ ht₁ p')) =
        pairCoeff1 a b • basisPair1 t₁ ht₁ p +
          pairCoeff2 a b • basisPair2 t₁ ht₁ p +
          pairCoeff3 a b • basisPair3 t₁ ht₁ p := by
    rw [Finset.sum_eq_single p]
    · rw [ha_eq, hb_eq]
    · intro p' _ hp'
      have hne' : p'.1.1 ≠ p'.1.2 := Fin.ne_of_lt p'.2
      by_cases h1 : p'.1.1 = p.1.1
      · have h2 : p'.1.2 ≠ p.1.2 := fun h2' ↦ hp' (Subtype.ext (Prod.ext h1 h2'))
        have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ hne' (h1.trans h21'.symm)
        simp [u, h1, h2, h21, pairCoeff1, pairCoeff2, pairCoeff3]
      · by_cases h12 : p'.1.1 = p.1.2
        · have h22 : p'.1.2 ≠ p.1.2 := fun h22' ↦ hne' (h12.trans h22'.symm)
          have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ by
            have hp'_lt := p'.2; rw [h12, h21'] at hp'_lt; exact absurd hp'_lt (not_lt_of_gt p.2)
          simp [u, hp_ne.symm, h12, h22, h21, pairCoeff1, pairCoeff2, pairCoeff3]
        · simp [u, h1, h12, pairCoeff1, pairCoeff2, pairCoeff3]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have htriple :
      (∑ q : FinTriples t₁,
        tripleCoeff (u q.1.1) (u q.1.2.1) (u q.1.2.2) • basisTriple t₁ ht₁ q) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq12 : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
    have hq23 : q.1.2.1 ≠ q.1.2.2 := Fin.ne_of_lt q.2.2
    have hq13 : q.1.1 ≠ q.1.2.2 := Fin.ne_of_lt (lt_trans q.2.1 q.2.2)
    have hzero_prod : u q.1.1 = 0 ∨ u q.1.2.1 = 0 ∨ u q.1.2.2 = 0 := by
      by_contra h
      push Not at h
      have hmem (x : Fin t₁) (hx : u x ≠ 0) : x = p.1.1 ∨ x = p.1.2 := by
        dsimp only [u] at hx
        split_ifs at hx with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hx
      rcases hmem q.1.1 h.1 with ha | ha <;> rcases hmem q.1.2.1 h.2.1 with hb | hb <;>
        rcases hmem q.1.2.2 h.2.2 with hc | hc
      all_goals try exact absurd (ha.trans hb.symm) hq12
      all_goals try exact absurd (hb.trans hc.symm) hq23
      all_goals exact absurd (ha.trans hc.symm) hq13
    rcases hzero_prod with h01 | h01 | h01 <;> simp [tripleCoeff, h01]
  rw [pureCarryVec_eq, hsingle, hpair, htriple, add_zero]
  abel

private lemma pair_combo_mem_span (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) (a b : Fin 3) :
    pairCoeff1 a b • basisPair1 t₁ ht₁ p +
      pairCoeff2 a b • basisPair2 t₁ ht₁ p +
      pairCoeff3 a b • basisPair3 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
  rw [← pureCarryVec_pair_eval t₁ ht₁ p a b]
  refine Submodule.sub_mem _ (pureCarryVec_mem_span t₁ ht₁ _) ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (basisSingle_mem_span t₁ ht₁ p.1.1))
    (Submodule.smul_mem _ _ (basisSingle_mem_span t₁ ht₁ p.1.2))

private lemma pairCoeff1_11 : pairCoeff1 1 1 = 2 := by decide
private lemma pairCoeff2_11 : pairCoeff2 1 1 = 2 := by decide
private lemma pairCoeff3_11 : pairCoeff3 1 1 = 2 := by decide
private lemma pairCoeff1_21 : pairCoeff1 2 1 = 1 := by decide
private lemma pairCoeff2_21 : pairCoeff2 2 1 = 2 := by decide
private lemma pairCoeff3_21 : pairCoeff3 2 1 = 1 := by decide
private lemma pairCoeff1_12 : pairCoeff1 1 2 = 1 := by decide
private lemma pairCoeff2_12 : pairCoeff2 1 2 = 1 := by decide
private lemma pairCoeff3_12 : pairCoeff3 1 2 = 2 := by decide

private lemma basisPair_mem_span (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (p : FinPairs t₁) :
    basisPair1 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) ∧
      basisPair2 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) ∧
      basisPair3 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
  have w11 := pair_combo_mem_span t₁ ht₁ p 1 1
  have w21 := pair_combo_mem_span t₁ ht₁ p 2 1
  have w12 := pair_combo_mem_span t₁ ht₁ p 1 2
  have hw2 : basisPair2 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
    have heq :
        basisPair2 t₁ ht₁ p =
          (pairCoeff1 1 1 • basisPair1 t₁ ht₁ p + pairCoeff2 1 1 • basisPair2 t₁ ht₁ p +
            pairCoeff3 1 1 • basisPair3 t₁ ht₁ p) +
          (pairCoeff1 2 1 • basisPair1 t₁ ht₁ p + pairCoeff2 2 1 • basisPair2 t₁ ht₁ p +
            pairCoeff3 2 1 • basisPair3 t₁ ht₁ p) := by
      rw [pairCoeff1_11, pairCoeff2_11, pairCoeff3_11, pairCoeff1_21, pairCoeff2_21, pairCoeff3_21]
      ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc basisPair2 t₁ ht₁ p idx
          = (3 : ZMod 3) * (basisPair1 t₁ ht₁ p idx + basisPair3 t₁ ht₁ p idx) +
              (3 : ZMod 3) * basisPair2 t₁ ht₁ p idx + basisPair2 t₁ ht₁ p idx := by
              rw [h3]; ring
        _ = _ := by ring
    rw [heq]
    exact Submodule.add_mem _ w11 w21
  have hw3 : basisPair3 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
    have heq :
        basisPair3 t₁ ht₁ p =
          (pairCoeff1 1 1 • basisPair1 t₁ ht₁ p + pairCoeff2 1 1 • basisPair2 t₁ ht₁ p +
            pairCoeff3 1 1 • basisPair3 t₁ ht₁ p) +
          (pairCoeff1 1 2 • basisPair1 t₁ ht₁ p + pairCoeff2 1 2 • basisPair2 t₁ ht₁ p +
            pairCoeff3 1 2 • basisPair3 t₁ ht₁ p) := by
      rw [pairCoeff1_11, pairCoeff2_11, pairCoeff3_11, pairCoeff1_12, pairCoeff2_12, pairCoeff3_12]
      ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc basisPair3 t₁ ht₁ p idx
          = (3 : ZMod 3) * (basisPair1 t₁ ht₁ p idx + basisPair2 t₁ ht₁ p idx +
              basisPair3 t₁ ht₁ p idx) + basisPair3 t₁ ht₁ p idx := by rw [h3]; ring
        _ = _ := by ring
    rw [heq]
    exact Submodule.add_mem _ w11 w12
  have hw1 : basisPair1 t₁ ht₁ p ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
    have heq :
        basisPair1 t₁ ht₁ p =
          (pairCoeff1 1 2 • basisPair1 t₁ ht₁ p + pairCoeff2 1 2 • basisPair2 t₁ ht₁ p +
            pairCoeff3 1 2 • basisPair3 t₁ ht₁ p) -
            basisPair2 t₁ ht₁ p - (2 : ZMod 3) • basisPair3 t₁ ht₁ p := by
      rw [pairCoeff1_12, pairCoeff2_12, pairCoeff3_12]
      ext idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ w12 hw2) (Submodule.smul_mem _ _ hw3)
  exact ⟨hw1, hw2, hw3⟩

private lemma basisTriple_mem_span (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (q : FinTriples t₁) :
    basisTriple t₁ ht₁ q ∈ Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) := by
  let u : Fin t₁ → Fin 3 := fun k ↦
    if k = q.1.1 ∨ k = q.1.2.1 ∨ k = q.1.2.2 then 1 else 0
  have heq :
      pureCarryVec t₁ ht₁ u -
          (∑ p : FinPairs t₁,
            (pairCoeff1 (u p.1.1) (u p.1.2) • basisPair1 t₁ ht₁ p +
            pairCoeff2 (u p.1.1) (u p.1.2) • basisPair2 t₁ ht₁ p +
            pairCoeff3 (u p.1.1) (u p.1.2) • basisPair3 t₁ ht₁ p)) =
        basisTriple t₁ ht₁ q := by
    have hsingle : (∑ i : Fin t₁, singleCoeff (u i) • basisSingle t₁ ht₁ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [u]
      split_ifs <;> simp [singleCoeff_zero, singleCoeff_one]
    have htriple :
        (∑ q' : FinTriples t₁,
          tripleCoeff (u q'.1.1) (u q'.1.2.1) (u q'.1.2.2) • basisTriple t₁ ht₁ q') =
          basisTriple t₁ ht₁ q := by
      rw [Finset.sum_eq_single q]
      · simp [u, tripleCoeff]
      · intro q' _ hq'
        have h12 : q'.1.1 < q'.1.2.1 := q'.2.1
        have h23 : q'.1.2.1 < q'.1.2.2 := q'.2.2
        have hq_12 : q.1.1 < q.1.2.1 := q.2.1
        have hq_23 : q.1.2.1 < q.1.2.2 := q.2.2
        by_cases hc :
            (q'.1.1 = q.1.1 ∨ q'.1.1 = q.1.2.1 ∨ q'.1.1 = q.1.2.2) ∧
            (q'.1.2.1 = q.1.1 ∨ q'.1.2.1 = q.1.2.1 ∨ q'.1.2.1 = q.1.2.2) ∧
            (q'.1.2.2 = q.1.1 ∨ q'.1.2.2 = q.1.2.1 ∨ q'.1.2.2 = q.1.2.2)
        · exfalso
          apply hq'
          apply Subtype.ext
          rcases hc with ⟨h1, h2, h3⟩
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            rcases h3 with h3 | h3 | h3
          all_goals try exact Prod.ext h1 (Prod.ext h2 h3)
          all_goals omega
        · have hnot : ¬((q'.1.1 = q.1.1 ∨ q'.1.1 = q.1.2.1 ∨ q'.1.1 = q.1.2.2)) ∨
              ¬((q'.1.2.1 = q.1.1 ∨ q'.1.2.1 = q.1.2.1 ∨ q'.1.2.1 = q.1.2.2)) ∨
              ¬((q'.1.2.2 = q.1.1 ∨ q'.1.2.2 = q.1.2.1 ∨ q'.1.2.2 = q.1.2.2)) := by
            tauto
          rcases hnot with hn | hn | hn <;> simp [u, tripleCoeff, hn]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [pureCarryVec_eq, hsingle, htriple, zero_add]
    abel
  rw [← heq]
  refine Submodule.sub_mem _ (pureCarryVec_mem_span t₁ ht₁ u) ?_
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  obtain ⟨hp1, hp2, hp3⟩ := basisPair_mem_span t₁ ht₁ p
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hp1) (Submodule.smul_mem _ _ hp2))
    (Submodule.smul_mem _ _ hp3)

private abbrev TernaryBasisIdx (t₁ : ℕ) : Type :=
  (Fin t₁ ⊕ Unit) ⊕ Fin t₁ ⊕ Fin t₁ ⊕
    ((FinPairs t₁ ⊕ FinPairs t₁ ⊕ FinPairs t₁) ⊕ FinTriples t₁)

private def ternBasisVec (t₁ : ℕ) (ht₁ : 1 ≤ t₁) : TernaryBasisIdx t₁ → TernWord t₁
  | Sum.inl (Sum.inl i) => vKern t₁ ht₁ i
  | Sum.inl (Sum.inr ()) => vConst t₁ ht₁
  | Sum.inr (Sum.inl i) => vRow t₁ ht₁ i
  | Sum.inr (Sum.inr (Sum.inl i)) => basisSingle t₁ ht₁ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))) => basisPair1 t₁ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))) => basisPair2 t₁ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p))))) => basisPair3 t₁ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => basisTriple t₁ ht₁ q

private lemma span_ghLinearCode_ternary_one (t₁ : ℕ) (ht₁ : 1 ≤ t₁) :
    Submodule.span (ZMod 3) (ghLinearCode 3 t₁ 1) =
      Submodule.span (ZMod 3) (Set.range (ternBasisVec t₁ ht₁)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro w hw
    rw [ghLinearCode_def, ghLinearCodeWith_def] at hw
    rcases hw with ⟨x, hx, rfl⟩
    rw [← range_rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl] at hx
    obtain ⟨⟨c, d⟩, rfl⟩ := hx
    let u : Fin t₁ → Fin 3 := fun i ↦ ⟨(c i).val % 3, Nat.mod_lt _ (by decide)⟩
    let c₁ : Fin t₁ → ZMod 3 := fun i ↦ ((c i).val / 3 : ℕ)
    have hsplit : (c, d) = (fun i ↦ liftMulP 3 (c₁ i), d) + (fun i ↦ ((u i).val : ZMod 9), 0) := by
      ext i
      · simp only [Prod.fst_add, Pi.add_apply]
        have hlt : (c i).val / 3 < 3 := by
          have := ZMod.val_lt (c i)
          omega
        have hdiv : (c i).val = 3 * ((c i).val / 3) + (c i).val % 3 :=
          (Nat.div_add_mod (c i).val 3).symm
        have hc1_val : (c₁ i).val = (c i).val / 3 := by
          simp only [c₁]; exact ZMod.val_natCast_of_lt hlt
        simp only [u]
        calc c i = ((c i).val : ZMod 9) := (ZMod.natCast_zmod_val (c i)).symm
          _ = ((3 * ((c i).val / 3) + (c i).val % 3 : ℕ) : ZMod 9) := by rw [← hdiv]
          _ = (((c i).val / 3 : ℕ) : ZMod 9) * (3 : ZMod 9) +
                (((c i).val % 3 : ℕ) : ZMod 9) := by push_cast; ring
          _ = liftMulP 3 (c₁ i) + (((c i).val % 3 : ℕ) : ZMod 9) := by
                rw [liftMulP_apply, hc1_val]
                push_cast
                ring
      · simp
    have hmod_zero :
        ∀ col : Fin (alpha2 3 t₁ 1),
          ((rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl
            (fun i ↦ liftMulP 3 (c₁ i), d)).2 col).val % 3 = 0 := by
      intro col
      rw [rowComboHomWith_snd]
      have hdvd :
          (3 : ℕ) ∣
            ((∑ i : Fin t₁, liftMulP 3 (c₁ i) *
                genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col) +
              ∑ j : Fin 1, ((d j).val : ZMod 9) *
                genMatrixRightWith 3 t₁ 1 (standardGenTuple 3)
                  (if j.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + j.val, by omega⟩) col).val := by
        have hx3 :
            ∃ y : ZMod (3 ^ 2),
              (∑ i : Fin t₁, liftMulP 3 (c₁ i) *
                  genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col) +
                ∑ j : Fin 1, ((d j).val : ZMod 9) *
                  genMatrixRightWith 3 t₁ 1 (standardGenTuple 3)
                    (if j.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + j.val, by omega⟩) col =
                ((3 : ℕ) : ZMod (3 ^ 2)) * y := by
          refine ⟨(∑ i : Fin t₁, ((c₁ i).val : ZMod 9) *
              genMatrixRightWith 3 t₁ 1 (standardGenTuple 3) ⟨i.val + 1, by omega⟩ col) +
            ((d 0).val : ZMod 9), ?_⟩
          rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, ↓reduceIte]
          rw [genMatrixRightWith_row_zero t₁ 1 (standardGenTuple 3) ht₁ le_rfl
            ⟨0, by omega⟩ rfl col]
          simp only [liftMulP_apply, show ((3 : ℕ) : ZMod 9) = 3 by rfl]
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          · ring
        obtain ⟨y, hy⟩ := hx3
        rw [hy]
        exact Nat.dvd_of_mod_eq_zero
          ((mem_mul_p_iff_mod_eq_zero (p := 3) (((3 : ℕ) : ZMod (3 ^ 2)) * y)).mp ⟨y, rfl⟩)
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hadd :
        Coding.mixedGrayMap 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1)
            (rowComboHomWith t₁ 1 (standardGenTuple 3) ht₁ le_rfl (c, d)) =
          orderPRowComboMap 3 t₁ 1 ht₁ le_rfl (c₁, d) + xWord t₁ ht₁ u := by
      rw [hsplit, map_add, mixedGrayMap_add_of_snd_mod_zero hmod_zero,
        orderPRowComboMap_apply, xWord]
    have hkern_eq :
        orderPRowComboMap 3 t₁ 1 ht₁ le_rfl (c₁, d) =
          d 0 • vConst t₁ ht₁ + ∑ i : Fin t₁, c₁ i • vKern t₁ ht₁ i := by
      have hcd : (c₁, d) = d 0 • (0, fun _ ↦ 1) + ∑ i : Fin t₁, c₁ i • (Pi.single i 1, 0) := by
        ext i
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, smul_zero, zero_add]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.smul_apply, smul_zero,
            Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
          fin_cases i; rfl
      conv_lhs => rw [hcd]
      rw [map_add, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    have hxword_eq :
        xWord t₁ ht₁ u =
          pureCarryVec t₁ ht₁ u + ∑ i : Fin t₁, ((u i).val : ZMod 3) • vRow t₁ ht₁ i := by
      simp only [pureCarryVec, sub_add_cancel]
    rw [SetLike.mem_coe, hadd, hkern_eq, hxword_eq, pureCarryVec_eq]
    refine Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inr ()), rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inl i), rfl⟩)))
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩))
            (Submodule.sum_mem _ fun p _ ↦
              Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))), rfl⟩))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))), rfl⟩)))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p))))), rfl⟩))))
          (Submodule.sum_mem _ fun q _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr q))), rfl⟩)))
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)))
  · rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    rcases idx with (i | ⟨⟩) | i | i | ((p | p | p) | q)
    · exact Submodule.subset_span (vKern_mem t₁ ht₁ i)
    · exact Submodule.subset_span (vConst_mem t₁ ht₁)
    · exact Submodule.subset_span (vRow_mem t₁ ht₁ i)
    · exact basisSingle_mem_span t₁ ht₁ i
    · exact (basisPair_mem_span t₁ ht₁ p).1
    · exact (basisPair_mem_span t₁ ht₁ p).2.1
    · exact (basisPair_mem_span t₁ ht₁ p).2.2
    · exact basisTriple_mem_span t₁ ht₁ q

private def polyEval (t₁ : ℕ) (c₁ α : Fin t₁ → ZMod 3)
    (β₁ β₂ β₃ : FinPairs t₁ → ZMod 3) (γ : FinTriples t₁ → ZMod 3)
    (y : Fin t₁ → ZMod 3) : ZMod 3 :=
  (∑ i : Fin t₁, c₁ i * y i) +
    (∑ i : Fin t₁, α i * ((2 : ZMod 3) * (y i) ^ 2 + y i)) +
    (∑ p : FinPairs t₁,
      (β₁ p * (y p.1.1 * y p.1.2) +
      β₂ p * ((y p.1.1) ^ 2 * y p.1.2) +
      β₃ p * (y p.1.1 * (y p.1.2) ^ 2))) +
    (∑ q : FinTriples t₁, γ q * (y q.1.1 * y q.1.2.1 * y q.1.2.2))

private lemma polyEval_zero (t₁ : ℕ) (c₁ α : Fin t₁ → ZMod 3)
    (β₁ β₂ β₃ : FinPairs t₁ → ZMod 3) (γ : FinTriples t₁ → ZMod 3) :
    polyEval t₁ c₁ α β₁ β₂ β₃ γ 0 = 0 := by
  simp [polyEval]

private lemma coeffs_zero_of_polyEval_eq_zero {t₁ : ℕ}
    (c₁ α : Fin t₁ → ZMod 3) (β₁ β₂ β₃ : FinPairs t₁ → ZMod 3)
    (γ : FinTriples t₁ → ZMod 3)
    (hpoly : ∀ y : Fin t₁ → ZMod 3, polyEval t₁ c₁ α β₁ β₂ β₃ γ y = 0) :
    c₁ = 0 ∧ α = 0 ∧ β₁ = 0 ∧ β₂ = 0 ∧ β₃ = 0 ∧ γ = 0 := by
  have hc₁ : c₁ = 0 := by
    ext i
    let y1 : Fin t₁ → ZMod 3 := Pi.single i 1
    have hy := hpoly y1
    simp only [polyEval] at hy
    have h1 : (∑ k : Fin t₁, c₁ k * y1 k) = c₁ i := by
      rw [Finset.sum_eq_single i]
      · simp [y1]
      · intro k _ hk; simp [y1, Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ k : Fin t₁, α k * ((2 : ZMod 3) * (y1 k) ^ 2 + y1 k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i
      · subst hk
        have hz : (2 : ZMod 3) + 1 = 0 := by decide
        simp [y1, hz]
      · simp [y1, Pi.single_eq_of_ne hk]
    have h3 : (∑ p : FinPairs t₁,
        (β₁ p * (y1 p.1.1 * y1 p.1.2) +
        β₂ p * ((y1 p.1.1) ^ 2 * y1 p.1.2) +
        β₃ p * (y1 p.1.1 * (y1 p.1.2) ^ 2))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
      by_cases h11 : p.1.1 = i
      · have h12 : p.1.2 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [y1, h11, Pi.single_eq_of_ne h12]
      · simp [y1, Pi.single_eq_of_ne h11]
    have h4 : (∑ q : FinTriples t₁,
        γ q * (y1 q.1.1 * y1 q.1.2.1 * y1 q.1.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      by_cases h11 : q.1.1 = i
      · have h12 : q.1.2.1 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [y1, h11, Pi.single_eq_of_ne h12]
      · simp [y1, Pi.single_eq_of_ne h11]
    rw [h1, h2, h3, h4, add_zero, add_zero, add_zero] at hy
    exact hy
  have hα : α = 0 := by
    ext i
    let y2 : Fin t₁ → ZMod 3 := Pi.single i 2
    have hy := hpoly y2
    simp only [polyEval, hc₁, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hy
    have h2 : (∑ k : Fin t₁, α k * ((2 : ZMod 3) * (y2 k) ^ 2 + y2 k)) = α i := by
      rw [Finset.sum_eq_single i]
      · have ho : (2 : ZMod 3) * (2 : ZMod 3) ^ 2 + 2 = 1 := by decide
        simp [y2, ho]
      · intro k _ hk; simp [y2, Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h3 : (∑ p : FinPairs t₁,
        (β₁ p * (y2 p.1.1 * y2 p.1.2) +
        β₂ p * ((y2 p.1.1) ^ 2 * y2 p.1.2) +
        β₃ p * (y2 p.1.1 * (y2 p.1.2) ^ 2))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
      by_cases h11 : p.1.1 = i
      · have h12 : p.1.2 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [y2, h11, Pi.single_eq_of_ne h12]
      · simp [y2, Pi.single_eq_of_ne h11]
    have h4 : (∑ q : FinTriples t₁,
        γ q * (y2 q.1.1 * y2 q.1.2.1 * y2 q.1.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      by_cases h11 : q.1.1 = i
      · have h12 : q.1.2.1 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [y2, h11, Pi.single_eq_of_ne h12]
      · simp [y2, Pi.single_eq_of_ne h11]
    rw [h2, h3, h4, add_zero, add_zero] at hy
    exact hy
  have hpair_eval :
      ∀ (p : FinPairs t₁) (a b : ZMod 3),
        β₁ p * (a * b) + β₂ p * (a ^ 2 * b) + β₃ p * (a * b ^ 2) = 0 := by
    intro p a b
    let y : Fin t₁ → ZMod 3 := fun k ↦ if k = p.1.1 then a else if k = p.1.2 then b else 0
    have hy := hpoly y
    have hp_ne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
    have hy1 : y p.1.1 = a := by simp [y]
    have hy2 : y p.1.2 = b := by simp [y, hp_ne.symm]
    have h3 : (∑ p' : FinPairs t₁,
        (β₁ p' * (y p'.1.1 * y p'.1.2) +
        β₂ p' * ((y p'.1.1) ^ 2 * y p'.1.2) +
        β₃ p' * (y p'.1.1 * (y p'.1.2) ^ 2))) =
        β₁ p * (a * b) + β₂ p * (a ^ 2 * b) + β₃ p * (a * b ^ 2) := by
      rw [Finset.sum_eq_single p]
      · rw [hy1, hy2]
      · intro p' _ hp'
        have hne' : p'.1.1 ≠ p'.1.2 := Fin.ne_of_lt p'.2
        by_cases h1 : p'.1.1 = p.1.1
        · have h2 : p'.1.2 ≠ p.1.2 := fun h2' ↦ hp' (Subtype.ext (Prod.ext h1 h2'))
          have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ hne' (h1.trans h21'.symm)
          simp [y, h1, h2, h21]
        · by_cases h12 : p'.1.1 = p.1.2
          · have h22 : p'.1.2 ≠ p.1.2 := fun h22' ↦ hne' (h12.trans h22'.symm)
            have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ by
              have hp'_lt := p'.2; rw [h12, h21'] at hp'_lt; exact absurd hp'_lt (not_lt_of_gt p.2)
            simp [y, hp_ne.symm, h12, h22, h21]
          · simp [y, h1, h12]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have h4 : (∑ q : FinTriples t₁, γ q * (y q.1.1 * y q.1.2.1 * y q.1.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hq12 : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      have hq23 : q.1.2.1 ≠ q.1.2.2 := Fin.ne_of_lt q.2.2
      have hq13 : q.1.1 ≠ q.1.2.2 := Fin.ne_of_lt (lt_trans q.2.1 q.2.2)
      have hzero_prod : y q.1.1 = 0 ∨ y q.1.2.1 = 0 ∨ y q.1.2.2 = 0 := by
        by_contra h
        push Not at h
        have hmem (x : Fin t₁) (hx : y x ≠ 0) : x = p.1.1 ∨ x = p.1.2 := by
          dsimp only [y] at hx
          split_ifs at hx with h1 h2
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd rfl hx
        rcases hmem q.1.1 h.1 with ha | ha <;> rcases hmem q.1.2.1 h.2.1 with hb | hb <;>
          rcases hmem q.1.2.2 h.2.2 with hc | hc
        all_goals try exact absurd (ha.trans hb.symm) hq12
        all_goals try exact absurd (hb.trans hc.symm) hq23
        all_goals exact absurd (ha.trans hc.symm) hq13
      rcases hzero_prod with h01 | h01 | h01 <;> simp [h01]
    simp only [polyEval, hc₁, hα, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add] at hy
    rw [h3, h4, add_zero] at hy
    exact hy
  have hpair_sys :
      ∀ a₁ a₂ a₃ : ZMod 3,
        a₁ + a₂ + a₃ = 0 → a₁ * 2 + a₂ + a₃ * 2 = 0 → a₁ * 2 + a₂ * 2 + a₃ = 0 →
          a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
    decide
  have hβ₁ : β₁ = 0 := by
    ext p
    have e11 := hpair_eval p 1 1
    have e21 := hpair_eval p 2 1
    have e12 := hpair_eval p 1 2
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    simp only [one_mul, mul_one, one_pow, h2] at e11 e21 e12
    exact (hpair_sys (β₁ p) (β₂ p) (β₃ p) e11 e21 e12).1
  have hβ₂ : β₂ = 0 := by
    ext p
    have e11 := hpair_eval p 1 1
    have e21 := hpair_eval p 2 1
    have e12 := hpair_eval p 1 2
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    simp only [one_mul, mul_one, one_pow, h2] at e11 e21 e12
    exact (hpair_sys (β₁ p) (β₂ p) (β₃ p) e11 e21 e12).2.1
  have hβ₃ : β₃ = 0 := by
    ext p
    have e11 := hpair_eval p 1 1
    have e21 := hpair_eval p 2 1
    have e12 := hpair_eval p 1 2
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    simp only [one_mul, mul_one, one_pow, h2] at e11 e21 e12
    exact (hpair_sys (β₁ p) (β₂ p) (β₃ p) e11 e21 e12).2.2
  have hγ : γ = 0 := by
    ext q
    let y : Fin t₁ → ZMod 3 := fun k ↦
      if k = q.1.1 ∨ k = q.1.2.1 ∨ k = q.1.2.2 then 1 else 0
    have hy := hpoly y
    simp only [polyEval, hc₁, hα, hβ₁, hβ₂, hβ₃, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at hy
    rw [Finset.sum_eq_single q] at hy
    · simpa [y] using hy
    · intro q' _ hq'
      have h12 : q'.1.1 < q'.1.2.1 := q'.2.1
      have h23 : q'.1.2.1 < q'.1.2.2 := q'.2.2
      have hq_12 : q.1.1 < q.1.2.1 := q.2.1
      have hq_23 : q.1.2.1 < q.1.2.2 := q.2.2
      by_cases hc :
          (q'.1.1 = q.1.1 ∨ q'.1.1 = q.1.2.1 ∨ q'.1.1 = q.1.2.2) ∧
          (q'.1.2.1 = q.1.1 ∨ q'.1.2.1 = q.1.2.1 ∨ q'.1.2.1 = q.1.2.2) ∧
          (q'.1.2.2 = q.1.1 ∨ q'.1.2.2 = q.1.2.1 ∨ q'.1.2.2 = q.1.2.2)
      · exfalso
        apply hq'
        apply Subtype.ext
        rcases hc with ⟨h1, h2, h3⟩
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          rcases h3 with h3 | h3 | h3
        all_goals try exact Prod.ext h1 (Prod.ext h2 h3)
        all_goals omega
      · have hnot : ¬((q'.1.1 = q.1.1 ∨ q'.1.1 = q.1.2.1 ∨ q'.1.1 = q.1.2.2)) ∨
            ¬((q'.1.2.1 = q.1.1 ∨ q'.1.2.1 = q.1.2.1 ∨ q'.1.2.1 = q.1.2.2)) ∨
            ¬((q'.1.2.2 = q.1.1 ∨ q'.1.2.2 = q.1.2.1 ∨ q'.1.2.2 = q.1.2.2)) := by
          tauto
        rcases hnot with hn | hn | hn <;> simp [y, hn]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  exact ⟨hc₁, hα, hβ₁, hβ₂, hβ₃, hγ⟩

private lemma sum_ternBasisVec (t₁ : ℕ) (ht₁ : 1 ≤ t₁) (g : TernaryBasisIdx t₁ → ZMod 3) :
    (∑ i : TernaryBasisIdx t₁, g i • ternBasisVec t₁ ht₁ i) =
      g (Sum.inl (Sum.inr ())) • vConst t₁ ht₁ +
        (∑ i : Fin t₁, g (Sum.inl (Sum.inl i)) • vKern t₁ ht₁ i) +
        (∑ i : Fin t₁, g (Sum.inr (Sum.inl i)) • vRow t₁ ht₁ i) +
        (∑ i : Fin t₁, g (Sum.inr (Sum.inr (Sum.inl i))) • basisSingle t₁ ht₁ i) +
        (∑ p : FinPairs t₁,
          (g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))) • basisPair1 t₁ ht₁ p +
          g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))))) • basisPair2 t₁ ht₁ p +
          g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))))) •
            basisPair3 t₁ ht₁ p)) +
        (∑ q : FinTriples t₁,
          g (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))) • basisTriple t₁ ht₁ q) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib]
  dsimp only [ternBasisVec]
  ext idx
  simp only [Pi.add_apply]
  ring

private lemma ternBasisVec_linearIndependent (t₁ : ℕ) (ht₁ : 1 ≤ t₁) :
    LinearIndependent (ZMod 3) (ternBasisVec t₁ ht₁) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let d0 : ZMod 3 := g (Sum.inl (Sum.inr ()))
  let c₁ : Fin t₁ → ZMod 3 := fun i ↦ g (Sum.inl (Sum.inl i))
  let μ : Fin t₁ → ZMod 3 := fun i ↦ g (Sum.inr (Sum.inl i))
  let α : Fin t₁ → ZMod 3 := fun i ↦ g (Sum.inr (Sum.inr (Sum.inl i)))
  let β₁ : FinPairs t₁ → ZMod 3 := fun p ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))))
  let β₂ : FinPairs t₁ → ZMod 3 :=
    fun p ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))))
  let β₃ : FinPairs t₁ → ZMod 3 :=
    fun p ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p))))))
  let γ : FinTriples t₁ → ZMod 3 := fun q ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))
  change (∑ i : TernaryBasisIdx t₁, g i • ternBasisVec t₁ ht₁ i) = 0 at hg
  rw [sum_ternBasisVec] at hg
  have hleft : ∀ z : Fin t₁ → ZMod 3, d0 + ∑ i : Fin t₁, μ i * z i = 0 := by
    intro z
    obtain ⟨col, hcol⟩ := genMatrixLeft_one_surj t₁ ht₁ z
    have hpt := congrFun hg
      (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inl col))
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      vConst_eq, mul_one, vKern_inl, mul_zero, Finset.sum_const_zero, add_zero, vRow_inl,
      basisSingle, basisPair1, basisPair2, basisPair3, basisTriple, Equiv.symm_apply_apply] at hpt
    rw [← hpt]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcol i]
  have hd0 : d0 = 0 := by simpa using hleft 0
  have hμ : μ = 0 := by
    ext i
    have h := hleft (Pi.single i 1)
    rw [hd0, zero_add] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpoly : ∀ y : Fin t₁ → ZMod 3, polyEval t₁ c₁ α β₁ β₂ β₃ γ y = 0 := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; exact polyEval_zero t₁ c₁ α β₁ β₂ β₃ γ
    · obtain ⟨col, hcol⟩ := genMatrixRight_one_mod_surj t₁ ht₁ y hy0
      have hpt := congrFun hg
        (Coding.mixedGrayIndexEquiv 3 (alpha1 3 t₁ 1) (alpha2 3 t₁ 1) (Sum.inr (col, 0)))
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        show g (Sum.inl (Sum.inr ())) = 0 from hd0,
        show ∀ i, g (Sum.inr (Sum.inl i)) = 0 from congrFun hμ,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero, vKern_inr,
        basisSingle, basisPair1, basisPair2, basisPair3, basisTriple, Equiv.symm_apply_apply] at hpt
      have hy_eq : ∀ i : Fin t₁, ((rightEntryMod t₁ ht₁ col i).val : ZMod 3) = y i := by
        intro i; rw [rightEntryMod_val_zmod3]; exact hcol i
      dsimp only [polyEval, c₁, α, β₁, β₂, β₃, γ]
      simp only [← hy_eq]
      exact hpt
  obtain ⟨hc₁, hα, hβ₁, hβ₂, hβ₃, hγ⟩ := coeffs_zero_of_polyEval_eq_zero c₁ α β₁ β₂ β₃ γ hpoly
  intro idx
  rcases idx with (i | ⟨⟩) | i | i | ((p | p | p) | q)
  · exact congrFun hc₁ i
  · exact hd0
  · exact congrFun hμ i
  · exact congrFun hα i
  · exact congrFun hβ₁ p
  · exact congrFun hβ₂ p
  · exact congrFun hβ₃ p
  · exact congrFun hγ q

/-- Base rank formula at $t_2 = 1$ for ternary $\mathbb{Z}_3\mathbb{Z}_9$-linear GH codes:
$r(H_3^{t_1, 1}) = (t_1 + 1) + \binom{t_1 + 1}{2} + \binom{t_1 + 2}{3}$ for all $t_1 \ge 1$. -/
theorem codeRank_ghLinearCode_ternary_one (t₁ : ℕ) (ht₁ : 1 ≤ t₁) :
    Coding.codeRank (ZMod 3) (ghLinearCode 3 t₁ 1) =
      (t₁ + 1) + Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 2) 3 := by
  rw [Coding.codeRank_def, span_ghLinearCode_ternary_one t₁ ht₁,
    finrank_span_eq_card (R := ZMod 3) (ternBasisVec_linearIndependent t₁ ht₁)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique,
    card_finPairs, card_finTriples]
  have hc2 : Nat.choose (t₁ + 1) 2 = t₁ + Nat.choose t₁ 2 := by
    rw [Nat.choose_succ_succ t₁ 1, Nat.choose_one_right]
  have hc3 : Nat.choose (t₁ + 2) 3 = t₁ + 2 * Nat.choose t₁ 2 + Nat.choose t₁ 3 := by
    have h1 : Nat.choose (t₁ + 2) 3 = Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 1) 3 :=
      Nat.choose_succ_succ (t₁ + 1) 2
    have h2 : Nat.choose (t₁ + 1) 3 = Nat.choose t₁ 2 + Nat.choose t₁ 3 :=
      Nat.choose_succ_succ t₁ 2
    omega
  omega

/-- Exact ternary rank formula (`arXiv:2203.15657v1`, Section 6 and Table 1):
$r(H_3^{t_1, t_2}) = (t_1 + t_2) + \binom{t_1 + 1}{2} + \binom{t_1 + 2}{3}$ for all
$t_1, t_2 \ge 1$. -/
theorem codeRank_ghLinearCode_ternary (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.codeRank (ZMod 3) (ghLinearCode 3 t₁ t₂) =
      (t₁ + t₂) + Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 2) 3 := by
  have hgen : ∀ k : ℕ,
      Coding.codeRank (ZMod 3) (ghLinearCode 3 t₁ (k + 1)) =
        (t₁ + (k + 1)) + Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 2) 3 := by
    intro k
    induction k with
    | zero => exact codeRank_ghLinearCode_ternary_one t₁ ht₁
    | succ k ih =>
      rw [codeRank_ghLinearCode_succ_right (p := 3) t₁ (k + 1) ht₁ (Nat.succ_pos k), ih]
      omega
  obtain ⟨k, rfl⟩ : ∃ k, t₂ = k + 1 := ⟨t₂ - 1, by omega⟩
  exact hgen k

end TernaryRank

end Papers.arxiv_2203_15657
