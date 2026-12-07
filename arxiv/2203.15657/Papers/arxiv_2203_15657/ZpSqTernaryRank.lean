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

public import Papers.arxiv_2203_15657.ZpSqKernel

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact Rank of Ternary $\mathbb{Z}_9$-Linear Generalized Hadamard Codes

This module proves the exact $\mathbb{F}_3$-rank formula for every ternary purely
$\mathbb{Z}_9$-linear generalized Hadamard code of type $(0, 3^{2 t_1 + t_2 - 2}; t_1, t_2)$
(`arXiv:2203.15657v1`, Section 6 and Table 1):

$$r(C) = t_1 + t_2 + 1 + \binom{t_1}{2} + \binom{t_1 + 1}{3}$$

for all $t_1 \ge 2$ and $t_2 \ge 0$ (`codeRank_zpSqLinearGHCode_ternary`). Together with
`codeRank_zpSqLinearGHCode_one` ($t_1 = 1$, $r = t_2 + 2$), this covers all $\mathbb{Z}_9$-linear
GH codes in Table 1.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section ZpSqTernaryRank

private abbrev ZpSqWord (t₁ t₂ : ℕ) : Type :=
  Fin (0 + 3 * zpSqAlpha2 3 t₁ t₂) → ZMod 3

private def colMod (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (col : Fin (zpSqAlpha2 3 t₁ t₂))
    (i : Fin (t₁ - 1)) : Fin 3 :=
  ⟨((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i).val % 3, Nat.mod_lt _ (by decide)⟩

private def colHigh (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (col : Fin (zpSqAlpha2 3 t₁ t₂))
    (i : Fin (t₁ - 1)) : Fin 3 :=
  ⟨((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i).val / 3, by
    have hlt := ZMod.val_lt ((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i)
    omega⟩

private def colY (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (col : Fin (zpSqAlpha2 3 t₁ t₂))
    (r : Fin t₂) : ZMod 3 :=
  (zpSqColEquiv 3 t₁ t₂ (by omega) col).2 r

private def colOf (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (a b : Fin (t₁ - 1) → Fin 3) (y : Fin t₂ → ZMod 3) : Fin (zpSqAlpha2 3 t₁ t₂) :=
  (zpSqColEquiv 3 t₁ t₂ (by omega)).symm
    (fun i ↦ (((a i).val + 3 * (b i).val : ℕ) : ZMod 9), y)

private lemma colMod_colOf (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (a b : Fin (t₁ - 1) → Fin 3) (y : Fin t₂ → ZMod 3) (i : Fin (t₁ - 1)) :
    colMod t₁ t₂ ht₁ (colOf t₁ t₂ ht₁ a b y) i = a i := by
  ext
  dsimp only [colMod, colOf]
  rw [Equiv.apply_symm_apply]
  have hlt : (a i).val + 3 * (b i).val < 9 := by have ha := (a i).isLt; have hb := (b i).isLt; omega
  rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a i).isLt]

private lemma colHigh_colOf (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (a b : Fin (t₁ - 1) → Fin 3) (y : Fin t₂ → ZMod 3) (i : Fin (t₁ - 1)) :
    colHigh t₁ t₂ ht₁ (colOf t₁ t₂ ht₁ a b y) i = b i := by
  ext
  dsimp only [colHigh, colOf]
  rw [Equiv.apply_symm_apply]
  have hlt : (a i).val + 3 * (b i).val < 9 := by have ha := (a i).isLt; have hb := (b i).isLt; omega
  rw [ZMod.val_natCast_of_lt hlt, mul_comm 3, Nat.add_mul_div_right _ _ (by decide : 0 < 3),
    Nat.div_eq_of_lt (a i).isLt, zero_add]

private lemma colY_colOf (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (a b : Fin (t₁ - 1) → Fin 3) (y : Fin t₂ → ZMod 3) (r : Fin t₂) :
    colY t₁ t₂ ht₁ (colOf t₁ t₂ ht₁ a b y) r = y r := by
  dsimp only [colY, colOf]
  rw [Equiv.apply_symm_apply]

private lemma zpSqColEquiv_fst_val_decomp (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (i : Fin (t₁ - 1)) :
    ((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i).val =
      3 * (colHigh t₁ t₂ ht₁ col i).val + (colMod t₁ t₂ ht₁ col i).val :=
  (Nat.div_add_mod _ 3).symm

private def zqVConst (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) : ZpSqWord t₁ t₂ :=
  zpSqOrderPMap 3 t₁ t₂ (by omega) (fun k ↦ if k = ⟨0, by omega⟩ then 1 else 0, 0)

private lemma zqVConst_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    zqVConst t₁ t₂ ht₁ ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) :=
  zpSqOrderPMap_mem 3 t₁ t₂ (by omega) _

private lemma zqVConst_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqVConst t₁ t₂ ht₁ ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) = 1 := by
  rw [zqVConst, zpSqOrderPMap_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ↓reduceIte]
  have hzero : (∑ i : Fin (t₁ - 1),
      (if (⟨i.val + 1, by omega⟩ : Fin t₁) = ⟨0, by omega⟩ then (1 : ZMod 3) else 0) *
        (((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i).val : ZMod 3)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (⟨i.val + 1, by omega⟩ : Fin t₁) ≠ ⟨0, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    simp [hne]
  rw [hzero, add_zero]

private def zqVKern (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  zpSqOrderPMap 3 t₁ t₂ (by omega) (Pi.single ⟨i.val + 1, by omega⟩ 1, 0)

private lemma zqVKern_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) :
    zqVKern t₁ t₂ ht₁ i ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) :=
  zpSqOrderPMap_mem 3 t₁ t₂ (by omega) _

private lemma zqVKern_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqVKern t₁ t₂ ht₁ i ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) := by
  rw [zqVKern, zpSqOrderPMap_apply]
  have h0 : (Pi.single (M := fun _ : Fin t₁ ↦ ZMod 3) ⟨i.val + 1, by omega⟩ 1) ⟨0, by omega⟩ =
      0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin t₁ ↦ ZMod 3) (by intro h; simp [Fin.ext_iff] at h) 1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, h0, zero_add]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul]
    rw [zpSqColEquiv_fst_val_decomp t₁ t₂ ht₁]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
  · intro k _ hk
    have hk' : (⟨k.val + 1, by omega⟩ : Fin t₁) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; apply hk; exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
    have hp := Pi.single_eq_of_ne (M := fun _ : Fin t₁ ↦ ZMod 3) hk' 1
    rw [hp, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def zqVOrd (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (r : Fin t₂) : ZpSqWord t₁ t₂ :=
  zpSqOrderPMap 3 t₁ t₂ (by omega) (0, Pi.single r 1)

private lemma zqVOrd_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (r : Fin t₂) :
    zqVOrd t₁ t₂ ht₁ r ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) :=
  zpSqOrderPMap_mem 3 t₁ t₂ (by omega) _

private lemma zqVOrd_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (r : Fin t₂)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqVOrd t₁ t₂ ht₁ r ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      colY t₁ t₂ ht₁ col r := by
  rw [zqVOrd, zpSqOrderPMap_apply]
  dsimp only [colY]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private def zqXWord (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3) : ZpSqWord t₁ t₂ :=
  Coding.mixedGrayMap 3 0 (zpSqAlpha2 3 t₁ t₂)
    (zpSqComboHom 3 t₁ t₂ (by omega)
      (fun k ↦ if k.val = 0 then (u₀.val : ZMod 9) else ((u' ⟨k.val - 1, by omega⟩).val : ZMod 9),
        0))

private lemma zqXWord_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3) :
    zqXWord t₁ t₂ ht₁ u₀ u' ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) := by
  rw [zqXWord, zpSqLinearGHCode_eq_range]
  exact ⟨_, rfl⟩

private lemma zqXWord_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqXWord t₁ t₂ ht₁ u₀ u' ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      (Nat.choose (u₀.val + ∑ i : Fin (t₁ - 1), (u' i).val * (colMod t₁ t₂ ht₁ col i).val) 3 :
          ZMod 3) +
        (∑ i : Fin (t₁ - 1), ((u' i).val : ZMod 3) * ((colHigh t₁ t₂ ht₁ col i).val : ZMod 3)) +
        (j.val : ZMod 3) *
          ((u₀.val : ZMod 3) +
            ∑ i : Fin (t₁ - 1),
              ((u' i).val : ZMod 3) * ((colMod t₁ t₂ ht₁ col i).val : ZMod 3)) := by
  dsimp only [zqXWord]
  rw [zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr, zpSqComboHom_apply_snd]
  dsimp only
  simp only [↓reduceIte, Pi.zero_apply, liftMulP_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  set Nmod : ℕ := u₀.val + ∑ i : Fin (t₁ - 1), (u' i).val * (colMod t₁ t₂ ht₁ col i).val
  set Nmul : ℕ := ∑ i : Fin (t₁ - 1), (u' i).val * (colHigh t₁ t₂ ht₁ col i).val
  have hsum_cast : (u₀.val : ZMod 9) +
      (∑ i : Fin (t₁ - 1),
        (if (⟨i.val + 1, by omega⟩ : Fin t₁).val = 0 then (u₀.val : ZMod 9)
          else ((u' ⟨(⟨i.val + 1, by omega⟩ : Fin t₁).val - 1, by omega⟩).val : ZMod 9)) *
          (zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i) =
      ((Nmod + 3 * Nmul : ℕ) : ZMod 9) := by
    have hterms : ∀ i : Fin (t₁ - 1),
        (if (⟨i.val + 1, by omega⟩ : Fin t₁).val = 0 then (u₀.val : ZMod 9)
          else ((u' ⟨(⟨i.val + 1, by omega⟩ : Fin t₁).val - 1, by omega⟩).val : ZMod 9)) *
          (zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i =
          (((u' i).val * (colMod t₁ t₂ ht₁ col i).val : ℕ) : ZMod 9) +
            (3 : ZMod 9) * (((u' i).val * (colHigh t₁ t₂ ht₁ col i).val : ℕ) : ZMod 9) := by
      intro i
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Fin.eta]
      conv_lhs =>
        arg 2
        rw [← ZMod.natCast_zmod_val ((zpSqColEquiv 3 t₁ t₂ (by omega) col).1 i),
          zpSqColEquiv_fst_val_decomp t₁ t₂ ht₁ col i]
      push_cast
      ring
    simp_rw [hterms, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [Nmod, Nmul]
    push_cast
    ring
  rw [hsum_cast, Coding.carletGrayMap_apply, Coding.pAryHigh_def, Coding.pAryLow_def]
  have hhigh :
      ((((Nmod + 3 * Nmul : ℕ) : ZMod 9).val / 3 : ℕ) : ZMod 3) =
        (Nat.choose Nmod 3 : ZMod 3) + (Nmul : ZMod 3) := by
    rw [ZMod.val_natCast, natCast_mod_nine_div_three,
      Nat.add_mul_div_left Nmod Nmul (by decide : 0 < 3), Nat.cast_add,
      natCast_div_three_eq_choose]
  have hlow :
      ((((Nmod + 3 * Nmul : ℕ) : ZMod 9).val % 3 : ℕ) : ZMod 3) = (Nmod : ZMod 3) := by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul, add_zero]
  rw [hhigh, hlow]
  dsimp only [Nmod, Nmul]
  push_cast
  ring

private def zqVRow₀ (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) : ZpSqWord t₁ t₂ :=
  zqXWord t₁ t₂ ht₁ 1 0

private lemma zqVRow₀_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    zqVRow₀ t₁ t₂ ht₁ ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) :=
  zqXWord_mem t₁ t₂ ht₁ 1 0

private lemma zqVRow₀_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqVRow₀ t₁ t₂ ht₁ ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      (j.val : ZMod 3) := by
  rw [zqVRow₀, zqXWord_eval]
  simp [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]

private def zqVRow' (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  zqXWord t₁ t₂ ht₁ 0 (Pi.single i 1)

private lemma zqVRow'_mem (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) :
    zqVRow' t₁ t₂ ht₁ i ∈ zpSqLinearGHCode 3 t₁ t₂ (by omega) :=
  zqXWord_mem t₁ t₂ ht₁ 0 (Pi.single i 1)

private lemma zqVRow'_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqVRow' t₁ t₂ ht₁ i ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colHigh t₁ t₂ ht₁ col i).val : ZMod 3) +
        (j.val : ZMod 3) * ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) := by
  rw [zqVRow', zqXWord_eval]
  have h0 : (∑ k : Fin (t₁ - 1), (Pi.single (M := fun _ : Fin (t₁ - 1) ↦ Fin 3) i 1 k).val *
      (colMod t₁ t₂ ht₁ col k).val) = (colMod t₁ t₂ ht₁ col i).val := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 : (∑ k : Fin (t₁ - 1),
      ((Pi.single (M := fun _ : Fin (t₁ - 1) ↦ Fin 3) i 1 k).val : ZMod 3) *
      ((colHigh t₁ t₂ ht₁ col k).val : ZMod 3)) = ((colHigh t₁ t₂ ht₁ col i).val : ZMod 3) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ k : Fin (t₁ - 1),
      ((Pi.single (M := fun _ : Fin (t₁ - 1) ↦ Fin 3) i 1 k).val : ZMod 3) *
      ((colMod t₁ t₂ ht₁ col k).val : ZMod 3)) = ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hch : Nat.choose (colMod t₁ t₂ ht₁ col i).val 3 = 0 :=
    Nat.choose_eq_zero_of_lt (colMod t₁ t₂ ht₁ col i).isLt
  rw [Fin.val_zero, zero_add, h0, hch, h1, h2]
  simp only [Nat.cast_zero, zero_add]

private def zqPureCarryVec (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3) : ZpSqWord t₁ t₂ :=
  zqXWord t₁ t₂ ht₁ u₀ u' - (u₀.val : ZMod 3) • zqVRow₀ t₁ t₂ ht₁ -
    ∑ i : Fin (t₁ - 1), ((u' i).val : ZMod 3) • zqVRow' t₁ t₂ ht₁ i

private lemma zqPureCarryVec_mem_span (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3) :
    zqPureCarryVec t₁ t₂ ht₁ u₀ u' ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
  refine Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.subset_span (zqXWord_mem t₁ t₂ ht₁ u₀ u'))
      (Submodule.smul_mem _ _ (Submodule.subset_span (zqVRow₀_mem t₁ t₂ ht₁))))
    (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (zqVRow'_mem t₁ t₂ ht₁ i)))

private lemma zqPureCarryVec_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3)
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqPureCarryVec t₁ t₂ ht₁ u₀ u' ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      (Nat.choose (u₀.val + ∑ i : Fin (t₁ - 1), (u' i).val * (colMod t₁ t₂ ht₁ col i).val) 3 :
        ZMod 3) := by
  simp only [zqPureCarryVec, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    zqXWord_eval, zqVRow₀_eval, zqVRow'_eval, mul_add, Finset.sum_add_distrib]
  have hj : (∑ x : Fin (t₁ - 1), ((u' x).val : ZMod 3) *
      ((j.val : ZMod 3) * ((colMod t₁ t₂ ht₁ col x).val : ZMod 3))) =
      (j.val : ZMod 3) * ∑ i : Fin (t₁ - 1),
        ((u' i).val : ZMod 3) * ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hj]
  ring

private def zqBasisSq (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  fun s ↦
    let col := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂) s).1
    ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) ^ 2

private lemma zqBasisSq_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqBasisSq t₁ t₂ ht₁ i ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col i).val : ZMod 3) ^ 2 := by
  dsimp only [zqBasisSq]
  rw [Equiv.apply_symm_apply]

private lemma zqBasisSq_mem_span (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (i : Fin (t₁ - 1)) :
    zqBasisSq t₁ t₂ ht₁ i ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
  have heq : zqPureCarryVec t₁ t₂ ht₁ 2 (Pi.single i 1) = zqBasisSq t₁ t₂ ht₁ i := by
    ext s
    obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm.surjective s
    rw [zqPureCarryVec_eval, zqBasisSq_eval]
    have hsum : (∑ k : Fin (t₁ - 1), (Pi.single (M := fun _ : Fin (t₁ - 1) ↦ Fin 3) i 1 k).val *
        (colMod t₁ t₂ ht₁ col k).val) = (colMod t₁ t₂ ht₁ col i).val := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have hpt : ∀ x : Fin 3, (Nat.choose (2 + x.val) 3 : ZMod 3) = (x.val : ZMod 3) ^ 2 := by
      decide
    exact hpt _
  rw [← heq]
  exact zqPureCarryVec_mem_span t₁ t₂ ht₁ 2 (Pi.single i 1)

private def zqBasisPair1 (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (p : FinPairs (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  fun s ↦
    let col := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂) s).1
    ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) *
      ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3)

private def zqBasisPair2 (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (p : FinPairs (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  fun s ↦
    let col := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂) s).1
    ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) ^ 2 *
      ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3)

private def zqBasisPair3 (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (p : FinPairs (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  fun s ↦
    let col := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂) s).1
    ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) *
      ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3) ^ 2

private def zqBasisTriple (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (q : FinTriples (t₁ - 1)) : ZpSqWord t₁ t₂ :=
  fun s ↦
    let col := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂) s).1
    ((colMod t₁ t₂ ht₁ col q.1.1).val : ZMod 3) *
      ((colMod t₁ t₂ ht₁ col q.1.2.1).val : ZMod 3) *
      ((colMod t₁ t₂ ht₁ col q.1.2.2).val : ZMod 3)

private lemma zqBasisPair1_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (p : FinPairs (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqBasisPair1 t₁ t₂ ht₁ p ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) *
        ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3) := by
  dsimp only [zqBasisPair1]; rw [Equiv.apply_symm_apply]

private lemma zqBasisPair2_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (p : FinPairs (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqBasisPair2 t₁ t₂ ht₁ p ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) ^ 2 *
        ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3) := by
  dsimp only [zqBasisPair2]; rw [Equiv.apply_symm_apply]

private lemma zqBasisPair3_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (p : FinPairs (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqBasisPair3 t₁ t₂ ht₁ p ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col p.1.1).val : ZMod 3) *
        ((colMod t₁ t₂ ht₁ col p.1.2).val : ZMod 3) ^ 2 := by
  dsimp only [zqBasisPair3]; rw [Equiv.apply_symm_apply]

private lemma zqBasisTriple_eval (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (q : FinTriples (t₁ - 1))
    (col : Fin (zpSqAlpha2 3 t₁ t₂)) (j : Fin 3) :
    zqBasisTriple t₁ t₂ ht₁ q ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) =
      ((colMod t₁ t₂ ht₁ col q.1.1).val : ZMod 3) *
        ((colMod t₁ t₂ ht₁ col q.1.2.1).val : ZMod 3) *
        ((colMod t₁ t₂ ht₁ col q.1.2.2).val : ZMod 3) := by
  dsimp only [zqBasisTriple]; rw [Equiv.apply_symm_apply]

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

private lemma zqPureCarryVec_zero_eq (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u' : Fin (t₁ - 1) → Fin 3) :
    zqPureCarryVec t₁ t₂ ht₁ 0 u' =
      (∑ i : Fin (t₁ - 1),
        singleCoeff (u' i) • ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ i + zqVKern t₁ t₂ ht₁ i)) +
        (∑ p : FinPairs (t₁ - 1),
          (pairCoeff1 (u' p.1.1) (u' p.1.2) • zqBasisPair1 t₁ t₂ ht₁ p +
          pairCoeff2 (u' p.1.1) (u' p.1.2) • zqBasisPair2 t₁ t₂ ht₁ p +
          pairCoeff3 (u' p.1.1) (u' p.1.2) • zqBasisPair3 t₁ t₂ ht₁ p)) +
        (∑ q : FinTriples (t₁ - 1),
          tripleCoeff (u' q.1.1) (u' q.1.2.1) (u' q.1.2.2) • zqBasisTriple t₁ t₂ ht₁ q) := by
  ext s
  obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm.surjective s
  rw [zqPureCarryVec_eval, Fin.val_zero, zero_add]
  rw [choose_sum_three_zmod3 (t₁ - 1) (fun i ↦ (u' i).val * (colMod t₁ t₂ ht₁ col i).val)]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zqBasisSq_eval,
    zqVKern_eval, zqBasisPair1_eval, zqBasisPair2_eval, zqBasisPair3_eval, zqBasisTriple_eval]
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
private lemma pairCoeff1_11 : pairCoeff1 1 1 = 2 := by decide
private lemma pairCoeff2_11 : pairCoeff2 1 1 = 2 := by decide
private lemma pairCoeff3_11 : pairCoeff3 1 1 = 2 := by decide
private lemma pairCoeff1_21 : pairCoeff1 2 1 = 1 := by decide
private lemma pairCoeff2_21 : pairCoeff2 2 1 = 2 := by decide
private lemma pairCoeff3_21 : pairCoeff3 2 1 = 1 := by decide
private lemma pairCoeff1_12 : pairCoeff1 1 2 = 1 := by decide
private lemma pairCoeff2_12 : pairCoeff2 1 2 = 1 := by decide
private lemma pairCoeff3_12 : pairCoeff3 1 2 = 2 := by decide

private lemma pair_combo_mem_span (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (p : FinPairs (t₁ - 1)) (a b : Fin 3) :
    pairCoeff1 a b • zqBasisPair1 t₁ t₂ ht₁ p +
      pairCoeff2 a b • zqBasisPair2 t₁ t₂ ht₁ p +
      pairCoeff3 a b • zqBasisPair3 t₁ t₂ ht₁ p ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
  let u' : Fin (t₁ - 1) → Fin 3 := fun k ↦ if k = p.1.1 then a else if k = p.1.2 then b else 0
  have hp_ne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
  have ha_eq : u' p.1.1 = a := by simp [u']
  have hb_eq : u' p.1.2 = b := by simp [u', hp_ne.symm]
  have hsingle :
      (∑ i : Fin (t₁ - 1),
        singleCoeff (u' i) • ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ i + zqVKern t₁ t₂ ht₁ i)) =
        singleCoeff a • ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ p.1.1 + zqVKern t₁ t₂ ht₁ p.1.1) +
          singleCoeff b •
            ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ p.1.2 + zqVKern t₁ t₂ ht₁ p.1.2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1)]
    have hmem2 : p.1.2 ∈ Finset.univ.erase p.1.1 :=
      Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest :
        (∑ i ∈ (Finset.univ.erase p.1.1).erase p.1.2,
          singleCoeff (u' i) •
            ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ i + zqVKern t₁ t₂ ht₁ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 : i ≠ p.1.2 := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [u', hi1, hi2, singleCoeff_zero]
    rw [ha_eq, hb_eq, hrest, add_zero]
  have hpair :
      (∑ p' : FinPairs (t₁ - 1),
        (pairCoeff1 (u' p'.1.1) (u' p'.1.2) • zqBasisPair1 t₁ t₂ ht₁ p' +
        pairCoeff2 (u' p'.1.1) (u' p'.1.2) • zqBasisPair2 t₁ t₂ ht₁ p' +
        pairCoeff3 (u' p'.1.1) (u' p'.1.2) • zqBasisPair3 t₁ t₂ ht₁ p')) =
        pairCoeff1 a b • zqBasisPair1 t₁ t₂ ht₁ p +
          pairCoeff2 a b • zqBasisPair2 t₁ t₂ ht₁ p +
          pairCoeff3 a b • zqBasisPair3 t₁ t₂ ht₁ p := by
    rw [Finset.sum_eq_single p]
    · rw [ha_eq, hb_eq]
    · intro p' _ hp'
      have hne' : p'.1.1 ≠ p'.1.2 := Fin.ne_of_lt p'.2
      by_cases h1 : p'.1.1 = p.1.1
      · have h2 : p'.1.2 ≠ p.1.2 := fun h2' ↦ hp' (Subtype.ext (Prod.ext h1 h2'))
        have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ hne' (h1.trans h21'.symm)
        simp [u', h1, h2, h21, pairCoeff1, pairCoeff2, pairCoeff3]
      · by_cases h12 : p'.1.1 = p.1.2
        · have h22 : p'.1.2 ≠ p.1.2 := fun h22' ↦ hne' (h12.trans h22'.symm)
          have h21 : p'.1.2 ≠ p.1.1 := fun h21' ↦ by
            have hp'_lt := p'.2; rw [h12, h21'] at hp'_lt; exact absurd hp'_lt (not_lt_of_gt p.2)
          simp [u', hp_ne.symm, h12, h22, h21, pairCoeff1, pairCoeff2, pairCoeff3]
        · simp [u', h1, h12, pairCoeff1, pairCoeff2, pairCoeff3]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have htriple :
      (∑ q : FinTriples (t₁ - 1),
        tripleCoeff (u' q.1.1) (u' q.1.2.1) (u' q.1.2.2) • zqBasisTriple t₁ t₂ ht₁ q) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq12 : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
    have hq23 : q.1.2.1 ≠ q.1.2.2 := Fin.ne_of_lt q.2.2
    have hq13 : q.1.1 ≠ q.1.2.2 := Fin.ne_of_lt (lt_trans q.2.1 q.2.2)
    have hzero_prod : u' q.1.1 = 0 ∨ u' q.1.2.1 = 0 ∨ u' q.1.2.2 = 0 := by
      by_contra h
      push Not at h
      have hmem (x : Fin (t₁ - 1)) (hx : u' x ≠ 0) : x = p.1.1 ∨ x = p.1.2 := by
        dsimp only [u'] at hx
        split_ifs at hx with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd rfl hx
      rcases hmem q.1.1 h.1 with h1 | h1 <;> rcases hmem q.1.2.1 h.2.1 with h2 | h2 <;>
        rcases hmem q.1.2.2 h.2.2 with h3 | h3
      all_goals try exact absurd (h1.trans h2.symm) hq12
      all_goals try exact absurd (h2.trans h3.symm) hq23
      all_goals exact absurd (h1.trans h3.symm) hq13
    rcases hzero_prod with h01 | h01 | h01 <;> simp [tripleCoeff, h01]
  have heq :
      zqPureCarryVec t₁ t₂ ht₁ 0 u' -
        (singleCoeff a • ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ p.1.1 + zqVKern t₁ t₂ ht₁ p.1.1) +
          singleCoeff b •
            ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ p.1.2 + zqVKern t₁ t₂ ht₁ p.1.2)) =
        pairCoeff1 a b • zqBasisPair1 t₁ t₂ ht₁ p +
          pairCoeff2 a b • zqBasisPair2 t₁ t₂ ht₁ p +
          pairCoeff3 a b • zqBasisPair3 t₁ t₂ ht₁ p := by
    rw [zqPureCarryVec_zero_eq, hsingle, hpair, htriple, add_zero]
    abel
  rw [← heq]
  refine Submodule.sub_mem _ (zqPureCarryVec_mem_span t₁ t₂ ht₁ 0 u') ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (zqBasisSq_mem_span t₁ t₂ ht₁ p.1.1))
      (Submodule.subset_span (zqVKern_mem t₁ t₂ ht₁ p.1.1))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (zqBasisSq_mem_span t₁ t₂ ht₁ p.1.2))
      (Submodule.subset_span (zqVKern_mem t₁ t₂ ht₁ p.1.2))))

private lemma zqBasisPair_mem_span (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (p : FinPairs (t₁ - 1)) :
    zqBasisPair1 t₁ t₂ ht₁ p ∈ Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) ∧
      zqBasisPair2 t₁ t₂ ht₁ p ∈ Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) ∧
      zqBasisPair3 t₁ t₂ ht₁ p ∈ Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
  have w11 := pair_combo_mem_span t₁ t₂ ht₁ p 1 1
  have w21 := pair_combo_mem_span t₁ t₂ ht₁ p 2 1
  have w12 := pair_combo_mem_span t₁ t₂ ht₁ p 1 2
  have hw2 : zqBasisPair2 t₁ t₂ ht₁ p ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
    have heq :
        zqBasisPair2 t₁ t₂ ht₁ p =
          (pairCoeff1 1 1 • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 1 1 • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 1 1 • zqBasisPair3 t₁ t₂ ht₁ p) +
          (pairCoeff1 2 1 • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 2 1 • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 2 1 • zqBasisPair3 t₁ t₂ ht₁ p) := by
      rw [pairCoeff1_11, pairCoeff2_11, pairCoeff3_11,
        pairCoeff1_21, pairCoeff2_21, pairCoeff3_21]
      ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc zqBasisPair2 t₁ t₂ ht₁ p idx
          = (3 : ZMod 3) * (zqBasisPair1 t₁ t₂ ht₁ p idx + zqBasisPair3 t₁ t₂ ht₁ p idx) +
              (3 : ZMod 3) * zqBasisPair2 t₁ t₂ ht₁ p idx + zqBasisPair2 t₁ t₂ ht₁ p idx := by
              rw [h3]; ring
        _ = _ := by ring
    rw [heq]
    exact Submodule.add_mem _ w11 w21
  have hw3 : zqBasisPair3 t₁ t₂ ht₁ p ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
    have heq :
        zqBasisPair3 t₁ t₂ ht₁ p =
          (pairCoeff1 1 1 • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 1 1 • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 1 1 • zqBasisPair3 t₁ t₂ ht₁ p) +
          (pairCoeff1 1 2 • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 1 2 • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 1 2 • zqBasisPair3 t₁ t₂ ht₁ p) := by
      rw [pairCoeff1_11, pairCoeff2_11, pairCoeff3_11,
        pairCoeff1_12, pairCoeff2_12, pairCoeff3_12]
      ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc zqBasisPair3 t₁ t₂ ht₁ p idx
          = (3 : ZMod 3) * (zqBasisPair1 t₁ t₂ ht₁ p idx + zqBasisPair2 t₁ t₂ ht₁ p idx +
              zqBasisPair3 t₁ t₂ ht₁ p idx) + zqBasisPair3 t₁ t₂ ht₁ p idx := by rw [h3]; ring
        _ = _ := by ring
    rw [heq]
    exact Submodule.add_mem _ w11 w12
  have hw1 : zqBasisPair1 t₁ t₂ ht₁ p ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
    have heq :
        zqBasisPair1 t₁ t₂ ht₁ p =
          (pairCoeff1 1 2 • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 1 2 • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 1 2 • zqBasisPair3 t₁ t₂ ht₁ p) -
            zqBasisPair2 t₁ t₂ ht₁ p - (2 : ZMod 3) • zqBasisPair3 t₁ t₂ ht₁ p := by
      rw [pairCoeff1_12, pairCoeff2_12, pairCoeff3_12]
      ext idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ w12 hw2) (Submodule.smul_mem _ _ hw3)
  exact ⟨hw1, hw2, hw3⟩

private lemma zqBasisTriple_mem_span (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) (q : FinTriples (t₁ - 1)) :
    zqBasisTriple t₁ t₂ ht₁ q ∈
      Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) := by
  let u' : Fin (t₁ - 1) → Fin 3 := fun k ↦
    if k = q.1.1 ∨ k = q.1.2.1 ∨ k = q.1.2.2 then 1 else 0
  have heq :
      zqPureCarryVec t₁ t₂ ht₁ 0 u' -
          (∑ p : FinPairs (t₁ - 1),
            (pairCoeff1 (u' p.1.1) (u' p.1.2) • zqBasisPair1 t₁ t₂ ht₁ p +
            pairCoeff2 (u' p.1.1) (u' p.1.2) • zqBasisPair2 t₁ t₂ ht₁ p +
            pairCoeff3 (u' p.1.1) (u' p.1.2) • zqBasisPair3 t₁ t₂ ht₁ p)) =
        zqBasisTriple t₁ t₂ ht₁ q := by
    have hsingle :
        (∑ i : Fin (t₁ - 1),
          singleCoeff (u' i) • ((2 : ZMod 3) • zqBasisSq t₁ t₂ ht₁ i + zqVKern t₁ t₂ ht₁ i)) =
          0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : singleCoeff 1 = 0 := by decide
      dsimp only [u']
      split_ifs <;> simp [singleCoeff_zero, h1]
    have htriple :
        (∑ q' : FinTriples (t₁ - 1),
          tripleCoeff (u' q'.1.1) (u' q'.1.2.1) (u' q'.1.2.2) • zqBasisTriple t₁ t₂ ht₁ q') =
          zqBasisTriple t₁ t₂ ht₁ q := by
      rw [Finset.sum_eq_single q]
      · simp [u', tripleCoeff]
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
          rcases hnot with hn | hn | hn <;> simp [u', tripleCoeff, hn]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [zqPureCarryVec_zero_eq, hsingle, htriple]
    abel
  rw [← heq]
  refine Submodule.sub_mem _ (zqPureCarryVec_mem_span t₁ t₂ ht₁ 0 u') ?_
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  obtain ⟨hp1, hp2, hp3⟩ := zqBasisPair_mem_span t₁ t₂ ht₁ p
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hp1) (Submodule.smul_mem _ _ hp2))
    (Submodule.smul_mem _ _ hp3)

private lemma zqPureCarryVec_mem_basisSpan (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (u₀ : Fin 3) (u' : Fin (t₁ - 1) → Fin 3)
    {S : Submodule (ZMod 3) (ZpSqWord t₁ t₂)}
    (hKern : ∀ i, zqVKern t₁ t₂ ht₁ i ∈ S)
    (hSq : ∀ i, zqBasisSq t₁ t₂ ht₁ i ∈ S)
    (hP1 : ∀ p, zqBasisPair1 t₁ t₂ ht₁ p ∈ S)
    (hP2 : ∀ p, zqBasisPair2 t₁ t₂ ht₁ p ∈ S)
    (hP3 : ∀ p, zqBasisPair3 t₁ t₂ ht₁ p ∈ S)
    (hT : ∀ q, zqBasisTriple t₁ t₂ ht₁ q ∈ S) :
    zqPureCarryVec t₁ t₂ ht₁ u₀ u' ∈ S := by
  have heq : zqPureCarryVec t₁ t₂ ht₁ u₀ u' =
      (∑ i : Fin (t₁ - 1),
        ((Nat.choose u₀.val 2 : ZMod 3) * ((u' i).val : ZMod 3)) • zqVKern t₁ t₂ ht₁ i) +
      (u₀.val : ZMod 3) • (
        (∑ i : Fin (t₁ - 1),
          (((2 : ZMod 3) * ((u' i).val : ZMod 3) ^ 2) • zqBasisSq t₁ t₂ ht₁ i +
            ((u' i).val : ZMod 3) • zqVKern t₁ t₂ ht₁ i)) +
        ∑ p : FinPairs (t₁ - 1),
          (((u' p.1.1).val : ZMod 3) * ((u' p.1.2).val : ZMod 3)) •
            zqBasisPair1 t₁ t₂ ht₁ p) +
      zqPureCarryVec t₁ t₂ ht₁ 0 u' := by
    ext s
    obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm.surjective s
    rw [zqPureCarryVec_eval, natCast_choose_add_three_zmod3]
    have hch0 : (Nat.choose u₀.val 3 : ZMod 3) = 0 := by fin_cases u₀ <;> decide
    rw [hch0, zero_add]
    have h0' :
        (Nat.choose (∑ i : Fin (t₁ - 1), (u' i).val * (colMod t₁ t₂ ht₁ col i).val) 3 :
          ZMod 3) =
          zqPureCarryVec t₁ t₂ ht₁ 0 u' ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j)) := by
      rw [zqPureCarryVec_eval, Fin.val_zero, zero_add]
    rw [h0']
    rw [choose_sum_two_zmod3 (t₁ - 1) (fun i ↦ (u' i).val * (colMod t₁ t₂ ht₁ col i).val)]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, zqVKern_eval,
      zqBasisSq_eval, zqBasisPair1_eval, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · congr 2
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [choose_mul_two_zmod3]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [heq]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hKern i))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
        (Submodule.smul_mem _ _ (hSq i)) (Submodule.smul_mem _ _ (hKern i)))
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hP1 p))))) ?_
  rw [zqPureCarryVec_zero_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hSq i)) (hKern i)))
    (Submodule.sum_mem _ fun p _ ↦ Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hP1 p)) (Submodule.smul_mem _ _ (hP2 p)))
      (Submodule.smul_mem _ _ (hP3 p))))
    (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hT q))

private abbrev ZpSqBasisIdx (t₁ t₂ : ℕ) : Type :=
  Unit ⊕ Fin (t₁ - 1) ⊕ Fin t₂ ⊕ Unit ⊕ Fin (t₁ - 1) ⊕ Fin (t₁ - 1) ⊕
    (FinPairs (t₁ - 1) ⊕ FinPairs (t₁ - 1) ⊕ FinPairs (t₁ - 1)) ⊕
    FinTriples (t₁ - 1)

private def zqBasisVec (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) : ZpSqBasisIdx t₁ t₂ → ZpSqWord t₁ t₂
  | Sum.inl () => zqVConst t₁ t₂ ht₁
  | Sum.inr (Sum.inl i) => zqVKern t₁ t₂ ht₁ i
  | Sum.inr (Sum.inr (Sum.inl r)) => zqVOrd t₁ t₂ ht₁ r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => zqVRow₀ t₁ t₂ ht₁
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => zqVRow' t₁ t₂ ht₁ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => zqBasisSq t₁ t₂ ht₁ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))))) =>
      zqBasisPair1 t₁ t₂ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))))))) =>
      zqBasisPair2 t₁ t₂ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))))))) =>
      zqBasisPair3 t₁ t₂ ht₁ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))) =>
      zqBasisTriple t₁ t₂ ht₁ q

private lemma span_zpSqLinearGHCode_ternary (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    Submodule.span (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) =
      Submodule.span (ZMod 3) (Set.range (zqBasisVec t₁ t₂ ht₁)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro w hw
    rw [zpSqLinearGHCode_eq_range, Set.mem_range] at hw
    rcases hw with ⟨⟨c, d⟩, rfl⟩
    dsimp only [Function.comp_apply]
    let u₀ : Fin 3 := ⟨(c ⟨0, by omega⟩).val % 3, Nat.mod_lt _ (by decide)⟩
    let u' : Fin (t₁ - 1) → Fin 3 := fun i ↦
      ⟨(c ⟨i.val + 1, by omega⟩).val % 3, Nat.mod_lt _ (by decide)⟩
    let k : Fin t₁ → ZMod 3 := fun idx ↦ ((c idx).val / 3 : ℕ)
    let uCast : Fin t₁ → ZMod 9 := fun idx ↦
      if idx.val = 0 then (u₀.val : ZMod 9) else ((u' ⟨idx.val - 1, by omega⟩).val : ZMod 9)
    have hsplit : (c, d) = (fun idx ↦ liftMulP 3 (k idx), d) + (uCast, 0) := by
      ext idx
      · simp only [Prod.fst_add, Pi.add_apply]
        have hlt : (c idx).val / 3 < 3 := by have := ZMod.val_lt (c idx); omega
        have hdiv : (c idx).val = 3 * ((c idx).val / 3) + (c idx).val % 3 :=
          (Nat.div_add_mod (c idx).val 3).symm
        have hk_val : (k idx).val = (c idx).val / 3 := by
          simp only [k]; exact ZMod.val_natCast_of_lt hlt
        have hu_eq : uCast idx = (((c idx).val % 3 : ℕ) : ZMod 9) := by
          by_cases h0 : idx.val = 0
          · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [hidx]; simp [uCast, u₀]
          · simp only [uCast, h0, ↓reduceIte, u']
            have hi : (⟨idx.val - 1 + 1, by omega⟩ : Fin t₁) = idx :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
            rw [hi]
        calc c idx = ((c idx).val : ZMod 9) := (ZMod.natCast_zmod_val (c idx)).symm
          _ = ((3 * ((c idx).val / 3) + (c idx).val % 3 : ℕ) : ZMod 9) := by rw [← hdiv]
          _ = (((c idx).val / 3 : ℕ) : ZMod 9) * (3 : ZMod 9) +
                (((c idx).val % 3 : ℕ) : ZMod 9) := by push_cast; ring
          _ = liftMulP 3 (k idx) + uCast idx := by
                rw [liftMulP_apply, hk_val, hu_eq]; push_cast; ring
      · simp
    have hadd :
        Coding.mixedGrayMap 3 0 (zpSqAlpha2 3 t₁ t₂) (zpSqComboHom 3 t₁ t₂ (by omega) (c, d)) =
          zpSqOrderPMap 3 t₁ t₂ (by omega) (k, d) + zqXWord t₁ t₂ ht₁ u₀ u' := by
      rw [hsplit, map_add,
        mixedGrayMap_add_of_snd_mod_zero (zpSqComboHom_orderP_snd_mod 3 t₁ t₂ (by omega) (k, d)),
        ← zpSqOrderPMap_eq_mixedGrayMap, zqXWord]
    have hkern_eq :
        zpSqOrderPMap 3 t₁ t₂ (by omega) (k, d) =
          k ⟨0, by omega⟩ • zqVConst t₁ t₂ ht₁ +
            (∑ i : Fin (t₁ - 1), k ⟨i.val + 1, by omega⟩ • zqVKern t₁ t₂ ht₁ i) +
            (∑ r : Fin t₂, d r • zqVOrd t₁ t₂ ht₁ r) := by
      have hkd :
          (k, d) = k ⟨0, by omega⟩ • (fun j ↦ if j = ⟨0, by omega⟩ then 1 else 0, 0) +
            (∑ i : Fin (t₁ - 1),
              k ⟨i.val + 1, by omega⟩ • (Pi.single ⟨i.val + 1, by omega⟩ 1, 0)) +
            (∑ r : Fin t₂, d r • (0, Pi.single r 1)) := by
        ext idx
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
          by_cases h0 : idx.val = 0
          · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [hidx]
            simp only [↓reduceIte, mul_one]
            have hzs : (∑ i : Fin (t₁ - 1), k ⟨i.val + 1, by omega⟩ *
                (Pi.single (M := fun _ : Fin t₁ ↦ ZMod 3) ⟨i.val + 1, by omega⟩ 1)
                  ⟨0, by omega⟩) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hne : (⟨i.val + 1, by omega⟩ : Fin t₁) ≠ ⟨0, by omega⟩ := by
                intro h; simp [Fin.ext_iff] at h
              have hp := Pi.single_eq_of_ne (M := fun _ : Fin t₁ ↦ ZMod 3) hne.symm (1 : ZMod 3)
              rw [hp, mul_zero]
            rw [hzs, add_zero]
          · have hne0 : idx ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
            simp only [hne0, ↓reduceIte, mul_zero, zero_add]
            let i₀ : Fin (t₁ - 1) := ⟨idx.val - 1, by omega⟩
            rw [Finset.sum_eq_single i₀]
            · have hi₀ : (⟨i₀.val + 1, by omega⟩ : Fin t₁) = idx := Fin.ext (by simp [i₀]; omega)
              rw [hi₀, Pi.single_eq_same, mul_one]
            · intro i _ hi
              have hne : idx ≠ ⟨i.val + 1, by omega⟩ := by
                intro h; apply hi; exact Fin.ext (by simp [i₀, Fin.ext_iff] at h ⊢; omega)
              have hp := Pi.single_eq_of_ne (M := fun _ : Fin t₁ ↦ ZMod 3) hne (1 : ZMod 3)
              rw [hp, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
            zero_add]
          rw [Finset.sum_eq_single idx]
          · simp
          · intro r _ hr; rw [Pi.single_eq_of_ne hr.symm, mul_zero]
          · intro hidx; exact absurd (Finset.mem_univ idx) hidx
      conv_lhs => rw [hkd]
      rw [map_add, map_add, map_smul, map_sum, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]; rfl
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul]; rfl
    have hxword_eq :
        zqXWord t₁ t₂ ht₁ u₀ u' =
          zqPureCarryVec t₁ t₂ ht₁ u₀ u' + (u₀.val : ZMod 3) • zqVRow₀ t₁ t₂ ht₁ +
            ∑ i : Fin (t₁ - 1), ((u' i).val : ZMod 3) • zqVRow' t₁ t₂ ht₁ i := by
      simp only [zqPureCarryVec]
      abel
    rw [SetLike.mem_coe, hadd, hkern_eq, hxword_eq]
    refine Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (), rfl⟩))
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)))
        (Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl r)), rfl⟩)))
      (Submodule.add_mem _
        (Submodule.add_mem _
          (zqPureCarryVec_mem_basisSpan t₁ t₂ ht₁ u₀ u'
            (fun i ↦ Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
            (fun i ↦ Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))), rfl⟩)
            (fun p ↦ Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))))),
                rfl⟩)
            (fun p ↦ Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
                (Sum.inl (Sum.inr (Sum.inl p)))))))), rfl⟩)
            (fun p ↦ Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
                (Sum.inl (Sum.inr (Sum.inr p)))))))), rfl⟩)
            (fun q ↦ Submodule.subset_span
              ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))), rfl⟩))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))), rfl⟩)))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), rfl⟩)))
  · rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    rcases idx with ⟨⟩ | i | r | ⟨⟩ | i | i | ((p | p | p) | q)
    · exact Submodule.subset_span (zqVConst_mem t₁ t₂ ht₁)
    · exact Submodule.subset_span (zqVKern_mem t₁ t₂ ht₁ i)
    · exact Submodule.subset_span (zqVOrd_mem t₁ t₂ ht₁ r)
    · exact Submodule.subset_span (zqVRow₀_mem t₁ t₂ ht₁)
    · exact Submodule.subset_span (zqVRow'_mem t₁ t₂ ht₁ i)
    · exact zqBasisSq_mem_span t₁ t₂ ht₁ i
    · exact (zqBasisPair_mem_span t₁ t₂ ht₁ p).1
    · exact (zqBasisPair_mem_span t₁ t₂ ht₁ p).2.1
    · exact (zqBasisPair_mem_span t₁ t₂ ht₁ p).2.2
    · exact zqBasisTriple_mem_span t₁ t₂ ht₁ q

private def zqPolyEval (m : ℕ) (c₁ α : Fin m → ZMod 3)
    (β₁ β₂ β₃ : FinPairs m → ZMod 3) (γ : FinTriples m → ZMod 3)
    (a : Fin m → ZMod 3) : ZMod 3 :=
  (∑ i : Fin m, c₁ i * a i) +
    (∑ i : Fin m, α i * (a i) ^ 2) +
    (∑ p : FinPairs m,
      (β₁ p * (a p.1.1 * a p.1.2) +
      β₂ p * ((a p.1.1) ^ 2 * a p.1.2) +
      β₃ p * (a p.1.1 * (a p.1.2) ^ 2))) +
    (∑ q : FinTriples m, γ q * (a q.1.1 * a q.1.2.1 * a q.1.2.2))

private lemma coeffs_zero_of_zqPolyEval_eq_zero {m : ℕ}
    (c₁ α : Fin m → ZMod 3) (β₁ β₂ β₃ : FinPairs m → ZMod 3)
    (γ : FinTriples m → ZMod 3)
    (hpoly : ∀ a : Fin m → ZMod 3, zqPolyEval m c₁ α β₁ β₂ β₃ γ a = 0) :
    c₁ = 0 ∧ α = 0 ∧ β₁ = 0 ∧ β₂ = 0 ∧ β₃ = 0 ∧ γ = 0 := by
  have hsingle_eval : ∀ (i : Fin m) (x : ZMod 3), c₁ i * x + α i * x ^ 2 = 0 := by
    intro i x
    let a : Fin m → ZMod 3 := Pi.single i x
    have ha := hpoly a
    have h1 : (∑ k : Fin m, c₁ k * a k) = c₁ i * x := by
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro k _ hk; simp [a, Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ k : Fin m, α k * (a k) ^ 2) = α i * x ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro k _ hk; simp [a, Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h3 : (∑ p : FinPairs m,
        (β₁ p * (a p.1.1 * a p.1.2) +
        β₂ p * ((a p.1.1) ^ 2 * a p.1.2) +
        β₃ p * (a p.1.1 * (a p.1.2) ^ 2))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
      by_cases h11 : p.1.1 = i
      · have h12 : p.1.2 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [a, h11, Pi.single_eq_of_ne h12]
      · simp [a, Pi.single_eq_of_ne h11]
    have h4 : (∑ q : FinTriples m, γ q * (a q.1.1 * a q.1.2.1 * a q.1.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      by_cases h11 : q.1.1 = i
      · have h12 : q.1.2.1 ≠ i := fun h ↦ hne (h11.trans h.symm)
        simp [a, h11, Pi.single_eq_of_ne h12]
      · simp [a, Pi.single_eq_of_ne h11]
    simp only [zqPolyEval] at ha
    rw [h1, h2, h3, h4, add_zero, add_zero] at ha
    exact ha
  have hsingle_sys : ∀ u v : ZMod 3, u + v = 0 → u * 2 + v = 0 → u = 0 ∧ v = 0 := by decide
  have hc₁ : c₁ = 0 := by
    ext i
    have e1 := hsingle_eval i 1
    have e2 := hsingle_eval i 2
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    simp only [mul_one, one_pow, h2] at e1 e2
    exact (hsingle_sys (c₁ i) (α i) e1 e2).1
  have hα : α = 0 := by
    ext i
    have e1 := hsingle_eval i 1
    have e2 := hsingle_eval i 2
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    simp only [mul_one, one_pow, h2] at e1 e2
    exact (hsingle_sys (c₁ i) (α i) e1 e2).2
  have hpair_eval :
      ∀ (p : FinPairs m) (a b : ZMod 3),
        β₁ p * (a * b) + β₂ p * (a ^ 2 * b) + β₃ p * (a * b ^ 2) = 0 := by
    intro p a b
    let y : Fin m → ZMod 3 := fun k ↦ if k = p.1.1 then a else if k = p.1.2 then b else 0
    have hy := hpoly y
    have hp_ne : p.1.1 ≠ p.1.2 := Fin.ne_of_lt p.2
    have hy1 : y p.1.1 = a := by simp [y]
    have hy2 : y p.1.2 = b := by simp [y, hp_ne.symm]
    have h3 : (∑ p' : FinPairs m,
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
    have h4 : (∑ q : FinTriples m, γ q * (y q.1.1 * y q.1.2.1 * y q.1.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hq12 : q.1.1 ≠ q.1.2.1 := Fin.ne_of_lt q.2.1
      have hq23 : q.1.2.1 ≠ q.1.2.2 := Fin.ne_of_lt q.2.2
      have hq13 : q.1.1 ≠ q.1.2.2 := Fin.ne_of_lt (lt_trans q.2.1 q.2.2)
      have hzero_prod : y q.1.1 = 0 ∨ y q.1.2.1 = 0 ∨ y q.1.2.2 = 0 := by
        by_contra h
        push Not at h
        have hmem (x : Fin m) (hx : y x ≠ 0) : x = p.1.1 ∨ x = p.1.2 := by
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
    simp only [zqPolyEval, hc₁, hα, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add] at hy
    rw [h3, h4, add_zero] at hy
    exact hy
  have hpair_sys :
      ∀ a₁ a₂ a₃ : ZMod 3,
        a₁ + a₂ + a₃ = 0 → a₁ * 2 + a₂ + a₃ * 2 = 0 → a₁ * 2 + a₂ * 2 + a₃ = 0 →
          a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by decide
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
    let y : Fin m → ZMod 3 := fun k ↦
      if k = q.1.1 ∨ k = q.1.2.1 ∨ k = q.1.2.2 then 1 else 0
    have hy := hpoly y
    simp only [zqPolyEval, hc₁, hα, hβ₁, hβ₂, hβ₃, Pi.zero_apply, zero_mul,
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

private lemma zqBasisVec_linearIndependent (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    LinearIndependent (ZMod 3) (zqBasisVec t₁ t₂ ht₁) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let gConst : ZMod 3 := g (Sum.inl ())
  let gKern : Fin (t₁ - 1) → ZMod 3 := fun i ↦ g (Sum.inr (Sum.inl i))
  let gOrd : Fin t₂ → ZMod 3 := fun r ↦ g (Sum.inr (Sum.inr (Sum.inl r)))
  let gRow₀ : ZMod 3 := g (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
  let gRow : Fin (t₁ - 1) → ZMod 3 := fun i ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  let gSq : Fin (t₁ - 1) → ZMod 3 :=
    fun i ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
  let gP1 : FinPairs (t₁ - 1) → ZMod 3 :=
    fun p ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl p))))))))
  let gP2 : FinPairs (t₁ - 1) → ZMod 3 :=
    fun p ↦
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))))))))
  let gP3 : FinPairs (t₁ - 1) → ZMod 3 :=
    fun p ↦
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr p)))))))))
  let gT : FinTriples (t₁ - 1) → ZMod 3 :=
    fun q ↦ g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))))
  have heval_pt : ∀ (a b : Fin (t₁ - 1) → Fin 3) (y : Fin t₂ → ZMod 3) (j : Fin 3),
      gConst + (∑ r : Fin t₂, gOrd r * y r) +
        (j.val : ZMod 3) * (gRow₀ + ∑ i : Fin (t₁ - 1), gRow i * ((a i).val : ZMod 3)) +
        (∑ i : Fin (t₁ - 1), gRow i * ((b i).val : ZMod 3)) +
        zqPolyEval (t₁ - 1) gKern gSq gP1 gP2 gP3 gT (fun i ↦ ((a i).val : ZMod 3)) = 0 := by
    intro a b y j
    let col := colOf t₁ t₂ ht₁ a b y
    have hpt := congrFun hg ((zpSqLenEquiv 3 (zpSqAlpha2 3 t₁ t₂)).symm (col, j))
    rw [Finset.sum_apply] at hpt
    dsimp only [col] at hpt
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, zqBasisVec, zqVConst_eval, zqVKern_eval, zqVOrd_eval, zqVRow₀_eval,
      zqVRow'_eval, zqBasisSq_eval, zqBasisPair1_eval, zqBasisPair2_eval, zqBasisPair3_eval,
      zqBasisTriple_eval, colMod_colOf, colHigh_colOf, colY_colOf] at hpt
    rw [← hpt]
    simp only [zqPolyEval, gConst, gKern, gOrd, gRow₀, gRow, gSq, gP1, gP2, gP3, gT,
      mul_add, Finset.sum_add_distrib]
    have hj : (∑ x : Fin (t₁ - 1), g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) *
        ((j.val : ZMod 3) * ((a x).val : ZMod 3))) =
        (j.val : ZMod 3) *
          ∑ x : Fin (t₁ - 1), g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) *
            ((a x).val : ZMod 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hj]
    ring
  have hgConst : gConst = 0 := by
    have h := heval_pt 0 0 0 0
    simpa [zqPolyEval] using h
  have hgRow₀ : gRow₀ = 0 := by
    have h := heval_pt 0 0 0 1
    simpa [zqPolyEval, hgConst] using h
  have hgOrd : gOrd = 0 := by
    ext r
    have h := heval_pt 0 0 (Pi.single r 1) 0
    simp only [hgConst, hgRow₀, zqPolyEval, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero,
      zero_add] at h
    have hz1 : (∑ i : Fin (t₁ - 1), gKern i * (((0 : Fin (t₁ - 1) → Fin 3) i).val : ZMod 3)) =
        0 := by simp
    have hz2 : (∑ i : Fin (t₁ - 1), gSq i * (((0 : Fin (t₁ - 1) → Fin 3) i).val : ZMod 3) ^ 2) =
        0 := by simp
    have hz3 : (∑ p : FinPairs (t₁ - 1),
        (gP1 p * ((((0 : Fin (t₁ - 1) → Fin 3) p.1.1).val : ZMod 3) *
            (((0 : Fin (t₁ - 1) → Fin 3) p.1.2).val : ZMod 3)) +
          gP2 p * ((((0 : Fin (t₁ - 1) → Fin 3) p.1.1).val : ZMod 3) ^ 2 *
            (((0 : Fin (t₁ - 1) → Fin 3) p.1.2).val : ZMod 3)) +
          gP3 p * ((((0 : Fin (t₁ - 1) → Fin 3) p.1.1).val : ZMod 3) *
            (((0 : Fin (t₁ - 1) → Fin 3) p.1.2).val : ZMod 3) ^ 2))) = 0 := by simp
    have hz4 : (∑ q : FinTriples (t₁ - 1),
        gT q * ((((0 : Fin (t₁ - 1) → Fin 3) q.1.1).val : ZMod 3) *
          (((0 : Fin (t₁ - 1) → Fin 3) q.1.2.1).val : ZMod 3) *
          (((0 : Fin (t₁ - 1) → Fin 3) q.1.2.2).val : ZMod 3))) = 0 := by simp
    rw [hz1, hz2, hz3, hz4, add_zero, add_zero, add_zero] at h
    rw [Finset.sum_eq_single r] at h
    · simpa using h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hgRow : gRow = 0 := by
    ext i
    have h := heval_pt 0 (Pi.single i 1) 0 0
    rw [hgConst, hgRow₀] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Fin.val_zero,
      Nat.cast_zero, zqPolyEval, zero_pow (by decide : 2 ≠ 0)] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpoly : ∀ a : Fin (t₁ - 1) → ZMod 3, zqPolyEval (t₁ - 1) gKern gSq gP1 gP2 gP3 gT a = 0 := by
    intro a
    let af : Fin (t₁ - 1) → Fin 3 := fun i ↦ ⟨(a i).val, ZMod.val_lt _⟩
    have ha : (fun i : Fin (t₁ - 1) ↦ ((af i).val : ZMod 3)) = a := funext fun i ↦
      ZMod.natCast_zmod_val (a i)
    have h := heval_pt af 0 0 0
    simp only [hgConst, hgOrd, hgRow₀, hgRow, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Fin.val_zero, Nat.cast_zero, mul_zero] at h
    rwa [ha] at h
  obtain ⟨hK, hS, h1, h2, h3, hTri⟩ :=
    coeffs_zero_of_zqPolyEval_eq_zero gKern gSq gP1 gP2 gP3 gT hpoly
  intro idx
  rcases idx with ⟨⟩ | i | r | ⟨⟩ | i | i | ((p | p | p) | q)
  · exact hgConst
  · exact congrFun hK i
  · exact congrFun hgOrd r
  · exact hgRow₀
  · exact congrFun hgRow i
  · exact congrFun hS i
  · exact congrFun h1 p
  · exact congrFun h2 p
  · exact congrFun h3 p
  · exact congrFun hTri q

/-- Exact $\mathbb{F}_3$-rank formula for ternary purely $\mathbb{Z}_9$-linear generalized
Hadamard codes of type $(0, 3^{2 t_1 + t_2 - 2}; t_1, t_2)$ (`arXiv:2203.15657v1`, Section 6
and Table 1): $r(C) = t_1 + t_2 + 1 + \binom{t_1}{2} + \binom{t_1 + 1}{3}$ for all $t_1 \ge 2$
and $t_2 \ge 0$. -/
theorem codeRank_zpSqLinearGHCode_ternary (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) =
      t₁ + t₂ + 1 + Nat.choose t₁ 2 + Nat.choose (t₁ + 1) 3 := by
  rw [Coding.codeRank_def, span_zpSqLinearGHCode_ternary t₁ t₂ ht₁,
    finrank_span_eq_card (R := ZMod 3) (zqBasisVec_linearIndependent t₁ t₂ ht₁)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique,
    card_finPairs, card_finTriples]
  have hm : t₁ = (t₁ - 1) + 1 := by omega
  have hc2 : Nat.choose t₁ 2 = (t₁ - 1) + Nat.choose (t₁ - 1) 2 := by
    conv_lhs => rw [hm]
    rw [Nat.choose_succ_succ (t₁ - 1) 1, Nat.choose_one_right]
  have hc3 : Nat.choose (t₁ + 1) 3 =
      (t₁ - 1) + 2 * Nat.choose (t₁ - 1) 2 + Nat.choose (t₁ - 1) 3 := by
    have hm2 : t₁ + 1 = (t₁ - 1) + 2 := by omega
    conv_lhs => rw [hm2]
    have h1 : Nat.choose ((t₁ - 1) + 2) 3 =
        Nat.choose ((t₁ - 1) + 1) 2 + Nat.choose ((t₁ - 1) + 1) 3 :=
      Nat.choose_succ_succ ((t₁ - 1) + 1) 2
    have h2 : Nat.choose ((t₁ - 1) + 1) 3 =
        Nat.choose (t₁ - 1) 2 + Nat.choose (t₁ - 1) 3 :=
      Nat.choose_succ_succ (t₁ - 1) 2
    have h3 : Nat.choose ((t₁ - 1) + 1) 2 = (t₁ - 1) + Nat.choose (t₁ - 1) 2 := by
      rw [Nat.choose_succ_succ (t₁ - 1) 1, Nat.choose_one_right]
    omega
  omega

end ZpSqTernaryRank

end Papers.arxiv_2203_15657
