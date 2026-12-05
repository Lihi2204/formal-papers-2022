module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01793.CoreReduction
public import Papers.arxiv_2210_01793.DivisorArithmetic
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors

import PaperLib.LinearAlgebra.Matrix.CriticalGroup
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int
import TauCeti.RingTheory.FittingIdeal.Matrix
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant-Factor Decomposition of Hinge Graphs with Different Base Shapes

This module formalizes the Smith normal form invariant-factor decomposition for critical groups of
hinge graphs with arbitrary base cycle lengths, the `n = 3` specialization (including `H_{4,4,6}`),
Theorem 4.6 (`\label{thm:diffcyclebasis}`), Example 4.7, Figures 13–15 (`pic2.pdf`, `figtoday.pdf`,
`fignew.pdf`), Case-2 counterexamples refuting Theorem 4.9 (`\label{thm:critical}`), and
Example 4.10 in *On the critical group of hinge graphs* (`arXiv:2210.01793v3`) by Aren Martinian
and Andrés R. Vindas-Meléndez, under standard Lean axioms.

## Main declarations

* `hingeLargeFactor`, `mul_hingeLargeFactor_eq`, `one_lt_hingeLargeFactor`,
  `hingeSmallFactor_dvd_hingeLargeFactor`, `criticalGroup_hingeGraph_equiv`,
  `invariantFactors_criticalGroup_hingeGraph`, `hingeSmallFactor_three`,
  `criticalGroup_hingeGraph_three_equiv`, `invariantFactors_criticalGroup_H446`.
* `diffcyclebasis_item_one`, `diffcyclebasis_item_two`, `diffcyclebasis_item_three`,
  `example_4_7_i`, `example_4_7_ii`, `example_4_7_iii`.
* `fig_pic2_witness`, `fig_today_witness_H266`, `fig_new_witness_H2366`,
  `critical_counterexample_H4_6_12`, `not_thm_critical_H4_6_12`,
  `critical_counterexample_H6_10_15_30`, `not_thm_critical_H6_10_15_30`,
  `critical_counterexample_H4_4_6_6_12_12`, `not_thm_critical_H4_4_6_6_12_12`,
  `diffcyclebasis_three_witness_H456`, `example_4_10_H4_4_4_6_6_24_7`.

## Source correspondence

* Section 4 (`arXiv:2210.01793v3`, `arxiv.tex:834-1066`): Theorem 4.6 (`\label{thm:diffcyclebasis}`,
  `arxiv.tex:834-849`), Example 4.7 (`arxiv.tex:854-869`), Figures 13–15 (`pic2.pdf`,
  `figtoday.pdf`, `fignew.pdf`, `arxiv.tex:898-965`), Theorem 4.9 (`\label{thm:critical}`,
  `arxiv.tex:1001-1008`), and Example 4.10 (`arxiv.tex:1053-1066`).

## Formalization notes

* Theorem 4.6(i)–(iii) (`\label{thm:diffcyclebasis}`, `arxiv.tex:834-849`) hold individually
  (`diffcyclebasis_item_one`, `diffcyclebasis_item_two`, `diffcyclebasis_item_three`), with cyclic
  subgroup embeddings realized via `hingeSmallFactor` and `hingeLargeFactor`.
* Theorem 4.9 (`\label{thm:critical}`, `arxiv.tex:1001-1008`) fails in general: when distinct
  unique cycles share common factors, the `γ_r` summands overcount rank and order—on `H_{4,6,12}`
  (`k = ![5, 7, 13]`, invariant factors `[2, 216]`, rank `2`, order `432`) it predicts
  `(ZMod 2 × ZMod 2 × ZMod 2) × ZMod 216` of order `1728` (`not_thm_critical_H4_6_12`), and on
  `H_{6,10,15,30}` (`k = ![7, 11, 16, 31]`, `[30, 1230]`, rank `2`, order `36900`) it predicts
  `(ZMod 6 × ZMod 10 × ZMod 15 × ZMod 30) × ZMod 1230` (`not_thm_critical_H6_10_15_30`); when
  multiple pairs share factors, one summand per pair undercounts rank and order—on
  `H_{4,4,6,6,12,12}` (`k = ![5, 5, 7, 7, 13, 13]`, `[2, 2, 12, 12, 288]`, rank `5`, order `165888`)
  it predicts `(ZMod 4 × ZMod 6 × ZMod 12) × ZMod 288` of rank `4` and order `82944`
  (`not_thm_critical_H4_4_6_6_12_12`). On `H_{2,3,6,6}` (`k = ![3, 4, 7, 7]`, Figure 15), the
  invariant factors are `[6, 78]` (`fig_new_witness_H2366`). The exact Smith normal form
  replacement is `criticalGroup_hingeGraph_equiv` and `invariantFactors_criticalGroup_hingeGraph`.
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-- Local finiteness instance for the critical group of any hinge graph `hingeGraph k`. -/
local instance instFiniteHingeGraphCriticalGroupStruct {n : ℕ} (k : Fin n → ℕ) :
    Finite (hingeGraph k).criticalGroup :=
  SimpleGraph.finite_criticalGroup (hingeGraph k)

/-- The largest invariant factor (group exponent) of `(hingeGraph k).criticalGroup`, equal to
`|K(H)| / Δ_{n-2}(k_0 - 1, …, k_{n-1} - 1)`. -/
def hingeLargeFactor {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ((∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1)) /
    subsetProdGcd (fun i ↦ k i - 1) (n - 2)

/-- Definitional equation for `hingeLargeFactor`. -/
theorem hingeLargeFactor_def {n : ℕ} (k : Fin n → ℕ) :
    hingeLargeFactor k =
      ((∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1)) /
        subsetProdGcd (fun i ↦ k i - 1) (n - 2) := by
  rfl

/-- Exact product identity `Δ_{n-2}(k - 1) * hingeLargeFactor k = |K(hingeGraph k)|`. -/
theorem mul_hingeLargeFactor_eq {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 3 ≤ k i) :
    subsetProdGcd (fun i ↦ k i - 1) (n - 2) * hingeLargeFactor k =
      (∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1) := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  rw [hingeLargeFactor_def]
  apply Nat.mul_div_cancel'
  by_cases hn2 : n < 2
  · rw [show n - 2 = 0 by omega, subsetProdGcd_zero]; exact one_dvd _
  · have hn1 : 1 ≤ n := by omega
    have hdvd_step : subsetProdGcd d (n - 2) ∣ subsetProdGcd d (n - 1) := by
      rw [← show n - 2 + 1 = n - 1 by omega]; exact subsetProdGcd_dvd_succ hd_pos (by omega)
    refine hdvd_step.trans ?_
    rw [subsetProdGcd_sub_one_eq_gcd_erase_prod hn1 d]
    let i0 : Fin n := ⟨0, hn1⟩
    have hdvd_prod : Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, d j) ∣ ∏ i, d i :=
      (Finset.gcd_dvd (Finset.mem_univ i0)).trans
        ⟨d i0, by rw [mul_comm, Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i0)]⟩
    exact dvd_add hdvd_prod (Finset.dvd_sum fun i _ ↦ Finset.gcd_dvd (Finset.mem_univ i))

/-- For `1 ≤ n` and `∀ i, 3 ≤ k i`, `1 < hingeLargeFactor k`. -/
theorem one_lt_hingeLargeFactor {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    1 < hingeLargeFactor k := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  have hmul := mul_hingeLargeFactor_eq hk
  suffices hlt : subsetProdGcd d (n - 2) < (∏ i, d i) + ∑ i, ∏ j ∈ Finset.univ.erase i, d j by
    rw [← hmul] at hlt
    exact Nat.lt_of_mul_lt_mul_left (show subsetProdGcd d (n - 2) * 1 < _ by simpa using hlt)
  by_cases hn2 : n = 1
  · subst hn2; simp only [Nat.reduceSubDiff, subsetProdGcd_zero]
    have h0 : 2 ≤ d 0 := by have := hk 0; dsimp [d]; omega
    have hp : 2 ≤ ∏ i : Fin 1, d i := by rw [Fin.prod_univ_one]; exact h0
    omega
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i1 ≠ i0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [i0, i1])
    let J : Finset (Fin n) := (Finset.univ.erase i0).erase i1
    have hJ_card : J.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]; omega
    have hJ_mem : J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩
    have hsub_le : subsetProdGcd d (n - 2) ≤ ∏ j ∈ J, d j := by
      rw [subsetProdGcd_def]
      exact Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hd_pos j) (Finset.gcd_dvd hJ_mem)
    have hprod_eq : ∏ i, d i = d i0 * (d i1 * ∏ j ∈ J, d j) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i0),
        ← Finset.mul_prod_erase (Finset.univ.erase i0) d
          (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i1⟩)]
    have hd0 : 2 ≤ d i0 := by have := hk i0; dsimp [d]; omega
    have hd1 : 2 ≤ d i1 := by have := hk i1; dsimp [d]; omega
    have hJ_pos : 1 ≤ ∏ j ∈ J, d j := Finset.prod_pos fun j _ ↦ hd_pos j
    have h4 : 4 * (∏ j ∈ J, d j) ≤ d i0 * (d i1 * ∏ j ∈ J, d j) := by
      calc 4 * (∏ j ∈ J, d j) = 2 * (2 * ∏ j ∈ J, d j) := by ring
        _ ≤ d i0 * (d i1 * ∏ j ∈ J, d j) := Nat.mul_le_mul hd0 (Nat.mul_le_mul hd1 le_rfl)
    rw [hprod_eq]; omega

private lemma strictMono_castLE_le_fin {p n : ℕ} (hp : p ≤ n) (φ : Fin p ↪o Fin n) (j : Fin p) :
    Fin.castLE hp j ≤ φ j := by
  change j.val ≤ (φ j).val
  obtain ⟨jv, hjv⟩ := j
  induction jv with
  | zero => exact Nat.zero_le _
  | succ jv ih =>
    have hlt : (⟨jv, by omega⟩ : Fin p) < ⟨jv + 1, hjv⟩ := by simp [Fin.lt_def]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) (φ.strictMono hlt))

private lemma minorsIdeal_range_diagonal_eq {n : ℕ} {s : Fin n → ℤ}
    (hs_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) {p : ℕ} (hp : p ≤ n) :
    (LinearMap.range (Matrix.diagonal s).mulVecLin).minorsIdeal p =
      Ideal.span {∏ j : Fin p, s (Fin.castLE hp j)} := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨row, col⟩, rfl⟩
    dsimp only []
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    by_cases hcol : Function.Injective col
    · rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      by_cases hall : ∀ j : Fin p, row (σ j) = col j
      · have hprod_eq : (∏ j : Fin p, (Matrix.diagonal s).submatrix row col (σ j) j) =
            ∏ j : Fin p, s (col j) :=
          Finset.prod_congr rfl fun j _ ↦ by simp [Matrix.submatrix_apply, hall j]
        let I : Finset (Fin n) := Finset.univ.image col
        have hI_card : I.card = p := by
          rw [Finset.card_image_of_injective _ hcol, Finset.card_fin]
        let φ : Fin p ↪o Fin n := I.orderEmbOfFin hI_card
        have hI_map : Finset.univ.map φ.toEmbedding = I := by ext x; simp [φ]
        have hprod_I : ∏ j : Fin p, s (col j) = ∏ j : Fin p, s (φ j) := by
          rw [← Finset.prod_image fun a _ b _ h ↦ hcol h]
          change ∏ x ∈ I, s x = _
          rw [← hI_map, Finset.prod_map]
          exact Finset.prod_congr rfl fun _ _ ↦ rfl
        rw [hprod_eq, hprod_I]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ hs_dvd (strictMono_castLE_le_fin hp φ j)
      · push Not at hall; obtain ⟨j0, hj0⟩ := hall
        have hprod0 : (∏ j : Fin p, (Matrix.diagonal s).submatrix row col (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [Matrix.submatrix_apply, hj0])
        rw [hprod0]; exact dvd_zero _
    · unfold Function.Injective at hcol; push Not at hcol
      obtain ⟨j1, j2, hcol_eq, hj_ne⟩ := hcol
      rw [Matrix.det_zero_of_column_eq (M := (Matrix.diagonal s).submatrix row col) hj_ne
        (fun i ↦ by simp [hcol_eq])]
      exact dvd_zero _
  · rintro _ rfl
    rw [SetLike.mem_coe]
    refine Ideal.subset_span ⟨(Fin.castLE hp, Fin.castLE hp), ?_⟩
    dsimp only []
    have hsub : (Matrix.diagonal s).submatrix (Fin.castLE hp) (Fin.castLE hp) =
        Matrix.diagonal (fun j : Fin p ↦ s (Fin.castLE hp j)) := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, (Fin.castLE_injective hp).eq_iff]
    rw [hsub, Matrix.det_diagonal]

private lemma det_add_ones_subset {q : ℕ} (M : Matrix (Fin q) (Fin q) ℤ) (S : Finset (Fin q)) :
    (Matrix.of fun a b ↦ M a b + if a ∈ S then 1 else 0).det =
      M.det + ∑ a ∈ S, (M.updateRow a (fun _ ↦ 1)).det := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    congr 1; ext a b; simp
  | insert a0 S ha0 ih =>
    let MS : Matrix (Fin q) (Fin q) ℤ := Matrix.of fun a b ↦ M a b + if a ∈ S then 1 else 0
    have hupd : (Matrix.of fun a b ↦ M a b + if a ∈ insert a0 S then 1 else 0) =
        MS.updateRow a0 (fun b ↦ M a0 b + 1) := by
      ext a b; by_cases ha : a = a0 <;> simp [MS, ha]
    have hsplit : (MS.updateRow a0 (fun b ↦ M a0 b + 1)).det =
        MS.det + (MS.updateRow a0 (fun _ ↦ 1)).det := by
      rw [show (fun b : Fin q ↦ M a0 b + 1) = (fun b ↦ MS a0 b) + (fun _ ↦ (1 : ℤ)) by
        ext b; simp [MS, ha0], Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    have hones : ∀ T : Finset (Fin q), a0 ∉ T →
        ((Matrix.of fun a b ↦ M a b + if a ∈ T then 1 else 0).updateRow a0 (fun _ ↦ 1)).det =
          (M.updateRow a0 (fun _ ↦ 1)).det := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro _; congr 2; ext a b; simp
      | insert c T hc ihT =>
        intro ha0_ins
        have hc_ne : c ≠ a0 := fun h ↦ ha0_ins (h ▸ Finset.mem_insert_self c T)
        have ha0T : a0 ∉ T := fun h ↦ ha0_ins (Finset.mem_insert_of_mem h)
        let B := (Matrix.of fun a b ↦ M a b + if a ∈ T then 1 else 0).updateRow a0 (fun _ ↦ 1)
        have hins_eq :
            (Matrix.of fun a b ↦ M a b + if a ∈ insert c T then 1 else 0).updateRow a0
              (fun _ ↦ 1) = B.updateRow c (B c + (1 : ℤ) • B a0) := by
          ext a b
          by_cases ha_a0 : a = a0
          · subst ha_a0; simp [B, hc_ne.symm]
          · by_cases ha_c : a = c
            · subst ha_c; simp [B, ha_a0, hc]
            · simp [B, ha_a0, ha_c]
        rw [hins_eq, Matrix.det_updateRow_add_smul_self B hc_ne 1, ihT ha0T]
    rw [hupd, hsplit, ih, hones S ha0, Finset.sum_insert ha0]; ring

private lemma natCast_finset_gcd_mem_ideal {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (I : Ideal ℤ) (hS : ∀ x ∈ S, (f x : ℤ) ∈ I) :
    ((S.gcd f : ℕ) : ℤ) ∈ I := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S _ ih =>
    have ha : (f a : ℤ) ∈ I := hS a (Finset.mem_insert_self a S)
    have hrest : ((S.gcd f : ℕ) : ℤ) ∈ I := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.gcd_insert]
    change ((Nat.gcd (f a) (S.gcd f) : ℕ) : ℤ) ∈ I
    have hbez := Int.gcd_eq_gcd_ab (f a : ℤ) ((S.gcd f : ℕ) : ℤ)
    rw [Int.gcd_natCast_natCast] at hbez
    rw [hbez]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hrest)

private lemma subsetProdGcd_dvd_erase_prod_image {n r : ℕ} (d : Fin n → ℕ)
    {col : Fin (r + 1) → Fin n} (hcol : Function.Injective col) (x0 : Fin (r + 1)) :
    (subsetProdGcd d r : ℤ) ∣ ∏ x ∈ Finset.univ.erase x0, (d (col x) : ℤ) := by
  let J : Finset (Fin n) := (Finset.univ.erase x0).image col
  have hJ_card : J.card = r := by
    rw [Finset.card_image_of_injective _ hcol,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hJ_mem : J ∈ (Finset.univ : Finset (Fin n)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩
  rw [show (∏ x ∈ Finset.univ.erase x0, (d (col x) : ℤ)) = ((∏ y ∈ J, d y : ℕ) : ℤ) by
    rw [Nat.cast_prod, Finset.prod_image fun u _ v _ h ↦ hcol h], subsetProdGcd_def]
  exact Int.ofNat_dvd.mpr (Finset.gcd_dvd hJ_mem)

private lemma minorsIdeal_range_hingeCoreMatrix_eq {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) {r : ℕ} (hr : r + 2 ≤ n) :
    (LinearMap.range (hingeCoreMatrix k).mulVecLin).minorsIdeal (r + 1) =
      Ideal.span {(subsetProdGcd (fun i ↦ k i - 1) r : ℤ)} := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hcast_d : ∀ i : Fin n, (k i - 1 : ℤ) = (d i : ℤ) := fun i ↦ by
    dsimp only [d]; have := hk i; omega
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨row, col⟩, rfl⟩
    dsimp only []
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    by_cases hcol : Function.Injective col
    · let D0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
        Matrix.of fun a b ↦ if row a = col b then (d (col b) : ℤ) else 0
      have hsub_eq : (hingeCoreMatrix k).submatrix row col =
          Matrix.of fun a b ↦
            D0 a b + if a ∈ (Finset.univ : Finset (Fin (r + 1))) then 1 else 0 := by
        ext a b
        simp only [Matrix.submatrix_apply, hingeCoreMatrix_apply, hcast_d, D0, Matrix.of_apply,
          Finset.mem_univ, ↓reduceIte]
        split_ifs with hrc <;> [rw [hrc]; rfl]
      rw [hsub_eq, det_add_ones_subset D0 Finset.univ]
      have hdvd_D0 : (subsetProdGcd d r : ℤ) ∣ D0.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]; refine dvd_mul_of_dvd_right ?_ _
        by_cases hall : ∀ x : Fin (r + 1), row (σ x) = col x
        · rw [show (∏ x : Fin (r + 1), D0 (σ x) x) = ∏ x : Fin (r + 1), (d (col x) : ℤ) from
            Finset.prod_congr rfl fun x _ ↦ by simp [D0, hall x],
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (r + 1)))]
          exact dvd_mul_of_dvd_right (subsetProdGcd_dvd_erase_prod_image d hcol 0) _
        · push Not at hall; obtain ⟨x0, hx0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ x0)]
          · exact dvd_zero _
          · simp [D0, hx0]
      refine dvd_add hdvd_D0 (Finset.dvd_sum fun a _ ↦ ?_)
      rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; refine dvd_mul_of_dvd_right ?_ _
      let x0 : Fin (r + 1) := σ.symm a
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x0),
        show D0.updateRow a (fun _ ↦ 1) (σ x0) x0 = 1 by simp [x0], one_mul]
      by_cases hall : ∀ x ∈ Finset.univ.erase x0, row (σ x) = col x
      · rw [show (∏ x ∈ Finset.univ.erase x0, D0.updateRow a (fun _ ↦ 1) (σ x) x) =
            ∏ x ∈ Finset.univ.erase x0, (d (col x) : ℤ) from
          Finset.prod_congr rfl fun x hx ↦ by
            have hx_ne : σ x ≠ a := fun h ↦ (Finset.mem_erase.mp hx).1 (by simp [x0, ← h])
            simp [D0, Matrix.updateRow_ne hx_ne, hall x hx]]
        exact subsetProdGcd_dvd_erase_prod_image d hcol x0
      · push Not at hall; obtain ⟨x1, hx1_mem, hx1_ne⟩ := hall
        rw [Finset.prod_eq_zero hx1_mem]
        · exact dvd_zero _
        · have hx1_a : σ x1 ≠ a := fun h ↦ (Finset.mem_erase.mp hx1_mem).1 (by simp [x0, ← h])
          simp [D0, Matrix.updateRow_ne hx1_a, hx1_ne]
    · unfold Function.Injective at hcol; push Not at hcol
      obtain ⟨j1, j2, hcol_eq, hj_ne⟩ := hcol
      rw [Matrix.det_zero_of_column_eq (M := (hingeCoreMatrix k).submatrix row col) hj_ne
        (fun i ↦ by simp [hcol_eq])]
      exact dvd_zero _
  · rintro _ rfl
    rw [SetLike.mem_coe, subsetProdGcd_def]
    refine natCast_finset_gcd_mem_ideal _ _ _ fun J hJ ↦ ?_
    have hJ_card : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    have hsdiff_card : 1 < (Finset.univ \ J).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hJ_card]; omega
    obtain ⟨i0, hi0_mem, j0, hj0_mem, hij0⟩ := Finset.one_lt_card.mp hsdiff_card
    have hi0J : i0 ∉ J := (Finset.mem_sdiff.mp hi0_mem).2
    have hj0J : j0 ∉ J := (Finset.mem_sdiff.mp hj0_mem).2
    let φ : Fin r ↪o Fin n := J.orderEmbOfFin hJ_card
    have hφ_mem : ∀ a : Fin r, φ a ∈ J := fun a ↦ Finset.orderEmbOfFin_mem J hJ_card a
    let row : Fin (r + 1) → Fin n := Fin.snoc (α := fun _ ↦ Fin n) φ i0
    let col : Fin (r + 1) → Fin n := Fin.snoc (α := fun _ ↦ Fin n) φ j0
    refine Ideal.subset_span ⟨(row, col), ?_⟩
    dsimp only []
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := (hingeCoreMatrix k).submatrix row col
    let L0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun x y ↦ if x = y then 1 else if y = Fin.last r then -1 else 0
    have hL0_tri : L0.IsUpperTriangular := fun x y hxy ↦ by
      have hne : x ≠ y := ne_of_gt (show y < x from hxy)
      have hy_last : y ≠ Fin.last r := fun hy ↦ not_lt_of_ge (Fin.le_last x) (hy ▸ hxy)
      simp [L0, hne, hy_last]
    have hL0_det : L0.det = 1 := by rw [Matrix.det_of_isUpperTriangular hL0_tri]; simp [L0]
    have hM_last_row : ∀ y : Fin (r + 1), M (Fin.last r) y = 1 := fun y ↦ by
      rcases Fin.eq_castSucc_or_eq_last y with ⟨b, rfl⟩ | rfl
      · simp [M, row, col, Fin.snoc_last, Fin.snoc_castSucc,
          show i0 ≠ φ b from fun h ↦ hi0J (h ▸ hφ_mem b)]
      · simp [M, row, col, Fin.snoc_last, hij0]
    have hL0M_cast : ∀ (a : Fin r) (y : Fin (r + 1)),
        (L0 * M) a.castSucc y = M a.castSucc y - 1 := fun a y ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single a
        (fun c _ hca ↦ by simp [L0, (Fin.castSucc_injective r).ne hca.symm, Fin.castSucc_ne_last])
        (fun ha_mem ↦ absurd (Finset.mem_univ a) ha_mem)]
      simp [L0, Fin.castSucc_ne_last, hM_last_row y]; ring
    have hL0M_last : ∀ y : Fin (r + 1), (L0 * M) (Fin.last r) y = 1 := fun y ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
        Finset.sum_eq_zero fun c _ ↦ by simp [L0, (Fin.castSucc_ne_last c).symm]]
      simp [L0, hM_last_row y]
    have hL0M_tri : (L0 * M).IsLowerTriangular := fun x y hxy ↦ by
      rcases Fin.eq_castSucc_or_eq_last x with ⟨a, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last y with ⟨b, rfl⟩ | rfl
        · have hab : a ≠ b := fun h ↦
            ne_of_lt (show a.castSucc < b.castSucc from hxy) (congrArg Fin.castSucc h)
          rw [hL0M_cast a b.castSucc]
          simp [M, row, col, Fin.snoc_castSucc, hab]
        · rw [hL0M_cast a (Fin.last r)]
          simp [M, row, col, Fin.snoc_castSucc, Fin.snoc_last,
            show φ a ≠ j0 from fun h ↦ hj0J (h ▸ hφ_mem a)]
      · exact absurd hxy (not_lt_of_ge (Fin.le_last y))
    have hdiag_prod :
        (∏ a : Fin r, (L0 * M) a.castSucc a.castSucc) = ∏ a : Fin r, (d (φ a) : ℤ) :=
      Finset.prod_congr rfl fun a _ ↦ by
        rw [hL0M_cast a a.castSucc]
        simp [M, row, col, Fin.snoc_castSucc, hcast_d]
    have hJ_map : Finset.univ.map φ.toEmbedding = J := by ext x; simp [φ]
    change M.det = ↑(∏ y ∈ J, d y)
    rw [show M.det = (L0 * M).det by rw [Matrix.det_mul, hL0_det, one_mul],
      Matrix.det_of_isLowerTriangular (L0 * M) hL0M_tri, Fin.prod_univ_castSucc,
      hL0M_last (Fin.last r), mul_one, hdiag_prod, Nat.cast_prod, ← hJ_map, Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl

private theorem exists_snf_hingeCoreMatrix_exact {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    ∃ (L R : SpecialLinearGroup (Fin n) ℤ) (s : Fin n → ℤ),
      (∀ i, 0 < s i) ∧
      (∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) ∧
      (L : Matrix (Fin n) (Fin n) ℤ) * hingeCoreMatrix k * (R : Matrix (Fin n) (Fin n) ℤ) =
        Matrix.diagonal s ∧
      (s ⟨0, by omega⟩).natAbs = 1 ∧
      (∀ r : Fin (n - 2),
        (s ⟨r.val + 1, by omega⟩).natAbs = hingeSmallFactor (fun i ↦ k i - 1) r) ∧
      (s ⟨n - 1, by omega⟩).natAbs = hingeLargeFactor k := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  obtain ⟨L, R, s, hs_pos, hs_dvd, hLR⟩ :=
    Matrix.exists_smith_normal_form_of_det_pos (hingeCoreMatrix k) (det_hingeCoreMatrix_pos hk)
  let U : Matrix (Fin n) (Fin n) ℤ := L
  let V : Matrix (Fin n) (Fin n) ℤ := R
  have hU : IsUnit U.det := by rw [L.prop]; exact isUnit_one
  have hV : IsUnit V.det := by rw [R.prop]; exact isUnit_one
  have hrange_eq : LinearMap.range (Matrix.diagonal s).mulVecLin =
      (LinearMap.range (hingeCoreMatrix k).mulVecLin).map
        (Matrix.linearEquivOfIsUnitDet hU : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) := by
    ext y
    simp only [← hLR, Matrix.mulVecLin_mul, LinearMap.mem_range, Submodule.mem_map,
      LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_coe,
      Matrix.linearEquivOfIsUnitDet_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨hingeCoreMatrix k *ᵥ (V *ᵥ x), ⟨V *ᵥ x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨(Matrix.linearEquivOfIsUnitDet hV).symm z, ?_⟩
      have hvz : V *ᵥ (Matrix.linearEquivOfIsUnitDet hV).symm z = z := by
        rw [← Matrix.linearEquivOfIsUnitDet_apply hV, LinearEquiv.apply_symm_apply]
      rw [hvz]
  set t : Fin n → ℕ := fun i ↦ (s i).natAbs
  have hst : ∀ i : Fin n, s i = (t i : ℤ) := fun i ↦ (Int.natAbs_of_nonneg (hs_pos i).le).symm
  have hprod_prefix : ∀ (r : ℕ) (hr : r + 2 ≤ n),
      (∏ j : Fin (r + 1), t ⟨j.val, by omega⟩) = subsetProdGcd d r := by
    intro r hr
    have hp : r + 1 ≤ n := by omega
    have hmin_eq : (LinearMap.range (Matrix.diagonal s).mulVecLin).minorsIdeal (r + 1) =
        (LinearMap.range (hingeCoreMatrix k).mulVecLin).minorsIdeal (r + 1) := by
      rw [hrange_eq]
      exact Submodule.minorsIdeal_map_equiv (Matrix.linearEquivOfIsUnitDet hU) _ (r + 1)
    rw [minorsIdeal_range_diagonal_eq hs_dvd hp, minorsIdeal_range_hingeCoreMatrix_eq hk hr]
      at hmin_eq
    have hdvd1 : (subsetProdGcd d r : ℤ) ∣ ∏ j : Fin (r + 1), s (Fin.castLE hp j) := by
      rw [← Ideal.mem_span_singleton, ← hmin_eq]; exact Ideal.subset_span rfl
    have hdvd2 : (∏ j : Fin (r + 1), s (Fin.castLE hp j)) ∣ (subsetProdGcd d r : ℤ) := by
      rw [← Ideal.mem_span_singleton, hmin_eq]; exact Ideal.subset_span rfl
    have hprod_cast : (∏ j : Fin (r + 1), s (Fin.castLE hp j)) =
        ((∏ j : Fin (r + 1), t ⟨j.val, by omega⟩ : ℕ) : ℤ) := by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ hst ⟨j.val, by omega⟩
    rw [hprod_cast] at hdvd1 hdvd2
    exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd2) (Int.ofNat_dvd.mp hdvd1)
  have ht0 : t ⟨0, by omega⟩ = 1 := by
    simpa [Fin.prod_univ_one, subsetProdGcd_zero] using hprod_prefix 0 (by omega)
  have ht_mid : ∀ r : Fin (n - 2), t ⟨r.val + 1, by omega⟩ = hingeSmallFactor d r := fun r ↦ by
    have h1 := hprod_prefix r.val (by omega)
    have h2 := hprod_prefix (r.val + 1) (by omega)
    rw [Fin.prod_univ_castSucc] at h2
    have hcast : (∏ x : Fin (r.val + 1), t ⟨x.castSucc.val, by omega⟩) =
        ∏ x : Fin (r.val + 1), t ⟨x.val, by omega⟩ := rfl
    have hlast : (⟨(Fin.last (r.val + 1)).val, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ := rfl
    rw [hcast, h1, hlast] at h2
    rw [hingeSmallFactor_apply, ← h2,
      Nat.mul_div_cancel_left _ (subsetProdGcd_pos hd_pos (by omega))]
  have ht_last : t ⟨n - 1, by omega⟩ = hingeLargeFactor k := by
    have hdet_eq : (Matrix.diagonal s).det = (hingeCoreMatrix k).det := by
      rw [← hLR, Matrix.det_mul, Matrix.det_mul, L.prop, R.prop, one_mul, mul_one]
    rw [Matrix.det_diagonal, det_hingeCoreMatrix_eq_natCast hk,
      show (∏ i : Fin n, s i) = ((∏ i : Fin n, t i : ℕ) : ℤ) by
        rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ hst i] at hdet_eq
    have htot : ∏ i : Fin n, t i = (∏ i, d i) + ∑ i, ∏ j ∈ Finset.univ.erase i, d j :=
      Nat.cast_injective hdet_eq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hp_m := hprod_prefix m (by omega)
    rw [Fin.prod_univ_castSucc] at htot
    have hcast_m : (∏ i : Fin (m + 1), t i.castSucc) = ∏ j : Fin (m + 1), t ⟨j.val, by omega⟩ :=
      rfl
    have hlast_idx : (Fin.last (m + 1) : Fin (m + 2)) = ⟨m + 2 - 1, by omega⟩ := by ext; simp
    rw [hcast_m, hp_m, hlast_idx] at htot
    rw [hingeLargeFactor_def, show m + 2 - 2 = m by omega]
    change t ⟨m + 2 - 1, by omega⟩ =
      ((∏ i, d i) + ∑ i, ∏ j ∈ Finset.univ.erase i, d j) / subsetProdGcd d m
    rw [← htot, Nat.mul_div_cancel_left _ (subsetProdGcd_pos hd_pos (by omega))]
  exact ⟨L, R, s, hs_pos, hs_dvd, hLR, ht0, ht_mid, ht_last⟩

/-- Every small invariant-factor step quotient `hingeSmallFactor (fun i ↦ k i - 1) r` divides
`hingeLargeFactor k`. -/
theorem hingeSmallFactor_dvd_hingeLargeFactor {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) (r : Fin (n - 2)) :
    hingeSmallFactor (fun i ↦ k i - 1) r ∣ hingeLargeFactor k := by
  obtain ⟨_, _, s, _, hs_dvd, _, _, ht_mid, ht_last⟩ := exists_snf_hingeCoreMatrix_exact hn hk
  rw [← ht_mid r, ← ht_last]
  exact Int.natAbs_dvd_natAbs.mpr
    (hs_dvd (show (⟨r.val + 1, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
      change r.val + 1 ≤ n - 1; omega))

private def listPiZModCongr {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    (∀ i : Fin l₁.length, ZMod l₁[i]) ≃+ (∀ i : Fin l₂.length, ZMod l₂[i]) := by
  subst h; exact AddEquiv.refl _

private def ofFnPiZModEquiv {m : ℕ} (f : Fin m → ℕ) :
    (∀ i : Fin m, ZMod (f i)) ≃+ (∀ i : Fin (List.ofFn f).length, ZMod (List.ofFn f)[i]) :=
  { toFun := fun g i ↦
      (ZMod.ringEquivCongr (by simp)).toAddEquiv (g ⟨i.val, by simpa using i.isLt⟩)
    invFun := fun g i ↦
      (ZMod.ringEquivCongr (by simp)).symm.toAddEquiv (g ⟨i.val, by simp [i.isLt]⟩)
    left_inv := fun g ↦ by ext i; simp
    right_inv := fun g ↦ by ext i; simp
    map_add' := fun _ _ ↦ by ext i; simp [map_add] }

private def piZModConsEquiv (a : ℕ) (l : List ℕ) :
    (∀ i : Fin (a :: l).length, ZMod (a :: l)[i]) ≃+
      ZMod a × (∀ j : Fin l.length, ZMod l[j]) where
  toFun g := (g ⟨0, by simp⟩, fun j ↦ g ⟨j.val + 1, by simp⟩)
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨m + 1, hm⟩ => p.2 ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  left_inv g := by ext ⟨m, _⟩; cases m <;> rfl
  right_inv _ := Prod.ext rfl (funext fun ⟨_, _⟩ ↦ rfl)
  map_add' _ _ := rfl

private def dropZModOneAddEquiv (A : Type*) [AddCommGroup A] :
    ZMod 1 × A ≃+ A where
  toFun p := p.2
  invFun x := (0, x)
  left_inv := fun ⟨z, _⟩ ↦ Prod.ext (Subsingleton.elim 0 z) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piZModSingletonEquiv (m : ℕ) : (∀ i : Fin [m].length, ZMod [m][i]) ≃+ ZMod m :=
  (piZModConsEquiv m []).trans
    { toFun := fun p ↦ p.1, invFun := fun z ↦ (z, fun i ↦ Fin.elim0 i),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private def piZModAppendSingletonEquiv :
    (l : List ℕ) → (M : ℕ) →
      (∀ i : Fin (l ++ [M]).length, ZMod (l ++ [M])[i]) ≃+
        (∀ i : Fin l.length, ZMod l[i]) × ZMod M
  | [], M =>
    (piZModConsEquiv M []).trans
      { toFun := fun p ↦ (fun i ↦ Fin.elim0 i, p.1)
        invFun := fun q ↦ (q.2, fun i ↦ Fin.elim0 i)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
        map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl }
  | a :: l, M =>
    (piZModConsEquiv a (l ++ [M])).trans
      (((AddEquiv.refl (ZMod a)).prodCongr (piZModAppendSingletonEquiv l M)).trans
        { toFun := fun ⟨z, f, w⟩ ↦ ((piZModConsEquiv a l).symm (z, f), w)
          invFun := fun ⟨g, w⟩ ↦ let p := piZModConsEquiv a l g; (p.1, p.2, w)
          left_inv := fun ⟨_, _, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp
          map_add' := fun ⟨z1, f1, w1⟩ ⟨z2, f2, w2⟩ ↦
            Prod.ext (map_add (piZModConsEquiv a l).symm (z1, f1) (z2, f2)) rfl })

private def piZModFilterOneLtEquiv :
    (l : List ℕ) → (hl : ∀ x ∈ l, 0 < x) →
      (∀ i : Fin l.length, ZMod l[i]) ≃+
        (∀ i : Fin (l.filter (1 < ·)).length, ZMod (l.filter (1 < ·))[i])
  | [], _ => AddEquiv.refl _
  | a :: l, hl =>
    have ha_pos : 0 < a := hl a List.mem_cons_self
    have hl_pos : ∀ x ∈ l, 0 < x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    if ha1 : 1 < a then
      have hfilt : a :: l.filter (1 < ·) = (a :: l).filter (1 < ·) := by simp [ha1]
      (piZModConsEquiv a l).trans
        (((AddEquiv.refl (ZMod a)).prodCongr (piZModFilterOneLtEquiv l hl_pos)).trans
          ((piZModConsEquiv a (l.filter (1 < ·))).symm.trans (listPiZModCongr hfilt)))
    else
      have ha_eq : a = 1 := by omega
      have hfilt : l.filter (1 < ·) = (a :: l).filter (1 < ·) := by simp [ha1]
      (listPiZModCongr (congrArg (· :: l) ha_eq)).trans
        ((piZModConsEquiv 1 l).trans
          ((dropZModOneAddEquiv _).trans
            ((piZModFilterOneLtEquiv l hl_pos).trans (listPiZModCongr hfilt))))

private noncomputable def criticalGroupHingeGraphListEquiv {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    let L := List.ofFn (hingeSmallFactor (fun i ↦ k i - 1)) ++ [hingeLargeFactor k]
    (hingeGraph k).criticalGroup ≃+ ∀ i : Fin L.length, ZMod L[i] := by
  classical
  dsimp only []
  set Lfull : List ℕ := List.ofFn (hingeSmallFactor (fun i ↦ k i - 1)) ++ [hingeLargeFactor k]
  have hsnf := exists_snf_hingeCoreMatrix_exact hn hk
  let L := hsnf.choose
  let R := hsnf.choose_spec.choose
  let s := hsnf.choose_spec.choose_spec.choose
  obtain ⟨hs_pos, _, hLR, ht0, ht_mid, ht_last⟩ := hsnf.choose_spec.choose_spec.choose_spec
  have hU : IsUnit (L : Matrix (Fin n) (Fin n) ℤ).det := by rw [L.prop]; exact isUnit_one
  have hV : IsUnit (R : Matrix (Fin n) (Fin n) ℤ).det := by rw [R.prop]; exact isUnit_one
  have hdiag_det : (Matrix.diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ ↦ hs_pos i).ne'
  let e1 : (hingeGraph k).criticalGroup ≃+ (Matrix.diagonal s).intCriticalGroup :=
    (hingeCriticalGroupEquiv k hk).trans
      (((Matrix.intCokerEquivOfIsUnitDet hU hV hLR).trans
        (Matrix.intCriticalGroupLinearEquivIntCokernel hdiag_det).symm).toAddEquiv)
  let e2 : (Matrix.diagonal s).intCriticalGroup ≃+ ∀ i : Fin n, ZMod (s i).natAbs :=
    (Matrix.intCriticalGroupDiagonalAddEquivZMod s).trans
      { toFun := fun f i ↦ f ⟨i, (hs_pos i).ne'⟩, invFun := fun g i ↦ g i.1
        left_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ funext fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  have hlist_eq : List.ofFn (fun i : Fin n ↦ (s i).natAbs) = 1 :: Lfull := by
    refine List.ext_getElem (by simp [Lfull]; omega) fun idx h1 _ ↦ ?_
    rw [List.getElem_ofFn]
    cases idx with
    | zero => exact ht0
    | succ m =>
      have hm_lt : m < n - 1 := by simp at h1; omega
      simp only [List.getElem_cons_succ, Lfull]
      by_cases hm_mid : m < n - 2
      · rw [List.getElem_append_left (by simp [hm_mid]), List.getElem_ofFn]
        exact ht_mid ⟨m, hm_mid⟩
      · obtain rfl : m = n - 2 := by omega
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
        rw [show (⟨n - 2 + 1, by simpa using h1⟩ : Fin n) = ⟨n - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact ht_last
  exact e1.trans (e2.trans ((ofFnPiZModEquiv _).trans
    ((listPiZModCongr hlist_eq).trans
      ((piZModConsEquiv 1 Lfull).trans (dropZModOneAddEquiv _)))))

/-- Explicit additive isomorphism decomposing `(hingeGraph k).criticalGroup` (`2 ≤ n`,
`∀ i, 3 ≤ k i`) into the product of `n - 2` small invariant-factor cyclic groups
`ZMod (hingeSmallFactor (k - 1) r)` and the large cyclic factor `ZMod (hingeLargeFactor k)`. -/
noncomputable def criticalGroup_hingeGraph_equiv {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    (hingeGraph k).criticalGroup ≃+
      (∀ r : Fin (n - 2), ZMod (hingeSmallFactor (fun i ↦ k i - 1) r)) ×
        ZMod (hingeLargeFactor k) :=
  (criticalGroupHingeGraphListEquiv hn hk).trans
    ((piZModAppendSingletonEquiv (List.ofFn (hingeSmallFactor (fun i ↦ k i - 1)))
      (hingeLargeFactor k)).trans
      ((ofFnPiZModEquiv (hingeSmallFactor (fun i ↦ k i - 1))).symm.prodCongr (AddEquiv.refl _)))

/-- Canonical invariant-factor list of `(hingeGraph k).criticalGroup` for `2 ≤ n` and
`∀ i, 3 ≤ k i`. -/
theorem invariantFactors_criticalGroup_hingeGraph {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    AddCommGroup.invariantFactors (hingeGraph k).criticalGroup =
      (List.ofFn (hingeSmallFactor (fun i ↦ k i - 1)) ++
        [hingeLargeFactor k]).filter (1 < ·) := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  set Lfull : List ℕ := List.ofFn (hingeSmallFactor d) ++ [hingeLargeFactor k]
  have hLfull_pos : ∀ x ∈ Lfull, 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx1; exact hingeSmallFactor_pos hd_pos r
    · rw [List.mem_singleton.mp hx2]
      exact Nat.zero_lt_of_lt (one_lt_hingeLargeFactor (by omega) hk)
  have hpair_full : Lfull.Pairwise (· ∣ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]; intro a b _ hb hab
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact hingeSmallFactor_dvd_le hd_pos hab.le
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx; rw [List.mem_singleton.mp hy]
      exact hingeSmallFactor_dvd_hingeLargeFactor hn hk r
  have hchain : AddCommGroup.IsInvariantFactorChain (Lfull.filter (1 < ·)) := by
    rw [AddCommGroup.isInvariantFactorChain_iff]
    exact ⟨fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2,
      List.Pairwise.isChain (hpair_full.filter (1 < ·))⟩
  rw [AddCommGroup.invariantFactors_eq_iff]
  exact ⟨hchain, ⟨(criticalGroupHingeGraphListEquiv hn hk).trans
    (piZModFilterOneLtEquiv Lfull hLfull_pos)⟩⟩

/-- For three base cycles (`n = 3`), the unique small invariant-factor step quotient equals the
3-tuple greatest common divisor `gcd(k_0 - 1, k_1 - 1, k_2 - 1)`. -/
theorem hingeSmallFactor_three (k : Fin 3 → ℕ) :
    hingeSmallFactor (fun i ↦ k i - 1) 0 = Finset.univ.gcd (fun i : Fin 3 ↦ k i - 1) := by
  rw [hingeSmallFactor_apply]
  change subsetProdGcd (fun i : Fin 3 ↦ k i - 1) 1 /
    subsetProdGcd (fun i : Fin 3 ↦ k i - 1) 0 = _
  rw [subsetProdGcd_one, subsetProdGcd_zero, Nat.div_one]

/-- Three-cycle specialization: `(hingeGraph k).criticalGroup` (`k : Fin 3 → ℕ`, `∀ i, 3 ≤ k i`)
is isomorphic to `ZMod (gcd(k_0 - 1, k_1 - 1, k_2 - 1)) × ZMod (hingeLargeFactor k)`. -/
noncomputable def criticalGroup_hingeGraph_three_equiv {k : Fin 3 → ℕ}
    (hk : ∀ i : Fin 3, 3 ≤ k i) :
    (hingeGraph k).criticalGroup ≃+
      ZMod (Finset.univ.gcd (fun i : Fin 3 ↦ k i - 1)) × ZMod (hingeLargeFactor k) :=
  (criticalGroupHingeGraphListEquiv (by decide : 2 ≤ 3) hk).trans
    ((piZModConsEquiv (hingeSmallFactor (fun i ↦ k i - 1) 0) [hingeLargeFactor k]).trans
      (((ZMod.ringEquivCongr (hingeSmallFactor_three k)).toAddEquiv).prodCongr
        (piZModSingletonEquiv (hingeLargeFactor k))))

/-- Concrete witness on `H_{4,4,6}` (`k = ![5, 5, 7]`, two pentagons and one heptagon): the
critical group has invariant factors `[2, 80]`, exhibiting a split factor of order `2` with no
triangle base cycles. -/
theorem invariantFactors_criticalGroup_H446 :
    AddCommGroup.invariantFactors (hingeGraph ![5, 5, 7]).criticalGroup = [2, 80] := by
  have hk : ∀ i : Fin 3, 3 ≤ (![5, 5, 7] : Fin 3 → ℕ) i := by decide
  rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 3) hk]
  simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]
  decide

private def zmodEmbedHom {m a : ℕ} (hm : 0 < m) (hdvd : m ∣ a) : ZMod m →+ ZMod a where
  toFun x := (((a / m) * x.val : ℕ) : ZMod a)
  map_zero' := by have : NeZero m := ⟨hm.ne'⟩; simp
  map_add' x y := by
    have : NeZero m := ⟨hm.ne'⟩; rw [ZMod.val_add]
    set q := (x.val + y.val) / m
    have hmul : (a / m) * (x.val + y.val) = a * q + (a / m) * ((x.val + y.val) % m) := by
      calc (a / m) * (x.val + y.val)
          = (a / m) * (m * q + (x.val + y.val) % m) := by rw [Nat.div_add_mod]
        _ = ((a / m) * m) * q + (a / m) * ((x.val + y.val) % m) := by ring
        _ = a * q + (a / m) * ((x.val + y.val) % m) := by rw [Nat.div_mul_cancel hdvd]
    have hcast : (((a / m) * (x.val + y.val) : ℕ) : ZMod a) =
        (((a / m) * ((x.val + y.val) % m) : ℕ) : ZMod a) := by
      rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [← hcast, Nat.mul_add, Nat.cast_add]

private lemma zmodEmbedHom_injective {m a : ℕ} (ha : 0 < a) (hm : 0 < m) (hdvd : m ∣ a) :
    Function.Injective (zmodEmbedHom hm hdvd) := by
  have : NeZero m := ⟨hm.ne'⟩; rw [injective_iff_map_eq_zero]
  intro x hx; change (((a / m) * x.val : ℕ) : ZMod a) = 0 at hx
  rw [ZMod.natCast_eq_zero_iff] at hx
  have hmul_eq : (a / m) * m = a := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < a / m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul_eq; omega
  exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt
    ((Nat.mul_dvd_mul_iff_left hq_pos).mp (hmul_eq.symm ▸ hx)) (ZMod.val_lt x))

private lemma lcm_dvd_hingeSmallFactor_last_of_card_three {ι : Type*} {n : ℕ} (hn : 3 ≤ n)
    {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) (F : Finset ι) (g : ι → ℕ) (hg : ∀ q ∈ F, g q ≠ 0)
    (h3 : ∀ q ∈ F, ∀ p : ℕ, p.Prime → ∀ e : ℕ, p ^ e ∣ g q →
      ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ x ∈ S, p ^ e ∣ k x - 1) :
    F.lcm g ∣ hingeSmallFactor (fun i ↦ k i - 1) ⟨n - 3, by omega⟩ := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  let r₀ : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hS_ne : hingeSmallFactor d r₀ ≠ 0 := (hingeSmallFactor_pos hd_pos r₀).ne'
  rw [← Nat.factorization_le_iff_dvd (Finset.lcm_ne_zero_iff.mpr hg) hS_ne]; intro p
  by_cases hp_zero : (F.lcm g).factorization p = 0
  · rw [hp_zero]; exact Nat.zero_le _
  have hp_prime : p.Prime := by
    by_contra hnot; exact hp_zero (Nat.factorization_eq_zero_of_not_prime (F.lcm g) hnot)
  have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hF0 ↦ by
    rw [hF0, Finset.lcm_empty, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hp_zero
    exact hp_zero rfl
  obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_sup F hF_ne (fun q ↦ (g q).factorization p)
  rw [← Finset.factorization_lcm hg p] at hq_eq
  obtain ⟨S, hS_card, hS_dvd⟩ := h3 q hq p hp_prime ((F.lcm g).factorization p)
    ((hp_prime.pow_dvd_iff_le_factorization (hg q hq)).mpr hq_eq.le)
  exact (hp_prime.pow_dvd_iff_le_factorization hS_ne).mp
    (dvd_hingeSmallFactor_of_card_dvd hd_pos hS_dvd r₀ (by change n - S.card ≤ n - 3; omega))

private lemma exists_addOrderOf_eq_of_dvd_hingeLargeFactor {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i, 3 ≤ k i) {c : ℕ} (hc : 0 < c) (hdvd : c ∣ hingeLargeFactor k) :
    ∃ g : (hingeGraph k).criticalGroup, addOrderOf g = c := by
  have hL_pos : 0 < hingeLargeFactor k :=
    Nat.zero_lt_of_lt (one_lt_hingeLargeFactor (by omega) hk)
  let e := criticalGroup_hingeGraph_equiv hn hk
  let φ : ZMod c →+ (hingeGraph k).criticalGroup :=
    { toFun := fun x ↦ e.symm (0, zmodEmbedHom hc hdvd x), map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [map_add, ← map_add e.symm, Prod.mk_add_mk, add_zero] }
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    zmodEmbedHom_injective hL_pos hc hdvd (congrArg Prod.snd (e.symm.injective hxy))
  exact ⟨φ 1, by rw [addOrderOf_injective φ hφ_inj 1, ZMod.addOrderOf_one]⟩

private lemma exists_injective_zmod_prod_of_dvd {n : ℕ} (hn : 3 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i, 3 ≤ k i) {L : ℕ} (hL : 0 < L)
    (hsmall : L ∣ hingeSmallFactor (fun i ↦ k i - 1) ⟨n - 3, by omega⟩)
    (hlarge : L ∣ hingeLargeFactor k) :
    ∃ f : (ZMod L × ZMod L) →+ (hingeGraph k).criticalGroup, Function.Injective f := by
  have hd_pos : ∀ i : Fin n, 0 < k i - 1 := fun i ↦ by have := hk i; omega
  let r₀ : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hS_pos : 0 < hingeSmallFactor (fun i ↦ k i - 1) r₀ := hingeSmallFactor_pos hd_pos r₀
  have hL_pos : 0 < hingeLargeFactor k :=
    Nat.zero_lt_of_lt (one_lt_hingeLargeFactor (by omega) hk)
  let e := criticalGroup_hingeGraph_equiv (by omega : 2 ≤ n) hk
  let f : (ZMod L × ZMod L) →+ (hingeGraph k).criticalGroup :=
    { toFun := fun p ↦
        e.symm (Pi.single r₀ (zmodEmbedHom hL hsmall p.1), zmodEmbedHom hL hlarge p.2)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.single_add]
        rw [← Prod.mk_add_mk, map_add] }
  refine ⟨f, fun _ _ hpq ↦ ?_⟩
  have heq := Prod.ext_iff.mp (e.symm.injective hpq)
  have h1 := congrFun heq.1 r₀; simp only [Pi.single_eq_same] at h1
  exact Prod.ext (zmodEmbedHom_injective hS_pos hL hsmall h1)
    (zmodEmbedHom_injective hL_pos hL hlarge heq.2)

/-- Theorem 4.6(i) (`\label{thm:diffcyclebasis}`, `arxiv.tex:838-839`): any collection `s` of at
least three identical base cycles of length `k₀` forces `(k₀ - 1)` to divide the top `s.card - 2`
small invariant factors `hingeSmallFactor` and `hingeLargeFactor k`, yielding embeddings of
`Fin (s.card - 2) → ZMod (k₀ - 1)` and `Fin (s.card - 1) → ZMod (k₀ - 1)` into
`(hingeGraph k).criticalGroup`. -/
theorem diffcyclebasis_item_one {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    (s : Finset (Fin n)) (hs : 3 ≤ s.card) {k₀ : ℕ} (hk₀ : ∀ i ∈ s, k i = k₀) :
    (∀ r : Fin (n - 2), n - s.card ≤ r.val →
        (k₀ - 1) ∣ hingeSmallFactor (fun i ↦ k i - 1) r) ∧
      (k₀ - 1) ∣ hingeLargeFactor k ∧
      (∃ f : (Fin (s.card - 2) → ZMod (k₀ - 1)) →+ (hingeGraph k).criticalGroup,
        Function.Injective f) ∧
      (∃ g : (Fin (s.card - 1) → ZMod (k₀ - 1)) →+ (hingeGraph k).criticalGroup,
        Function.Injective g) := by
  have hs_le : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hn2 : 2 ≤ n := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hm_pos : 0 < k₀ - 1 := by have := hk i₀; have := hk₀ i₀ hi₀; omega
  have hd_pos : ∀ i : Fin n, 0 < k i - 1 := fun i ↦ by have := hk i; omega
  have hsmall : ∀ r : Fin (n - 2), n - s.card ≤ r.val →
      (k₀ - 1) ∣ hingeSmallFactor (fun i ↦ k i - 1) r := fun r hr ↦
    dvd_hingeSmallFactor_of_card_dvd hd_pos (fun i hi ↦ by rw [hk₀ i hi]) r hr
  have hlarge : (k₀ - 1) ∣ hingeLargeFactor k :=
    (hsmall ⟨n - 3, by omega⟩ (by dsimp; omega)).trans
      (hingeSmallFactor_dvd_hingeLargeFactor hn2 hk ⟨n - 3, by omega⟩)
  have hL_pos : 0 < hingeLargeFactor k :=
    Nat.zero_lt_of_lt (one_lt_hingeLargeFactor (by omega) hk)
  let e := criticalGroup_hingeGraph_equiv hn2 hk
  let embSmall : (r : Fin (n - 2)) → (hr : n - s.card ≤ r.val) →
      ZMod (k₀ - 1) →+ ZMod (hingeSmallFactor (fun i ↦ k i - 1) r) :=
    fun r hr ↦ zmodEmbedHom hm_pos (hsmall r hr)
  let embLarge := zmodEmbedHom hm_pos hlarge
  let slice : (Fin (s.card - 2) → ZMod (k₀ - 1)) →+
      (∀ r : Fin (n - 2), ZMod (hingeSmallFactor (fun i ↦ k i - 1) r)) :=
    { toFun := fun c r ↦ if h : n - s.card ≤ r.val then
        embSmall r h (c ⟨r.val - (n - s.card), by have := r.isLt; omega⟩) else 0
      map_zero' := by
        ext r; by_cases h : n - s.card ≤ r.val
        · simp only [Pi.zero_apply, h, ↓reduceDIte, map_zero]
        · simp only [Pi.zero_apply, h, ↓reduceDIte]
      map_add' := fun _ _ ↦ by
        ext r; by_cases h : n - s.card ≤ r.val
        · simp only [Pi.add_apply, h, ↓reduceDIte, map_add]
        · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero] }
  have hslice_inj : Function.Injective slice := fun _ _ hc ↦ by
    ext j; let r : Fin (n - 2) := ⟨n - s.card + j.val, by have := j.isLt; omega⟩
    have hr_ge : n - s.card ≤ r.val := by dsimp [r]; omega
    have hcon := congrFun hc r
    simp only [slice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, r, hr_ge, ↓reduceDIte] at hcon
    rw [show (⟨n - s.card + j.val - (n - s.card), by have := j.isLt; omega⟩ :
        Fin (s.card - 2)) = j from Fin.ext (by dsimp; omega)] at hcon
    exact zmodEmbedHom_injective (hingeSmallFactor_pos hd_pos r) hm_pos (hsmall r hr_ge) hcon
  let f : (Fin (s.card - 2) → ZMod (k₀ - 1)) →+ (hingeGraph k).criticalGroup :=
    { toFun := fun c ↦ e.symm (slice c, 0), map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [map_add, ← map_add e.symm, Prod.mk_add_mk, add_zero] }
  let proj : (Fin (s.card - 1) → ZMod (k₀ - 1)) →+ (Fin (s.card - 2) → ZMod (k₀ - 1)) :=
    { toFun := fun c j ↦ c ⟨j.val, by have := j.isLt; omega⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let g : (Fin (s.card - 1) → ZMod (k₀ - 1)) →+ (hingeGraph k).criticalGroup :=
    { toFun := fun c ↦ e.symm (slice (proj c), embLarge (c ⟨s.card - 2, by omega⟩))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        rw [map_add proj, map_add slice, Pi.add_apply, map_add embLarge, ← Prod.mk_add_mk,
          map_add e.symm] }
  refine ⟨hsmall, hlarge, ⟨f, fun _ _ hc ↦
    hslice_inj (Prod.ext_iff.mp (e.symm.injective hc)).1⟩, ⟨g, fun _ _ hc ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (e.symm.injective hc)
  have hp := hslice_inj h1; ext j
  by_cases hj : j.val < s.card - 2
  · simpa [proj, show (⟨(⟨j.val, hj⟩ : Fin (s.card - 2)).val, by omega⟩ :
      Fin (s.card - 1)) = j from Fin.ext rfl] using congrFun hp ⟨j.val, hj⟩
  · rw [show (⟨s.card - 2, by omega⟩ : Fin (s.card - 1)) = j from
      Fin.ext (by dsimp; have := j.isLt; omega)] at h2
    exact zmodEmbedHom_injective hL_pos hm_pos hlarge h2

private lemma hingeGraph_lcm_large_and_prod {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    {L : ℕ} (hL : 0 < L) (hn2_eq : n = 2 → L = 1)
    (hsmall : ∀ hn3 : 3 ≤ n, L ∣ hingeSmallFactor (fun i ↦ k i - 1) ⟨n - 3, by omega⟩) :
    (2 ≤ n → L ∣ hingeLargeFactor k) ∧
      (2 ≤ n → ∃ f : (ZMod L × ZMod L) →+ (hingeGraph k).criticalGroup,
        Function.Injective f) := by
  have hlarge : 2 ≤ n → L ∣ hingeLargeFactor k := fun hn2 ↦ by
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · rw [hn2_eq rfl]; exact one_dvd _
    · exact (hsmall hn3).trans (hingeSmallFactor_dvd_hingeLargeFactor hn2 hk ⟨n - 3, by omega⟩)
  refine ⟨hlarge, fun hn2 ↦ ?_⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have : Subsingleton (ZMod L × ZMod L) := by rw [hn2_eq rfl]; infer_instance
    exact ⟨0, fun x y _ ↦ Subsingleton.elim x y⟩
  · exact exists_injective_zmod_prod_of_dvd hn3 hk hL (hsmall hn3) (hlarge hn2)

/-- Theorem 4.6(ii) (`\label{thm:diffcyclebasis}`, `arxiv.tex:842-848`): given distinct cycles
`a ≠ b` of length `t := k a`, `L := lcm_{k j ≠ t} gcd(k j - 1, t - 1)` divides `hingeSmallFactor`
at `n - 3` and `hingeLargeFactor k`, each `gcd(k j - 1, t - 1)` occurs as an element order, and
`ZMod L × ZMod L` embeds injectively into `(hingeGraph k).criticalGroup`. -/
theorem diffcyclebasis_item_two {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    {a b : Fin n} (hab : a ≠ b) (hkab : k a = k b) :
    let t := k a
    let L := (Finset.univ.filter fun j ↦ k j ≠ t).lcm (fun j ↦ Nat.gcd (k j - 1) (t - 1))
    (∀ hn3 : 3 ≤ n, L ∣ hingeSmallFactor (fun i ↦ k i - 1) ⟨n - 3, by omega⟩) ∧
      (2 ≤ n → L ∣ hingeLargeFactor k) ∧
      (∀ j : Fin n, k j ≠ t →
        ∃ g : (hingeGraph k).criticalGroup, addOrderOf g = Nat.gcd (k j - 1) (t - 1)) ∧
      (2 ≤ n → ∃ f : (ZMod L × ZMod L) →+ (hingeGraph k).criticalGroup, Function.Injective f) := by
  dsimp only []; set t := k a
  set F : Finset (Fin n) := Finset.univ.filter fun j ↦ k j ≠ t
  set L := F.lcm (fun j ↦ Nat.gcd (k j - 1) (t - 1))
  have ht_pos : 0 < t - 1 := by have := hk a; omega
  have hg_ne : ∀ j ∈ F, Nat.gcd (k j - 1) (t - 1) ≠ 0 :=
    fun _ _ ↦ Nat.gcd_ne_zero_right ht_pos.ne'
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr hg_ne)
  have hsmall : ∀ hn3 : 3 ≤ n, L ∣ hingeSmallFactor (fun i ↦ k i - 1) ⟨n - 3, by omega⟩ :=
    fun hn3 ↦ lcm_dvd_hingeSmallFactor_last_of_card_three hn3 hk F _ hg_ne
      fun j hj _ _ _ hpow ↦ by
        have hj_ne : k j ≠ t := (Finset.mem_filter.mp hj).2
        have hja : j ≠ a := fun h ↦ hj_ne (h ▸ rfl)
        have hjb : j ≠ b := fun h ↦ hj_ne (h ▸ hkab.symm)
        refine ⟨{a, b, j}, by
          rw [Finset.card_insert_of_notMem (by simp [hab, hja.symm]),
            Finset.card_insert_of_notMem (by simp [hjb.symm]), Finset.card_singleton],
              fun x hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hpow.trans (Nat.gcd_dvd_right _ _)
        · rw [← hkab]; exact hpow.trans (Nat.gcd_dvd_right _ _)
        · exact hpow.trans (Nat.gcd_dvd_left _ _)
  have hL2 : n = 2 → L = 1 := fun hn2 ↦ by
    subst hn2
    have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have hj_ne : k j ≠ t := (Finset.mem_filter.mp hj).2
      have hja : j ≠ a := fun h ↦ hj_ne (h ▸ rfl)
      have hjb : j ≠ b := fun h ↦ hj_ne (h ▸ hkab.symm)
      have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hja; have := Fin.val_ne_of_ne hjb
      omega
    simp [L, hF0]
  obtain ⟨hlarge, hprod⟩ := hingeGraph_lcm_large_and_prod hk hL_pos hL2 hsmall
  refine ⟨hsmall, hlarge, fun j hj ↦ ?_, hprod⟩
  have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  rw [Fintype.card_fin] at hlt
  exact exists_addOrderOf_eq_of_dvd_hingeLargeFactor (by omega) hk
    (Nat.pos_of_ne_zero (hg_ne j hjF)) ((Finset.dvd_lcm hjF).trans (hlarge (by omega)))

/-- Theorem 4.6(iii) (`\label{thm:diffcyclebasis}`, `arxiv.tex:845-848`): for a unique cycle
length `k i` (`∀ j ≠ i, k j ≠ k i`), `L := lcm gcd(k i - 1, gcd(k p.1 - 1, k p.2 - 1))` over
`(Finset.univ.erase i).offDiag` divides `hingeSmallFactor` at `n - 3` and `hingeLargeFactor k`,
each triple gcd occurs as an element order, and `ZMod L × ZMod L` embeds injectively into
`(hingeGraph k).criticalGroup`. -/
theorem diffcyclebasis_item_three {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    (i : Fin n) (huniq : ∀ j ≠ i, k j ≠ k i) :
    let L := ((Finset.univ.erase i).offDiag).lcm
      (fun p ↦ Nat.gcd (k i - 1) (Nat.gcd (k p.1 - 1) (k p.2 - 1)))
    (∀ hn3 : 3 ≤ n, L ∣ hingeSmallFactor (fun l ↦ k l - 1) ⟨n - 3, by omega⟩) ∧
      (2 ≤ n → L ∣ hingeLargeFactor k) ∧
      (∀ a ∈ Finset.univ.erase i, ∀ b ∈ Finset.univ.erase i, a ≠ b →
        ∃ g : (hingeGraph k).criticalGroup,
          addOrderOf g = Nat.gcd (k i - 1) (Nat.gcd (k a - 1) (k b - 1))) ∧
      (2 ≤ n → ∃ f : (ZMod L × ZMod L) →+ (hingeGraph k).criticalGroup, Function.Injective f) := by
  dsimp only []; set F := (Finset.univ.erase i).offDiag
  set L := F.lcm (fun p ↦ Nat.gcd (k i - 1) (Nat.gcd (k p.1 - 1) (k p.2 - 1)))
  have hki_pos : 0 < k i - 1 := by have := hk i; omega
  have hg_ne : ∀ p ∈ F, Nat.gcd (k i - 1) (Nat.gcd (k p.1 - 1) (k p.2 - 1)) ≠ 0 :=
    fun _ _ ↦ Nat.gcd_ne_zero_left hki_pos.ne'
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr hg_ne)
  have hsmall : ∀ hn3 : 3 ≤ n, L ∣ hingeSmallFactor (fun l ↦ k l - 1) ⟨n - 3, by omega⟩ :=
    fun hn3 ↦ lcm_dvd_hingeSmallFactor_last_of_card_three hn3 hk F _ hg_ne
      fun q hq _ _ _ hpow ↦ by
        obtain ⟨hq1, hq2, hq12⟩ := Finset.mem_offDiag.mp hq
        have h1i : i ≠ q.1 := (Finset.mem_erase.mp hq1).1.symm
        have h2i : i ≠ q.2 := (Finset.mem_erase.mp hq2).1.symm
        refine ⟨{i, q.1, q.2}, by
          rw [Finset.card_insert_of_notMem (by simp [h1i, h2i]),
            Finset.card_insert_of_notMem (by simp [hq12]), Finset.card_singleton], fun x hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hpow.trans (Nat.gcd_dvd_left _ _)
        · exact hpow.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
        · exact hpow.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hL2 : n = 2 → L = 1 := fun hn2 ↦ by
    subst hn2
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
    simp [L, F, hu]
  obtain ⟨hlarge, hprod⟩ := hingeGraph_lcm_large_and_prod hk hL_pos hL2 hsmall
  refine ⟨hsmall, hlarge, fun a ha b hb hab ↦ ?_, hprod⟩
  have hpF : (a, b) ∈ F := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  rw [Fintype.card_fin] at hlt
  exact exists_addOrderOf_eq_of_dvd_hingeLargeFactor (by omega) hk
    (Nat.pos_of_ne_zero (hg_ne (a, b) hpF)) ((Finset.dvd_lcm hpF).trans (hlarge (by omega)))

private lemma nonempty_addEquiv_pi_zmod_two_prod {G : Type*} [AddCommGroup G] [Finite G]
    {a b : ℕ} (hinv : AddCommGroup.invariantFactors G = [a, a, b]) :
    Nonempty (G ≃+ (Fin 2 → ZMod a) × ZMod b) := by
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  let e2 := (piZModConsEquiv a [a, b]).trans ((AddEquiv.refl _).prodCongr
    ((piZModConsEquiv a [b]).trans ((AddEquiv.refl _).prodCongr (piZModSingletonEquiv b))))
  let e3 : ZMod a × ZMod a × ZMod b ≃+ (Fin 2 → ZMod a) × ZMod b :=
    { toFun := fun p ↦ (![p.1, p.2.1], p.2.2), invFun := fun q ↦ (q.1 0, q.1 1, q.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      map_add' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl }
  exact ⟨e.trans ((listPiZModCongr hinv).trans (e2.trans e3))⟩

private lemma nonempty_addEquiv_prod_five {G : Type*} [AddCommGroup G] [Finite G]
    {a b c d m : ℕ} (hinv : AddCommGroup.invariantFactors G = [a, b, c, d, m]) :
    Nonempty (G ≃+ ZMod a × ZMod b × ZMod c × ZMod d × ZMod m) := by
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  exact ⟨e.trans ((listPiZModCongr hinv).trans ((piZModConsEquiv a [b, c, d, m]).trans
    ((AddEquiv.refl _).prodCongr ((piZModConsEquiv b [c, d, m]).trans
      ((AddEquiv.refl _).prodCongr ((piZModConsEquiv c [d, m]).trans
        ((AddEquiv.refl _).prodCongr ((piZModConsEquiv d [m]).trans
          ((AddEquiv.refl _).prodCongr (piZModSingletonEquiv m))))))))))⟩

/-- Example 4.7(i) (`arxiv.tex:858-859`): `k = ![3, 3, 3, 4, 6]` (`d = {2, 2, 2, 3, 5}`) has
invariant factors `[2, 182]` and critical group isomorphic to `ZMod 2 × ZMod 182`. -/
theorem example_4_7_i :
    let k : Fin 5 → ℕ := ![3, 3, 3, 4, 6]
    AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 182] ∧
      Nonempty ((hingeGraph k).criticalGroup ≃+ ZMod 2 × ZMod 182) := by
  dsimp only []; set k : Fin 5 → ℕ := ![3, 3, 3, 4, 6]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 182] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 5) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  refine ⟨hinv, ?_⟩
  rw [AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq, hinv,
    AddCommGroup.invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide : 1 < Nat.gcd 2 182)]
  decide

/-- Example 4.7(ii) (`arxiv.tex:861-863`): `k = ![3, 3, 5, 5, 6]` (`d = {2, 2, 4, 4, 5}`) has
invariant factors `[2, 2, 216]` and critical group isomorphic to `(Fin 2 → ZMod 2) × ZMod 216`. -/
theorem example_4_7_ii :
    let k : Fin 5 → ℕ := ![3, 3, 5, 5, 6]
    AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 216] ∧
      Nonempty ((hingeGraph k).criticalGroup ≃+ (Fin 2 → ZMod 2) × ZMod 216) := by
  dsimp only []; set k : Fin 5 → ℕ := ![3, 3, 5, 5, 6]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 216] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 5) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  exact ⟨hinv, nonempty_addEquiv_pi_zmod_two_prod hinv⟩

/-- Example 4.7(iii) (`arxiv.tex:865-866`): `k = ![3, 3, 4, 4, 13]` (`d = {2, 2, 3, 3, 12}`) has
invariant factors `[6, 198]` and critical group isomorphic to `(ZMod 2 × ZMod 3) × ZMod 198`. -/
theorem example_4_7_iii :
    let k : Fin 5 → ℕ := ![3, 3, 4, 4, 13]
    AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [6, 198] ∧
      Nonempty ((hingeGraph k).criticalGroup ≃+ (ZMod 2 × ZMod 3) × ZMod 198) := by
  dsimp only []; set k : Fin 5 → ℕ := ![3, 3, 4, 4, 13]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [6, 198] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 5) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  have h6 : Nonempty ((hingeGraph k).criticalGroup ≃+ ZMod 6 × ZMod 198) := by
    rw [AddCommGroup.nonempty_addEquiv_iff_invariantFactors_eq, hinv,
      AddCommGroup.invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide : 1 < Nat.gcd 6 198)]
    decide
  obtain ⟨e6⟩ := h6
  let e23 : ZMod 2 × ZMod 3 ≃+ ZMod 6 :=
    (ZMod.prodGcdLcmAddEquiv 2 3).trans
      (((ZMod.ringEquivCongr (by decide : Nat.gcd 2 3 = 1)).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr (by decide : Nat.lcm 2 3 = 6)).toAddEquiv).trans
        (dropZModOneAddEquiv (ZMod 6)))
  exact ⟨hinv, ⟨e6.trans (e23.symm.prodCongr (AddEquiv.refl _))⟩⟩

/-- Figure 13 (`pic2.pdf`, `arxiv.tex:898-913`): pushing `3` chips from `firstInternal 0` on
`k = ![4, 4]` via `consecutiveFiringVec ![4, 4] 0` (`2` at `s = 0`, `1` at `s = 1`), and pushing
`3` chips from `cycleInternal 2 ⟨1, _⟩` on `k = ![4, 4, 7]` via firing `[2, 4, 3, 2, 1]` along
cycle `2`, both yield `2 • Pi.single hingeX 1 + Pi.single hingeY 1`. -/
theorem fig_pic2_witness :
    let k₂ : Fin 2 → ℕ := ![4, 4]
    let k₃ : Fin 3 → ℕ := ![4, 4, 7]
    let r₃ : HingeVertex k₃ → ℤ := fun v ↦
      match v with | Sum.inr ⟨2, s⟩ => (![2, 4, 3, 2, 1] : Fin 5 → ℤ) s | _ => 0
    (hingeGraph k₂).chipFire (3 • Pi.single (firstInternal 0 (by decide)) 1)
        (consecutiveFiringVec k₂ 0) =
      2 • Pi.single hingeX 1 + Pi.single hingeY 1 ∧
    (hingeGraph k₃).chipFire (3 • Pi.single (cycleInternal 2 ⟨1, by decide⟩) 1) r₃ =
      2 • Pi.single hingeX 1 + Pi.single hingeY 1 := by
  dsimp only []; set k₂ : Fin 2 → ℕ := ![4, 4]; set k₃ : Fin 3 → ℕ := ![4, 4, 7]
  let r₃ : HingeVertex k₃ → ℤ := fun v ↦
    match v with | Sum.inr ⟨2, s⟩ => (![2, 4, 3, 2, 1] : Fin 5 → ℤ) s | _ => 0
  have hk₃ : ∀ i : Fin 3, 3 ≤ k₃ i := by decide
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.chipFire_def, lapMatrix_mulVec_consecutiveFiringVec k₂ 0 (by decide)]
    ext v; simp [k₂]; ring
  · ext v; rw [SimpleGraph.chipFire_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    rcases v with ((_ | _) | ⟨i, s⟩)
    · rw [SimpleGraph.lapMatrix_mulVec_apply, degree_hingeX hk₃, neighborFinset_hingeX hk₃,
        Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
      simp [Fin.sum_univ_three]; rfl
    · rw [SimpleGraph.lapMatrix_mulVec_apply, degree_hingeY hk₃, neighborFinset_hingeY hk₃,
        Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
      simp [Fin.sum_univ_three]; rfl
    · change 3 * (Pi.single (cycleInternal (k := k₃) 2 ⟨1, by decide⟩) (1 : ℤ) :
            HingeVertex k₃ → ℤ) (cycleInternal i s) -
          ((hingeGraph k₃).lapMatrix ℤ *ᵥ r₃) (cycleInternal i s) =
        (2 • (Pi.single hingeX (1 : ℤ) : HingeVertex k₃ → ℤ)) (cycleInternal i s) +
          (Pi.single hingeY (1 : ℤ) : HingeVertex k₃ → ℤ) (cycleInternal i s)
      rw [lapMatrix_mulVec_cycleInternal r₃ i s]
      fin_cases i
      · simp [r₃]
      · simp [r₃]
      · simp only [Pi.single_apply]; fin_cases s <;> decide

private lemma sum_hingeSweep_single_internal {n : ℕ} {k : Fin n → ℕ}
    (i₀ : Fin n) (s₀ : Fin (k i₀ - 2)) (l : Fin n) :
    (∑ s : Fin (k l - 2), (k l - 2 - s.val : ℤ) *
        (Pi.single (cycleInternal (k := k) i₀ s₀) (1 : ℤ) : HingeVertex k → ℤ)
          (cycleInternal l s)) =
      if l = i₀ then (k i₀ - 2 - s₀.val : ℤ) else 0 := by
  by_cases hl : l = i₀
  · subst hl
    rw [Finset.sum_eq_single s₀ (fun t _ hts ↦ by
      simp [show cycleInternal (k := k) l t ≠ cycleInternal l s₀ from fun h ↦
        hts (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  · rw [Finset.sum_eq_zero fun t _ ↦ by simp [hl]]; simp [hl]

private lemma hingeSweepVec_deltaDivisor_internal {n : ℕ} {k : Fin n → ℕ}
    (i₁ i₂ : Fin n) (s₁ : Fin (k i₁ - 2)) (s₂ : Fin (k i₂ - 2)) (l : Fin n) :
    hingeSweepVec k
        (SimpleGraph.deltaDivisor (cycleInternal (k := k) i₁ s₁) (cycleInternal i₂ s₂)).1 l =
      (if l = i₁ then (k i₁ - 2 - s₁.val : ℤ) else 0) -
        (if l = i₂ then (k i₂ - 2 - s₂.val : ℤ) else 0) := by
  simp only [hingeSweepVec_apply, SimpleGraph.coe_deltaDivisor, Pi.sub_apply,
    Pi.single_eq_of_ne (show hingeX ≠ cycleInternal (k := k) i₁ s₁ by simp),
    Pi.single_eq_of_ne (show hingeX ≠ cycleInternal (k := k) i₂ s₂ by simp),
    sub_zero, mul_sub, Finset.sum_sub_distrib,
    sum_hingeSweep_single_internal i₁ s₁ l, sum_hingeSweep_single_internal i₂ s₂ l]

private lemma addOrderOf_mk_intCokernel_eq_prime {n : ℕ} {k : Fin n → ℕ} {p : ℕ}
    [Fact p.Prime] {v w : Fin n → ℤ} (hmul : (p : ℕ) • v = hingeCoreMatrix k *ᵥ w)
    (hnot : ∀ u : Fin n → ℤ, hingeCoreMatrix k *ᵥ u ≠ v) :
    addOrderOf (Submodule.Quotient.mk v : Matrix.intCokernel (hingeCoreMatrix k)) = p :=
  addOrderOf_eq_prime
    (by change Submodule.Quotient.mk ((p : ℕ) • v) = 0
        rw [hmul, Submodule.Quotient.mk_eq_zero]; exact ⟨w, rfl⟩)
    (fun h0 ↦ by rw [Submodule.Quotient.mk_eq_zero] at h0; obtain ⟨u, hu⟩ := h0; exact hnot u hu)

/-- Figure 14 (`figtoday.pdf`, `arxiv.tex:945-950`): on `H_{2,6,6}` (`k = ![3, 7, 7]`),
`3 • hingeEtaDiv k 1 2` is linearly equivalent to `deltaDivisor` between the middle internal
vertices `cycleInternal 1 ⟨2, _⟩` and `cycleInternal 2 ⟨2, _⟩`, and has additive order `2`. -/
theorem fig_today_witness_H266 :
    let k : Fin 3 → ℕ := ![3, 7, 7]
    have hk : ∀ i : Fin 3, 3 ≤ k i := by decide
    let D : SimpleGraph.degZeroDivisors (HingeVertex k) :=
      SimpleGraph.deltaDivisor (cycleInternal (k := k) 1 ⟨2, by decide⟩)
        (cycleInternal (k := k) 2 ⟨2, by decide⟩)
    (hingeGraph_connected k).toCriticalGroup (3 • hingeEtaDiv k 1 2 (hk 1) (hk 2)) =
        (hingeGraph_connected k).toCriticalGroup D ∧
      addOrderOf ((hingeGraph_connected k).toCriticalGroup D) = 2 := by
  dsimp only []; set k : Fin 3 → ℕ := ![3, 7, 7]; have hk : ∀ i : Fin 3, 3 ≤ k i := by decide
  let D : SimpleGraph.degZeroDivisors (HingeVertex k) :=
    SimpleGraph.deltaDivisor (cycleInternal (k := k) 1 ⟨2, by decide⟩)
      (cycleInternal (k := k) 2 ⟨2, by decide⟩)
  have himg : hingeCriticalGroupEquiv k hk ((hingeGraph_connected k).toCriticalGroup D) =
      Submodule.Quotient.mk (![0, 3, -3] : Fin 3 → ℤ) := by
    rw [hingeCriticalGroupEquiv_toCriticalGroup]; congr 1
    ext i; rw [hingeSweepVec_deltaDivisor_internal 1 2]; fin_cases i <;> decide
  have heq : (hingeGraph_connected k).toCriticalGroup (3 • hingeEtaDiv k 1 2 (hk 1) (hk 2)) =
      (hingeGraph_connected k).toCriticalGroup D := by
    apply (hingeCriticalGroupEquiv k hk).injective
    rw [map_nsmul, map_nsmul, hingeCriticalGroupEquiv_hingeEtaDiv, himg,
      show (3 : ℕ) • (Submodule.Quotient.mk (Pi.single (2 : Fin 3) 1 - Pi.single 1 1) :
          Matrix.intCokernel (hingeCoreMatrix k)) =
        Submodule.Quotient.mk ((3 : ℕ) • (Pi.single (2 : Fin 3) 1 - Pi.single 1 1)) from rfl,
      Submodule.Quotient.eq]
    refine ⟨![0, -1, 1], by rw [mulVecLin_apply,
      hingeCoreMatrix_def]; ext i; fin_cases i <;> decide⟩
  refine ⟨heq, ?_⟩
  rw [← AddEquiv.addOrderOf_eq (hingeCriticalGroupEquiv k hk), himg]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_mk_intCokernel_eq_prime (w := ![0, 1, -1])
    (by rw [hingeCoreMatrix_def]; ext i; fin_cases i <;> decide) fun p hp ↦ ?_
  have hp0 := congrFun hp 0; have hp1 := congrFun hp 1
  simp [mulVec, dotProduct, Fin.sum_univ_three, k] at hp0 hp1; omega

/-- Figure 15 (`fignew.pdf`, `arxiv.tex:960-965`): on `H_{2,3,6,6}` (`k = ![3, 4, 7, 7]`), the
critical group has exact invariant factors `[6, 78]`, `deltaDivisor` at index `2` between cycles
`3` and `2` has additive order `2`, and `deltaDivisor` at index `1` between cycles `3` and `2`
has additive order `3`. -/
theorem fig_new_witness_H2366 :
    let k : Fin 4 → ℕ := ![3, 4, 7, 7]
    AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [6, 78] ∧
      addOrderOf ((hingeGraph_connected k).toCriticalGroup
        (SimpleGraph.deltaDivisor (cycleInternal (k := k) 3 ⟨2, by decide⟩)
          (cycleInternal (k := k) 2 ⟨2, by decide⟩))) = 2 ∧
      addOrderOf ((hingeGraph_connected k).toCriticalGroup
        (SimpleGraph.deltaDivisor (cycleInternal (k := k) 3 ⟨1, by decide⟩)
          (cycleInternal (k := k) 2 ⟨1, by decide⟩))) = 3 := by
  dsimp only []; set k : Fin 4 → ℕ := ![3, 4, 7, 7]; have hk : ∀ i : Fin 4, 3 ≤ k i := by decide
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [6, 78] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 4) hk]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  refine ⟨hinv, ?_, ?_⟩
  · rw [← AddEquiv.addOrderOf_eq (hingeCriticalGroupEquiv k hk),
      hingeCriticalGroupEquiv_toCriticalGroup, show hingeSweepVec k _ = (![0, 0, -3, 3] : Fin 4 → ℤ)
        from by ext i; rw [hingeSweepVec_deltaDivisor_internal 3 2]; fin_cases i <;> decide]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine addOrderOf_mk_intCokernel_eq_prime (w := ![0, 0, -1, 1])
      (by rw [hingeCoreMatrix_def]; ext i; fin_cases i <;> decide) fun p hp ↦ ?_
    have hp0 := congrFun hp 0; have hp2 := congrFun hp 2
    simp [mulVec, dotProduct, Fin.sum_univ_four, k] at hp0 hp2; omega
  · rw [← AddEquiv.addOrderOf_eq (hingeCriticalGroupEquiv k hk),
      hingeCriticalGroupEquiv_toCriticalGroup, show hingeSweepVec k _ = (![0, 0, -4, 4] : Fin 4 → ℤ)
        from by ext i; rw [hingeSweepVec_deltaDivisor_internal 3 2]; fin_cases i <;> decide]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine addOrderOf_mk_intCokernel_eq_prime (w := ![0, 0, -2, 2])
      (by rw [hingeCoreMatrix_def]; ext i; fin_cases i <;> decide) fun p hp ↦ ?_
    have hp1 := congrFun hp 1; have hp2 := congrFun hp 2
    simp [mulVec, dotProduct, Fin.sum_univ_four, k] at hp1 hp2; omega

private lemma not_nonempty_addEquiv_of_card_ne {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (h : Nat.card G ≠ Nat.card H) : ¬ Nonempty (G ≃+ H) :=
  fun ⟨e⟩ ↦ h (Nat.card_congr e.toEquiv)

private lemma hingeGraph_rank_and_card_of_inv {n : ℕ} {k : Fin n → ℕ} {L : List ℕ}
    (hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = L) :
    AddGroup.rank (hingeGraph k).criticalGroup = L.length ∧
      Nat.card (hingeGraph k).criticalGroup = L.prod :=
  ⟨by rw [AddCommGroup.rank_eq_length_invariantFactors, hinv],
    by rw [← AddCommGroup.prod_invariantFactors (hingeGraph k).criticalGroup, hinv]⟩

/-- Counterexample `H_{4,6,12}` (`k = ![5, 7, 13]`, `d = [4, 6, 12]`) refuting Theorem 4.9
(`\label{thm:critical}`, `arxiv.tex:1001-1008`): invariant factors `[2, 216]`, rank `2`, and order
`432`, whereas Theorem 4.9 predicts `(ZMod 2 × ZMod 2 × ZMod 2) × ZMod 216` of order `1728`. -/
theorem critical_counterexample_H4_6_12 :
    let k : Fin 3 → ℕ := ![5, 7, 13]
    Function.Injective k ∧
      (∀ i : Fin 3, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 216] ∧
      AddGroup.rank (hingeGraph k).criticalGroup = 2 ∧
      Nat.card (hingeGraph k).criticalGroup = 432 ∧
      ¬ Nonempty ((hingeGraph k).criticalGroup ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 216) := by
  dsimp only []; set k : Fin 3 → ℕ := ![5, 7, 13]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 216] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 3) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  obtain ⟨hrank, hcard⟩ := hingeGraph_rank_and_card_of_inv hinv
  exact ⟨by decide, by decide, hingeGraph_connected k, hinv, hrank, hcard,
    not_nonempty_addEquiv_of_card_ne (by simp [hcard])⟩

/-- Direct Case-2 negation disproof of Theorem 4.9 (`\label{thm:critical}`) on `H_{4,6,12}`. -/
theorem not_thm_critical_H4_6_12 :
    ¬ Nonempty ((hingeGraph ![5, 7, 13]).criticalGroup ≃+
      (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 216) :=
  critical_counterexample_H4_6_12.2.2.2.2.2.2

/-- Counterexample `H_{6,10,15,30}` (`k = ![7, 11, 16, 31]`, `d = [6, 10, 15, 30]`) refuting
Theorem 4.9 (`\label{thm:critical}`, `arxiv.tex:1001-1008`): invariant factors `[30, 1230]`,
rank `2`, and order `36900`, whereas Theorem 4.9 predicts
`(ZMod 6 × ZMod 10 × ZMod 15 × ZMod 30) × ZMod 1230`. -/
theorem critical_counterexample_H6_10_15_30 :
    let k : Fin 4 → ℕ := ![7, 11, 16, 31]
    Function.Injective k ∧
      (∀ i : Fin 4, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [30, 1230] ∧
      AddGroup.rank (hingeGraph k).criticalGroup = 2 ∧
      Nat.card (hingeGraph k).criticalGroup = 36900 ∧
      ¬ Nonempty ((hingeGraph k).criticalGroup ≃+
        (ZMod 6 × ZMod 10 × ZMod 15 × ZMod 30) × ZMod 1230) := by
  dsimp only []; set k : Fin 4 → ℕ := ![7, 11, 16, 31]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [30, 1230] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 4) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  obtain ⟨hrank, hcard⟩ := hingeGraph_rank_and_card_of_inv hinv
  exact ⟨by decide, by decide, hingeGraph_connected k, hinv, hrank, hcard,
    not_nonempty_addEquiv_of_card_ne (by simp [hcard])⟩

/-- Direct Case-2 negation disproof of Theorem 4.9 (`\label{thm:critical}`) on `H_{6,10,15,30}`.
-/
theorem not_thm_critical_H6_10_15_30 :
    ¬ Nonempty ((hingeGraph ![7, 11, 16, 31]).criticalGroup ≃+
      (ZMod 6 × ZMod 10 × ZMod 15 × ZMod 30) × ZMod 1230) :=
  critical_counterexample_H6_10_15_30.2.2.2.2.2.2

/-- Counterexample `H_{4,4,6,6,12,12}` (`k = ![5, 5, 7, 7, 13, 13]`, `d = [4, 4, 6, 6, 12, 12]`)
refuting Theorem 4.9 (`\label{thm:critical}`, `arxiv.tex:1001-1008`): invariant factors
`[2, 2, 12, 12, 288]`, rank `5`, and order `165888`, whereas Theorem 4.9 predicts
`(ZMod 4 × ZMod 6 × ZMod 12) × ZMod 288` of rank `4` and order `82944`. -/
theorem critical_counterexample_H4_4_6_6_12_12 :
    let k : Fin 6 → ℕ := ![5, 5, 7, 7, 13, 13]
    (∀ i : Fin 6, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 12, 12, 288] ∧
      AddGroup.rank (hingeGraph k).criticalGroup = 5 ∧
      Nat.card (hingeGraph k).criticalGroup = 165888 ∧
      ¬ Nonempty ((hingeGraph k).criticalGroup ≃+ (ZMod 4 × ZMod 6 × ZMod 12) × ZMod 288) := by
  dsimp only []; set k : Fin 6 → ℕ := ![5, 5, 7, 7, 13, 13]
  have hinv :
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 12, 12, 288] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 6) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  obtain ⟨hrank, hcard⟩ := hingeGraph_rank_and_card_of_inv hinv
  exact ⟨by decide, hingeGraph_connected k, hinv, hrank, hcard,
    not_nonempty_addEquiv_of_card_ne (by simp [hcard])⟩

/-- Direct Case-2 negation disproof of Theorem 4.9 (`\label{thm:critical}`) on
`H_{4,4,6,6,12,12}`. -/
theorem not_thm_critical_H4_4_6_6_12_12 :
    ¬ Nonempty ((hingeGraph ![5, 5, 7, 7, 13, 13]).criticalGroup ≃+
      (ZMod 4 × ZMod 6 × ZMod 12) × ZMod 288) :=
  critical_counterexample_H4_4_6_6_12_12.2.2.2.2.2

/-- Positive standing-hypothesis witness on `H_{4,5,6}` (`k = ![5, 6, 7]`): pairwise distinct
cycle lengths `≥ 3`, connected hinge graph, cyclic critical group of invariant factors `[194]`,
and minimal generator rank `1`. -/
theorem diffcyclebasis_three_witness_H456 :
    let k : Fin 3 → ℕ := ![5, 6, 7]
    Function.Injective k ∧
      (∀ i : Fin 3, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [194] ∧
      AddGroup.rank (hingeGraph k).criticalGroup = 1 := by
  dsimp only []; set k : Fin 3 → ℕ := ![5, 6, 7]
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [194] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 3) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  exact ⟨by decide, by decide, hingeGraph_connected k, hinv,
    (hingeGraph_rank_and_card_of_inv hinv).1⟩

/-- Example 4.10 (`arxiv.tex:1053-1066`): on `k = ![5, 5, 5, 7, 7, 25, 8]`
(`d = {4, 4, 4, 6, 6, 24, 7}`), `Δ_6 = 2304`, `|K(H)| = 877824`, and the critical group has
invariant factors `[2, 2, 4, 12, 4572]`. -/
theorem example_4_10_H4_4_4_6_6_24_7 :
    let k : Fin 7 → ℕ := ![5, 5, 5, 7, 7, 25, 8]
    (∀ i : Fin 7, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      subsetProdGcd (fun i ↦ k i - 1) 6 = 2304 ∧
      Nat.card (hingeGraph k).criticalGroup = 877824 ∧
      AddCommGroup.invariantFactors (hingeGraph k).criticalGroup = [2, 2, 4, 12, 4572] ∧
      Nonempty ((hingeGraph k).criticalGroup ≃+
        ZMod 2 × ZMod 2 × ZMod 4 × ZMod 12 × ZMod 4572) := by
  dsimp only []; set k : Fin 7 → ℕ := ![5, 5, 5, 7, 7, 25, 8]
  have hsub : subsetProdGcd (fun i ↦ k i - 1) 6 = 2304 := by
    rw [subsetProdGcd_sub_one_eq_gcd_erase_prod (by decide : 1 ≤ 7)]; decide
  have hinv : AddCommGroup.invariantFactors (hingeGraph k).criticalGroup =
      [2, 2, 4, 12, 4572] := by
    rw [invariantFactors_criticalGroup_hingeGraph (by decide : 2 ≤ 7) (by decide)]
    simp only [hingeSmallFactor_def, hingeLargeFactor_def, subsetProdGcd_def]; decide
  exact ⟨by decide, hingeGraph_connected k, hsub,
    (hingeGraph_rank_and_card_of_inv hinv).2, hinv, nonempty_addEquiv_prod_five hinv⟩

end Papers.arxiv_2210_01793
