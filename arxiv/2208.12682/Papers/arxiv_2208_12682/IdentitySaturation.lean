module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Order.Chain.StrictProduct
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics
public import Papers.arxiv_2208_12682.Extremal
public import Papers.arxiv_2208_12682.DiagonalLemma

/-!
# Saturation and Extremal Numbers for Multidimensional Identity Matrices

This module formalizes the staircase-erasure reduction, double diagonal-concatenation recurrence,
and exact saturation and extremal weight formulas for multidimensional identity 0-1 matrices from
Section 4 (lines 76–98) of Shen-Fu Tsai, *Saturation of multidimensional 0-1 matrices*,
`arXiv:2208.12682v1` (building on `ZeroOneMatrix.supportFinset`, `ZeroOneMatrix.staircaseWeight`,
`ZeroOneMatrix.exists_completeStaircase_of_isSaturating`, `ZeroOneMatrix.shellExtend`,
`ZeroOneMatrix.weight_shellExtend`, and `ZeroOneMatrix.isSaturating_shellExtend_of_isSaturating`
from `Papers.arxiv_2208_12682.DiagonalLemma`, under standard Lean axioms).

## Main declarations

* `ZeroOneMatrix.eraseStaircaseRestrict`,
  `ZeroOneMatrix.eraseStaircaseRestrict_def`,
  `ZeroOneMatrix.eraseStaircaseRestrict_apply_eq_true_iff`,
  `ZeroOneMatrix.disjoint_supportFinset_eraseStaircaseRestrict`,
  `ZeroOneMatrix.supportFinset_eq_union_eraseStaircaseRestrict`,
  `ZeroOneMatrix.weight_eq_weight_eraseStaircaseRestrict_add`,
  `ZeroOneMatrix.isSaturating_eraseStaircaseRestrict_of_isSaturating`: complete-staircase erasure
  and restriction map from `n` to `n - 1` preserving saturation under double diagonal
  concatenation with `identityMatrix d 1`.
* `ZeroOneMatrix.sat_diagConcat_one_twice`, `ZeroOneMatrix.ex_diagConcat_one_twice`: exact
  additive recurrence for `sat` and `ex` under two diagonal concatenations with
  `identityMatrix d 1` (using `ZeroOneMatrix.shellExtend` and
  `ZeroOneMatrix.isSaturating_shellExtend_of_isSaturating` from
  `Papers.arxiv_2208_12682.DiagonalLemma`).
* `ZeroOneMatrix.isSaturating_identityMatrix_one_iff`,
  `ZeroOneMatrix.sat_identityMatrix_eq`, `ZeroOneMatrix.ex_identityMatrix_eq`,
  `ZeroOneMatrix.satUnif_identityMatrix_eq`, `ZeroOneMatrix.exUnif_identityMatrix_eq`,
  `ZeroOneMatrix.satUnif_identityMatrix_isTheta_pow`,
  `ZeroOneMatrix.exUnif_identityMatrix_isTheta_pow`,
  `ZeroOneMatrix.exists_staircase_decomp_of_isSaturating_identityMatrix`: exact formulas,
  `Θ(n^{d - 1})` asymptotics, and staircase decomposition for `identityMatrix d (k + 1)`.
* `ZeroOneMatrix.not_isCompleteStaircase_preimage_strictChainShell`,
  `ZeroOneMatrix.not_satUnif_identityMatrix_one_isTheta_pow`,
  `ZeroOneMatrix.not_exUnif_identityMatrix_one_isTheta_pow`,
  `ZeroOneMatrix.exists_isSaturating_identityMatrix_dim_three`: boundary sharpness and
  intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to Section 4 (lines 76–98) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices*, `arXiv:2208.12682v1` (with Section 3's
`ZeroOneMatrix.supportFinset`, `ZeroOneMatrix.staircaseWeight`, Section 4 Lemma 1's
`ZeroOneMatrix.exists_completeStaircase_of_isSaturating`, and the shell-extension half of
Lemma 2 in `Papers.arxiv_2208_12682.DiagonalLemma`):

* Section 4, Lemma 2 (lines 76–88): `ZeroOneMatrix.eraseStaircaseRestrict`,
  `ZeroOneMatrix.isSaturating_eraseStaircaseRestrict_of_isSaturating`,
  `ZeroOneMatrix.sat_diagConcat_one_twice`, `ZeroOneMatrix.ex_diagConcat_one_twice`.
* Section 4, Theorem 1 (lines 91–98):
  `ZeroOneMatrix.isSaturating_identityMatrix_one_iff`, `ZeroOneMatrix.sat_identityMatrix_eq`,
  `ZeroOneMatrix.ex_identityMatrix_eq`, `ZeroOneMatrix.satUnif_identityMatrix_eq`,
  `ZeroOneMatrix.exUnif_identityMatrix_eq`, `ZeroOneMatrix.satUnif_identityMatrix_isTheta_pow`,
  `ZeroOneMatrix.exUnif_identityMatrix_isTheta_pow`,
  `ZeroOneMatrix.exists_staircase_decomp_of_isSaturating_identityMatrix`.

## Formalization notes

* **Proof-step note on Section 4, Lemma 2 proof (line 87) of `arXiv:2208.12682v1`**:
  When erasing the complete staircase `T` of `N` and removing the boundary shell of `N` to form
  `N'`, the proof prose remarks that the coordinates `T'` of `N'` corresponding to `T` also form a
  complete staircase of `N'`. When `T = Order.strictChainShell n`, its preimage in `N'` is empty
  and hence not a complete staircase
  (`ZeroOneMatrix.not_isCompleteStaircase_preimage_strictChainShell`). The statement of
  Lemma 2 holds unconditionally via complete-staircase trichotomy in `N`.
* **`k = 0` boundary on Section 4, Theorem 1 (line 95) of `arXiv:2208.12682v1`**:
  At `k = 0` (`identityMatrix d 1`), the exact formulas `sat = ex = 0` and `satUnif = exUnif = 0`
  hold, whereas `sat(n; P, d) = ex(n; P, d) = Θ(n^{d - 1})` requires `0 < k`
  (`ZeroOneMatrix.not_satUnif_identityMatrix_one_isTheta_pow`,
  `ZeroOneMatrix.not_exUnif_identityMatrix_one_isTheta_pow`,
  `ZeroOneMatrix.satUnif_identityMatrix_isTheta_pow`,
  `ZeroOneMatrix.exUnif_identityMatrix_isTheta_pow`).
-/

namespace Papers.arxiv_2208_12682

public section

open Function PaperLib
open scoped Finset

namespace ZeroOneMatrix

/-! ### Complete-Staircase Erasure and Double Diagonal-Concatenation Recurrence -/

section DoubleDiagConcat

/-- Sets all entries in `T` of an `n₁ × ⋯ × n_d` 0-1 matrix `N` to `false` and restricts the
resulting matrix to the `(n₁ - 1) × ⋯ × (n_d - 1)` prefix grid via `Order.liftPoint`. -/
@[expose] def eraseStaircaseRestrict {d : ℕ} {n : Fin d → ℕ}
    (N : ZeroOneMatrix n) (T : Finset (∀ i : Fin d, Fin (n i))) :
    ZeroOneMatrix (fun i ↦ n i - 1) :=
  fun x' ↦
    let x := Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1) x'
    !decide (x ∈ T) && N x

/-- Definitional unfolding of `eraseStaircaseRestrict`. -/
theorem eraseStaircaseRestrict_def {d : ℕ} {n : Fin d → ℕ}
    (N : ZeroOneMatrix n) (T : Finset (∀ i : Fin d, Fin (n i))) :
    eraseStaircaseRestrict N T = fun x' ↦
      let x := Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1) x'
      !decide (x ∈ T) && N x :=
  rfl

@[simp, grind =]
theorem eraseStaircaseRestrict_apply_eq_true_iff {d : ℕ} {n : Fin d → ℕ}
    {N : ZeroOneMatrix n} {T : Finset (∀ i : Fin d, Fin (n i))}
    {x' : ∀ i : Fin d, Fin (n i - 1)} :
    eraseStaircaseRestrict N T x' = true ↔
      Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1) x' ∉ T ∧
        N (Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1) x') = true := by
  simp [eraseStaircaseRestrict]

/-- `T` is disjoint from the lifted support of `eraseStaircaseRestrict N T`. -/
theorem disjoint_supportFinset_eraseStaircaseRestrict {d : ℕ} {n : Fin d → ℕ}
    (N : ZeroOneMatrix n) (T : Finset (∀ i : Fin d, Fin (n i))) :
    Disjoint T
      ((supportFinset (eraseStaircaseRestrict N T)).map
        (Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1))) := by
  rw [Finset.disjoint_right]
  intro y hy hT
  rcases Finset.mem_map.mp hy with ⟨x', hx', rfl⟩
  exact (eraseStaircaseRestrict_apply_eq_true_iff.mp (mem_supportFinset_iff.mp hx')).1 hT

/-- When `T` is an all-`1` complete staircase in `N` whose strictly lower region is all `0`,
`supportFinset N` decomposes as the disjoint union of `T` and the lifted support of
`eraseStaircaseRestrict N T`. -/
theorem supportFinset_eq_union_eraseStaircaseRestrict {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, 0 < n i) {N : ZeroOneMatrix n}
    {T : Finset (∀ i : Fin d, Fin (n i))} (hT_comp : Order.IsCompleteStaircase T)
    (hT_one : ∀ x ∈ T, N x = true)
    (hT_below_false : ∀ x, Order.BelowStaircase T x → N x = false) :
    supportFinset N =
      T ∪ (supportFinset (eraseStaircaseRestrict N T)).map
        (Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ext x
  simp only [mem_supportFinset_iff, Finset.mem_union, Finset.mem_map,
    eraseStaircaseRestrict_apply_eq_true_iff]
  constructor
  · intro hNx
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · have hx_notshell : x ∉ Order.strictChainShell n := fun hxs ↦ by
        rcases hT_comp.trichotomy x with ⟨t, _, hxt⟩ | hxT' | hbelow
        · exact Order.not_belowStaircase_strictChainShell t ⟨x, hxs, hxt⟩
        · exact hxT hxT'
        · exact Bool.false_ne_true ((hT_below_false x hbelow).symm.trans hNx)
      obtain ⟨x', rfl⟩ := exists_liftPoint_eq_of_notMem_strictChainShell hn hx_notshell
      exact Or.inr ⟨x', ⟨hxT, hNx⟩, rfl⟩
  · rintro (hxT | ⟨_, ⟨-, hNx'⟩, rfl⟩)
    · exact hT_one x hxT
    · exact hNx'

/-- Under the hypotheses of `supportFinset_eq_union_eraseStaircaseRestrict`, `weight N` equals
`weight (eraseStaircaseRestrict N T) + ((∏ i, n i) - ∏ i, (n i - 1))`. -/
theorem weight_eq_weight_eraseStaircaseRestrict_add {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, 0 < n i) {N : ZeroOneMatrix n}
    {T : Finset (∀ i : Fin d, Fin (n i))} (hT_comp : Order.IsCompleteStaircase T)
    (hT_one : ∀ x ∈ T, N x = true)
    (hT_below_false : ∀ x, Order.BelowStaircase T x → N x = false) :
    weight N =
      weight (eraseStaircaseRestrict N T) + ((∏ i, n i) - ∏ i, (n i - 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [← card_supportFinset N,
    supportFinset_eq_union_eraseStaircaseRestrict hd hn hT_comp hT_one hT_below_false,
    Finset.card_union_of_disjoint (disjoint_supportFinset_eraseStaircaseRestrict N T),
    Finset.card_map, card_supportFinset, hT_comp.card_eq hn, Nat.add_comm]

private lemma aboveStaircase_of_strictChainLT_of_true {d : ℕ} {n : Fin d → ℕ}
    {N : ZeroOneMatrix n} {T : Finset (∀ i : Fin d, Fin (n i))}
    (hT_comp : Order.IsCompleteStaircase T)
    (hT_below_false : ∀ x, Order.BelowStaircase T x → N x = false)
    {u q : ∀ i : Fin d, Fin (n i)} (hNq : N q = true) (huq : Order.StrictChainLT u q) :
    Order.AboveStaircase T u := by
  rcases hT_comp.trichotomy q with ⟨t, ht, hqt⟩ | hqT | hq_below
  · exact Order.aboveStaircase_iff.mpr ⟨t, ht, Order.strictChainLT_trans huq hqt⟩
  · exact Order.aboveStaircase_iff.mpr ⟨q, hqT, huq⟩
  · exact absurd ((hT_below_false q hq_below).symm.trans hNq) Bool.false_ne_true

private lemma castAdd_ne_corner {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d)
    (y : ∀ i : Fin d, Fin (m i)) :
    (fun i ↦ Fin.castAdd 1 (y i)) ≠ Order.strictChainCorner (fun i ↦ pos_add_one (m i)) := by
  intro heq
  have hi₀ := congrArg Fin.val (congrFun heq ⟨0, hd⟩)
  have := (y ⟨0, hd⟩).isLt
  simp only [Fin.val_castAdd, Order.strictChainCorner_apply] at hi₀; omega

private lemma avoids_eraseStaircaseRestrict_of_isSaturating {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) {A : ZeroOneMatrix l} {N : ZeroOneMatrix n}
    (hN : Avoids N (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)))
    {T : Finset (∀ i : Fin d, Fin (n i))} (hT_comp : Order.IsCompleteStaircase T)
    (hT_one : ∀ x ∈ T, N x = true)
    (hT_below_false : ∀ x, Order.BelowStaircase T x → N x = false) :
    Avoids (eraseStaircaseRestrict N T) (diagConcat A (identityMatrix d 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hsub : ∀ i, n i - 1 ≤ n i := fun i ↦ Nat.sub_le (n i) 1
  let cP' := Order.strictChainCorner (fun i ↦ pos_add_one (l i))
  rw [avoids_iff, contains_iff]
  rintro ⟨φ', hcopy'⟩
  obtain ⟨hu_notT, hNu⟩ := eraseStaircaseRestrict_apply_eq_true_iff.mp
    (isCopy_iff.mp hcopy' cP' (diagConcat_identityMatrix_one_corner hd A))
  let u := Order.liftPoint hsub (φ'.applyPoint cP')
  have hu_above : Order.AboveStaircase T u := by
    rcases hT_comp.trichotomy u with hA | huT | huB
    · exact hA
    · exact absurd huT hu_notT
    · exact absurd ((hT_below_false u huB).symm.trans hNu) Bool.false_ne_true
  obtain ⟨t, htT, hut⟩ := Order.aboveStaircase_iff.mp hu_above
  let φ_lift := liftGridEmb hsub φ'
  have ht_lt : ∀ i (x : Fin (l i + 1)), φ_lift i x < t i := fun i x ↦ by
    have hxc : (x : ℕ) ≤ (cP' i : ℕ) := by
      have := x.isLt; simp only [cP', Order.strictChainCorner_apply]; omega
    have hle_φ : (φ_lift i x : ℕ) ≤ (u i : ℕ) := by
      rcases Nat.eq_or_lt_of_le hxc with heq | hlt
      · rw [Fin.ext heq]; rfl
      · exact Nat.le_of_lt (Fin.lt_def.mp ((φ_lift i).strictMono (Fin.lt_def.mpr hlt)))
    have hut_i := Fin.lt_def.mp (Order.strictChainLT_iff.mp hut i)
    exact Fin.lt_def.mpr (Nat.lt_of_le_of_lt hle_φ hut_i)
  refine avoids_iff.mp hN (contains_iff.mpr ⟨snocGridEmb φ_lift t ht_lt,
    isCopy_iff.mpr fun y hyP ↦ ?_⟩)
  rcases (diagConcat_eq_true_iff hd).mp hyP with ⟨y', hyy', hyP'⟩ | ⟨v, hyv, -⟩
  · rw [show y = fun i ↦ Fin.castAdd 1 (y' i) from funext fun i ↦ Fin.ext (hyy' i),
      snocGridEmb_applyPoint_castAdd, liftGridEmb_applyPoint]
    exact (eraseStaircaseRestrict_apply_eq_true_iff.mp (isCopy_iff.mp hcopy' y' hyP')).2
  · rw [eq_corner_of_fin_one_shift hyv, snocGridEmb_applyPoint_corner]; exact hT_one t htT

/-- If `N` is saturating for `P = diagConcat (diagConcat A I₁) I₁` and `T` is a complete staircase
of `1`-entries of `N` such that every entry strictly below `T` is `0` and potentially matches the
corner of `P`, then `eraseStaircaseRestrict N T` is saturating for `P' = diagConcat A I₁`. -/
theorem isSaturating_eraseStaircaseRestrict_of_isSaturating {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) {A : ZeroOneMatrix l} {N : ZeroOneMatrix n}
    (hN : IsSaturating N (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)))
    {T : Finset (∀ i : Fin d, Fin (n i))} (hT_comp : Order.IsCompleteStaircase T)
    (hT_one : ∀ x ∈ T, N x = true)
    (hT_below : ∀ x, Order.BelowStaircase T x →
      N x = false ∧
      PotentiallyMatches N
        (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) x
        (Order.strictChainCorner (fun i ↦ Nat.add_pos_right (l i + 1) Nat.one_pos))) :
    IsSaturating (eraseStaircaseRestrict N T) (diagConcat A (identityMatrix d 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P' := diagConcat A (identityMatrix d 1)
  let P := diagConcat P' (identityMatrix d 1)
  let hsub : ∀ i, n i - 1 ≤ n i := fun i ↦ Nat.sub_le (n i) 1
  let cP' := Order.strictChainCorner (fun i ↦ pos_add_one (l i))
  let cP := Order.strictChainCorner (fun i ↦ pos_add_one (l i + 1))
  have hT_below_false : ∀ x, Order.BelowStaircase T x → N x = false := fun x hx ↦ (hT_below x hx).1
  have havoids' := avoids_eraseStaircaseRestrict_of_isSaturating hd hN.1 hT_comp hT_one
    hT_below_false
  rw [isSaturating_def]
  refine ⟨havoids', fun z' hz' ↦ ?_⟩
  let z := Order.liftPoint hsub z'
  rcases hT_comp.trichotomy z with hz_above | hz_mem_or_below
  · have hz_notT : z ∉ T := fun hzT ↦ hT_comp.isStaircase.not_aboveStaircase_of_mem hzT hz_above
    have hNz : N z = false := by
      cases hval : N z
      · rfl
      · exact False.elim (Bool.false_ne_true (hz'.symm.trans
          (eraseStaircaseRestrict_apply_eq_true_iff.mpr ⟨hz_notT, hval⟩)))
    obtain ⟨o, ho_pm⟩ := hN.exists_potentiallyMatches hNz
    obtain ⟨-, hoP, ψ, hψo, hrest⟩ := potentiallyMatches_iff.mp ho_pm
    let φ' := initGridEmb ψ (castAdd_lt_sub_one_of_gridEmb ψ)
    rcases (diagConcat_eq_true_iff hd).mp hoP with ⟨o', hoo', -⟩ | ⟨v, hov, -⟩
    · have ho_eq : o = fun i ↦ Fin.castAdd 1 (o' i) := funext fun i ↦ Fin.ext (hoo' i)
      have hNr : N (ψ.applyPoint cP) = true :=
        hrest cP (diagConcat_identityMatrix_one_corner hd P')
          (ho_eq ▸ (castAdd_ne_corner hd o').symm)
      refine contains_iff.mpr ⟨φ', isCopy_iff.mpr fun y' hyP' ↦ ?_⟩
      by_cases hyo' : y' = o'
      · subst hyo'
        have hφ'o' : φ'.applyPoint y' = z' := (Order.liftPoint hsub).injective
          ((liftPoint_initGridEmb_applyPoint hsub ψ _ y').trans (ho_eq ▸ hψo))
        rw [hφ'o', flipEntry_self]
      · refine flipEntry_eq_true_iff.mpr (Or.inr ?_)
        rw [eraseStaircaseRestrict_apply_eq_true_iff, liftPoint_initGridEmb_applyPoint hsub ψ _ y']
        have habove_y := aboveStaircase_of_strictChainLT_of_true hT_comp hT_below_false hNr
          (strictChainLT_applyPoint_castAdd_corner ψ y')
        have hyP_ne_o : (fun i ↦ Fin.castAdd 1 (y' i)) ≠ o := fun heq ↦
          hyo' (funext fun i ↦ Fin.ext (by
            have hi := congrArg Fin.val (congrFun heq i)
            rwa [Fin.val_castAdd, hoo' i] at hi))
        exact ⟨fun hmem ↦ hT_comp.isStaircase.not_aboveStaircase_of_mem hmem habove_y,
          hrest _ ((diagConcat_identityMatrix_one_castAdd P' y').trans hyP') hyP_ne_o⟩
    · exfalso
      have ho_eq : o = cP := eq_corner_of_fin_one_shift hov
      obtain ⟨t, htT, hzt⟩ := Order.aboveStaircase_iff.mp hz_above
      refine avoids_iff.mp havoids' (contains_iff.mpr ⟨φ', isCopy_iff.mpr fun y' hyP' ↦ ?_⟩)
      rw [eraseStaircaseRestrict_apply_eq_true_iff, liftPoint_initGridEmb_applyPoint hsub ψ _ y']
      have habove_y : Order.AboveStaircase T (ψ.applyPoint (fun i ↦ Fin.castAdd 1 (y' i))) :=
        Order.aboveStaircase_iff.mpr ⟨t, htT, Order.strictChainLT_trans
          ((ho_eq ▸ hψo) ▸ strictChainLT_applyPoint_castAdd_corner ψ y') hzt⟩
      exact ⟨fun hmem ↦ hT_comp.isStaircase.not_aboveStaircase_of_mem hmem habove_y,
        hrest _ ((diagConcat_identityMatrix_one_castAdd P' y').trans hyP')
          (ho_eq ▸ castAdd_ne_corner hd y')⟩
  · have hn_pos : ∀ i, 0 < n i := fun i ↦ by have := (z' i).isLt; omega
    have hu₁ : 1 ≤ Order.diagMaxStep z := Order.one_le_diagMaxStep_of_strictChainLT
      (y := Order.strictChainCorner (n := n) hn_pos)
      (Order.strictChainLT_iff.mpr fun i ↦ Fin.lt_def.mpr (by
        simp only [z, Order.liftPoint_apply, Fin.val_castLE, Order.strictChainCorner_apply]
        exact (z' i).isLt))
    let w := Order.diagStep z 1 hu₁
    have hzw : Order.StrictChainLT z w :=
      Order.strictChainLT_iff.mpr fun i ↦ Fin.lt_def.mpr (by simp [w, Order.diagStep_apply])
    have hw_below : Order.BelowStaircase T w :=
      hz_mem_or_below.elim (fun hzT ↦ Order.belowStaircase_iff.mpr ⟨z, hzT, hzw⟩)
        fun ⟨s, hsT, hsz⟩ ↦ Order.belowStaircase_iff.mpr ⟨s, hsT, Order.strictChainLT_trans hsz hzw⟩
    obtain ⟨-, -, ψ, hψcP, hrest⟩ := potentiallyMatches_iff.mp (hT_below w hw_below).2
    let cP'_cast : ∀ i, Fin ((l i + 1) + 1) := fun i ↦ Fin.castAdd 1 (cP' i)
    let q := ψ.applyPoint cP'_cast
    have hNq : N q = true := hrest cP'_cast
      ((diagConcat_identityMatrix_one_castAdd P' cP').trans
        (diagConcat_identityMatrix_one_corner hd A))
      (castAdd_ne_corner hd cP')
    have hq_le_z' : ∀ i, (q i : ℕ) ≤ (z' i : ℕ) := fun i ↦ by
      have hlt_ψ : (q i : ℕ) < (ψ.applyPoint cP i : ℕ) :=
        Fin.lt_def.mp (Order.strictChainLT_iff.mp (strictChainLT_applyPoint_castAdd_corner ψ cP') i)
      have hwc : (ψ.applyPoint cP i : ℕ) = (z' i : ℕ) + 1 := by
        rw [congrArg Fin.val (congrFun hψcP i)]
        simp [w, z, Order.diagStep_apply, Order.liftPoint_apply]
      omega
    have hx_lt_q : ∀ i (x : Fin (l i)),
        (ψ i (Fin.castAdd 1 (Fin.castAdd 1 x)) : ℕ) < (q i : ℕ) := fun i x ↦
      Fin.lt_def.mp ((ψ i).strictMono
        (by simp [Fin.lt_def, cP'_cast, cP', Order.strictChainCorner_apply, Fin.val_castAdd]))
    let ψ₀ : GridEmb l (fun i ↦ n i - 1) := fun i ↦ OrderEmbedding.ofStrictMono
      (fun x ↦ ⟨(ψ i (Fin.castAdd 1 (Fin.castAdd 1 x)) : ℕ),
        Nat.lt_of_lt_of_le (hx_lt_q i x) ((hq_le_z' i).trans (Nat.le_of_lt (z' i).isLt))⟩)
      (fun _ _ hxy ↦ Fin.lt_def.mpr ((ψ i).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hxy))))
    have hz'_gt : ∀ i (x : Fin (l i)), ψ₀ i x < z' i := fun i x ↦
      Fin.lt_def.mpr (Nat.lt_of_lt_of_le (hx_lt_q i x) (hq_le_z' i))
    refine contains_iff.mpr ⟨snocGridEmb ψ₀ z' hz'_gt, isCopy_iff.mpr fun y' hyP' ↦ ?_⟩
    rcases (diagConcat_eq_true_iff hd).mp hyP' with ⟨y₀, hyy₀, hyA⟩ | ⟨v, hyv, -⟩
    · rw [show y' = fun i ↦ Fin.castAdd 1 (y₀ i) from funext fun i ↦ Fin.ext (hyy₀ i),
        snocGridEmb_applyPoint_castAdd]
      refine flipEntry_eq_true_iff.mpr (Or.inr (eraseStaircaseRestrict_apply_eq_true_iff.mpr ?_))
      let yP : ∀ i, Fin ((l i + 1) + 1) := fun i ↦ Fin.castAdd 1 (Fin.castAdd 1 (y₀ i))
      have hlift_eq : Order.liftPoint hsub (ψ₀.applyPoint y₀) = ψ.applyPoint yP :=
        funext fun _ ↦ Fin.ext rfl
      rw [hlift_eq]
      have habove_y : Order.AboveStaircase T (ψ.applyPoint yP) :=
        aboveStaircase_of_strictChainLT_of_true hT_comp hT_below_false hNq
          (Order.strictChainLT_iff.mpr fun i ↦ Fin.lt_def.mpr (hx_lt_q i (y₀ i)))
      have hyP_true : P yP = true :=
        (diagConcat_identityMatrix_one_castAdd P' (fun i ↦ Fin.castAdd 1 (y₀ i))).trans
          ((diagConcat_identityMatrix_one_castAdd A y₀).trans hyA)
      exact ⟨fun hmem ↦ hT_comp.isStaircase.not_aboveStaircase_of_mem hmem habove_y,
        hrest yP hyP_true (castAdd_ne_corner hd (fun i ↦ Fin.castAdd 1 (y₀ i)))⟩
    · rw [eq_corner_of_fin_one_shift hyv, snocGridEmb_applyPoint_corner, flipEntry_self]

private lemma exists_eraseStaircase_of_isSaturating_twice {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, 0 < n i) {A : ZeroOneMatrix l} {N : ZeroOneMatrix n}
    (hN : IsSaturating N (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1))) :
    ∃ T : Finset (∀ i : Fin d, Fin (n i)),
      Order.IsCompleteStaircase T ∧ (∀ x ∈ T, N x = true) ∧
      (∀ x, Order.BelowStaircase T x → N x = false) ∧
      IsSaturating (eraseStaircaseRestrict N T) (diagConcat A (identityMatrix d 1)) ∧
      weight N = weight (eraseStaircaseRestrict N T) + ((∏ i, n i) - ∏ i, (n i - 1)) := by
  let P' := diagConcat A (identityMatrix d 1)
  obtain ⟨T, hT_comp, hT_one, hT_below⟩ := exists_completeStaircase_of_isSaturating hd
    (fun _ ↦ by omega) hn (diagConcat_identityMatrix_one_corner hd P')
    (fun _ hys hyP ↦ eq_corner_of_mem_strictChainShell_diagConcat_identityMatrix_one hd P'
      hys hyP) hN
  refine ⟨T, hT_comp, hT_one, fun x hx ↦ (hT_below x hx).1,
    isSaturating_eraseStaircaseRestrict_of_isSaturating hd hN hT_comp hT_one hT_below,
    weight_eq_weight_eraseStaircaseRestrict_add hd hn hT_comp hT_one fun x hx ↦ (hT_below x hx).1⟩

private lemma sat_diagConcat_one_twice_of_pos {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, 0 < n i) (A : ZeroOneMatrix l) :
    sat n (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) =
      sat (fun i ↦ n i - 1) (diagConcat A (identityMatrix d 1)) +
        ((∏ i, n i) - ∏ i, (n i - 1)) := by
  let P' := diagConcat A (identityMatrix d 1)
  let P := diagConcat P' (identityMatrix d 1)
  have hP'_nz : IsNonzero P' := isNonzero_diagConcat_right hd (isNonzero_identityMatrix Nat.one_pos)
  have hP_nz : IsNonzero P := isNonzero_diagConcat_right hd (isNonzero_identityMatrix Nat.one_pos)
  apply le_antisymm
  · obtain ⟨M', hM'_sat, hM'_wt⟩ :=
      exists_isSaturating_weight_eq_sat_of_isNonzero (n := fun i ↦ n i - 1) hP'_nz
    calc sat n P ≤ weight (shellExtend M') :=
          sat_le_weight_of_isSaturating (isSaturating_shellExtend_of_isSaturating hd hM'_sat)
      _ = sat (fun i ↦ n i - 1) P' + ((∏ i, n i) - ∏ i, (n i - 1)) := by
          rw [weight_shellExtend hd hn M', hM'_wt]
  · obtain ⟨N, hN_sat, hN_wt⟩ := exists_isSaturating_weight_eq_sat_of_isNonzero (n := n) hP_nz
    obtain ⟨T, -, -, -, hsat_N', hw_N⟩ := exists_eraseStaircase_of_isSaturating_twice hd hn hN_sat
    rw [← hN_wt, hw_N]
    exact Nat.add_le_add_right (sat_le_weight_of_isSaturating hsat_N') _

private lemma ex_diagConcat_one_twice_of_pos {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, 0 < n i) (A : ZeroOneMatrix l) :
    ex n (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) =
      ex (fun i ↦ n i - 1) (diagConcat A (identityMatrix d 1)) +
        ((∏ i, n i) - ∏ i, (n i - 1)) := by
  let P' := diagConcat A (identityMatrix d 1)
  let P := diagConcat P' (identityMatrix d 1)
  have hP'_nz : IsNonzero P' := isNonzero_diagConcat_right hd (isNonzero_identityMatrix Nat.one_pos)
  have hP_nz : IsNonzero P := isNonzero_diagConcat_right hd (isNonzero_identityMatrix Nat.one_pos)
  apply le_antisymm
  · obtain ⟨N, hN_sat, hN_wt⟩ := exists_isSaturating_weight_eq_ex_of_isNonzero (n := n) hP_nz
    obtain ⟨T, -, -, -, hsat_N', hw_N⟩ := exists_eraseStaircase_of_isSaturating_twice hd hn hN_sat
    rw [← hN_wt, hw_N]
    exact Nat.add_le_add_right (weight_le_ex_of_isSaturating hsat_N') _
  · obtain ⟨M', hM'_sat, hM'_wt⟩ :=
      exists_isSaturating_weight_eq_ex_of_isNonzero (n := fun i ↦ n i - 1) hP'_nz
    calc ex (fun i ↦ n i - 1) P' + ((∏ i, n i) - ∏ i, (n i - 1))
        = weight (shellExtend M') := by rw [← hM'_wt, weight_shellExtend hd hn M']
      _ ≤ ex n P :=
        weight_le_ex_of_isSaturating (isSaturating_shellExtend_of_isSaturating hd hM'_sat)

/-- Additive recurrence for `sat` under double diagonal concatenation with `identityMatrix d 1`:
for `0 < d` and `l i + 2 ≤ n i`, `sat n P = sat (n - 1) P' + ((∏ i, n i) - ∏ i, (n i - 1))`
where `P' = diagConcat A (identityMatrix d 1)` and `P = diagConcat P' (identityMatrix d 1)`. -/
theorem sat_diagConcat_one_twice {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hln : ∀ i, l i + 2 ≤ n i) (A : ZeroOneMatrix l) :
    sat n (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) =
      sat (fun i ↦ n i - 1) (diagConcat A (identityMatrix d 1)) +
        ((∏ i, n i) - ∏ i, (n i - 1)) :=
  sat_diagConcat_one_twice_of_pos hd (fun i ↦ by have := hln i; omega) A

/-- Additive recurrence for `ex` under double diagonal concatenation with `identityMatrix d 1`:
for `0 < d` and `l i + 2 ≤ n i`, `ex n P = ex (n - 1) P' + ((∏ i, n i) - ∏ i, (n i - 1))`
where `P' = diagConcat A (identityMatrix d 1)` and `P = diagConcat P' (identityMatrix d 1)`. -/
theorem ex_diagConcat_one_twice {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hln : ∀ i, l i + 2 ≤ n i) (A : ZeroOneMatrix l) :
    ex n (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) =
      ex (fun i ↦ n i - 1) (diagConcat A (identityMatrix d 1)) +
        ((∏ i, n i) - ∏ i, (n i - 1)) :=
  ex_diagConcat_one_twice_of_pos hd (fun i ↦ by have := hln i; omega) A

/-- Boundary counterexample for the proof-step remark in Section 4 on the
`3 × 3` grid `![3, 3]`: the boundary shell `T = Order.strictChainShell ![3, 3]` is a complete
staircase, yet its preimage `{x' : Fin 2 → Fin 2 | Order.liftPoint _ x' ∈ T}` in `Fin 2 → Fin 2`
is empty and hence not a complete staircase of `Fin 2 → Fin 2`. -/
theorem not_isCompleteStaircase_preimage_strictChainShell :
    (Finset.univ.filter fun x' : Fin 2 → Fin 2 ↦
      Order.liftPoint (by decide : ∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i) x' ∈
        Order.strictChainShell ![3, 3]) = ∅ ∧
    ¬ Order.IsCompleteStaircase
      (Finset.univ.filter fun x' : Fin 2 → Fin 2 ↦
        Order.liftPoint (by decide : ∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i) x' ∈
          Order.strictChainShell ![3, 3]) := by
  have hempty : (Finset.univ.filter fun x' : Fin 2 → Fin 2 ↦
      Order.liftPoint (by decide : ∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i) x' ∈
        Order.strictChainShell ![3, 3]) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x' _ hmem ↦ Finset.disjoint_left.mp
      (Order.disjoint_map_liftPoint_strictChainShell
        (by decide : ∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i)
        (by decide : ∀ i : Fin 2, 2 + 1 ≤ (![3, 3] : Fin 2 → ℕ) i) Finset.univ)
      (Finset.mem_map_of_mem _ (Finset.mem_univ x')) hmem
  refine ⟨hempty, hempty ▸ fun hcomp ↦ ?_⟩
  have hcard := hcomp.card_eq (fun _ : Fin 2 ↦ Nat.zero_lt_two)
  rw [Finset.card_empty, show (∏ _i : Fin 2, 2) - (∏ _i : Fin 2, (2 - 1)) = 3 by decide] at hcard
  exact absurd hcard (by decide)

end DoubleDiagConcat

/-! ### Identity-Matrix Saturation, Asymptotics, and Staircase Decomposition -/

section IdentityMatrixSaturation

/-- A 0-1 matrix `M` is saturating for the `1 × ⋯ × 1` identity matrix `identityMatrix d 1` if and
only if `M = zeroMatrix n`. -/
theorem isSaturating_identityMatrix_one_iff {d : ℕ} {n : Fin d → ℕ} {M : ZeroOneMatrix n} :
    IsSaturating M (identityMatrix d 1) ↔ M = zeroMatrix n := by
  let ptEmb (z : ∀ i : Fin d, Fin (n i)) : GridEmb (fun _ : Fin d ↦ 1) n :=
    fun i ↦ OrderEmbedding.ofStrictMono (fun _ ↦ z i)
      (fun a b hab ↦ False.elim (lt_irrefl a (Subsingleton.elim b a ▸ hab)))
  refine ⟨fun hM ↦ funext fun z ↦ ?_, ?_⟩
  · cases hMz : M z
    · rfl
    · exact False.elim (avoids_iff.mp hM.1
        (contains_iff.mpr ⟨ptEmb z, isCopy_iff.mpr fun _ _ ↦ hMz⟩))
  · rintro rfl
    exact (isSaturating_def _ _).mpr ⟨avoids_zeroMatrix_of_isNonzero
      (isNonzero_identityMatrix Nat.one_pos),
      fun z _ ↦ contains_iff.mpr ⟨ptEmb z, isCopy_iff.mpr fun _ _ ↦ flipEntry_self _ z⟩⟩

private lemma sat_identityMatrix_one {d : ℕ} (n : Fin d → ℕ) :
    sat n (identityMatrix d 1) = 0 :=
  Nat.eq_zero_of_le_zero ((sat_le_weight_of_isSaturating
    (M := zeroMatrix n) (isSaturating_identityMatrix_one_iff.mpr rfl)).trans_eq
      (weight_zeroMatrix n))

private lemma ex_identityMatrix_one {d : ℕ} (n : Fin d → ℕ) :
    ex n (identityMatrix d 1) = 0 :=
  Nat.eq_zero_of_le_zero (ex_le_of_forall_isSaturating fun M hM ↦ by
    rw [isSaturating_identityMatrix_one_iff.mp hM, weight_zeroMatrix])

private lemma identityMatrix_succ_succ_eq_diagConcat {d : ℕ} (hd : 0 < d) (k : ℕ) :
    identityMatrix d (k + 2) =
      diagConcat (diagConcat (identityMatrix d k) (identityMatrix d 1)) (identityMatrix d 1) := by
  rw [diagConcat_identityMatrix_one hd k, diagConcat_identityMatrix_one hd (k + 1)]

private lemma prod_sub_add_prod_sub {d k : ℕ} (n : Fin d → ℕ) :
    ((∏ i, (n i - 1)) - ∏ i, ((n i - 1) - k)) + ((∏ i, n i) - ∏ i, (n i - 1)) =
      (∏ i, n i) - ∏ i, (n i - (k + 1)) := by
  rw [show (∏ i, ((n i - 1) - k)) = ∏ i, (n i - (k + 1)) from
    Finset.prod_congr rfl fun _ _ ↦ by omega]
  have hle₁ : (∏ i, (n i - (k + 1))) ≤ ∏ i, (n i - 1) := Finset.prod_le_prod fun _ _ ↦ by omega
  have hle₂ : (∏ i, (n i - 1)) ≤ ∏ i, n i := Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
  omega

/-- For `0 < d` and `k ≤ n i` for all `i`, the saturation number of the `d`-dimensional
`(k + 1) × ⋯ × (k + 1)` identity matrix on grid `n` equals `(∏ i, n i) - ∏ i, (n i - k)`. -/
theorem sat_identityMatrix_eq {d k : ℕ} {n : Fin d → ℕ} (hd : 0 < d) (hn : ∀ i, k ≤ n i) :
    sat n (identityMatrix d (k + 1)) = (∏ i, n i) - ∏ i, (n i - k) := by
  induction k generalizing n with
  | zero => simp [sat_identityMatrix_one]
  | succ k ih =>
    rw [identityMatrix_succ_succ_eq_diagConcat hd k,
      sat_diagConcat_one_twice_of_pos hd (fun i ↦ by have := hn i; omega),
      diagConcat_identityMatrix_one hd k, ih (fun i ↦ by have := hn i; omega),
      prod_sub_add_prod_sub]

/-- For `0 < d` and `k ≤ n i` for all `i`, the extremal number `ex n` of the `d`-dimensional
`(k + 1) × ⋯ × (k + 1)` identity matrix equals `(∏ i, n i) - ∏ i, (n i - k)` (coinciding with
`sat n (identityMatrix d (k + 1))`). -/
theorem ex_identityMatrix_eq {d k : ℕ} {n : Fin d → ℕ} (hd : 0 < d) (hn : ∀ i, k ≤ n i) :
    ex n (identityMatrix d (k + 1)) = (∏ i, n i) - ∏ i, (n i - k) := by
  induction k generalizing n with
  | zero => simp [ex_identityMatrix_one]
  | succ k ih =>
    rw [identityMatrix_succ_succ_eq_diagConcat hd k,
      ex_diagConcat_one_twice_of_pos hd (fun i ↦ by have := hn i; omega),
      diagConcat_identityMatrix_one hd k, ih (fun i ↦ by have := hn i; omega),
      prod_sub_add_prod_sub]

/-- Uniform-grid saturation number of `identityMatrix d (k + 1)`: for `0 < d` and `k ≤ n`,
`satUnif n (identityMatrix d (k + 1)) = n ^ d - (n - k) ^ d`. -/
theorem satUnif_identityMatrix_eq {d k n : ℕ} (hd : 0 < d) (hn : k ≤ n) :
    satUnif n (identityMatrix d (k + 1)) = n ^ d - (n - k) ^ d := by
  rw [satUnif_def, sat_identityMatrix_eq hd (fun _ ↦ hn)]; simp

/-- Uniform-grid extremal number of `identityMatrix d (k + 1)`: for `0 < d` and `k ≤ n`,
`exUnif n (identityMatrix d (k + 1)) = n ^ d - (n - k) ^ d`. -/
theorem exUnif_identityMatrix_eq {d k n : ℕ} (hd : 0 < d) (hn : k ≤ n) :
    exUnif n (identityMatrix d (k + 1)) = n ^ d - (n - k) ^ d := by
  rw [exUnif_def, ex_identityMatrix_eq hd (fun _ ↦ hn)]; simp

private lemma real_pow_sub_pow_bounds (m : ℕ) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a - b) * a ^ m ≤ a ^ (m + 1) - b ^ (m + 1) ∧
      a ^ (m + 1) - b ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * (a - b) * a ^ m := by
  have hsplit : ∀ r : ℕ, a ^ (r + 1) - b ^ (r + 1) = (a - b) * a ^ r + b * (a ^ r - b ^ r) :=
    fun _ ↦ by rw [sub_mul, mul_sub, ← pow_succ', ← pow_succ', sub_add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hnonneg : 0 ≤ a ^ (m + 1) - b ^ (m + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba (m + 1))
    rw [hsplit (m + 1)]
    refine ⟨le_add_of_nonneg_right (mul_nonneg hb0 hnonneg), ?_⟩
    let c := ((m + 1 : ℕ) : ℝ)
    have hmul := mul_le_mul hba ih.2 hnonneg (hb0.trans hba)
    refine (add_le_add_right hmul ((a - b) * a ^ (m + 1))).trans_eq ?_
    rw [show ((m + 1 + 1 : ℕ) : ℝ) = 1 + c by dsimp [c]; rw [Nat.cast_add, Nat.cast_one, add_comm],
      add_mul, add_mul, one_mul]
    congr 1
    rw [pow_succ', mul_left_comm a (c * (a - b)) (a ^ m), mul_assoc]

/-- For `0 < d` and `0 < k`, `satUnif n (identityMatrix d (k + 1))` grows as `Θ(n^{d - 1})` as
`n → ∞`. -/
theorem satUnif_identityMatrix_isTheta_pow {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (fun n : ℕ ↦ (satUnif n (identityMatrix d (k + 1)) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) := by
  have hm : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpointwise : ∀ n : ℕ, k ≤ n →
      (k : ℝ) * (n : ℝ) ^ (d - 1) ≤ (satUnif n (identityMatrix d (k + 1)) : ℝ) ∧
        (satUnif n (identityMatrix d (k + 1)) : ℝ) ≤
          ((d : ℝ) * (k : ℝ)) * (n : ℝ) ^ (d - 1) := fun n hn ↦ by
    rw [satUnif_identityMatrix_eq hd hn,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le n k) d), Nat.cast_pow, Nat.cast_pow]
    obtain ⟨hlow, hup⟩ := real_pow_sub_pow_bounds (d - 1) (Nat.cast_nonneg (n - k))
      (Nat.cast_le.mpr (Nat.sub_le n k))
    rw [hm, show (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) by rw [Nat.cast_sub hn, sub_sub_cancel]]
      at hlow hup
    exact ⟨hlow, hup⟩
  refine Asymptotics.IsBigO.antisymm
    (Asymptotics.IsBigO.of_bound ((d : ℝ) * (k : ℝ))
      (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩))
    (Asymptotics.IsBigO.of_bound (k : ℝ)⁻¹ (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩))
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    exact (hpointwise n hn).2
  · rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) ^ (d - 1) = (k : ℝ)⁻¹ * ((k : ℝ) * (n : ℝ) ^ (d - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hk_pos), one_mul]
      _ ≤ (k : ℝ)⁻¹ * (satUnif n (identityMatrix d (k + 1)) : ℝ) :=
          mul_le_mul_of_nonneg_left (hpointwise n hn).1 (inv_nonneg.mpr (le_of_lt hk_pos))

/-- For `0 < d` and `0 < k`, `exUnif n (identityMatrix d (k + 1))` grows as `Θ(n^{d - 1})` as
`n → ∞`. -/
theorem exUnif_identityMatrix_isTheta_pow {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (fun n : ℕ ↦ (exUnif n (identityMatrix d (k + 1)) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) := by
  obtain ⟨h₁, h₂⟩ := satUnif_identityMatrix_isTheta_pow (d := d) (k := k) hd hk
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp h₁
  obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.mp h₂
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hc₁
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hc₂
  refine ⟨Asymptotics.IsBigO.of_bound c₁ (Filter.eventually_atTop.mpr ⟨max k N₁, fun n hn ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound c₂ (Filter.eventually_atTop.mpr ⟨max k N₂, fun n hn ↦ ?_⟩)⟩
  · rw [exUnif_identityMatrix_eq hd (le_of_max_le_left hn),
      ← satUnif_identityMatrix_eq hd (le_of_max_le_left hn)]
    exact hN₁ n (le_of_max_le_right hn)
  · rw [exUnif_identityMatrix_eq hd (le_of_max_le_left hn),
      ← satUnif_identityMatrix_eq hd (le_of_max_le_left hn)]
    exact hN₂ n (le_of_max_le_right hn)

/-- Boundary counterexample at `k = 0`: for `0 < d`, `satUnif n (identityMatrix d 1) = 0` for all
`n`, which does not grow as `Θ(n^{d - 1})`. -/
theorem not_satUnif_identityMatrix_one_isTheta_pow {d : ℕ} (hd : 0 < d) :
    ¬ ((fun n : ℕ ↦ (satUnif n (identityMatrix d 1) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d - 1))) := by
  intro htheta
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp htheta.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  let n := max N 1
  have hbound := hN n (le_max_left N 1)
  rw [show satUnif n (identityMatrix d 1) = 0 by
      simpa using satUnif_identityMatrix_eq (k := 0) hd (Nat.zero_le n),
    Nat.cast_zero, norm_zero, mul_zero,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at hbound
  exact absurd ((one_le_pow₀ (by exact_mod_cast le_max_right N 1)).trans hbound) (by norm_num)

/-- Boundary counterexample at `k = 0`: for `0 < d`, `exUnif n (identityMatrix d 1) = 0` for all
`n`, which does not grow as `Θ(n^{d - 1})`. -/
theorem not_exUnif_identityMatrix_one_isTheta_pow {d : ℕ} (hd : 0 < d) :
    ¬ ((fun n : ℕ ↦ (exUnif n (identityMatrix d 1) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d - 1))) := by
  intro htheta
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp htheta.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  let n := max N 1
  have hbound := hN n (le_max_left N 1)
  rw [show exUnif n (identityMatrix d 1) = 0 by
      simpa using exUnif_identityMatrix_eq (k := 0) hd (Nat.zero_le n),
    Nat.cast_zero, norm_zero, mul_zero,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at hbound
  exact absurd ((one_le_pow₀ (by exact_mod_cast le_max_right N 1)).trans hbound) (by norm_num)

/-- Decomposition of every matrix `M` saturating for `identityMatrix d (k + 1)` (with `0 < d` and
`k ≤ n i` for all `i`) into `k` pairwise disjoint staircases `S j` whose union is `supportFinset M`
and whose weights satisfy
`#(S j) = staircaseWeight M (S j) = (∏ i, (n i - j)) - ∏ i, (n i - (j + 1))`. -/
theorem exists_staircase_decomp_of_isSaturating_identityMatrix {d k : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ i, k ≤ n i) {M : ZeroOneMatrix n}
    (hM : IsSaturating M (identityMatrix d (k + 1))) :
    ∃ S : Fin k → Finset (∀ i : Fin d, Fin (n i)),
      (∀ j, Order.IsStaircase (S j)) ∧
      Pairwise (Disjoint on S) ∧
      Finset.univ.biUnion S = supportFinset M ∧
      ∀ j : Fin k,
        #(S j) = staircaseWeight M (S j) ∧
        staircaseWeight M (S j) = (∏ i, (n i - j.1)) - ∏ i, (n i - (j.1 + 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction k generalizing n with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0⟩
    rw [isSaturating_identityMatrix_one_iff.mp hM, supportFinset_zeroMatrix]; simp
  | succ k ih =>
    have hn_pos : ∀ i, 0 < n i := fun i ↦ by have := hn i; omega
    have hn' : ∀ i, k ≤ n i - 1 := fun i ↦ by have := hn i; omega
    let hsub : ∀ i, n i - 1 ≤ n i := fun i ↦ Nat.sub_le (n i) 1
    have hM_twice : IsSaturating M
        (diagConcat (diagConcat (identityMatrix d k) (identityMatrix d 1))
          (identityMatrix d 1)) := by rwa [← identityMatrix_succ_succ_eq_diagConcat hd k]
    obtain ⟨T, hT_comp, hT_one, hT_below_false, hM'_sat₀, -⟩ :=
      exists_eraseStaircase_of_isSaturating_twice hd hn_pos hM_twice
    obtain ⟨S', hS'_stair, hS'_disj, hS'_union, hS'_wt⟩ :=
      ih hn' (by rwa [← diagConcat_identityMatrix_one hd k])
    let S : Fin (k + 1) → Finset (∀ i : Fin d, Fin (n i)) :=
      Fin.cons T (fun j ↦ (S' j).map (Order.liftPoint hsub))
    have hdisj_T_map : ∀ j : Fin k, Disjoint T ((S' j).map (Order.liftPoint hsub)) := fun j ↦
      Disjoint.mono_right (Finset.map_subset_map.mpr
        (hS'_union ▸ Finset.subset_biUnion_of_mem S' (Finset.mem_univ j)))
        (disjoint_supportFinset_eraseStaircaseRestrict M T)
    have hunion : Finset.univ.biUnion S = supportFinset M := by
      rw [supportFinset_eq_union_eraseStaircaseRestrict hd hn_pos hT_comp hT_one hT_below_false,
        ← hS'_union]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ, S,
        Fin.cons_zero, Fin.cons_succ, Finset.mem_union, Finset.mem_map]
      exact or_congr_right ⟨fun ⟨j, x', hx', h⟩ ↦ ⟨x', ⟨j, hx'⟩, h⟩,
        fun ⟨x', ⟨j, hx'⟩, h⟩ ↦ ⟨j, x', hx', h⟩⟩
    refine ⟨S, Fin.cases hT_comp.isStaircase (fun j' ↦ (hS'_stair j').map_liftPoint hsub),
      ?_, hunion, ?_⟩
    · intro i₁ i₂
      refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun j₂ _ ↦ hdisj_T_map j₂) i₂)
        (fun j₁ ↦ Fin.cases (fun _ ↦ (hdisj_T_map j₁).symm) (fun j₂ hne ↦ ?_) i₂) i₁
      exact (Finset.disjoint_map (Order.liftPoint hsub)).mpr
        (hS'_disj fun h ↦ hne (congrArg Fin.succ h))
    · intro j
      have hcard_eq_wt : #(S j) = staircaseWeight M (S j) :=
        (staircaseWeight_eq_card_iff.mpr fun x hx ↦ mem_supportFinset_iff.mp
          (hunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)).symm
      refine ⟨hcard_eq_wt, hcard_eq_wt ▸
        Fin.cases (by simpa [S] using hT_comp.card_eq hn_pos) (fun j' ↦ ?_) j⟩
      simp only [S, Fin.cons_succ, Finset.card_map, Fin.val_succ, (hS'_wt j').1, (hS'_wt j').2]
      rw [show (∏ i, ((n i - 1) - j'.1)) = ∏ i, (n i - (j'.1 + 1)) from
          Finset.prod_congr rfl fun _ _ ↦ by omega,
        show (∏ i, ((n i - 1) - (j'.1 + 1))) = ∏ i, (n i - (j'.1 + 1 + 1)) from
          Finset.prod_congr rfl fun _ _ ↦ by omega]

/-- Non-vacuity witness on the `3`-dimensional `4 × 4 × 4` grid (`d = 3`, `k = 2`): there exists
an explicit `4 × 4 × 4` 0-1 matrix saturating for `identityMatrix 3 3` of weight
`4 ^ 3 - (4 - 2) ^ 3 = 56`. -/
theorem exists_isSaturating_identityMatrix_dim_three :
    ∃ M : ZeroOneMatrix ![4, 4, 4],
      IsSaturating M (identityMatrix 3 3) ∧ weight M = 56 := by
  let n₂ : Fin 3 → ℕ := ![4, 4, 4]
  let n₁ : Fin 3 → ℕ := fun i ↦ n₂ i - 1
  let n₀ : Fin 3 → ℕ := fun i ↦ n₁ i - 1
  have hd : 0 < 3 := by decide
  have hM₀ : IsSaturating (zeroMatrix n₀) (identityMatrix 3 1) :=
    isSaturating_identityMatrix_one_iff.mpr rfl
  have hM₁ : IsSaturating (shellExtend (zeroMatrix n₀)) (identityMatrix 3 2) := by
    have := isSaturating_shellExtend_of_isSaturating (A := identityMatrix 3 0) hd
      (by rwa [diagConcat_identityMatrix_one hd 0])
    rwa [identityMatrix_succ_succ_eq_diagConcat hd 0]
  have hM₂ : IsSaturating (shellExtend (shellExtend (zeroMatrix n₀))) (identityMatrix 3 3) := by
    have := isSaturating_shellExtend_of_isSaturating (A := identityMatrix 3 1) hd
      (by rwa [diagConcat_identityMatrix_one hd 1])
    rwa [identityMatrix_succ_succ_eq_diagConcat hd 1]
  refine ⟨shellExtend (shellExtend (zeroMatrix n₀)), hM₂, le_antisymm ?_ ?_⟩
  · exact (weight_le_ex_of_isSaturating hM₂).trans_eq
      (by rw [ex_identityMatrix_eq (k := 2) hd (by decide)]; decide)
  · exact (by rw [sat_identityMatrix_eq (k := 2) hd (by decide)]; decide :
      56 = sat n₂ (identityMatrix 3 3)).trans_le (sat_le_weight_of_isSaturating hM₂)

end IdentityMatrixSaturation

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
