module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Hong Liu, Zixiang Xu, "Stability
   Through Non-Shadows", arXiv:2212.07821v2, https://arxiv.org/abs/2212.07821v2, DOI:
   https://doi.org/10.1007/s00493-023-00053-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Snevily

import PaperLib.Combinatorics.SetFamily.HiltonMilner
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability for Set Families with Bounded Symmetric Differences via Non-Shadows

This module formalizes the non-shadow linear-algebraic and structural stability theory for finite
set families with pairwise symmetric differences bounded by `2 * k + 1` (and the even-diameter
reduction for `2 * k`) from Gao, Liu, and Xu (*Stability through non-shadows*, *Combinatorica*
2023, `arXiv:2212.07821`, Section 1 lines 181–186 and Section 3.1 lines 298–351):

1. **Even symmetric-difference multilinear forms and non-shadow linear independence**: for an
   even-sized family `ℱe` with pairwise symmetric differences at most `2 * k + 1`, associating
   `Papers.«arxiv-2212.07821».evenSymmDiffForm k F` to each `F ∈ ℱe` and `Finset.subsetMonomial ℚ T`
   to each `k`-set `T` in the `k`-non-shadow `{T ∈ powersetCard k univ | ∀ F ∈ ℱe, ¬ T ⊆ F}` yields
   a `ℚ`-linearly independent family in `Finset.multilinearSubmodule ℚ α k`, bounding
   `#ℱe + #𝒮 ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i`.
2. **Parity balance and non-shadow structural concentration**: when `∅ ∈ ℱ`, pairwise symmetric
   differences are at most `2 * k + 1`, and the even-subfamily `k`-non-shadow has cardinality
   strictly below `(Fintype.card α - 5 * k - 1).choose k`, there is a center `A` with
   `#(F ∆ A) ≤ k + 1` for every `F ∈ ℱ`.
3. **Unconditional Hamming-ball dichotomy and sharp Kleitman odd-ball stability**:
   - Unconditionally for all `[Fintype α]`, `k : ℕ`, and `ℱ`, pairwise symmetric-difference
     diameter `≤ 2 * k + 1` implies either
     `#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
       2 * (Fintype.card α - 5 * k - 1).choose k`
     or `ℱ` lies in a translate of `powersetCardLe (k + 1) univ`.
   - Under the sharp threshold `2 * k + 2 ≤ Fintype.card α` (or unconditionally for `k ≤ 1`),
     containment in a translate of `powersetCardLe (k + 1) univ` further implies either containment
     in a translate of `Finset.kleitmanOddBallFamily y k` or the Frankl–Hilton–Milner bound
     `#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
       (Fintype.card α - k - 2).choose k + 1`.
4. **Comparison with Frankl's odd-diameter stability bound and even-diameter corollary**: for
   `1 ≤ k` and `10 * k ^ 2 ≤ n` (strictly for `10 * k ^ 2 < n`), the non-shadow bound improves on
   Frankl's bound; lifting `α` to `Option α` yields the even-diameter `2 * k` stability bound.

## Main declarations

* `Papers.«arxiv-2212.07821».evenSymmDiffForm`, `Papers.«arxiv-2212.07821».evenSymmDiffForm_def`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_apply`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_mem_multilinearSubmodule`: degree-`k` multilinear
  polynomial vanishing when `#(F ∆ X) ∈ {2, 4, ..., 2 * k}`.
* `Papers.«arxiv-2212.07821».linearIndependent_evenSymmDiffNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_add_card_nonShadow_le_sum_choose`: joint linear independence
  with `k`-non-shadow monomials and resulting dimension inequality.
* `Papers.«arxiv-2212.07821».card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le`,
  `Papers.«arxiv-2212.07821».exists_forall_card_symmDiff_le_succ_of_card_nonShadow_lt`:
  set-difference parity balance and radius-`(k + 1)` Hamming-ball concentration from small
  non-shadows.
* `Papers.«arxiv-2212.07821».card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ`:
  unconditional first clause of symmetric-difference stability.
* `Papers.«arxiv-2212.07821».exists_counterexample_symmetricStability_fin_five`,
  `Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le`,
  `Papers.«arxiv-2212.07821».card_le_or_exists_subset_kleitmanOddBallFamily`,
  `Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one`,
  `Papers.«arxiv-2212.07821».card_le_or_exists_subset_kleitmanOddBallFamily_of_le_one`: boundary
  counterexample at `n = 5, k = 2`, sharp repaired Kleitman odd-ball refinement for
  `2 * k + 2 ≤ Fintype.card α`, and unconditional `k ≤ 1` refinement.
* `Papers.«arxiv-2212.07821».two_mul_sum_choose_sub_le_frankl_odd_of_ten_mul_sq_le`,
  `Papers.«arxiv-2212.07821».two_mul_sum_choose_sub_lt_frankl_odd_of_ten_mul_sq_lt`,
  `Papers.«arxiv-2212.07821».card_le_sum_choose_succ_sub_of_forall_card_symmDiff_le_two_mul`,
  `Papers.«arxiv-2212.07821».exists_nontrivial_symmetricStability_witnesses`: comparison at
  `n ≥ 10 * k ^ 2`, even-diameter `Option α` reduction, and `[Nontrivial]` witnesses on `Fin 7`.

## Source correspondence

From `main.tex`:

- `\label{claim:S1}` (lines 302–322): `Papers.«arxiv-2212.07821».evenSymmDiffForm`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_def`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_apply`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_mem_multilinearSubmodule`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_self_ne_zero`,
  `Papers.«arxiv-2212.07821».evenSymmDiffForm_eq_zero_of_even_ne`,
  `Papers.«arxiv-2212.07821».linearIndependent_evenSymmDiffNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_add_card_nonShadow_le_sum_choose`.
- `\label{claim:S2}` (lines 327–329):
  `Papers.«arxiv-2212.07821».card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le`.
- `\label{claim:S3}` (lines 333–344):
  `Papers.«arxiv-2212.07821».exists_forall_card_symmDiff_le_succ_of_card_nonShadow_lt`.
- `\label{thm:SymmetricStability}` (lines 181–184, 300–350):
  `Papers.«arxiv-2212.07821».card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ`,
  `Papers.«arxiv-2212.07821».exists_counterexample_symmetricStability_fin_five`,
  `Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le`,
  `Papers.«arxiv-2212.07821».card_le_or_exists_subset_kleitmanOddBallFamily`,
  `Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one`,
  `Papers.«arxiv-2212.07821».card_le_or_exists_subset_kleitmanOddBallFamily_of_le_one`.
- Lines 185–186 remarks and non-vacuity witnesses:
  `Papers.«arxiv-2212.07821».two_mul_sum_choose_sub_le_frankl_odd_of_ten_mul_sq_le`,
  `Papers.«arxiv-2212.07821».two_mul_sum_choose_sub_lt_frankl_odd_of_ten_mul_sq_lt`,
  `Papers.«arxiv-2212.07821».card_le_sum_choose_succ_sub_of_forall_card_symmDiff_le_two_mul`,
  `Papers.«arxiv-2212.07821».exists_nontrivial_symmetricStability_witnesses`.

## Formalization notes

In `main.tex` (Theorem 1.8, lines 181–184 and
346–350), the first clause holds unconditionally for all `n, k ≥ 0`, whereas the "Furthermore"
refinement omits the ground-set size threshold `n ≥ 2 * k + 2` needed when invoking the
Hilton–Milner bound (`n > 2 * (k + 1)`) on the `(k + 1)`-uniform slice `ℋ` (with `n = 2 * k + 2`
also valid via complementary pairing). At `n = 5, k = 2`, the Hamming ball
`ℱ = powersetCardLe 3 univ` on `Fin 5` has pairwise symmetric differences at most `5 = 2 * 2 + 1`,
is trivially a translate of `powersetCardLe 3 univ`, and has `#ℱ = 26`, strictly exceeding both
every translate of `kleitmanOddBallFamily y 2` (size `22`) and the stated bound `22 - 0 + 1 = 23`
(`Papers.«arxiv-2212.07821».exists_counterexample_symmetricStability_fin_five`). Adding
`2 * k + 2 ≤ Fintype.card α` sharply repairs the refinement
(`Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le`,
`Papers.«arxiv-2212.07821».card_le_or_exists_subset_kleitmanOddBallFamily`), while for `k ≤ 1` the
refinement holds unconditionally on all finite ground types
(`Papers.«arxiv-2212.07821».exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one`).
-/

public section

namespace Papers.arxiv_2212_07821

open Finset
open scoped FinsetFamily symmDiff

/-! ### 1. Even symmetric-difference multilinear forms and non-shadow linear independence -/

section EvenSymmDiffParity

variable {α : Type*} [DecidableEq α]

private lemma card_symmDiff_eq_add_sdiff (A B : Finset α) :
    #(A ∆ B) = #(A \ B) + #(B \ A) := by
  rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]

private lemma card_symmDiff_add_two_mul_inter (A B : Finset α) :
    #(A ∆ B) + 2 * #(A ∩ B) = #A + #B := by
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  rw [card_symmDiff_eq_add_sdiff]
  omega

end EvenSymmDiffParity

section NonShadowIndependence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree-`k` multilinear symmetric-difference polynomial associated to `F : Finset α`,
written as a product of `k` degree-`1` affine intersection-difference factors so that evaluating at
`X : Finset α` gives `∏ l ∈ Icc 1 k, ((#(F ∆ X) : ℚ) - 2 * l)`. -/
@[expose]
def evenSymmDiffForm (k : ℕ) (F : Finset α) : Finset α → ℚ :=
  fun X ↦ ∏ l ∈ Icc 1 k,
    (1 * (#(Fᶜ ∩ X) : ℚ) + (-1) * (#(F ∩ X) : ℚ) - (2 * (l : ℚ) - (#F : ℚ)))

/-- Definitional unfolding of `Papers.«arxiv-2212.07821».evenSymmDiffForm`. -/
theorem evenSymmDiffForm_def (k : ℕ) (F : Finset α) :
    evenSymmDiffForm k F =
      fun X ↦ ∏ l ∈ Icc 1 k,
        (1 * (#(Fᶜ ∩ X) : ℚ) + (-1) * (#(F ∩ X) : ℚ) - (2 * (l : ℚ) - (#F : ℚ))) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2212.07821».evenSymmDiffForm` in terms of `#(F ∆ X)`. -/
@[simp, grind =]
theorem evenSymmDiffForm_apply (k : ℕ) (F X : Finset α) :
    evenSymmDiffForm k F X = ∏ l ∈ Icc 1 k, ((#(F ∆ X) : ℚ) - 2 * (l : ℚ)) := by
  rw [evenSymmDiffForm_def]
  refine prod_congr rfl fun l _ ↦ ?_
  have hcompl : Fᶜ ∩ X = X \ F := by
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  have hcardF : #(F \ X) + #(F ∩ X) = #F := card_sdiff_add_card_inter F X
  have hsymm : #(F ∆ X) = #(F \ X) + #(X \ F) := card_symmDiff_eq_add_sdiff F X
  rw [hcompl]
  have hF_q : (#(F \ X) : ℚ) + (#(F ∩ X) : ℚ) = (#F : ℚ) := by exact_mod_cast hcardF
  have hsymm_q : (#(F ∆ X) : ℚ) = (#(F \ X) : ℚ) + (#(X \ F) : ℚ) := by exact_mod_cast hsymm
  linarith

/-- Every `evenSymmDiffForm k F` belongs to the multilinear subspace `multilinearSubmodule ℚ α k`
of degree at most `k`. -/
theorem evenSymmDiffForm_mem_multilinearSubmodule (k : ℕ) (F : Finset α) :
    evenSymmDiffForm k F ∈ multilinearSubmodule ℚ α k := by
  have hfun : evenSymmDiffForm k F =
      ∏ l ∈ Icc 1 k, (fun X : Finset α ↦
        1 * (#(Fᶜ ∩ X) : ℚ) + (-1) * (#(F ∩ X) : ℚ) - (2 * (l : ℚ) - (#F : ℚ))) := by
    ext X
    rw [evenSymmDiffForm_def, Finset.prod_apply]
  have hcard : #(Icc 1 k) ≤ k := by
    rw [Nat.card_Icc]
    omega
  rw [hfun]
  exact prod_mem_multilinearSubmodule hcard fun l _ ↦
    affineInterDiffForm_mem_multilinearSubmodule Fᶜ F 1 (-1) (2 * (l : ℚ) - (#F : ℚ))

/-- Diagonal nonvanishing of `evenSymmDiffForm`: `evenSymmDiffForm k F F ≠ 0`. -/
theorem evenSymmDiffForm_self_ne_zero (k : ℕ) (F : Finset α) :
    evenSymmDiffForm k F F ≠ 0 := by
  rw [evenSymmDiffForm_apply, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero,
    prod_ne_zero_iff]
  intro l hl
  have hl1 : (1 : ℚ) ≤ (l : ℚ) := by exact_mod_cast (mem_Icc.mp hl).1
  linarith

/-- Off-diagonal vanishing of `evenSymmDiffForm` on distinct sets of even cardinality with
symmetric difference at most `2 * k + 1`. -/
theorem evenSymmDiffForm_eq_zero_of_even_ne {k : ℕ} {A B : Finset α}
    (hA : Even #A) (hB : Even #B) (hdiam : #(A ∆ B) ≤ 2 * k + 1) (hne : A ≠ B) :
    evenSymmDiffForm k A B = 0 := by
  rw [evenSymmDiffForm_apply]
  have hpar := card_symmDiff_add_two_mul_inter A B
  rw [Nat.even_iff] at hA hB
  have heven_sd : Even #(A ∆ B) := by
    rw [Nat.even_iff]
    omega
  obtain ⟨l, hl_add⟩ := heven_sd
  have hl_eq : #(A ∆ B) = 2 * l := by omega
  have hpos : 0 < #(A ∆ B) :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne))
  have hl_mem : l ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
  refine prod_eq_zero hl_mem ?_
  rw [hl_eq]
  push_cast
  ring

/-- Joint `ℚ`-linear independence of `{evenSymmDiffForm k F | F ∈ ℱe}` and the `k`-non-shadow
monomials `{subsetMonomial ℚ T | T ∈ powersetCard k univ, ∀ F ∈ ℱe, ¬ T ⊆ F}` for any family `ℱe`
of even-sized subsets with pairwise symmetric differences at most `2 * k + 1`. -/
theorem linearIndependent_evenSymmDiffNonShadowForms {k : ℕ} {ℱe : Finset (Finset α)}
    (hEven : ∀ F ∈ ℱe, Even #F)
    (hDiam : ∀ A ∈ ℱe, ∀ B ∈ ℱe, #(A ∆ B) ≤ 2 * k + 1) :
    LinearIndependent ℚ
      (Sum.elim (fun F : ↥ℱe ↦ evenSymmDiffForm k F.1)
        (fun T : ↥{T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱe, ¬ T ⊆ F} ↦
          subsetMonomial ℚ T.1)) := by
  set 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱe, ¬ T ⊆ F}
  set g : ↥ℱe ⊕ ↥𝒮 → Finset α → ℚ :=
    Sum.elim (fun F : ↥ℱe ↦ evenSymmDiffForm k F.1) (fun T : ↥𝒮 ↦ subsetMonomial ℚ T.1)
  let z : ↥ℱe ⊕ ↥𝒮 → Finset α := Sum.elim (fun F : ↥ℱe ↦ F.1) (fun T : ↥𝒮 ↦ T.1)
  let e₁ : ↥ℱe ≃ Fin (Fintype.card ↥ℱe) := Fintype.equivFin ↥ℱe
  let e₂ : ↥𝒮 ≃ Fin (Fintype.card ↥𝒮) := Fintype.equivFin ↥𝒮
  let e : ↥ℱe ⊕ ↥𝒮 ≃ Fin (Fintype.card ↥ℱe + Fintype.card ↥𝒮) :=
    (Equiv.sumCongr e₁ e₂).trans finSumFinEquiv
  have hli_fin : LinearIndependent ℚ (g ∘ e.symm) := by
    refine Function.linearIndependent_of_triangular_gt (z := z ∘ e.symm) ?_ ?_
    · intro i j hji
      simp only [Function.comp_apply]
      obtain ⟨i', rfl⟩ := e.surjective i
      obtain ⟨j', rfl⟩ := e.surjective j
      simp only [Equiv.symm_apply_apply]
      have hij_ne : i' ≠ j' := fun hEq ↦ hji.ne (congrArg e hEq.symm)
      rcases i' with F₁ | T₁ <;> rcases j' with F₂ | T₂
      · exact evenSymmDiffForm_eq_zero_of_even_ne (hEven F₁.1 F₁.2) (hEven F₂.1 F₂.2)
          (hDiam F₁.1 F₁.2 F₂.1 F₂.2) fun hEq ↦ hij_ne (congrArg Sum.inl (Subtype.ext hEq))
      · exfalso
        have hlt₁ : (e (Sum.inl F₁)).1 < Fintype.card ↥ℱe := (e₁ F₁).isLt
        have hge₂ : Fintype.card ↥ℱe ≤ (e (Sum.inr T₂)).1 := by
          simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        exact not_lt_of_ge (lt_of_lt_of_le hlt₁ hge₂).le hji
      · simp only [g, z, Sum.elim_inr, Sum.elim_inl, subsetMonomial_apply, ite_eq_right_iff,
          one_ne_zero, imp_false]
        exact (mem_filter.mp T₁.2).2 F₂.1 F₂.2
      · simp only [g, z, Sum.elim_inr, subsetMonomial_apply, ite_eq_right_iff, one_ne_zero,
          imp_false]
        intro hsub
        have hcard₁ : #T₁.1 = k := (mem_powersetCard.mp (mem_filter.mp T₁.2).1).2
        have hcard₂ : #T₂.1 = k := (mem_powersetCard.mp (mem_filter.mp T₂.2).1).2
        have hEq : T₁.1 = T₂.1 := eq_of_subset_of_card_le hsub (by omega)
        exact hij_ne (congrArg Sum.inr (Subtype.ext hEq))
    · intro i
      simp only [Function.comp_apply]
      rcases e.symm i with F | T
      · exact evenSymmDiffForm_self_ne_zero k F.1
      · simp [g, z]
  have hcomp : (g ∘ e.symm) ∘ e = g := by
    ext x X
    simp
  rw [← hcomp]
  exact hli_fin.comp e e.injective

/-- Multilinear dimension bound combining an even-sized family `ℱe` of pairwise symmetric
difference at most `2 * k + 1` with its `k`-non-shadow:
`#ℱe + #{T ∈ powersetCard k univ | ∀ F ∈ ℱe, ¬ T ⊆ F} ≤ ∑ i ∈ range (k + 1), (card α).choose i`. -/
theorem card_add_card_nonShadow_le_sum_choose {k : ℕ} {ℱe : Finset (Finset α)}
    (hEven : ∀ F ∈ ℱe, Even #F)
    (hDiam : ∀ A ∈ ℱe, ∀ B ∈ ℱe, #(A ∆ B) ≤ 2 * k + 1) :
    #ℱe + #{T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱe, ¬ T ⊆ F} ≤
      ∑ i ∈ range (k + 1), (Fintype.card α).choose i := by
  let 𝒮 : Finset (Finset α) := {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱe, ¬ T ⊆ F}
  have hbound := card_add_card_le_sum_choose_of_linearIndependent_mem (s := k)
    (f₁ := fun F : ↥ℱe ↦ evenSymmDiffForm k F.1)
    (f₂ := fun T : ↥𝒮 ↦ subsetMonomial ℚ T.1)
    (fun F ↦ evenSymmDiffForm_mem_multilinearSubmodule k F.1)
    (fun T ↦ subsetMonomial_mem_multilinearSubmodule
      (mem_powersetCard.mp (mem_filter.mp T.2).1).2.le)
    (linearIndependent_evenSymmDiffNonShadowForms hEven hDiam)
  simpa only [Fintype.card_coe, 𝒮] using hbound

end NonShadowIndependence

/-! ### 2. Set-difference parity balance and small non-shadow concentration -/

section StructuralClaims

/-- For sets `F₁, F` of even cardinality with `#F ≤ #F₁` and `#(F₁ ∆ F) ≤ 2 * k + 1`, attaining
`#(F \ F₁) = k` forces `#(F₁ \ F) = k` and `#F₁ = #F`. -/
theorem card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le {α : Type*} [DecidableEq α] {k : ℕ}
    {F₁ F : Finset α} (hF₁ : Even #F₁) (hF : Even #F) (hle : #F ≤ #F₁)
    (hdiam : #(F₁ ∆ F) ≤ 2 * k + 1) (hsdiff : #(F \ F₁) = k) :
    #(F₁ \ F) = k ∧ #F₁ = #F := by
  have hcard₁ := card_sdiff_add_card_inter F₁ F
  have hcard₂ := card_sdiff_add_card_inter F F₁
  rw [inter_comm F F₁] at hcard₂
  have hsymm := card_symmDiff_eq_add_sdiff F₁ F
  rw [Nat.even_iff] at hF₁ hF
  omega

private lemma card_sdiff_le_of_card_le_card_symmDiff_le {α : Type*} [DecidableEq α] {k : ℕ}
    {F₁ F : Finset α} (hle : #F ≤ #F₁) (hdiam : #(F₁ ∆ F) ≤ 2 * k + 1) :
    #(F \ F₁) ≤ k := by
  have hcard₁ := card_sdiff_add_card_inter F₁ F
  have hcard₂ := card_sdiff_add_card_inter F F₁
  rw [inter_comm F F₁] at hcard₂
  have hsymm := card_symmDiff_eq_add_sdiff F₁ F
  omega

private lemma exists_subset_compl_and_mem_even_of_card_nonShadow_lt {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} {U : Finset α}
    (hn : 6 * k + 1 ≤ Fintype.card α) (hU : #U ≤ 5 * k + 1)
    (hnonShadow :
      #({T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, Even #F → ¬ T ⊆ F}) <
        (Fintype.card α - 5 * k - 1).choose k) :
    ∃ Q : Finset α, #Q = k ∧ Q ⊆ Uᶜ ∧ ∃ G ∈ ℱ, Even #G ∧ Q ⊆ G := by
  let 𝒮 : Finset (Finset α) :=
    {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, Even #F → ¬ T ⊆ F}
  have hcompl_ge : Fintype.card α - 5 * k - 1 ≤ #Uᶜ := by
    rw [card_compl]
    omega
  have hlt : #𝒮 < #(powersetCard k Uᶜ) := by
    rw [card_powersetCard]
    exact lt_of_lt_of_le hnonShadow (Nat.choose_le_choose k hcompl_ge)
  have hnot_sub : ¬ (powersetCard k Uᶜ ⊆ 𝒮) := fun hsub ↦ hlt.not_ge (card_le_card hsub)
  obtain ⟨Q, hQU, hQnot⟩ := not_subset.mp hnot_sub
  rw [mem_powersetCard] at hQU
  have hQuniv : Q ∈ powersetCard k (univ : Finset α) :=
    mem_powersetCard.mpr ⟨subset_univ Q, hQU.2⟩
  have hnot_all : ¬ (∀ F ∈ ℱ, Even #F → ¬ Q ⊆ F) := fun hall ↦
    hQnot (mem_filter.mpr ⟨hQuniv, hall⟩)
  push Not at hnot_all
  obtain ⟨G, hG, hGeven, hQG⟩ := hnot_all
  exact ⟨Q, hQU.2, hQU.1, G, hG, hGeven, hQG⟩

/-- If `∅ ∈ ℱ`, every pair in `ℱ` has symmetric difference at most `2 * k + 1`, and fewer than
`(Fintype.card α - 5 * k - 1).choose k` sets of size `k` fail to lie in the `k`-shadow of the
even-sized subfamily `{F ∈ ℱ | Even #F}`, then there exists `A : Finset α` with
`#(F ∆ A) ≤ k + 1` for every `F ∈ ℱ`. -/
theorem exists_forall_card_symmDiff_le_succ_of_card_nonShadow_lt {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)} (hempty : ∅ ∈ ℱ)
    (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1)
    (hnonShadow :
      #({T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ ℱ, Even #F → ¬ T ⊆ F}) <
        (Fintype.card α - 5 * k - 1).choose k) :
    ∃ A : Finset α, ∀ F ∈ ℱ, #(F ∆ A) ≤ k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨∅, fun F hF ↦ ?_⟩
    simpa using hdiam F hF ∅ hempty
  have hchoose_pos : 0 < (Fintype.card α - 5 * k - 1).choose k :=
    lt_of_le_of_lt (Nat.zero_le _) hnonShadow
  have hk_le_sub : k ≤ Fintype.card α - 5 * k - 1 := by
    by_contra hlt
    exact hchoose_pos.ne' (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
  have hn : 6 * k + 1 ≤ Fintype.card α := by omega
  have hcard_le : ∀ F ∈ ℱ, #F ≤ 2 * k + 1 := fun F hF ↦ by
    have h := hdiam F hF ∅ hempty
    rwa [← bot_eq_empty, symmDiff_bot] at h
  let ℱe : Finset (Finset α) := {F ∈ ℱ | Even #F}
  have hempty_e : ∅ ∈ ℱe := mem_filter.mpr ⟨hempty, by simp⟩
  obtain ⟨F₁, hF₁e, hF₁_max⟩ := exists_max_image ℱe card ⟨∅, hempty_e⟩
  have hF₁_mem : F₁ ∈ ℱ := (mem_filter.mp hF₁e).1
  have hF₁_even : Even #F₁ := (mem_filter.mp hF₁e).2
  have hF₁_le : #F₁ ≤ 2 * k := by
    have hle := hcard_le F₁ hF₁_mem
    have hev := hF₁_even
    rw [Nat.even_iff] at hev
    omega
  obtain ⟨R, hR_card, hR_compl, E, hE_mem, hE_even, hRE⟩ :=
    exists_subset_compl_and_mem_even_of_card_nonShadow_lt hn (by omega : #F₁ ≤ 5 * k + 1)
      hnonShadow
  have hEe : E ∈ ℱe := mem_filter.mpr ⟨hE_mem, hE_even⟩
  have hRE_sdiff : R ⊆ E \ F₁ := fun x hx ↦
    mem_sdiff.mpr ⟨hRE hx, mem_compl.mp (hR_compl hx)⟩
  have hE_sdiff_eq : #(E \ F₁) = k := le_antisymm
    (card_sdiff_le_of_card_le_card_symmDiff_le (hF₁_max E hEe) (hdiam F₁ hF₁_mem E hE_mem))
    (hR_card ▸ card_le_card hRE_sdiff)
  obtain ⟨hF₁E_sdiff, hF₁E_card⟩ := card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le
    hF₁_even hE_even (hF₁_max E hEe) (hdiam F₁ hF₁_mem E hE_mem) hE_sdiff_eq
  set A : Finset α := F₁ ∩ E
  refine ⟨A, fun F hF ↦ ?_⟩
  by_contra hF_gt
  push Not at hF_gt
  have hunion_le : #(F₁ ∪ E ∪ F) ≤ 5 * k + 1 := by
    have hFE_eq : F₁ ∪ E = F₁ ∪ (E \ F₁) := union_sdiff_self_eq_union.symm
    have hFE_le : #(F₁ ∪ E) ≤ 3 * k := by
      rw [hFE_eq]
      exact (card_union_le F₁ (E \ F₁)).trans (by omega)
    exact (card_union_le (F₁ ∪ E) F).trans
      ((Nat.add_le_add hFE_le (hcard_le F hF)).trans (by omega))
  obtain ⟨Q, hQ_card, hQ_compl, T, hT_mem, hT_even, hQT⟩ :=
    exists_subset_compl_and_mem_even_of_card_nonShadow_lt hn hunion_le hnonShadow
  have hTe : T ∈ ℱe := mem_filter.mpr ⟨hT_mem, hT_even⟩
  have hQ_not_union : ∀ x ∈ Q, x ∉ F₁ ∧ x ∉ E ∧ x ∉ F := fun x hx ↦ by
    have hnot := mem_compl.mp (hQ_compl hx)
    simp only [mem_union, not_or] at hnot
    exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
  have hQ_sub_TF₁ : Q ⊆ T \ F₁ := fun x hx ↦
    mem_sdiff.mpr ⟨hQT hx, (hQ_not_union x hx).1⟩
  have hQ_sub_TE : Q ⊆ T \ E := fun x hx ↦
    mem_sdiff.mpr ⟨hQT hx, (hQ_not_union x hx).2.1⟩
  have hTF₁_le : #(T \ F₁) ≤ k :=
    card_sdiff_le_of_card_le_card_symmDiff_le (hF₁_max T hTe) (hdiam F₁ hF₁_mem T hT_mem)
  have hTE_le : #(T \ E) ≤ k :=
    card_sdiff_le_of_card_le_card_symmDiff_le (hF₁E_card ▸ hF₁_max T hTe)
      (hdiam E hE_mem T hT_mem)
  have hQ_eq_TF₁ : Q = T \ F₁ := eq_of_subset_of_card_le hQ_sub_TF₁ (hQ_card ▸ hTF₁_le)
  have hQ_eq_TE : Q = T \ E := eq_of_subset_of_card_le hQ_sub_TE (hQ_card ▸ hTE_le)
  have hTF₁_card : #(T \ F₁) = k := by rw [← hQ_eq_TF₁, hQ_card]
  obtain ⟨_, hF₁T_card⟩ := card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le
    hF₁_even hT_even (hF₁_max T hTe) (hdiam F₁ hF₁_mem T hT_mem) hTF₁_card
  have hT_sub_AQ : T ⊆ A ∪ Q := fun x hxT ↦ by
    by_cases hxF₁ : x ∈ F₁
    · by_cases hxE : x ∈ E
      · exact mem_union_left Q (mem_inter.mpr ⟨hxF₁, hxE⟩)
      · exact mem_union_right A (hQ_eq_TE.symm ▸ mem_sdiff.mpr ⟨hxT, hxE⟩)
    · exact mem_union_right A (hQ_eq_TF₁.symm ▸ mem_sdiff.mpr ⟨hxT, hxF₁⟩)
  have hdisj_AQ : Disjoint A Q := disjoint_right.mpr fun x hxQ hxA ↦
    (hQ_not_union x hxQ).1 (mem_inter.mp hxA).1
  have hA_add_k : #A + k = #F₁ := by
    have h := card_sdiff_add_card_inter F₁ E
    dsimp only [A]
    omega
  have hAQ_card : #(A ∪ Q) = #T := by
    rw [card_union_of_disjoint hdisj_AQ, hQ_card, hA_add_k, hF₁T_card]
  have hT_eq_AQ : T = A ∪ Q := eq_of_subset_of_card_le hT_sub_AQ hAQ_card.le
  have hTF_eq : T ∆ F = (F ∆ A) ∪ Q := by
    rw [hT_eq_AQ]
    ext x
    have hxQ : x ∈ Q → x ∉ A ∧ x ∉ F := fun hx ↦
      ⟨fun hxA ↦ (hQ_not_union x hx).1 (mem_inter.mp hxA).1, (hQ_not_union x hx).2.2⟩
    simp only [mem_symmDiff, mem_union]
    tauto
  have hdisj_FAQ : Disjoint (F ∆ A) Q := disjoint_right.mpr fun x hxQ hxFA ↦ by
    rcases mem_symmDiff.mp hxFA with ⟨hxF, _⟩ | ⟨hxA, _⟩
    · exact (hQ_not_union x hxQ).2.2 hxF
    · exact (hQ_not_union x hxQ).1 (mem_inter.mp hxA).1
  have hTF_card : 2 * k + 2 ≤ #(T ∆ F) := by
    rw [hTF_eq, card_union_of_disjoint hdisj_FAQ, hQ_card]
    omega
  exact hTF_card.not_gt (Nat.lt_succ_of_le (hdiam T hT_mem F hF))

end StructuralClaims

/-! ### 3. Unconditional first clause, boundary counterexample, and Kleitman odd-ball refinement -/

section ParityTranslate

private lemma exists_mem_symmDiffFamily_card_le_two_mul_even {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    ∃ W ∈ ℱ, #ℱ ≤ 2 * #({F ∈ symmDiffFamily W ℱ | Even #F}) := by
  obtain ⟨U, hU⟩ := hℱ
  set ℱ₁ : Finset (Finset α) := symmDiffFamily U ℱ
  have hpart := card_filter_add_card_filter_not (s := ℱ₁) (fun F : Finset α ↦ Even #F)
  have hcard₁ : #ℱ₁ = #ℱ := card_symmDiffFamily U ℱ
  by_cases hle : #({F ∈ ℱ₁ | ¬ Even #F}) ≤ #({F ∈ ℱ₁ | Even #F})
  · refine ⟨U, hU, ?_⟩
    change #ℱ ≤ 2 * #({F ∈ ℱ₁ | Even #F})
    calc
      #ℱ = #ℱ₁ := hcard₁.symm
      _ = #({F ∈ ℱ₁ | Even #F}) + #({F ∈ ℱ₁ | ¬ Even #F}) := hpart.symm
      _ ≤ #({F ∈ ℱ₁ | Even #F}) + #({F ∈ ℱ₁ | Even #F}) := Nat.add_le_add_left hle _
      _ = 2 * #({F ∈ ℱ₁ | Even #F}) := (two_mul _).symm
  · have hgt : #({F ∈ ℱ₁ | Even #F}) < #({F ∈ ℱ₁ | ¬ Even #F}) := Nat.lt_of_not_ge hle
    have hne : ({F ∈ ℱ₁ | ¬ Even #F}).Nonempty := card_pos.mp (by omega)
    obtain ⟨V, hV⟩ := hne
    have hV_mem : V ∈ ℱ₁ := (mem_filter.mp hV).1
    have hV_odd : ¬ Even #V := (mem_filter.mp hV).2
    obtain ⟨W, hW, hUW⟩ := mem_symmDiffFamily.mp hV_mem
    have hVU : V ∆ U = W := by
      rw [← hUW, symmDiff_comm U W, symmDiff_symmDiff_cancel_right]
    have hcomp : symmDiffFamily V ℱ₁ = symmDiffFamily W ℱ := by
      rw [symmDiffFamily_comp, hVU]
    have himg_sub : ({F ∈ ℱ₁ | ¬ Even #F}).image (fun A ↦ V ∆ A) ⊆
        {G ∈ symmDiffFamily W ℱ | Even #G} := by
      intro G hG
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hG
      have hA_mem : A ∈ ℱ₁ := (mem_filter.mp hA).1
      have hA_odd : ¬ Even #A := (mem_filter.mp hA).2
      refine mem_filter.mpr ⟨hcomp ▸ symmDiff_mem_symmDiffFamily hA_mem, ?_⟩
      have hpar := card_symmDiff_add_two_mul_inter V A
      rw [Nat.even_iff] at hV_odd hA_odd ⊢
      omega
    have himg_card : #({F ∈ ℱ₁ | ¬ Even #F}) ≤ #({G ∈ symmDiffFamily W ℱ | Even #G}) := by
      rw [← card_image_of_injective _ (symmDiff_right_involutive V).injective]
      exact card_le_card himg_sub
    refine ⟨W, hW, ?_⟩
    calc
      #ℱ = #ℱ₁ := hcard₁.symm
      _ = #({F ∈ ℱ₁ | Even #F}) + #({F ∈ ℱ₁ | ¬ Even #F}) := hpart.symm
      _ ≤ #({F ∈ ℱ₁ | ¬ Even #F}) + #({F ∈ ℱ₁ | ¬ Even #F}) := Nat.add_le_add_right hgt.le _
      _ = 2 * #({F ∈ ℱ₁ | ¬ Even #F}) := (two_mul _).symm
      _ ≤ 2 * #({G ∈ symmDiffFamily W ℱ | Even #G}) := Nat.mul_le_mul_left 2 himg_card

end ParityTranslate

section SymmetricStability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Symmetric-Difference Stability (Unconditional First Clause)**: for any finite ground type
`α`, radius parameter `k : ℕ`, and family `ℱ : Finset (Finset α)` with pairwise symmetric
differences at most `2 * k + 1`, either
`#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (card α).choose i - 2 * (card α - 5 * k - 1).choose k`
or `ℱ` is contained in a symmetric-difference translate of the radius-`(k + 1)` Hamming ball
`powersetCardLe (k + 1) univ`. -/
theorem card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ {k : ℕ}
    {ℱ : Finset (Finset α)} (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1) :
    #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
        2 * (Fintype.card α - 5 * k - 1).choose k ∨
      ∃ S : Finset α, ℱ ⊆ symmDiffFamily S (powersetCardLe (k + 1) univ) := by
  rcases eq_empty_or_nonempty ℱ with rfl | hℱ_ne
  · exact Or.inr ⟨∅, empty_subset _⟩
  obtain ⟨W, hW, hcard_le⟩ := exists_mem_symmDiffFamily_card_le_two_mul_even hℱ_ne
  let 𝒢 : Finset (Finset α) := symmDiffFamily W ℱ
  let 𝒢e : Finset (Finset α) := {F ∈ 𝒢 | Even #F}
  let 𝒮 : Finset (Finset α) :=
    {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ 𝒢, Even #F → ¬ T ⊆ F}
  have hempty_𝒢 : ∅ ∈ 𝒢 := empty_mem_symmDiffFamily_self hW
  have hdiam_𝒢 : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, #(A ∆ B) ≤ 2 * k + 1 :=
    forall_card_symmDiff_le_symmDiffFamily_iff.mpr hdiam
  have h𝒮_eq : 𝒮 = {T ∈ powersetCard k (univ : Finset α) | ∀ F ∈ 𝒢e, ¬ T ⊆ F} := by
    ext T
    simp only [𝒮, 𝒢e, mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h F hF ↦ h F hF.1 hF.2, fun h F hF₁ hF₂ ↦ h F ⟨hF₁, hF₂⟩⟩
  have hdim : #𝒢e + #𝒮 ≤ ∑ i ∈ range (k + 1), (Fintype.card α).choose i := by
    rw [h𝒮_eq]
    exact card_add_card_nonShadow_le_sum_choose (fun F hF ↦ (mem_filter.mp hF).2)
      (fun A hA B hB ↦ hdiam_𝒢 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
  by_cases h𝒮_ge : (Fintype.card α - 5 * k - 1).choose k ≤ #𝒮
  · left
    change #ℱ ≤ 2 * #𝒢e at hcard_le
    omega
  · right
    push Not at h𝒮_ge
    obtain ⟨A, hA⟩ := exists_forall_card_symmDiff_le_succ_of_card_nonShadow_lt hempty_𝒢 hdiam_𝒢
      h𝒮_ge
    refine ⟨W ∆ A, subset_symmDiffFamily_iff.mpr fun X hX ↦ ?_⟩
    have hWA : symmDiffFamily (W ∆ A) ℱ = symmDiffFamily A 𝒢 := by
      rw [symmDiff_comm W A, ← symmDiffFamily_comp]
    rw [hWA] at hX
    obtain ⟨G, hG, rfl⟩ := mem_symmDiffFamily.mp hX
    rw [mem_powersetCardLe]
    exact ⟨subset_univ _, symmDiff_comm A G ▸ hA G hG⟩

/-- **Boundary Counterexample at `n = 5, k = 2` (`2 * k + 1 = n`)**: on `Fin 5` with `k = 2`, the
radius-`3` Hamming ball `ℱ = powersetCardLe 3 univ` satisfies pairwise symmetric-difference bound
`2 * 2 + 1 = 5` and lies in `symmDiffFamily ∅ (powersetCardLe (2 + 1) univ)`, yet `#ℱ = 26`
strictly exceeds both `#(symmDiffFamily S (kleitmanOddBallFamily y 2)) = 22` (so `ℱ` lies in no
translate of any `kleitmanOddBallFamily y 2`) and the literal stability bound
`2 * ∑ i ∈ range (2 + 1), (5 - 1).choose i - (5 - 2 - 2).choose 2 + 1 = 23`. -/
theorem exists_counterexample_symmetricStability_fin_five :
    let ℱ : Finset (Finset (Fin 5)) := powersetCardLe 3 univ
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * 2 + 1) ∧
      (∃ S : Finset (Fin 5), ℱ ⊆ symmDiffFamily S (powersetCardLe (2 + 1) univ)) ∧
      (∀ (S : Finset (Fin 5)) (y : Fin 5),
        ¬ (ℱ ⊆ symmDiffFamily S (kleitmanOddBallFamily y 2))) ∧
      2 * ∑ i ∈ range (2 + 1), (Fintype.card (Fin 5) - 1).choose i -
        (Fintype.card (Fin 5) - 2 - 2).choose 2 + 1 < #ℱ := by
  intro ℱ
  have hcard_ℱ : #ℱ = 26 := by
    rw [card_powersetCardLe, card_univ, Fintype.card_fin]
    decide
  refine ⟨fun A _ B _ ↦ ?_, ⟨∅, by simp [ℱ]⟩, fun S y hsub ↦ ?_, ?_⟩
  · exact (card_le_univ (A ∆ B)).trans_eq (by rw [Fintype.card_fin])
  · have hle := card_le_card hsub
    rw [hcard_ℱ, card_symmDiffFamily, card_kleitmanOddBallFamily, Fintype.card_fin] at hle
    exact absurd hle (by decide)
  · rw [hcard_ℱ, Fintype.card_fin]
    decide

private lemma sum_choose_add_choose_pred_eq_two_mul_sum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ i ∈ range (k + 1), n.choose i) + (n - 1).choose k =
      2 * ∑ i ∈ range (k + 1), (n - 1).choose i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
      Nat.choose_succ_succ m k
    rw [sum_range_succ _ (k + 1), sum_range_succ _ (k + 1), hp]
    omega

/-- **Sharp Repaired Kleitman Odd-Ball Refinement**: whenever `2 * k + 2 ≤ Fintype.card α`, if
`ℱ : Finset (Finset α)` has pairwise symmetric differences at most `2 * k + 1` and lies in some
translate of `powersetCardLe (k + 1) univ`, then either `ℱ` lies in some translate of
`kleitmanOddBallFamily y k` or `#ℱ` is at most
`2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i - (Fintype.card α - k - 2).choose k + 1`. -/
theorem exists_subset_kleitmanOddBallFamily_or_card_le {k : ℕ} {ℱ : Finset (Finset α)}
    (hn : 2 * k + 2 ≤ Fintype.card α)
    (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1)
    (hsub : ∃ S : Finset α, ℱ ⊆ symmDiffFamily S (powersetCardLe (k + 1) univ)) :
    (∃ (T : Finset α) (y : α), ℱ ⊆ symmDiffFamily T (kleitmanOddBallFamily y k)) ∨
      #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
        (Fintype.card α - k - 2).choose k + 1 := by
  obtain ⟨S, hS⟩ := hsub
  set n := Fintype.card α
  let ℱ' : Finset (Finset α) := symmDiffFamily S ℱ
  have hℱ'_sub : ℱ' ⊆ powersetCardLe (k + 1) univ := subset_symmDiffFamily_iff.mp hS
  have hℱ'_diam : ∀ A ∈ ℱ', ∀ B ∈ ℱ', #(A ∆ B) ≤ 2 * k + 1 :=
    forall_card_symmDiff_le_symmDiffFamily_iff.mpr hdiam
  have hℱ'_card : #ℱ' = #ℱ := card_symmDiffFamily S ℱ
  let ℋ : Finset (Finset α) := {H ∈ ℱ' | #H = k + 1}
  let ℬ : Finset (Finset α) := {H ∈ ℱ' | #H ≤ k}
  have hpart : ℱ' = ℬ ∪ ℋ := by
    ext F
    simp only [ℬ, ℋ, mem_union, mem_filter]
    refine ⟨fun hF ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hle : #F ≤ k + 1 := (mem_powersetCardLe.mp (hℱ'_sub hF)).2
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hF, Nat.lt_succ_iff.mp hlt⟩
    · exact Or.inr ⟨hF, heq⟩
  have hdisj_ℬℋ : Disjoint ℬ ℋ := disjoint_left.mpr fun F hB hH ↦ by
    have h1 := (mem_filter.mp hB).2
    have h2 := (mem_filter.mp hH).2
    omega
  have hℬ_sub : ℬ ⊆ powersetCardLe k univ := fun F hF ↦
    mem_powersetCardLe.mpr ⟨subset_univ F, (mem_filter.mp hF).2⟩
  have hℬ_card : #ℬ ≤ ∑ i ∈ range (k + 1), n.choose i :=
    (card_le_card hℬ_sub).trans_eq (by rw [card_powersetCardLe, card_univ])
  have hℱ_le_add : #ℱ ≤ (∑ i ∈ range (k + 1), n.choose i) + #ℋ := by
    rw [← hℱ'_card, hpart, card_union_of_disjoint hdisj_ℬℋ]
    exact Nat.add_le_add_right hℬ_card #ℋ
  have hℋ_sized : (ℋ : Set (Finset α)).Sized (k + 1) := fun H hH ↦ (mem_filter.mp hH).2
  have hℋ_int : (ℋ : Set (Finset α)).Intersecting := fun A hA B hB hdisj ↦ by
    have hA' := (mem_filter.mp hA).1
    have hB' := (mem_filter.mp hB).1
    have hAB_eq : A ∆ B = A ∪ B := by
      rw [symmDiff_def, sdiff_eq_self_of_disjoint hdisj,
        sdiff_eq_self_of_disjoint hdisj.symm]
    have hAB_card : #(A ∆ B) = 2 * k + 2 := by
      rw [hAB_eq, card_union_of_disjoint hdisj, (mem_filter.mp hA).2, (mem_filter.mp hB).2]
      omega
    have hle := hℱ'_diam A hA' B hB'
    omega
  have hpascal := sum_choose_add_choose_pred_eq_two_mul_sum (by omega : 1 ≤ n) k
  rcases eq_or_lt_of_le hn with hn_eq | hn_gt
  · right
    have hℋ_pow : ℋ ⊆ powersetCard (k + 1) univ := fun H hH ↦
      mem_powersetCard.mpr ⟨subset_univ H, (mem_filter.mp hH).2⟩
    have hc_pow : ℋ.image compl ⊆ powersetCard (k + 1) univ := by
      intro C hC
      obtain ⟨H, hH, rfl⟩ := mem_image.mp hC
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_compl, (mem_filter.mp hH).2]
      change n - (k + 1) = k + 1
      omega
    have hdisj_compl : Disjoint ℋ (ℋ.image compl) := disjoint_right.mpr fun C hC hCℋ ↦ by
      obtain ⟨H, hH, rfl⟩ := mem_image.mp hC
      exact hℋ_int hH hCℋ disjoint_compl_right
    have htwo_ℋ : 2 * #ℋ ≤ (2 * k + 2).choose (k + 1) := by
      have hunion_sub : ℋ ∪ ℋ.image compl ⊆ powersetCard (k + 1) univ :=
        union_subset hℋ_pow hc_pow
      have hle := card_le_card hunion_sub
      rw [card_union_of_disjoint hdisj_compl, card_image_of_injective _ compl_injective,
        card_powersetCard, card_univ] at hle
      change #ℋ + #ℋ ≤ n.choose (k + 1) at hle
      rw [← hn_eq] at hle
      omega
    have hchoose_double : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      have hp : (2 * k + 2).choose (k + 1) =
          (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k + 1) k
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1
        omega
      omega
    have hℋ_le : #ℋ ≤ (n - 1).choose k := by
      rw [← hn_eq, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
      omega
    have hsub_one : (n - k - 2).choose k = 1 := by
      rw [← hn_eq, show 2 * k + 2 - k - 2 = k by omega, Nat.choose_self]
    have hpos_sum : 1 ≤ 2 * ∑ i ∈ range (k + 1), (n - 1).choose i := by
      have hk0 : 1 ≤ (n - 1).choose k := Nat.choose_pos (by omega)
      have hmem_k : (n - 1).choose k ≤ ∑ i ∈ range (k + 1), (n - 1).choose i :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))
      omega
    rw [hsub_one]
    omega
  · by_cases hstar : Set.IsStarFamily (ℋ : Set (Finset α))
    · left
      obtain ⟨y, hy⟩ := Set.isStarFamily_iff.mp hstar
      refine ⟨S, y, subset_symmDiffFamily_iff.mpr fun F hF ↦ ?_⟩
      rw [mem_kleitmanOddBallFamily]
      have hle : #F ≤ k + 1 := (mem_powersetCardLe.mp (hℱ'_sub hF)).2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact card_erase_le.trans (Nat.lt_succ_iff.mp hlt)
      · have hyF : y ∈ F := hy (mem_coe.mpr (mem_filter.mpr ⟨hF, heq⟩))
        rw [card_erase_of_mem hyF, heq, Nat.add_sub_cancel]
    · right
      have hHM := card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily
        (Nat.le_add_left 1 k) (by omega : 2 * (k + 1) < n) hℋ_sized hℋ_int hstar
      simp only [Nat.add_sub_cancel] at hHM
      change #ℋ ≤ (n - 1).choose k - (n - (k + 1) - 1).choose k + 1 at hHM
      rw [show n - (k + 1) - 1 = n - k - 2 by omega] at hHM
      have hchoose_le : (n - k - 2).choose k ≤ (n - 1).choose k :=
        Nat.choose_le_choose k (by omega)
      omega

/-- **Full Repaired Symmetric-Difference Stability**: when `2 * k + 2 ≤ Fintype.card α` and every
pair `A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ 2 * k + 1`, either
1. `#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
     2 * (Fintype.card α - 5 * k - 1).choose k`,
2. `ℱ` lies in some symmetric-difference translate of `kleitmanOddBallFamily y k`, or
3. `#ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
     (Fintype.card α - k - 2).choose k + 1`. -/
theorem card_le_or_exists_subset_kleitmanOddBallFamily {k : ℕ} {ℱ : Finset (Finset α)}
    (hn : 2 * k + 2 ≤ Fintype.card α)
    (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1) :
    #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
        2 * (Fintype.card α - 5 * k - 1).choose k ∨
      (∃ (T : Finset α) (y : α), ℱ ⊆ symmDiffFamily T (kleitmanOddBallFamily y k)) ∨
      #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
        (Fintype.card α - k - 2).choose k + 1 := by
  rcases card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ hdiam with h1 | hsub
  · exact Or.inl h1
  · exact Or.inr (exists_subset_kleitmanOddBallFamily_or_card_le hn hdiam hsub)

/-- **Unconditional Kleitman Odd-Ball Refinement for `k ≤ 1`**: when `k ≤ 1`, the refinement holds
for every finite ground type `α` without any cardinality threshold on `Fintype.card α`. -/
theorem exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one {k : ℕ} {ℱ : Finset (Finset α)}
    (hk : k ≤ 1) (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1)
    (hsub : ∃ S : Finset α, ℱ ⊆ symmDiffFamily S (powersetCardLe (k + 1) univ)) :
    (∃ (T : Finset α) (y : α), ℱ ⊆ symmDiffFamily T (kleitmanOddBallFamily y k)) ∨
      #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
        (Fintype.card α - k - 2).choose k + 1 := by
  by_cases hn : 2 * k + 2 ≤ Fintype.card α
  · exact exists_subset_kleitmanOddBallFamily_or_card_le hn hdiam hsub
  · right
    obtain ⟨S, hS⟩ := hsub
    have hcard_ℱ : #ℱ ≤ ∑ i ∈ range (k + 2), (Fintype.card α).choose i := by
      calc #ℱ ≤ #(symmDiffFamily S (powersetCardLe (k + 1) univ)) := card_le_card hS
        _ = ∑ i ∈ range (k + 2), (Fintype.card α).choose i := by
          rw [card_symmDiffFamily, card_powersetCardLe, card_univ]
    set n := Fintype.card α
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have hn1 : n = 0 ∨ n = 1 := by omega
      rcases hn1 with h | h <;> { rw [h] at hcard_ℱ ⊢; exact hcard_ℱ.trans (by decide) }
    · have hn3 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn3 with h | h | h | h <;> { rw [h] at hcard_ℱ ⊢; exact hcard_ℱ.trans (by decide) }

/-- **Unconditional Full Symmetric-Difference Stability for `k ≤ 1`** on arbitrary finite ground
types `α`. -/
theorem card_le_or_exists_subset_kleitmanOddBallFamily_of_le_one {k : ℕ} {ℱ : Finset (Finset α)}
    (hk : k ≤ 1) (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k + 1) :
    #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α).choose i -
        2 * (Fintype.card α - 5 * k - 1).choose k ∨
      (∃ (T : Finset α) (y : α), ℱ ⊆ symmDiffFamily T (kleitmanOddBallFamily y k)) ∨
      #ℱ ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i -
        (Fintype.card α - k - 2).choose k + 1 := by
  rcases card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ hdiam with h1 | hsub
  · exact Or.inl h1
  · exact Or.inr (exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one hk hdiam hsub)

end SymmetricStability

/-! ### 4. Asymptotic comparison with Frankl's bound, even-diameter reduction, and witnesses -/

section ComparisonAndEvenCase

private lemma descFactorial_eq_prod_range (a : ℕ) :
    ∀ k : ℕ, a.descFactorial k = ∏ i ∈ range k, (a - i)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, prod_range_succ, mul_comm, descFactorial_eq_prod_range a k]

private lemma factorial_mul_choose_eq_prod_range (a k : ℕ) :
    k.factorial * a.choose k = ∏ i ∈ range k, (a - i) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]

private lemma one_sub_mul_le_pow {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow hx0 hx1 k
    have hmul : (1 - (k : ℚ) * x) * (1 - x) ≤ (1 - x) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℚ) * (x * x) := by positivity
    have hexp : 1 - ((k + 1 : ℕ) : ℚ) * x ≤ (1 - (k : ℚ) * x) * (1 - x) := by
      push_cast
      nlinarith
    exact hexp.trans hmul

private lemma choose_sub_ge_bernoulli {a d k : ℕ} (hk : k ≤ a - d) :
    (1 - (k : ℚ) * (d : ℚ) / ((a - k + 1 : ℕ) : ℚ)) * (a.choose k : ℚ) ≤
      ((a - d).choose k : ℚ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hpos_ak : 0 < a - k + 1 := by omega
  have hak_q : (0 : ℚ) < ((a - k + 1 : ℕ) : ℚ) := by exact_mod_cast hpos_ak
  have hd_le : (d : ℚ) ≤ ((a - k + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show d ≤ a - k + 1 by omega)
  let r : ℚ := (d : ℚ) / ((a - k + 1 : ℕ) : ℚ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le_one : r ≤ 1 := (div_le_iff₀ hak_q).mpr (by linarith)
  have h1mr_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr_le_one
  have hbern : 1 - (k : ℚ) * r ≤ (1 - r) ^ k := one_sub_mul_le_pow hr_nonneg hr_le_one k
  have hpow_prod : (1 - r) ^ k = ∏ _i ∈ range k, (1 - r) := by
    rw [prod_const, card_range]
  have hprod_le : (∏ i ∈ range k, ((a - i : ℕ) : ℚ)) * (1 - r) ^ k ≤
      ∏ i ∈ range k, ((a - d - i : ℕ) : ℚ) := by
    rw [hpow_prod, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (a - i)) h1mr_nonneg) fun i hi ↦ ?_
    rw [mem_range] at hi
    have hai_pos : 0 < a - i := by omega
    have hai_q : (0 : ℚ) < ((a - i : ℕ) : ℚ) := by exact_mod_cast hai_pos
    have hai_ge : ((a - k + 1 : ℕ) : ℚ) ≤ ((a - i : ℕ) : ℚ) := by
      exact_mod_cast (show a - k + 1 ≤ a - i by omega)
    have hdiv_le : (d : ℚ) / ((a - i : ℕ) : ℚ) ≤ r :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) hak_q hai_ge
    have hmul_le : ((a - i : ℕ) : ℚ) * (1 - r) ≤
        ((a - i : ℕ) : ℚ) * (1 - (d : ℚ) / ((a - i : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hai_q.le
    have hsub_eq : ((a - i : ℕ) : ℚ) * (1 - (d : ℚ) / ((a - i : ℕ) : ℚ)) =
        ((a - d - i : ℕ) : ℚ) := by
      have hnat : a - d - i + d = a - i := by omega
      have hq : ((a - d - i : ℕ) : ℚ) + (d : ℚ) = ((a - i : ℕ) : ℚ) := by exact_mod_cast hnat
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hai_q.ne']
      linarith
    exact hmul_le.trans_eq hsub_eq
  have hfac_pos : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr k.factorial_pos
  have ha_id : (k.factorial : ℚ) * (a.choose k : ℚ) = ∏ i ∈ range k, ((a - i : ℕ) : ℚ) := by
    exact_mod_cast factorial_mul_choose_eq_prod_range a k
  have had_id : (k.factorial : ℚ) * ((a - d).choose k : ℚ) =
      ∏ i ∈ range k, ((a - d - i : ℕ) : ℚ) := by
    exact_mod_cast factorial_mul_choose_eq_prod_range (a - d) k
  have hcomb : (k.factorial : ℚ) *
        ((1 - (k : ℚ) * (d : ℚ) / ((a - k + 1 : ℕ) : ℚ)) * (a.choose k : ℚ)) ≤
      (k.factorial : ℚ) * ((a - d).choose k : ℚ) := by
    calc (k.factorial : ℚ) *
          ((1 - (k : ℚ) * (d : ℚ) / ((a - k + 1 : ℕ) : ℚ)) * (a.choose k : ℚ))
        = (∏ i ∈ range k, ((a - i : ℕ) : ℚ)) * (1 - (k : ℚ) * r) := by
          dsimp only [r]
          rw [← ha_id]
          ring
      _ ≤ (∏ i ∈ range k, ((a - i : ℕ) : ℚ)) * (1 - r) ^ k :=
          mul_le_mul_of_nonneg_left hbern (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ ≤ ∏ i ∈ range k, ((a - d - i : ℕ) : ℚ) := hprod_le
      _ = (k.factorial : ℚ) * ((a - d).choose k : ℚ) := had_id.symm
  exact le_of_mul_le_mul_left hcomb hfac_pos

private lemma choose_mono_left_of_two_mul_le {m i j : ℕ} (hij : i ≤ j) (h2j : 2 * j ≤ m) :
    m.choose i ≤ m.choose j := by
  induction hij using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ r hr ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (by omega : r < m / 2)).trans ih

private lemma two_mul_sum_choose_lt_of_two_le {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ^ 2 ≤ n) :
    2 * ∑ i ∈ range (k + 1), n.choose i - 2 * (n - 5 * k - 1).choose k <
      2 * ∑ i ∈ range (k + 1), (n - 1).choose i - (n - k - 2).choose k + 1 := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn_quad : 10 * k₀ * k₀ + 40 * k₀ + 40 ≤ n := by nlinarith
  have hpascal := sum_choose_add_choose_pred_eq_two_mul_sum (by omega : 1 ≤ n) (k₀ + 2)
  have hsplit_T : ∑ i ∈ range (k₀ + 2 + 1), (n - 1).choose i =
      (∑ j ∈ range (k₀ + 2), (n - 1).choose j) + (n - 1).choose (k₀ + 2) :=
    sum_range_succ _ (k₀ + 2)
  have hdiff_ST : ∑ i ∈ range (k₀ + 2 + 1), n.choose i =
      (∑ i ∈ range (k₀ + 2 + 1), (n - 1).choose i) + ∑ j ∈ range (k₀ + 2), (n - 1).choose j := by
    omega
  have hrange_k : ∑ j ∈ range (k₀ + 2), (n - 1).choose j ≤
      (n - 1).choose (k₀ + 1) + (k₀ + 1) * (n - 1).choose k₀ := by
    rw [sum_range_succ _ (k₀ + 1), Nat.add_comm]
    refine Nat.add_le_add_left ?_ _
    calc ∑ j ∈ range (k₀ + 1), (n - 1).choose j
        ≤ ∑ _j ∈ range (k₀ + 1), (n - 1).choose k₀ :=
          sum_le_sum fun j hj ↦ choose_mono_left_of_two_mul_le
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by omega)
      _ = (k₀ + 1) * (n - 1).choose k₀ := by rw [sum_const, card_range, smul_eq_mul]
  have hadj1 : (n - k₀ - 1) * (n - 1).choose k₀ = (k₀ + 1) * (n - 1).choose (k₀ + 1) := by
    have h := Nat.choose_succ_right_eq (n - 1) k₀
    rw [show n - 1 - k₀ = n - k₀ - 1 by omega] at h
    linarith
  have hadj2 : (n - k₀ - 2) * (n - 1).choose (k₀ + 1) = (k₀ + 2) * (n - 1).choose (k₀ + 2) := by
    have h := Nat.choose_succ_right_eq (n - 1) (k₀ + 1)
    rw [show n - 1 - (k₀ + 1) = n - k₀ - 2 by omega] at h
    linarith
  have hstep_km2 : 9 * ((k₀ + 1) * (n - 1).choose k₀) ≤ (n - 1).choose (k₀ + 1) := by
    have hcoef : 9 * (k₀ + 1) * (k₀ + 1) ≤ n - k₀ - 1 := by
      have hadd : 9 * (k₀ + 1) * (k₀ + 1) + (k₀ + 1) ≤ n := by nlinarith
      have hsub : n - (k₀ + 1) = n - k₀ - 1 := by omega
      exact hsub ▸ Nat.le_sub_of_add_le hadd
    have hmul : (n - k₀ - 1) * (9 * ((k₀ + 1) * (n - 1).choose k₀)) ≤
        (n - k₀ - 1) * (n - 1).choose (k₀ + 1) := by
      calc (n - k₀ - 1) * (9 * ((k₀ + 1) * (n - 1).choose k₀))
          = 9 * (k₀ + 1) * ((n - k₀ - 1) * (n - 1).choose k₀) := by ring
        _ = (9 * (k₀ + 1) * (k₀ + 1)) * (n - 1).choose (k₀ + 1) := by rw [hadj1]; ring
        _ ≤ (n - k₀ - 1) * (n - 1).choose (k₀ + 1) := Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hstep_km1 : 19 * (n - 1).choose (k₀ + 1) ≤ (n - 1).choose (k₀ + 2) := by
    have hcoef : 19 * (k₀ + 2) ≤ n - k₀ - 2 := by omega
    have hmul : (n - k₀ - 2) * (19 * (n - 1).choose (k₀ + 1)) ≤
        (n - k₀ - 2) * (n - 1).choose (k₀ + 2) := by
      calc (n - k₀ - 2) * (19 * (n - 1).choose (k₀ + 1))
          = 19 * ((n - k₀ - 2) * (n - 1).choose (k₀ + 1)) := by ring
        _ = (19 * (k₀ + 2)) * (n - 1).choose (k₀ + 2) := by rw [hadj2]; ring
        _ ≤ (n - k₀ - 2) * (n - 1).choose (k₀ + 2) := Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hsum_q : 2 * (∑ j ∈ range (k₀ + 2), (n - 1).choose j : ℚ) <
      (4 / 25 : ℚ) * ((n - 1).choose (k₀ + 2) : ℚ) := by
    have hpos_ck : (0 : ℚ) < ((n - 1).choose (k₀ + 2) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1_q : (∑ j ∈ range (k₀ + 2), (n - 1).choose j : ℚ) ≤
        ((n - 1).choose (k₀ + 1) : ℚ) +
          ((k₀ + 1 : ℕ) : ℚ) * ((n - 1).choose k₀ : ℚ) := by exact_mod_cast hrange_k
    have h2_q : 9 * (((k₀ + 1 : ℕ) : ℚ) * ((n - 1).choose k₀ : ℚ)) ≤
        ((n - 1).choose (k₀ + 1) : ℚ) := by exact_mod_cast hstep_km2
    have h3_q : 19 * ((n - 1).choose (k₀ + 1) : ℚ) ≤ ((n - 1).choose (k₀ + 2) : ℚ) := by
      exact_mod_cast hstep_km1
    linarith
  have hb_nk2 : (4 / 5 : ℚ) * ((n - 1).choose (k₀ + 2) : ℚ) ≤
      ((n - (k₀ + 2) - 2).choose (k₀ + 2) : ℚ) := by
    have hbern := choose_sub_ge_bernoulli (a := n - 1) (d := k₀ + 3) (k := k₀ + 2)
      (by omega : k₀ + 2 ≤ (n - 1) - (k₀ + 3))
    rw [show (n - 1) - (k₀ + 3) = n - (k₀ + 2) - 2 by omega,
      show (n - 1) - (k₀ + 2) + 1 = n - (k₀ + 2) by omega] at hbern
    have hnk_pos : (0 : ℚ) < ((n - (k₀ + 2) : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < n - (k₀ + 2) by omega)
    have h5_add : 5 * ((k₀ + 2) * (k₀ + 3)) + (k₀ + 2) ≤ n := by nlinarith
    have h5 : 5 * ((k₀ + 2) * (k₀ + 3)) ≤ n - (k₀ + 2) := Nat.le_sub_of_add_le h5_add
    have h5_q : 5 * (((k₀ + 2 : ℕ) : ℚ) * ((k₀ + 3 : ℕ) : ℚ)) ≤ ((n - (k₀ + 2) : ℕ) : ℚ) := by
      exact_mod_cast h5
    have hdiv : ((k₀ + 2 : ℕ) : ℚ) * ((k₀ + 3 : ℕ) : ℚ) / ((n - (k₀ + 2) : ℕ) : ℚ) ≤ 1 / 5 :=
      (div_le_iff₀ hnk_pos).mpr (by linarith)
    have hfac : (4 / 5 : ℚ) ≤
        1 - ((k₀ + 2 : ℕ) : ℚ) * ((k₀ + 3 : ℕ) : ℚ) / ((n - (k₀ + 2) : ℕ) : ℚ) := by linarith
    exact (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)).trans hbern
  have hb_n5k : (6 / 5 : ℚ) * ((n - (k₀ + 2) - 2).choose (k₀ + 2) : ℚ) ≤
      2 * ((n - 5 * (k₀ + 2) - 1).choose (k₀ + 2) : ℚ) := by
    have hbern := choose_sub_ge_bernoulli (a := n - (k₀ + 2) - 2) (d := 4 * k₀ + 7)
      (k := k₀ + 2) (by omega : k₀ + 2 ≤ (n - (k₀ + 2) - 2) - (4 * k₀ + 7))
    rw [show (n - (k₀ + 2) - 2) - (4 * k₀ + 7) = n - 5 * (k₀ + 2) - 1 by omega,
      show (n - (k₀ + 2) - 2) - (k₀ + 2) + 1 = n - 2 * (k₀ + 2) - 1 by omega] at hbern
    have hden_pos : (0 : ℚ) < ((n - 2 * (k₀ + 2) - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < n - 2 * (k₀ + 2) - 1 by omega)
    have h5_add : 5 * ((k₀ + 2) * (4 * k₀ + 7)) + (4 * k₀ + 10) ≤ 2 * n := by nlinarith
    have h2sub : 2 * n - (4 * k₀ + 10) = 2 * (n - 2 * (k₀ + 2) - 1) := by omega
    have h5 : 5 * ((k₀ + 2) * (4 * k₀ + 7)) ≤ 2 * (n - 2 * (k₀ + 2) - 1) :=
      h2sub ▸ Nat.le_sub_of_add_le h5_add
    have h5_q : 5 * (((k₀ + 2 : ℕ) : ℚ) * ((4 * k₀ + 7 : ℕ) : ℚ)) ≤
        2 * ((n - 2 * (k₀ + 2) - 1 : ℕ) : ℚ) := by exact_mod_cast h5
    have hdiv : ((k₀ + 2 : ℕ) : ℚ) * ((4 * k₀ + 7 : ℕ) : ℚ) /
        ((n - 2 * (k₀ + 2) - 1 : ℕ) : ℚ) ≤ 2 / 5 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have hfac : (3 / 5 : ℚ) ≤
        1 - ((k₀ + 2 : ℕ) : ℚ) * ((4 * k₀ + 7 : ℕ) : ℚ) /
          ((n - 2 * (k₀ + 2) - 1 : ℕ) : ℚ) := by linarith
    have hmul := (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)).trans hbern
    linarith
  have hmain_q : 2 * (∑ j ∈ range (k₀ + 2), (n - 1).choose j : ℚ) +
      ((n - (k₀ + 2) - 2).choose (k₀ + 2) : ℚ) <
      2 * ((n - 5 * (k₀ + 2) - 1).choose (k₀ + 2) : ℚ) := by linarith
  have hmain_nat : 2 * (∑ j ∈ range (k₀ + 2), (n - 1).choose j) +
      (n - (k₀ + 2) - 2).choose (k₀ + 2) <
      2 * (n - 5 * (k₀ + 2) - 1).choose (k₀ + 2) := by exact_mod_cast hmain_q
  have hle_sub1 : (n - 5 * (k₀ + 2) - 1).choose (k₀ + 2) ≤
      ∑ i ∈ range (k₀ + 2 + 1), n.choose i := by
    calc (n - 5 * (k₀ + 2) - 1).choose (k₀ + 2) ≤ n.choose (k₀ + 2) :=
          Nat.choose_le_choose (k₀ + 2) (by omega)
      _ ≤ ∑ i ∈ range (k₀ + 2 + 1), n.choose i :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self (k₀ + 2)))
  have hle_sub2 : (n - (k₀ + 2) - 2).choose (k₀ + 2) ≤
      2 * ∑ i ∈ range (k₀ + 2 + 1), (n - 1).choose i := by
    have hck : (n - (k₀ + 2) - 2).choose (k₀ + 2) ≤ (n - 1).choose (k₀ + 2) :=
      Nat.choose_le_choose (k₀ + 2) (by omega)
    omega
  omega

/-- **Comparison with Frankl's Odd-Diameter Stability Bound (`n ≥ 10 * k ^ 2`)**: for every
`1 ≤ k` and `10 * k ^ 2 ≤ n`, the non-shadow stability bound
`2 * ∑ i ∈ range (k + 1), n.choose i - 2 * (n - 5 * k - 1).choose k` is at most Frankl's bound
`2 * ∑ i ∈ range (k + 1), (n - 1).choose i - (n - k - 2).choose k + 1` (with equality at
`k = 1, n = 10`, where both equal `14`). -/
theorem two_mul_sum_choose_sub_le_frankl_odd_of_ten_mul_sq_le {n k : ℕ}
    (hk : 1 ≤ k) (hn : 10 * k ^ 2 ≤ n) :
    2 * ∑ i ∈ range (k + 1), n.choose i - 2 * (n - 5 * k - 1).choose k ≤
      2 * ∑ i ∈ range (k + 1), (n - 1).choose i - (n - k - 2).choose k + 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [one_pow, mul_one] at hn
    simp only [sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right,
      Nat.choose_one_right]
    omega
  · exact (two_mul_sum_choose_lt_of_two_le hk2 hn).le

/-- **Strict Comparison with Frankl's Odd-Diameter Stability Bound (`n > 10 * k ^ 2`)**: for every
`1 ≤ k` and `10 * k ^ 2 < n`, the non-shadow stability bound is strictly smaller than Frankl's
odd-diameter stability bound. -/
theorem two_mul_sum_choose_sub_lt_frankl_odd_of_ten_mul_sq_lt {n k : ℕ}
    (hk : 1 ≤ k) (hn : 10 * k ^ 2 < n) :
    2 * ∑ i ∈ range (k + 1), n.choose i - 2 * (n - 5 * k - 1).choose k <
      2 * ∑ i ∈ range (k + 1), (n - 1).choose i - (n - k - 2).choose k + 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [one_pow, mul_one] at hn
    simp only [sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right,
      Nat.choose_one_right]
    omega
  · exact two_mul_sum_choose_lt_of_two_le hk2 hn.le

/-- **Even-Diameter Non-Shadow Stability Bound**: if every pair `A, B ∈ ℱ` satisfies
`#(A ∆ B) ≤ 2 * k` and `ℱ` is not contained in any symmetric-difference translate of the radius-`k`
Hamming ball `powersetCardLe k univ`, then
`#ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α + 1).choose i - (Fintype.card α - 5 * k).choose k`. -/
theorem card_le_sum_choose_succ_sub_of_forall_card_symmDiff_le_two_mul {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {ℱ : Finset (Finset α)}
    (hdiam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ 2 * k)
    (hnot : ∀ S : Finset α, ¬ (ℱ ⊆ symmDiffFamily S (powersetCardLe k univ))) :
    #ℱ ≤ ∑ i ∈ range (k + 1), (Fintype.card α + 1).choose i -
      (Fintype.card α - 5 * k).choose k := by
  let liftSet : Finset α → Finset (Option α) := fun F ↦ F.map Function.Embedding.some
  have hnone_not : ∀ F : Finset α, none ∉ liftSet F := fun F ↦ by simp [liftSet]
  have hlift_inj : Function.Injective liftSet := fun A B hAB ↦ by
    ext x
    simpa [liftSet] using congrArg (fun S : Finset (Option α) ↦ some x ∈ S) hAB
  have hins_inj : Function.Injective (fun F : Finset α ↦ insert none (liftSet F)) := by
    intro A B hAB
    have her := congrArg (fun S : Finset (Option α) ↦ S.erase none) hAB
    rw [erase_insert (hnone_not A), erase_insert (hnone_not B)] at her
    exact hlift_inj her
  have hlift_symm : ∀ A B : Finset α, liftSet A ∆ liftSet B = liftSet (A ∆ B) := fun A B ↦ by
    ext o
    cases o <;> simp [liftSet, mem_symmDiff]
  let ℱ₀ : Finset (Finset (Option α)) := ℱ.image liftSet
  let ℱ₁ : Finset (Finset (Option α)) := ℱ.image fun F ↦ insert none (liftSet F)
  let ℱ' : Finset (Finset (Option α)) := ℱ₀ ∪ ℱ₁
  have hdisj : Disjoint ℱ₀ ℱ₁ := disjoint_left.mpr fun X hX₀ hX₁ ↦ by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hX₀
    obtain ⟨B, _, hB⟩ := mem_image.mp hX₁
    exact hnone_not A (hB ▸ mem_insert_self none _)
  have hcard_ℱ' : #ℱ' = 2 * #ℱ := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hlift_inj,
      card_image_of_injective _ hins_inj, two_mul]
  have herase_mem : ∀ X ∈ ℱ', ∃ A ∈ ℱ, X.erase none = liftSet A := by
    intro X hX
    rcases mem_union.mp hX with hX₀ | hX₁
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hX₀
      exact ⟨A, hA, erase_eq_of_notMem (hnone_not A)⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hX₁
      exact ⟨A, hA, erase_insert (hnone_not A)⟩
  have hdiam_ℱ' : ∀ X ∈ ℱ', ∀ Y ∈ ℱ', #(X ∆ Y) ≤ 2 * k + 1 := by
    intro X hX Y hY
    obtain ⟨A, hA, hXA⟩ := herase_mem X hX
    obtain ⟨B, hB, hYB⟩ := herase_mem Y hY
    have herase_sd : (X ∆ Y).erase none = X.erase none ∆ Y.erase none := by
      ext o
      simp only [mem_erase, mem_symmDiff]
      tauto
    have herase_le : #((X ∆ Y).erase none) ≤ 2 * k := by
      rw [herase_sd, hXA, hYB, hlift_symm, card_map]
      exact hdiam A hA B hB
    have hsub : X ∆ Y ⊆ insert none ((X ∆ Y).erase none) := fun o ho ↦ by
      by_cases hon : o = none
      · rw [hon]
        exact mem_insert_self none _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hon, ho⟩)
    exact (card_le_card hsub).trans
      ((card_insert_le none _).trans (Nat.add_le_add_right herase_le 1))
  rcases card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ hdiam_ℱ' with
      hbound | ⟨S', hS'⟩
  · rw [hcard_ℱ', Fintype.card_option,
      show Fintype.card α + 1 - 5 * k - 1 = Fintype.card α - 5 * k by omega] at hbound
    omega
  · exfalso
    let S : Finset α := univ.filter fun x ↦ some x ∈ S'
    refine hnot S (subset_symmDiffFamily_iff.mpr fun G hG ↦ ?_)
    obtain ⟨F, hF, rfl⟩ := mem_symmDiffFamily.mp hG
    let X : Finset (Option α) := if none ∈ S' then liftSet F else insert none (liftSet F)
    have hX_mem : X ∈ ℱ' := by
      by_cases hnS' : none ∈ S'
      · simp only [X, hnS', ↓reduceIte]
        exact mem_union_left _ (mem_image_of_mem _ hF)
      · simp only [X, hnS', ↓reduceIte]
        exact mem_union_right _ (mem_image_of_mem _ hF)
    have hSX_le : #(S' ∆ X) ≤ k + 1 :=
      (mem_powersetCardLe.mp
        (subset_symmDiffFamily_iff.mp hS' (symmDiff_mem_symmDiffFamily hX_mem))).2
    have hnone_in : none ∈ S' ∆ X := by
      by_cases hnS' : none ∈ S' <;> simp [X, hnS', mem_symmDiff, hnone_not F]
    have herase_SX : (S' ∆ X).erase none = liftSet (S ∆ F) := by
      ext o
      cases o with
      | none => simp [liftSet]
      | some x =>
        by_cases hnS' : none ∈ S' <;>
          simp [X, hnS', S, liftSet, mem_symmDiff]
    have hSF_card : #(S ∆ F) ≤ k := by
      have hadd := card_erase_add_one hnone_in
      rw [herase_SX, card_map] at hadd
      omega
    exact mem_powersetCardLe.mpr ⟨subset_univ _, hSF_card⟩

end ComparisonAndEvenCase

/-! ### 5. Concrete `[Nontrivial]` witnesses across all three stability regimes on `Fin 7` -/

section Witnesses

private lemma not_witnessFamilyTwo_subset_kleitmanOddBallFamily (T : Finset (Fin 7))
    (y : Fin 7) :
    ¬ ((powersetCardLe 1 univ ∪ {{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))) ⊆
      symmDiffFamily T (kleitmanOddBallFamily y 1)) := by
  set ℱ₂ : Finset (Finset (Fin 7)) := powersetCardLe 1 univ ∪ {{0, 1}, {0, 2}, {1, 2}}
  intro hsub
  have hmem : ∀ F ∈ ℱ₂, #((T ∆ F).erase y) ≤ 1 := fun F hF ↦
    mem_kleitmanOddBallFamily.mp
      (subset_symmDiffFamily_iff.mp hsub (symmDiff_mem_symmDiffFamily hF))
  have hempty_ℱ₂ : (∅ : Finset (Fin 7)) ∈ ℱ₂ :=
    mem_union_left _ (mem_powersetCardLe.mpr ⟨subset_univ _, by simp⟩)
  have hT0 : #(T.erase y) ≤ 1 := by
    have h := hmem ∅ hempty_ℱ₂
    rwa [← bot_eq_empty, symmDiff_bot] at h
  by_cases hTe : T.erase y = ∅
  · have hTy : T ⊆ {y} := fun z hzT ↦ by
      rw [mem_singleton]
      by_contra hzy
      exact notMem_empty z (hTe ▸ mem_erase.mpr ⟨hzy, hzT⟩)
    let E : Finset (Fin 7) := if y = 0 then {1, 2} else if y = 1 then {0, 2} else {0, 1}
    have hE_props : E ∈ ℱ₂ ∧ y ∉ E ∧ #E = 2 := by
      by_cases hy0 : y = 0
      · subst hy0
        simp only [E, ↓reduceIte]
        refine ⟨mem_union_right _ (by simp), by decide, by decide⟩
      · by_cases hy1 : y = 1
        · subst hy1
          simp only [E, hy0, ↓reduceIte]
          refine ⟨mem_union_right _ (by simp), by decide, by decide⟩
        · simp only [E, hy0, hy1, ↓reduceIte]
          refine ⟨mem_union_right _ (by simp), ?_, by decide⟩
          simp [hy0, hy1]
    obtain ⟨hE_mem, hyE, hcardE⟩ := hE_props
    have herase_TE : (T ∆ E).erase y = E := by
      ext z
      simp only [mem_erase, mem_symmDiff]
      constructor
      · rintro ⟨hzy, ⟨hzT, _⟩ | ⟨hzE, _⟩⟩
        · exact absurd (mem_singleton.mp (hTy hzT)) hzy
        · exact hzE
      · intro hzE
        have hzy : z ≠ y := fun h ↦ hyE (h ▸ hzE)
        exact ⟨hzy, Or.inr ⟨hzE, fun hzT ↦ hzy (mem_singleton.mp (hTy hzT))⟩⟩
    have hle := hmem E hE_mem
    rw [herase_TE, hcardE] at hle
    omega
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hTe
    have haT : a ∈ T := mem_of_mem_erase ha
    have hay : a ≠ y := ne_of_mem_erase ha
    have hU_card : 4 ≤ #((univ : Finset (Fin 7)) \ insert y T) := by
      have hT_le : #T ≤ 2 := by
        have hsub_ins : T ⊆ insert y (T.erase y) := fun z hz ↦ by
          by_cases hzy : z = y
          · rw [hzy]
            exact mem_insert_self y _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hzy, hz⟩)
        exact (card_le_card hsub_ins).trans ((card_insert_le y _).trans (by omega))
      have hins_le : #(insert y T) ≤ 3 := (card_insert_le y T).trans (by omega)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #((univ : Finset (Fin 7)) \ insert y T))
    have hb_not : b ∉ insert y T := (mem_sdiff.mp hb).2
    have hby : b ≠ y := fun h ↦ hb_not (h ▸ mem_insert_self y T)
    have hbT : b ∉ T := fun h ↦ hb_not (mem_insert_of_mem h)
    have hab : a ≠ b := fun h ↦ hbT (h ▸ haT)
    have hb_mem : ({b} : Finset (Fin 7)) ∈ ℱ₂ :=
      mem_union_left _ (mem_powersetCardLe.mpr ⟨subset_univ _, by simp⟩)
    have hpair_sub : ({a, b} : Finset (Fin 7)) ⊆ (T ∆ {b}).erase y := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzb
      · exact mem_erase.mpr ⟨hay, mem_symmDiff.mpr (Or.inl ⟨haT, by simp [hab]⟩)⟩
      · rw [mem_singleton.mp hzb]
        exact mem_erase.mpr ⟨hby, mem_symmDiff.mpr (Or.inr ⟨mem_singleton_self b, hbT⟩)⟩
    have hle := (card_le_card hpair_sub).trans (hmem {b} hb_mem)
    rw [card_pair hab] at hle
    omega

private lemma not_witnessFamilyThree_subset_powersetCardLe (S : Finset (Fin 7)) :
    ¬ (({∅, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 7))) ⊆
      symmDiffFamily S (powersetCardLe (1 + 1) univ)) := by
  set ℱ₃ : Finset (Finset (Fin 7)) := {∅, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
  intro hsub
  have hmem : ∀ F ∈ ℱ₃, #(S ∆ F) ≤ 2 := fun F hF ↦
    (mem_powersetCardLe.mp (subset_symmDiffFamily_iff.mp hsub
      (symmDiff_mem_symmDiffFamily hF))).2
  have hempty_ℱ₃ : (∅ : Finset (Fin 7)) ∈ ℱ₃ := by simp [ℱ₃]
  have hS_le : #S ≤ 2 := by
    have h := hmem ∅ hempty_ℱ₃
    rwa [← bot_eq_empty, symmDiff_bot] at h
  let U : Finset (Fin 7) := {0, 1, 2, 3}
  by_cases hSU : Disjoint S U
  · have h012_U : ({0, 1, 2} : Finset (Fin 7)) ⊆ U := by
      dsimp only [U]
      decide
    have h012_mem : ({0, 1, 2} : Finset (Fin 7)) ∈ ℱ₃ := by simp [ℱ₃]
    have h012_sub : ({0, 1, 2} : Finset (Fin 7)) ⊆ S ∆ {0, 1, 2} := fun x hx ↦
      mem_symmDiff.mpr (Or.inr ⟨hx, fun hxS ↦ disjoint_left.mp hSU hxS (h012_U hx)⟩)
    have hle := (card_le_card h012_sub).trans (hmem {0, 1, 2} h012_mem)
    exact absurd hle (by decide)
  · obtain ⟨x, hxS, hxU⟩ := not_disjoint_iff.mp hSU
    let B : Finset (Fin 7) := U.erase x
    have hB_mem : B ∈ ℱ₃ := by
      have hxU' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa [U] using hxU
      rcases hxU' with rfl | rfl | rfl | rfl
      · have hEq : B = {1, 2, 3} := by dsimp only [B, U]; decide
        rw [hEq]; simp [ℱ₃]
      · have hEq : B = {0, 2, 3} := by dsimp only [B, U]; decide
        rw [hEq]; simp [ℱ₃]
      · have hEq : B = {0, 1, 3} := by dsimp only [B, U]; decide
        rw [hEq]; simp [ℱ₃]
      · have hEq : B = {0, 1, 2} := by dsimp only [B, U]; decide
        rw [hEq]; simp [ℱ₃]
    have hB_card : #B = 3 := by
      rw [card_erase_of_mem hxU]
      dsimp only [U]
      decide
    have hx_not_B : x ∉ B := notMem_erase x U
    have hSB_inter : #(S ∩ B) + 1 ≤ #S := by
      have hsub_er : S ∩ B ⊆ S.erase x := fun z hz ↦
        mem_erase.mpr ⟨fun hzx ↦ hx_not_B (hzx ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
      have hx_er : #(S.erase x) + 1 = #S := card_erase_add_one hxS
      have hle_er := card_le_card hsub_er
      omega
    have hpar := card_symmDiff_add_two_mul_inter S B
    have hSB_le := hmem B hB_mem
    omega

/-- Concrete `[Nontrivial]` witnesses on `Fin 7` at `k = 1` (`2 * k + 1 = 3`, `6 * k + 1 = 7`)
inhabiting all three stability regimes:
1. `ℱ₁ = kleitmanOddBallFamily 0 1` has diameter `≤ 3` and `#ℱ₁ = 14 > 11` (strictly exceeding the
   Frankl–Hilton–Milner bound `11`).
2. `ℱ₂ = powersetCardLe 1 univ ∪ {{0, 1}, {0, 2}, {1, 2}}` has diameter `≤ 3`, lies in
   `powersetCardLe 2 univ`, lies in no translate of any `kleitmanOddBallFamily y 1`, and attains
   the exact Frankl–Hilton–Milner bound
   `#ℱ₂ = 11 = 2 * ∑ i ∈ range 2, 6.choose i - 4.choose 1 + 1`.
3. `ℱ₃ = {∅, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}` has diameter `≤ 3`, lies in no translate
   of `powersetCardLe 2 univ`, and satisfies the non-shadow bound `#ℱ₃ = 5 ≤ 14`. -/
theorem exists_nontrivial_symmetricStability_witnesses :
    let ℱ₁ : Finset (Finset (Fin 7)) := kleitmanOddBallFamily 0 1
    let ℱ₂ : Finset (Finset (Fin 7)) := powersetCardLe 1 univ ∪ {{0, 1}, {0, 2}, {1, 2}}
    let ℱ₃ : Finset (Finset (Fin 7)) := {∅, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
    Nontrivial (Fin 7) ∧
      (∀ A ∈ ℱ₁, ∀ B ∈ ℱ₁, #(A ∆ B) ≤ 2 * 1 + 1) ∧
      #ℱ₁ = 14 ∧
      (∀ A ∈ ℱ₂, ∀ B ∈ ℱ₂, #(A ∆ B) ≤ 2 * 1 + 1) ∧
      ℱ₂ ⊆ powersetCardLe (1 + 1) univ ∧
      (∀ (T : Finset (Fin 7)) (y : Fin 7),
        ¬ (ℱ₂ ⊆ symmDiffFamily T (kleitmanOddBallFamily y 1))) ∧
      #ℱ₂ = 2 * ∑ i ∈ range (1 + 1), (Fintype.card (Fin 7) - 1).choose i -
        (Fintype.card (Fin 7) - 1 - 2).choose 1 + 1 ∧
      (∀ A ∈ ℱ₃, ∀ B ∈ ℱ₃, #(A ∆ B) ≤ 2 * 1 + 1) ∧
      (∀ S : Finset (Fin 7), ¬ (ℱ₃ ⊆ symmDiffFamily S (powersetCardLe (1 + 1) univ))) ∧
      #ℱ₃ ≤ 2 * ∑ i ∈ range (1 + 1), (Fintype.card (Fin 7)).choose i -
        2 * (Fintype.card (Fin 7) - 5 * 1 - 1).choose 1 := by
  intro ℱ₁ ℱ₂ ℱ₃
  have h𝒯_diam : ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))),
      ∀ B ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))), #(A ∆ B) ≤ 3 := by
    intro A hA B hB
    simp only [mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
  have h𝒯_card : ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))), #A = 2 := by
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  have h𝒯_len : #({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))) = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      intro h
      have h0 : (0 : Fin 7) ∈ ({0, 2} : Finset (Fin 7)) := by decide
      rw [h] at h0
      exact absurd h0 (by decide)
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 : (1 : Fin 7) ∈ ({0, 1} : Finset (Fin 7)) := by decide
        rw [h] at h1
        exact absurd h1 (by decide)
      · have h0 : (0 : Fin 7) ∈ ({0, 1} : Finset (Fin 7)) := by decide
        rw [h] at h0
        exact absurd h0 (by decide)
  refine ⟨inferInstance,
    fun A hA B hB ↦ card_symmDiff_le_of_mem_kleitmanOddBallFamily hA hB, ?_,
    ?_, ?_, not_witnessFamilyTwo_subset_kleitmanOddBallFamily, ?_, ?_,
    not_witnessFamilyThree_subset_powersetCardLe, ?_⟩
  · rw [card_kleitmanOddBallFamily, Fintype.card_fin]
    decide
  · intro A hA B hB
    have hpar := card_symmDiff_add_two_mul_inter A B
    rcases mem_union.mp hA with hA1 | hA2 <;> rcases mem_union.mp hB with hB1 | hB2
    · have h1 := (mem_powersetCardLe.mp hA1).2
      have h2 := (mem_powersetCardLe.mp hB1).2
      omega
    · have h1 := (mem_powersetCardLe.mp hA1).2
      have h2 := h𝒯_card B hB2
      omega
    · have h1 := h𝒯_card A hA2
      have h2 := (mem_powersetCardLe.mp hB1).2
      omega
    · exact h𝒯_diam A hA2 B hB2
  · intro A hA
    rw [mem_powersetCardLe]
    rcases mem_union.mp hA with hA1 | hA2
    · exact ⟨subset_univ _, (mem_powersetCardLe.mp hA1).2.trans (by omega)⟩
    · exact ⟨subset_univ _, (h𝒯_card A hA2).le⟩
  · have hdisj_ℱ₂ : Disjoint (powersetCardLe 1 (univ : Finset (Fin 7)))
        ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 7))) := by
      refine disjoint_right.mpr fun A hA2 hA1 ↦ ?_
      have h1 := (mem_powersetCardLe.mp hA1).2
      have h2 := h𝒯_card A hA2
      omega
    dsimp only [ℱ₂]
    rw [card_union_of_disjoint hdisj_ℱ₂, h𝒯_len, card_powersetCardLe, card_univ, Fintype.card_fin]
    decide
  · intro A hA B hB
    simp only [ℱ₃, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hℱ₃_le : #ℱ₃ ≤ 5 := by
      dsimp only [ℱ₃]
      have h1 := card_insert_le (∅ : Finset (Fin 7)) {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
      have h2 := card_insert_le ({0, 1, 2} : Finset (Fin 7)) {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
      have h3 := card_insert_le ({0, 1, 3} : Finset (Fin 7)) {{0, 2, 3}, {1, 2, 3}}
      have h4 := card_insert_le ({0, 2, 3} : Finset (Fin 7)) {{1, 2, 3}}
      have h5 : #({{1, 2, 3}} : Finset (Finset (Fin 7))) = 1 := card_singleton _
      omega
    have hrhs : 2 * ∑ i ∈ range (1 + 1), (Fintype.card (Fin 7)).choose i -
        2 * (Fintype.card (Fin 7) - 5 * 1 - 1).choose 1 = 14 := by
      rw [Fintype.card_fin]
      decide
    omega

end Witnesses

end Papers.arxiv_2212_07821
