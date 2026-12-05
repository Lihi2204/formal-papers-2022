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
public import PaperLib.Combinatorics.SetFamily.Wilson

import PaperLib.Combinatorics.SetFamily.HiltonMilner

/-!
# Sperner Families with Restricted Intersections and Non-Shadow Katona Bounds

This module formalizes the restricted-intersection results, preliminary tools, and non-shadow
Katona warm-up from Jun Gao, Hong Liu, and Zixiang Xu, *Stability through non-shadows*
(*Combinatorica* 43 (2023), 1125–1137; `arXiv:2212.07821`):

1. **Ray-Chaudhuri–Wilson upper-bound counterexample**: omitting `∀ l ∈ L, l < k` fails on `Fin 4`
   at `k = 2`, `L = {0, 1, 5}`, `ℱ = powersetCard 2 univ`
   (`Papers.«arxiv-2212.07821».exists_counterexample_rcw_missing_upper_bound`).
2. **Hilton–Milner in empty-total-intersection form**: under `(⋂ F ∈ ℱ, (F : Set α)) = ∅`
   (`Papers.«arxiv-2212.07821».card_le_hiltonMilner_of_sized_intersecting_biInter_empty`).
3. **Non-shadow multilinear proof of Katona's shadow bound**: the `3`-block family
   `Papers.«arxiv-2212.07821».katonaNonShadowForms` is linearly independent over `ℚ` inside
   `Finset.multilinearSubmodule ℚ α k`
   (`Papers.«arxiv-2212.07821».linearIndependent_katonaNonShadowForms`), giving `#ℱ ≤ #(∂ ℱ)`
   (`Papers.«arxiv-2212.07821».card_le_card_shadow_of_sized_intersecting`).
4. **Sperner `L`-intersecting bounds and `0 ∈ L` equality rigidity**: general `n - 1` polynomial
   bound and singleton sharpness
   (`Papers.«arxiv-2212.07821».card_le_sum_choose_pred_of_isAntichain_isIntersectingOf`,
   `Papers.«arxiv-2212.07821».card_singletons_eq_sum_choose_pred`), plus
   `#ℱ ≤ (Fintype.card α).choose #L` and `L = range #L ∧ ℱ = powersetCard #L univ` rigidity for
   `0 ∈ L`, `3 * #L ^ 2 ≤ Fintype.card α`
   (`Papers.«arxiv-2212.07821».card_le_choose_of_zero_mem_isAntichain_isIntersectingOf`,
   `Papers.«arxiv-2212.07821».card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf`).
5. **Bounded-rank positive `L`-intersecting dichotomy and eventual Snevily conjecture**:
   dichotomy into trivially `(L.min' hLne)`-intersecting vs `O_{M, s}(n^{s - 1})` (`s = #L`)
   families and eventual resolution of `Finset.SnevilyConjectureAt n L K`
   (`Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_pos_isAntichain`,
   `Papers.«arxiv-2212.07821».eventually_snevilyConjectureAt`,
   `Papers.«arxiv-2212.07821».exists_card_le_choose_of_forall_card_mem_isIntersectingOf`).

## Main declarations

* `Papers.«arxiv-2212.07821».exists_counterexample_rcw_missing_upper_bound`
* `Papers.«arxiv-2212.07821».card_le_hiltonMilner_of_sized_intersecting_biInter_empty`
* `Papers.«arxiv-2212.07821».katonaNonShadowForms`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_mem_multilinearSubmodule`,
  `Papers.«arxiv-2212.07821».linearIndependent_katonaNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_le_card_shadow_of_sized_intersecting`
* `Papers.«arxiv-2212.07821».card_le_sum_choose_pred_of_isAntichain_isIntersectingOf`,
  `Papers.«arxiv-2212.07821».card_singletons_eq_sum_choose_pred`,
  `Papers.«arxiv-2212.07821».card_le_choose_of_zero_mem_isAntichain_isIntersectingOf`,
  `Papers.«arxiv-2212.07821».card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf`
* `Papers.«arxiv-2212.07821».card_le_of_not_isTriviallyTIntersecting_of_two_le_card`,
  `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_pos_isAntichain`,
  `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_sup_card_eq`,
  `Papers.«arxiv-2212.07821».sum_choose_sub_two_add_choose_pred`,
  `Papers.«arxiv-2212.07821».exists_pos_sum_choose_sub_two_le_choose_sub`,
  `Papers.«arxiv-2212.07821».exists_pos_nontrivial_branch_le_mul_pow`
* `Papers.«arxiv-2212.07821».eventually_snevilyConjectureAt`,
  `Papers.«arxiv-2212.07821».exists_card_le_choose_of_forall_card_mem_isIntersectingOf`,
  `Papers.«arxiv-2212.07821».exists_nontrivial_restrictedIntersections_witness`

## Source correspondence

From `main.tex`:

- `\label{thm:RCW}` (lines 118–120): `Finset.card_le_choose_of_sized_isIntersectingOf`
  (`PaperLib.Combinatorics.SetFamily.LinearAlgebra`) and
  `Papers.«arxiv-2212.07821».exists_counterexample_rcw_missing_upper_bound`.
- `\label{conj:main}`, `\label{conj:new}`, and lines 125–139: `Finset.SnevilyConjectureAt`,
  `Finset.SnevilyConjecture`, `Finset.SpernerLIntersectingConjectureAt`,
  `Finset.SpernerLIntersectingConjecture`, `Finset.isAntichain_of_forall_card_mem_isIntersectingOf`,
  `Finset.snevilyConjectureAt_of_le_two_mul_add_one`,
  `Finset.snevilyConjectureAt_of_spernerLIntersectingConjectureAt`,
  `Finset.snevilyConjecture_of_spernerLIntersectingConjecture`,
  `Finset.snevilyConjectureAt_of_card_le_one`, `Finset.snevilyConjectureAt_range`, and
  `Finset.card_le_sum_choose_of_isIntersectingOf`.
- `\label{thm :0}` and line 144 (lines 141–144, 420–445):
  `Papers.«arxiv-2212.07821».card_le_sum_choose_pred_of_isAntichain_isIntersectingOf`,
  `Papers.«arxiv-2212.07821».card_singletons_eq_sum_choose_pred`,
  `Papers.«arxiv-2212.07821».card_le_choose_of_zero_mem_isAntichain_isIntersectingOf`,
  `Papers.«arxiv-2212.07821».card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf`.
- `\label{thm:large}` (lines 147–149, 446–456):
  `Papers.«arxiv-2212.07821».card_le_of_not_isTriviallyTIntersecting_of_two_le_card`,
  `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_pos_isAntichain`,
  `Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_sup_card_eq`,
  `Papers.«arxiv-2212.07821».sum_choose_sub_two_add_choose_pred`,
  `Papers.«arxiv-2212.07821».exists_pos_sum_choose_sub_two_le_choose_sub`,
  `Papers.«arxiv-2212.07821».exists_pos_nontrivial_branch_le_mul_pow`.
- `\label{cor:large}` (lines 153–155): `Papers.«arxiv-2212.07821».eventually_snevilyConjectureAt`,
  `Papers.«arxiv-2212.07821».exists_card_le_choose_of_forall_card_mem_isIntersectingOf`.
- `\label{thm:HiltonMilner}` (lines 234–239):
  `Papers.«arxiv-2212.07821».card_le_hiltonMilner_of_sized_intersecting_biInter_empty` (via
  `Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily`).
- `\label{thm:LYM}` (lines 242–247): `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose`.
- `\label{prop:triangular}` (lines 251–253): `Function.linearIndependent_of_triangular_gt`,
  `Function.linearIndependent_of_triangular_lt`.
- `\label{thm:shadow}` & `\label{claim:S7}` (lines 257–278):
  `Papers.«arxiv-2212.07821».katonaNonShadowForms`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_def`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_inl_apply`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_inr_inl_apply`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_inr_inr_apply`,
  `Papers.«arxiv-2212.07821».katonaNonShadowForms_mem_multilinearSubmodule`,
  `Papers.«arxiv-2212.07821».linearIndependent_katonaNonShadowForms`,
  `Papers.«arxiv-2212.07821».card_le_card_shadow_of_sized_intersecting`.

## Formalization notes

In `main.tex` lines 118–120 (Theorem 1.1), the background
Ray-Chaudhuri–Wilson statement omits `∀ l ∈ L, l < k`: on `Fin 4` with `k = 2`, `L = {0, 1, 5}`,
and `ℱ = powersetCard 2 univ`, `(4).choose #L = 4 < 6 = #ℱ`
(`Papers.«arxiv-2212.07821».exists_counterexample_rcw_missing_upper_bound`). The sharp repaired
theorem under `∀ l ∈ L, l < k` is `Finset.card_le_choose_of_sized_isIntersectingOf` in
`PaperLib.Combinatorics.SetFamily.LinearAlgebra`.
-/

public section

namespace Papers.arxiv_2212_07821

open Finset
open scoped FinsetFamily

/-! ### Internal triangular key-ordering and binomial helpers -/

private lemma linearIndependent_of_key_gt {ι β K : Type*} [Finite ι]
    [Semiring K] [IsCancelAdd K] [IsCancelMulZero K]
    {f : ι → β → K} {z : ι → β} (key : ι → ℕ)
    (h₀ : ∀ i j, j ≠ i → key j ≤ key i → f i (z j) = 0) (hp : ∀ i, f i (z i) ≠ 0) :
    LinearIndependent K f := by
  classical
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : ℕ := Fintype.card ι + 1
  let code : ι → ℕ := fun x ↦ key x * B + (e x).val
  have hcode_inj : Function.Injective code := fun x y hxy ↦ by
    have hx : (e x).val < B := Nat.lt_succ_of_lt (e x).isLt
    have hy : (e y).val < B := Nat.lt_succ_of_lt (e y).isLt
    have hkey : key x = key y := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (key x + 1) * B ≤ key y * B := Nat.mul_le_mul_right B hlt
        dsimp only [code] at hxy; linarith
      · have hmul : (key y + 1) * B ≤ key x * B := Nat.mul_le_mul_right B hgt
        dsimp only [code] at hxy; linarith
    exact e.injective (Fin.ext (by dsimp only [code] at hxy; rw [hkey] at hxy; omega))
  let instLO : LinearOrder ι := LinearOrder.lift' code hcode_inj
  refine @Function.linearIndependent_of_triangular_gt ι β K instLO _ _ _ f z (fun i j hji ↦ ?_) hp
  change code j < code i at hji
  have hj_ne_i : j ≠ i := fun hEq ↦ by subst hEq; exact lt_irrefl _ hji
  have hkey_le : key j ≤ key i := by
    by_contra hgt; push Not at hgt
    have hi : (e i).val < B := Nat.lt_succ_of_lt (e i).isLt
    have hmul : (key i + 1) * B ≤ key j * B := Nat.mul_le_mul_right B hgt
    dsimp only [code] at hji; linarith
  exact h₀ i j hj_ne_i hkey_le

private lemma choose_le_choose_of_le_half_nat {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le hb)).trans ih

private lemma sum_choose_le_two_mul_choose {m k : ℕ} (hkm : 3 * k ≤ m) :
    ∑ i ∈ range (k + 1), m.choose i ≤ 2 * m.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hprev := ih (by omega)
    have hmul : 2 * m.choose k * (k + 1) ≤ m.choose (k + 1) * (k + 1) := by
      rw [Nat.choose_succ_right_eq m k,
        show 2 * m.choose k * (k + 1) = m.choose k * (2 * (k + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have hstep := Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
    omega

private lemma mul_choose_pred_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = k * n.choose k := by
  have hid := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at hid; linarith

private lemma real_pow_le_choose_mul_factorial {n m k : ℕ} (hnm : n ≤ 2 * (m - k)) :
    (n : ℝ) ^ k ≤ (m.choose k : ℝ) * (k.factorial : ℝ) * (2 : ℝ) ^ k := by
  have hnat : (m - k) ^ k ≤ m.choose k * k.factorial :=
    (Nat.pow_le_pow_left (by omega : m - k ≤ m + 1 - k) k).trans
      ((m.pow_sub_le_descFactorial k).trans_eq
        (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]))
  have hpow : ((m - k : ℕ) : ℝ) ^ k ≤ (m.choose k : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast hnat
  have hhalf : (n : ℝ) / 2 ≤ ((m - k : ℕ) : ℝ) := by
    have hreal : (n : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by exact_mod_cast hnm
    linarith
  have hstep : (n : ℝ) ^ k / (2 : ℝ) ^ k ≤ (m.choose k : ℝ) * (k.factorial : ℝ) :=
    div_pow (n : ℝ) 2 k ▸ (pow_le_pow_left₀ (by positivity) hhalf k).trans hpow
  exact (div_le_iff₀ (pow_pos zero_lt_two k)).mp hstep

/-! ### 1. Ray-Chaudhuri–Wilson missing upper-bound counterexample and Hilton–Milner bridge -/

/-- Necessity of the upper bound `∀ l ∈ L, l < k` in the Ray-Chaudhuri–Wilson theorem: on `Fin 4`,
taking `k = 2`, `L = {0, 1, 5}`, and `ℱ = powersetCard 2 univ` yields a `2`-uniform (`0 < 2`)
`L`-intersecting family with `(4).choose #L = 4 < 6 = #ℱ`. -/
theorem exists_counterexample_rcw_missing_upper_bound :
    ∃ (k : ℕ) (L : Finset ℕ) (ℱ : Finset (Finset (Fin 4))),
      0 < k ∧ (ℱ : Set (Finset (Fin 4))).Sized k ∧
      Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin 4))) ∧ (4).choose #L < #ℱ := by
  refine ⟨2, {0, 1, 5}, powersetCard 2 univ, Nat.zero_lt_two, Set.sized_powersetCard univ 2,
    fun A hA B hB hAB ↦ ?_, ?_⟩
  · have hrange := (sized_and_isIntersectingOf_powersetCard_univ (α := Fin 4) 2).2.2.1
    have hlt : #(A ∩ B) < 2 := mem_range.mp (mem_coe.mp (hrange hA hB hAB))
    change #(A ∩ B) ∈ (({0, 1, 5} : Finset ℕ) : Set ℕ)
    rw [mem_coe]
    rcases (by omega : #(A ∩ B) = 0 ∨ #(A ∩ B) = 1) with h | h <;> rw [h] <;> decide
  · rw [card_powersetCard, card_univ, Fintype.card_fin]; decide

/-- **Hilton–Milner Theorem (Empty Total Intersection Form)**: on any finite ground type `α` with
`1 ≤ k` and `2 * k < Fintype.card α`, if `ℱ : Finset (Finset α)` is `k`-uniform, intersecting, and
satisfies `(⋂ F ∈ ℱ, (F : Set α)) = ∅`, then
`#ℱ ≤ (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1`. -/
theorem card_le_hiltonMilner_of_sized_intersecting_biInter_empty {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting)
    (hinter : (⋂ F ∈ ℱ, (F : Set α)) = ∅) :
    #ℱ ≤ (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1 := by
  refine card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily hk h2k hℱ hint fun hstar ↦ ?_
  obtain ⟨x₀, hx₀⟩ := Set.isStarFamily_iff.mp hstar
  have hx₀_mem : x₀ ∈ ⋂ F ∈ ℱ, (F : Set α) :=
    Set.mem_iInter₂.mpr fun F hF ↦ mem_coe.mpr (hx₀ (mem_coe.mpr hF))
  exact Set.notMem_empty x₀ (hinter ▸ hx₀_mem)

/-! ### 2. Non-shadow multilinear proof of Katona's uniform intersecting shadow bound -/

section KatonaNonShadow

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `3`-block multilinear polynomial family over `ℚ` associated to a `(k + 1)`-uniform family
`ℱ : Finset (Finset α)`:
1. For `F ∈ ℱ`: `fun X ↦ ∏ j ∈ Icc 1 k, ((#(Fᶜ ∩ X) : ℚ) - (j : ℚ))`;
2. For `S` with `#S < k`: `fun X ↦ ((#(univ ∩ X) : ℚ) - (k + 1 : ℚ)) * subsetMonomial ℚ S X`;
3. For `T ∈ powersetCard k univ \ ∂ ℱ`: `subsetMonomial ℚ T`. -/
@[expose]
def katonaNonShadowForms (k : ℕ) (ℱ : Finset (Finset α)) :
    ↥ℱ ⊕ ↥({S ∈ (univ : Finset α).powerset | #S < k}) ⊕
      ↥(powersetCard k (univ : Finset α) \ ∂ ℱ) → Finset α → ℚ :=
  Sum.elim (fun F X ↦ ∏ j ∈ Icc 1 k, ((#(F.1ᶜ ∩ X) : ℚ) - (j : ℚ)))
    (Sum.elim (fun S X ↦ ((#(univ ∩ X) : ℚ) - (k + 1 : ℚ)) * subsetMonomial ℚ S.1 X)
      (fun T ↦ subsetMonomial ℚ T.1))

/-- Definitional unfolding of `Papers.«arxiv-2212.07821».katonaNonShadowForms`. -/
theorem katonaNonShadowForms_def (k : ℕ) (ℱ : Finset (Finset α)) :
    katonaNonShadowForms k ℱ =
      Sum.elim (fun F X ↦ ∏ j ∈ Icc 1 k, ((#(F.1ᶜ ∩ X) : ℚ) - (j : ℚ)))
        (Sum.elim (fun S X ↦ ((#(univ ∩ X) : ℚ) - (k + 1 : ℚ)) * subsetMonomial ℚ S.1 X)
          (fun T ↦ subsetMonomial ℚ T.1)) := rfl

/-- Evaluation of `Papers.«arxiv-2212.07821».katonaNonShadowForms` on the first (`ℱ`) block. -/
@[simp, grind =]
theorem katonaNonShadowForms_inl_apply (k : ℕ) (ℱ : Finset (Finset α)) (F : ↥ℱ) (X : Finset α) :
    katonaNonShadowForms k ℱ (Sum.inl F) X = ∏ j ∈ Icc 1 k, ((#(F.1ᶜ ∩ X) : ℚ) - (j : ℚ)) := rfl

/-- Evaluation of `Papers.«arxiv-2212.07821».katonaNonShadowForms` on the second (`#S < k`)
block. -/
@[simp, grind =]
theorem katonaNonShadowForms_inr_inl_apply (k : ℕ) (ℱ : Finset (Finset α))
    (S : ↥({S ∈ (univ : Finset α).powerset | #S < k})) (X : Finset α) :
    katonaNonShadowForms k ℱ (Sum.inr (Sum.inl S)) X =
      ((#(univ ∩ X) : ℚ) - (k + 1 : ℚ)) * subsetMonomial ℚ S.1 X := rfl

/-- Evaluation of `Papers.«arxiv-2212.07821».katonaNonShadowForms` on the third (`k`-non-shadow)
block. -/
@[simp, grind =]
theorem katonaNonShadowForms_inr_inr_apply (k : ℕ) (ℱ : Finset (Finset α))
    (T : ↥(powersetCard k (univ : Finset α) \ ∂ ℱ)) (X : Finset α) :
    katonaNonShadowForms k ℱ (Sum.inr (Sum.inr T)) X = subsetMonomial ℚ T.1 X := rfl

/-- Every polynomial in `Papers.«arxiv-2212.07821».katonaNonShadowForms k ℱ` belongs to the
multilinear subspace `Finset.multilinearSubmodule ℚ α k` of degree at most `k`. -/
theorem katonaNonShadowForms_mem_multilinearSubmodule (k : ℕ) (ℱ : Finset (Finset α))
    (idx : ↥ℱ ⊕ ↥({S ∈ (univ : Finset α).powerset | #S < k}) ⊕
      ↥(powersetCard k (univ : Finset α) \ ∂ ℱ)) :
    katonaNonShadowForms k ℱ idx ∈ multilinearSubmodule ℚ α k := by
  rcases idx with F | (S | T)
  · have hprod : katonaNonShadowForms k ℱ (Sum.inl F) =
        ∏ j ∈ Icc 1 k, (fun X : Finset α ↦ (#(F.1ᶜ ∩ X) : ℚ) - (j : ℚ)) := by
      ext X; simp [Finset.prod_apply]
    rw [hprod]
    exact prod_mem_multilinearSubmodule (by rw [Nat.card_Icc]; omega)
      fun j _ ↦ affineInterForm_mem_multilinearSubmodule F.1ᶜ (j : ℚ)
  · have hS_lt : #S.1 < k := (mem_filter.mp S.2).2
    have hmul : katonaNonShadowForms k ℱ (Sum.inr (Sum.inl S)) =
        (fun X : Finset α ↦ (#(univ ∩ X) : ℚ) - ((k : ℚ) + 1)) * subsetMonomial ℚ S.1 := by
      ext X; simp
    rw [hmul]
    exact multilinearSubmodule_mono (by omega : 1 + (k - 1) ≤ k) (mul_mem_multilinearSubmodule
      (affineInterForm_mem_multilinearSubmodule univ ((k : ℚ) + 1))
      (subsetMonomial_mem_multilinearSubmodule (by omega : #S.1 ≤ k - 1)))
  · have heq : katonaNonShadowForms k ℱ (Sum.inr (Sum.inr T)) = subsetMonomial ℚ T.1 := by
      ext X; simp
    rw [heq]
    exact subsetMonomial_mem_multilinearSubmodule
      (mem_powersetCard_univ.mp (mem_sdiff.mp T.2).1).le

/-- **Linear Independence of Katona Non-Shadow Forms**: for every `k : ℕ` and any `(k + 1)`-uniform
intersecting family `ℱ : Finset (Finset α)`, the `3`-block multilinear family
`Papers.«arxiv-2212.07821».katonaNonShadowForms k ℱ` is linearly independent over `ℚ`. -/
theorem linearIndependent_katonaNonShadowForms {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (k + 1)) (hint : (ℱ : Set (Finset α)).Intersecting) :
    LinearIndependent ℚ (katonaNonShadowForms k ℱ) := by
  let z : ↥ℱ ⊕ ↥({S ∈ (univ : Finset α).powerset | #S < k}) ⊕
      ↥(powersetCard k (univ : Finset α) \ ∂ ℱ) → Finset α :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  let key : ↥ℱ ⊕ ↥({S ∈ (univ : Finset α).powerset | #S < k}) ⊕
      ↥(powersetCard k (univ : Finset α) \ ∂ ℱ) → ℕ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun S ↦ #S.1 + 1) (fun _ ↦ k + 1))
  refine linearIndependent_of_key_gt (z := z) key (fun i j hne hkey ↦ ?_) (fun i ↦ ?_)
  · rcases i with F | (S | T)
    · rcases j with F' | (S' | T')
      · simp only [katonaNonShadowForms_inl_apply, z, Sum.elim_inl]
        have hF_ne : F'.1 ≠ F.1 := fun hEq ↦ hne (congrArg Sum.inl (Subtype.ext hEq))
        obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint F.2 F'.2)
        have hinter_pos : 1 ≤ #(F.1 ∩ F'.1) := card_pos.mpr ⟨x, mem_inter.mpr hx⟩
        have hnot_sub : ¬ (F'.1 ⊆ F.1) := fun hsub ↦
          hF_ne (eq_of_subset_of_card_le hsub ((hℱ F.2).trans (hℱ F'.2).symm).le)
        obtain ⟨y, hyF', hyF⟩ := not_subset.mp hnot_sub
        have hdiff_pos : 1 ≤ #(F.1ᶜ ∩ F'.1) :=
          card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_compl.mpr hyF, hyF'⟩⟩
        have hsum : #(F.1ᶜ ∩ F'.1) + #(F.1 ∩ F'.1) = k + 1 := by
          have heq : F.1ᶜ ∩ F'.1 = F'.1 \ F.1 := by ext a; simp [and_comm]
          rw [heq, inter_comm, card_sdiff_add_card_inter, hℱ F'.2]
        exact Finset.prod_eq_zero (mem_Icc.mpr ⟨hdiff_pos, by omega⟩) (by simp)
      · simp only [key, Sum.elim_inl, Sum.elim_inr] at hkey; omega
      · simp only [key, Sum.elim_inl, Sum.elim_inr] at hkey; omega
    · have hS_lt : #S.1 < k := (mem_filter.mp S.2).2
      rcases j with F' | (S' | T')
      · simp only [katonaNonShadowForms_inr_inl_apply, z, Sum.elim_inl, univ_inter, hℱ F'.2]
        push_cast; ring
      · simp only [katonaNonShadowForms_inr_inl_apply, z, Sum.elim_inr, Sum.elim_inl]
        simp only [key, Sum.elim_inr, Sum.elim_inl] at hkey
        have hS_ne : S.1 ≠ S'.1 := fun hEq ↦
          hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hEq.symm))
        have hnot_sub : ¬ (S.1 ⊆ S'.1) := fun hsub ↦
          hS_ne (eq_of_subset_of_card_le hsub (by omega))
        simp [hnot_sub]
      · simp only [key, Sum.elim_inr, Sum.elim_inl] at hkey; omega
    · have hT_mem := mem_sdiff.mp T.2
      have hT_card : #T.1 = k := mem_powersetCard_univ.mp hT_mem.1
      rcases j with F' | (S' | T')
      · simp only [katonaNonShadowForms_inr_inr_apply, z, Sum.elim_inl]
        have hnot_sub : ¬ (T.1 ⊆ F'.1) := fun hsub ↦
          hT_mem.2 (mem_shadow_iff_exists_mem_card_add_one.mpr
            ⟨F'.1, F'.2, hsub, by rw [hℱ F'.2, hT_card]⟩)
        simp [hnot_sub]
      · simp only [katonaNonShadowForms_inr_inr_apply, z, Sum.elim_inr, Sum.elim_inl]
        have hS'_lt : #S'.1 < k := (mem_filter.mp S'.2).2
        have hnot_sub : ¬ (T.1 ⊆ S'.1) := fun hsub ↦ by have := card_le_card hsub; omega
        simp [hnot_sub]
      · simp only [katonaNonShadowForms_inr_inr_apply, z, Sum.elim_inr]
        have hT'_card : #T'.1 = k := mem_powersetCard_univ.mp (mem_sdiff.mp T'.2).1
        have hT_ne : T.1 ≠ T'.1 := fun hEq ↦
          hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hEq.symm))
        have hnot_sub : ¬ (T.1 ⊆ T'.1) := fun hsub ↦
          hT_ne (eq_of_subset_of_card_le hsub (hT'_card.trans hT_card.symm).le)
        simp [hnot_sub]
  · rcases i with F | (S | T)
    · have hdisj : F.1ᶜ ∩ F.1 = ∅ := by ext a; simp
      simp only [katonaNonShadowForms_inl_apply, z, Sum.elim_inl, hdisj, card_empty,
        CharP.cast_eq_zero, zero_sub]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hj).1))
    · simp only [katonaNonShadowForms_inr_inl_apply, z, Sum.elim_inr, Sum.elim_inl, univ_inter,
        subsetMonomial_apply, Subset.rfl, ↓reduceIte, mul_one]
      exact sub_ne_zero.mpr (by exact_mod_cast (Nat.lt_succ_of_lt (mem_filter.mp S.2).2).ne)
    · simp [z]

end KatonaNonShadow

/-- **Katona's Uniform Intersecting Shadow Bound**: for every `k : ℕ` and any `(k + 1)`-uniform
intersecting family `ℱ : Finset (Finset α)` on a finite ground type `α`, `#ℱ ≤ #(∂ ℱ)`. -/
theorem card_le_card_shadow_of_sized_intersecting {α : Type*} [Finite α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (k + 1))
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    #ℱ ≤ #(∂ ℱ) := by
  cases nonempty_fintype α
  have hdim := card_le_sum_choose_of_linearIndependent_mem
    (katonaNonShadowForms_mem_multilinearSubmodule k ℱ)
    (linearIndependent_katonaNonShadowForms hℱ hint)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    at hdim
  have hlt_eq : #{S ∈ (univ : Finset α).powerset | #S < k} =
      ∑ i ∈ range k, (Fintype.card α).choose i := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hset_eq : {S ∈ (univ : Finset α).powerset | #S < k} =
          ({S : Finset α | #S ≤ k - 1} : Finset (Finset α)) := by
        ext S; simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_univ]; omega
      rw [hset_eq, card_filter_card_le_eq_sum_choose, Nat.sub_add_cancel hk_pos]
  have hshadow_sub : ∂ ℱ ⊆ powersetCard k (univ : Finset α) := by
    have hsz : (∂ ℱ : Set (Finset α)).Sized k := by simpa using hℱ.shadow
    exact fun T hT ↦ mem_powersetCard_univ.mpr (hsz hT)
  have hsdiff : #(powersetCard k (univ : Finset α) \ ∂ ℱ) + #(∂ ℱ) =
      (Fintype.card α).choose k := by
    rw [card_sdiff_add_card_eq_card hshadow_sub, card_powersetCard, card_univ]
  rw [hlt_eq, sum_range_succ] at hdim; omega

/-! ### 3. Sperner `L`-intersecting bounds and `0 ∈ L` equality rigidity -/

section SpernerRestrictedIntersections

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Sperner `L`-Intersecting Dimension Bound**: on any finite ground type `α`, every
`L`-intersecting antichain `ℱ : Finset (Finset α)` satisfies
`#ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α - 1).choose i`. -/
theorem card_le_sum_choose_pred_of_isAntichain_isIntersectingOf {L : Finset ℕ}
    {ℱ : Finset (Finset α)} (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α - 1).choose i := by
  by_cases hα : Nonempty α
  · obtain ⟨x₀⟩ := hα
    let β := {x : α // x ≠ x₀}
    have hcard_β : Fintype.card β = Fintype.card α - 1 := by simp [β]
    let A : ↥ℱ → Finset β := fun F ↦ F.1.subtype (· ≠ x₀)
    let c : ↥ℱ → ℕ → ℚ := fun F l ↦ (l : ℚ) - if x₀ ∈ F.1 then 1 else 0
    let P : ↥ℱ → Finset β → ℚ := fun F S ↦ ∏ l ∈ L.erase #F.1, ((#(A F ∩ S) : ℚ) - c F l)
    have hP_mem : ∀ F : ↥ℱ, P F ∈ multilinearSubmodule ℚ β #L := fun F ↦ by
      have hprod : P F = ∏ l ∈ L.erase #F.1, (fun S : Finset β ↦ (#(A F ∩ S) : ℚ) - c F l) := by
        ext S; simp [P, Finset.prod_apply]
      rw [hprod]
      exact prod_mem_multilinearSubmodule card_erase_le
        fun l _ ↦ affineInterForm_mem_multilinearSubmodule (A F) (c F l)
    have hinter_eval : ∀ F G : ↥ℱ, ∀ l : ℕ,
        (#(A F ∩ A G) : ℚ) - c F l = (#(F.1 ∩ insert x₀ G.1) : ℚ) - (l : ℚ) := by
      intro F G l
      have hmap : #(A F ∩ A G) = #(F.1 ∩ G.1.erase x₀) := by
        rw [← card_map (Function.Embedding.subtype (· ≠ x₀))]
        congr 1; ext y; simp [A, mem_inter, mem_erase, and_left_comm, and_assoc]
      rw [hmap]
      by_cases hxF : x₀ ∈ F.1
      · have hins : F.1 ∩ insert x₀ G.1 = insert x₀ (F.1 ∩ G.1.erase x₀) := by
          ext y; by_cases hy : y = x₀ <;> simp [hy, hxF]
        rw [hins, card_insert_of_notMem (by simp)]; simp [c, hxF]; ring
      · have hins : F.1 ∩ insert x₀ G.1 = F.1 ∩ G.1.erase x₀ := by
          ext y; by_cases hy : y = x₀ <;> simp [hy, hxF]
        rw [hins]; simp [c, hxF]
    let key : ↥ℱ → ℕ := fun F ↦ if x₀ ∈ F.1 then 0 else 1
    have hP_li : LinearIndependent ℚ P := by
      refine linearIndependent_of_key_gt (z := A) key (fun F G hGF hkey ↦ ?_) (fun F ↦ ?_)
      · have hFG_ne : F.1 ≠ G.1 := fun hEq ↦ hGF (Subtype.ext hEq.symm)
        have hins_eq : F.1 ∩ insert x₀ G.1 = F.1 ∩ G.1 := by
          by_cases hxG : x₀ ∈ G.1
          · rw [insert_eq_of_mem hxG]
          · have hxF : x₀ ∉ F.1 := fun hxF ↦ by simp [key, hxG, hxF] at hkey
            ext y; by_cases hy : y = x₀ <;> simp [hy, hxF]
        have hl_mem : #(F.1 ∩ G.1) ∈ L := mem_coe.mp (hL F.2 G.2 hFG_ne)
        have hl_ne : #(F.1 ∩ G.1) ≠ #F.1 := fun hcard_eq ↦
          hanti F.2 G.2 hFG_ne
            (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hcard_eq.ge))
        dsimp only [P]
        refine Finset.prod_eq_zero (mem_erase.mpr ⟨hl_ne, hl_mem⟩) ?_
        rw [hinter_eval F G #(F.1 ∩ G.1), hins_eq, sub_self]
      · dsimp only [P]
        refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
        rw [hinter_eval F F l, inter_eq_left.mpr (subset_insert x₀ F.1)]
        exact sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_mem_erase hl).symm)
    have hbound := card_le_sum_choose_of_linearIndependent_mem hP_mem hP_li
    rwa [Fintype.card_coe, hcard_β] at hbound
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    have hℱ_le : #ℱ ≤ 1 := card_le_one.mpr fun A _ B _ ↦ by ext x; exact (hEmpty.false x).elim
    have hsum_ge := single_le_sum (f := fun i ↦ (Fintype.card α - 1).choose i)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.succ_pos #L))
    exact hℱ_le.trans (by simpa using hsum_ge)

/-- Sharpness of `Papers.«arxiv-2212.07821».card_le_sum_choose_pred_of_isAntichain_isIntersectingOf`
at `L = {0}`: on any nonempty finite ground type `α`, the family `univ.image singleton` of all
singletons is a `{0}`-intersecting antichain of exact cardinality
`Fintype.card α = ∑ i ∈ range (#({0} : Finset ℕ) + 1), (Fintype.card α - 1).choose i`. -/
theorem card_singletons_eq_sum_choose_pred [Nonempty α] :
    let ℱ : Finset (Finset α) := (univ : Finset α).image singleton
    IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) ∧
      Set.IsIntersectingOf ({0} : Set ℕ) (ℱ : Set (Finset α)) ∧ #ℱ = Fintype.card α ∧
      #ℱ = ∑ i ∈ range (#({0} : Finset ℕ) + 1), (Fintype.card α - 1).choose i := by
  dsimp only
  have hn_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hcard : #((univ : Finset α).image (singleton : α → Finset α)) = Fintype.card α := by
    rw [card_image_of_injective univ singleton_injective, card_univ]
  refine ⟨fun A hA B hB hAB hsub ↦ ?_, fun A hA B hB hAB ↦ ?_, hcard, ?_⟩
  · rw [mem_coe, mem_image] at hA hB; obtain ⟨a, _, rfl⟩ := hA; obtain ⟨b, _, rfl⟩ := hB
    exact hAB (congrArg singleton (mem_singleton.mp (hsub (mem_singleton_self a))))
  · rw [mem_coe, mem_image] at hA hB; obtain ⟨a, _, rfl⟩ := hA; obtain ⟨b, _, rfl⟩ := hB
    have hab : a ≠ b := fun hEq ↦ hAB (congrArg singleton hEq)
    simp [hab]
  · rw [hcard, card_singleton, sum_range_succ, sum_range_one, Nat.choose_zero_right,
      Nat.choose_one_right]; omega

private lemma card_lt_or_eq_range_of_zero_mem_isAntichain_isIntersectingOf :
    ∀ (s : ℕ) {α : Type*} [Fintype α] [DecidableEq α] {L : Finset ℕ} {ℱ : Finset (Finset α)},
      #L = s → 0 ∈ L → 3 * s ^ 2 ≤ Fintype.card α →
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
      Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) →
      #ℱ ≤ (Fintype.card α).choose s ∧ (L ≠ range s → #ℱ < (Fintype.card α).choose s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro α _ _ L ℱ hs h0 hn hanti hL
    let n := Fintype.card α
    change 3 * s ^ 2 ≤ n at hn; change #ℱ ≤ n.choose s ∧ (L ≠ range s → #ℱ < n.choose s)
    have hs_pos : 1 ≤ s := hs ▸ card_pos.mpr ⟨0, h0⟩
    by_cases hL_range : L = range s
    · exact ⟨card_le_choose_of_isAntichain_isIntersectingOf_range (by nlinarith) hanti
        (hL_range ▸ hL), fun hne ↦ absurd hL_range hne⟩
    · suffices hlt : #ℱ < n.choose s from ⟨hlt.le, fun _ ↦ hlt⟩
      have hs_ge2 : 2 ≤ s := by
        by_contra hlt2; have hs1 : s = 1 := by omega
        have heq0 : ({0} : Finset ℕ) = L := eq_of_subset_of_card_le
          (singleton_subset_iff.mpr h0) (by rw [hs, hs1, card_singleton])
        exact hL_range (by rw [← heq0, hs1]; rfl)
      have h3s_le : 3 * s + 6 ≤ n := by nlinarith
      let L' : Finset ℕ := L ∩ range s
      let ℋ : Finset (Finset α) := {F ∈ ℱ | #F ≤ s}
      have h0_L' : 0 ∈ L' := mem_inter.mpr ⟨h0, mem_range.mpr (by omega)⟩
      have hcard_L'_lt : #L' < s := by
        rcases eq_or_lt_of_le ((card_le_card inter_subset_right).trans_eq (card_range s)) with
          heq | hlt
        · have hL'_eq : L' = range s :=
            eq_of_subset_of_card_le inter_subset_right (by rw [card_range, heq])
          have hL_eq : range s = L :=
            eq_of_subset_of_card_le (hL'_eq ▸ inter_subset_left) (by rw [hs, card_range])
          exact absurd hL_eq.symm hL_range
        · exact hlt
      have hanti_ℋ : IsAntichain (· ⊆ ·) (ℋ : Set (Finset α)) :=
        hanti.subset (coe_subset.mpr (filter_subset _ _))
      have hL'_ℋ : Set.IsIntersectingOf (L' : Set ℕ) (ℋ : Set (Finset α)) := by
        intro A hA B hB hAB; rw [mem_coe, mem_filter] at hA hB
        have hssub : A ∩ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_left, fun hEq ↦ hanti hA.1 hB.1 hAB (inter_eq_left.mp hEq)⟩
        exact mem_coe.mpr (mem_inter.mpr
          ⟨mem_coe.mp (hL hA.1 hB.1 hAB), mem_range.mpr ((card_lt_card hssub).trans_le hA.2)⟩)
      have hℋ_le : #ℋ ≤ n.choose (s - 1) :=
        (ih #L' hcard_L'_lt rfl h0_L' (by nlinarith) hanti_ℋ hL'_ℋ).1.trans
          (choose_le_choose_of_le_half_nat (by omega) (by omega))
      have hdouble : (s + 1) * #(ℱ \ ℋ) ≤ n * ∑ i ∈ range s, (n - 1).choose i := by
        have h1 : (s + 1) * #(ℱ \ ℋ) ≤ ∑ F ∈ ℱ \ ℋ, #F := by
          calc
            (s + 1) * #(ℱ \ ℋ) = #(ℱ \ ℋ) • (s + 1) := by rw [smul_eq_mul, mul_comm]
            _ = ∑ _F ∈ ℱ \ ℋ, (s + 1) := (sum_const _).symm
            _ ≤ ∑ F ∈ ℱ \ ℋ, #F := sum_le_sum fun F hF ↦ by
              have hnot : ¬ (#F ≤ s) := fun hle ↦
                (mem_sdiff.mp hF).2 (mem_filter.mpr ⟨(mem_sdiff.mp hF).1, hle⟩)
              omega
        have h3 : ∑ F ∈ ℱ, #F = ∑ x : α, #{F ∈ ℱ | x ∈ F} := by
          simp_rw [Finset.card_eq_sum_ones, sum_filter]; rw [sum_comm]
          exact sum_congr rfl fun x _ ↦ by simp [sum_ite_mem]
        have h4 : ∀ x : α, #{F ∈ ℱ | x ∈ F} ≤ ∑ i ∈ range s, (n - 1).choose i := fun x ↦ by
          let ℱx : Finset (Finset α) := {F ∈ ℱ | x ∈ F}
          have hanti_x : IsAntichain (· ⊆ ·) (ℱx : Set (Finset α)) :=
            hanti.subset (coe_subset.mpr (filter_subset _ _))
          have hLx : Set.IsIntersectingOf ((L.erase 0 : Finset ℕ) : Set ℕ)
              (ℱx : Set (Finset α)) := by
            intro A hA B hB hAB; rw [mem_coe, mem_filter] at hA hB
            have hpos : 0 < #(A ∩ B) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hA.2, hB.2⟩⟩
            exact mem_coe.mpr (mem_erase.mpr ⟨by omega, mem_coe.mp (hL hA.1 hB.1 hAB)⟩)
          have hbd := card_le_sum_choose_pred_of_isAntichain_isIntersectingOf hanti_x hLx
          rwa [card_erase_of_mem h0, hs, Nat.sub_add_cancel hs_pos] at hbd
        calc
          (s + 1) * #(ℱ \ ℋ) ≤ ∑ F ∈ ℱ, #F := h1.trans (sum_le_sum_of_subset sdiff_subset)
          _ = ∑ x : α, #{F ∈ ℱ | x ∈ F} := h3
          _ ≤ ∑ _x : α, ∑ i ∈ range s, (n - 1).choose i := sum_le_sum fun x _ ↦ h4 x
          _ = n * ∑ i ∈ range s, (n - 1).choose i := by rw [sum_const, card_univ, smul_eq_mul]
      have hpart : #(ℱ \ ℋ) + #ℋ = #ℱ := card_sdiff_add_card_eq_card (filter_subset _ _)
      have htail : ∑ i ∈ range (s - 1), (n - 1).choose i ≤ 2 * (n - 1).choose (s - 2) := by
        rw [show s - 1 = (s - 2) + 1 by omega]; exact sum_choose_le_two_mul_choose (by omega)
      have habs1 : n * (n - 1).choose (s - 2) = (s - 1) * n.choose (s - 1) := by
        simpa [show s - 1 - 1 = s - 2 by omega] using
          mul_choose_pred_eq (n := n) (k := s - 1) (by omega) (by omega)
      have habs2 : n * (n - 1).choose (s - 1) = s * n.choose s :=
        mul_choose_pred_eq (n := n) (k := s) (by omega) (by omega)
      have hsum_split : ∑ i ∈ range s, (n - 1).choose i =
          (∑ i ∈ range (s - 1), (n - 1).choose i) + (n - 1).choose (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, sum_range_succ]
      have hmul_bound : (s + 1) * #ℱ ≤ (3 * s - 1) * n.choose (s - 1) + s * n.choose s := by
        calc
          (s + 1) * #ℱ = (s + 1) * #(ℱ \ ℋ) + (s + 1) * #ℋ := by rw [← hpart]; ring
          _ ≤ n * (∑ i ∈ range s, (n - 1).choose i) + (s + 1) * n.choose (s - 1) :=
            Nat.add_le_add hdouble (Nat.mul_le_mul_left _ hℋ_le)
          _ = n * (∑ i ∈ range (s - 1), (n - 1).choose i) + s * n.choose s +
              (s + 1) * n.choose (s - 1) := by rw [hsum_split, mul_add, habs2]
          _ ≤ 2 * (n * (n - 1).choose (s - 2)) + s * n.choose s + (s + 1) * n.choose (s - 1) := by
            have hle := Nat.mul_le_mul_left n htail; linarith
          _ = (2 * (s - 1) + (s + 1)) * n.choose (s - 1) + s * n.choose s := by rw [habs1]; ring
          _ = (3 * s - 1) * n.choose (s - 1) + s * n.choose s := by
            rw [show 2 * (s - 1) + (s + 1) = 3 * s - 1 by omega]
      have hstrict_choose : (3 * s - 1) * n.choose (s - 1) < n.choose s := by
        have hrec := Nat.choose_succ_right_eq n (s - 1)
        rw [show s - 1 + 1 = s by omega] at hrec
        have h3s2 : (3 * s - 1) * s < n - (s - 1) := by
          have hn_sq : 3 * s * s ≤ n := by simpa [sq, mul_assoc] using hn
          have hsub_id : (3 * s - 1) * s + s = 3 * s * s := by
            obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
            simp only [show 3 * (t + 1) - 1 = 3 * t + 2 by omega]; ring
          omega
        have hmul_lt : ((3 * s - 1) * n.choose (s - 1)) * s < n.choose s * s := by
          rw [hrec, show ((3 * s - 1) * n.choose (s - 1)) * s =
            n.choose (s - 1) * ((3 * s - 1) * s) by ring]
          exact Nat.mul_lt_mul_of_pos_left h3s2 (Nat.choose_pos (by omega))
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      exact Nat.lt_of_mul_lt_mul_left (a := s + 1) (by linarith)

/-- **Sperner `L`-Intersecting Upper Bound for `0 ∈ L`**: on any finite ground type `α`, if
`0 ∈ L`, `3 * #L ^ 2 ≤ Fintype.card α`, and `ℱ : Finset (Finset α)` is an `L`-intersecting
antichain, then `#ℱ ≤ (Fintype.card α).choose #L`. -/
theorem card_le_choose_of_zero_mem_isAntichain_isIntersectingOf {L : Finset ℕ}
    {ℱ : Finset (Finset α)} (h0 : 0 ∈ L) (hn : 3 * #L ^ 2 ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ (Fintype.card α).choose #L :=
  (card_lt_or_eq_range_of_zero_mem_isAntichain_isIntersectingOf #L rfl h0 hn hanti hL).1

/-- **Equality Rigidity for Sperner `L`-Intersecting Families with `0 ∈ L`**: when `0 ∈ L`,
`3 * #L ^ 2 ≤ Fintype.card α`, and `ℱ : Finset (Finset α)` is an `L`-intersecting antichain,
`#ℱ = (Fintype.card α).choose #L` holds if and only if `L = range #L` and
`ℱ = powersetCard #L univ`. -/
theorem card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf {L : Finset ℕ}
    {ℱ : Finset (Finset α)} (h0 : 0 ∈ L) (hn : 3 * #L ^ 2 ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ = (Fintype.card α).choose #L ↔ L = range #L ∧ ℱ = powersetCard #L univ := by
  refine ⟨fun hcard_eq ↦ ?_, ?_⟩
  · have hstrict :=
      (card_lt_or_eq_range_of_zero_mem_isAntichain_isIntersectingOf #L rfl h0 hn hanti hL).2
    have hL_range : L = range #L := by by_contra hne; exact (hstrict hne).ne hcard_eq
    exact ⟨hL_range, (card_eq_choose_iff_of_isAntichain_isIntersectingOf_range
      (card_pos.mpr ⟨0, h0⟩) (by nlinarith) hanti (hL_range ▸ hL)).mp hcard_eq⟩
  · rintro ⟨-, rfl⟩; rw [card_powersetCard, card_univ]

end SpernerRestrictedIntersections

/-! ### 4. Bounded-rank positive `L`-intersecting dichotomy and eventual Snevily conjecture -/

section PositiveRestrictedIntersections

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Nontrivial Branch Upper Bound for Positive `L`-Intersecting Antichains**: if
`(hLne : L.Nonempty)` and `ℱ : Finset (Finset α)` is an `L`-intersecting antichain with `2 ≤ #ℱ`,
`∀ F ∈ ℱ, #F ≤ M`, and `¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne)`, then
`#ℱ ≤ M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i`. -/
theorem card_le_of_not_isTriviallyTIntersecting_of_two_le_card {M : ℕ} {L : Finset ℕ}
    (hLne : L.Nonempty) {ℱ : Finset (Finset α)} (h2 : 2 ≤ #ℱ) (hM : ∀ F ∈ ℱ, #F ≤ M)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)))
    (hnot : ¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne)) :
    #ℱ ≤ M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i := by
  let ℓ₁ : ℕ := L.min' hLne
  let B : ℕ := ∑ i ∈ range #L, (Fintype.card α - 1).choose i
  have hℋ_bound : ∀ T : Finset α, #T = ℓ₁ → #{F ∈ ℱ | T ⊆ F} ≤ M * B := by
    intro T hT_card
    have hex_E : ∃ E ∈ ℱ, ¬ (T ⊆ E) := by
      by_contra hall; push Not at hall
      exact hnot (Set.isTriviallyTIntersecting_iff.mpr ⟨T, hT_card, fun F hF ↦ hall F hF⟩)
    obtain ⟨E, hE_mem, hnot_TE⟩ := hex_E
    let ℋT : Finset (Finset α) := {F ∈ ℱ | T ⊆ F}
    have hcov : ℋT ⊆ (E \ T).biUnion (fun x ↦ {F ∈ ℋT | x ∈ F}) := by
      intro F hF; obtain ⟨hF_ℱ, hTF⟩ := mem_filter.mp hF
      have hℓ_le : ℓ₁ ≤ #(F ∩ E) :=
        min'_le L _ (mem_coe.mp (hL hF_ℱ hE_mem fun hEq ↦ hnot_TE (hEq ▸ hTF)))
      have hnonempty : (F ∩ (E \ T)).Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
        have hsub_T : F ∩ E ⊆ T := fun x hx ↦ by
          by_contra hxT
          have hx_mem : x ∈ F ∩ (E \ T) :=
            mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxT⟩⟩
          exact notMem_empty x (hempty ▸ hx_mem)
        exact hnot_TE (eq_of_subset_of_card_le hsub_T (hT_card ▸ hℓ_le) ▸ inter_subset_right)
      obtain ⟨x, hx⟩ := hnonempty
      exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, mem_filter.mpr ⟨hF, (mem_inter.mp hx).1⟩⟩
    have hx_bound : ∀ x ∈ E \ T, #{F ∈ ℋT | x ∈ F} ≤ B := by
      intro x hx
      let ℱx : Finset (Finset α) := {F ∈ ℋT | x ∈ F}
      have hanti_x : IsAntichain (· ⊆ ·) (ℱx : Set (Finset α)) :=
        hanti.subset (coe_subset.mpr ((filter_subset _ _).trans (filter_subset _ _)))
      have hLx : Set.IsIntersectingOf ((L.erase ℓ₁ : Finset ℕ) : Set ℕ)
          (ℱx : Set (Finset α)) := by
        intro A hA C hC hAC; rw [mem_coe, mem_filter] at hA hC
        obtain ⟨hA_ℱ, hTA⟩ := mem_filter.mp hA.1; obtain ⟨hC_ℱ, hTC⟩ := mem_filter.mp hC.1
        have hins_sub : insert x T ⊆ A ∩ C :=
          insert_subset (mem_inter.mpr ⟨hA.2, hC.2⟩) (subset_inter hTA hTC)
        have hgt : ℓ₁ < #(A ∩ C) := by
          have hle := card_le_card hins_sub
          rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hT_card] at hle; omega
        exact mem_coe.mpr (mem_erase.mpr ⟨hgt.ne', mem_coe.mp (hL hA_ℱ hC_ℱ hAC)⟩)
      have hcard_erase : #(L.erase ℓ₁) + 1 = #L :=
        Nat.sub_add_cancel (card_pos.mpr hLne) ▸
          congrArg (· + 1) (card_erase_of_mem (min'_mem L hLne))
      have hbd := card_le_sum_choose_pred_of_isAntichain_isIntersectingOf hanti_x hLx
      rwa [hcard_erase] at hbd
    calc
      #ℋT ≤ ∑ x ∈ E \ T, #{F ∈ ℋT | x ∈ F} := (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _x ∈ E \ T, B := sum_le_sum hx_bound
      _ ≤ M * B := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right B ((card_le_card sdiff_subset).trans (hM E hE_mem))
  obtain ⟨X, Z, hX, hZ, hXZ⟩ := one_lt_card_iff.mp (by omega : 1 < #ℱ)
  have hℓ_le_X : ℓ₁ ≤ #X :=
    (min'_le L _ (mem_coe.mp (hL hX hZ hXZ))).trans (card_le_card inter_subset_left)
  have hℱ_cov : ℱ ⊆ (powersetCard ℓ₁ X).biUnion (fun Y ↦ {F ∈ ℱ | Y ⊆ F}) := by
    intro F hF
    have hℓ_le_inter : ℓ₁ ≤ #(X ∩ F) := by
      by_cases hXF : X = F
      · simpa [hXF] using hℓ_le_X
      · exact min'_le L _ (mem_coe.mp (hL hX hF hXF))
    obtain ⟨Y, hY_sub, hY_card⟩ := exists_subset_card_eq hℓ_le_inter
    exact mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨hY_sub.trans inter_subset_left, hY_card⟩,
      mem_filter.mpr ⟨hF, hY_sub.trans inter_subset_right⟩⟩
  calc
    #ℱ ≤ ∑ Y ∈ powersetCard ℓ₁ X, #{F ∈ ℱ | Y ⊆ F} := (card_le_card hℱ_cov).trans card_biUnion_le
    _ ≤ ∑ _Y ∈ powersetCard ℓ₁ X, (M * B) :=
      sum_le_sum fun Y hY ↦ hℋ_bound Y (mem_powersetCard.mp hY).2
    _ ≤ M.choose ℓ₁ * M * B := by
      rw [sum_const, card_powersetCard, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right B (Nat.mul_le_mul_right M (Nat.choose_le_choose ℓ₁ (hM X hX)))

/-- **Bounded-Rank Positive `L`-Intersecting Dichotomy**: on any finite ground type `α`, if
`(hLne : L.Nonempty)` with `∀ l ∈ L, 0 < l`, and `ℱ : Finset (Finset α)` is an `L`-intersecting
antichain with `∀ F ∈ ℱ, #F ≤ M`, then either:
1. `ℱ` is trivially `(L.min' hLne)`-intersecting and
   `#ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α - 2).choose i`; or
2. `ℱ` is not trivially `(L.min' hLne)`-intersecting and
   `#ℱ ≤ max 1 (M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i)`. -/
theorem isTriviallyTIntersecting_or_card_le_of_pos_isAntichain {M : ℕ} {L : Finset ℕ}
    (hLne : L.Nonempty) (hLpos : ∀ l ∈ L, 0 < l) {ℱ : Finset (Finset α)}
    (hM : ∀ F ∈ ℱ, #F ≤ M) (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    ((ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne) ∧
        #ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α - 2).choose i) ∨
      (¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne) ∧
        #ℱ ≤ max 1
          (M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i)) := by
  let ℓ₁ : ℕ := L.min' hLne
  by_cases htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting ℓ₁
  · left; refine ⟨htriv, ?_⟩
    obtain ⟨T, hT_card, hT_sub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
    have hℓ_pos : 1 ≤ ℓ₁ := hLpos ℓ₁ (min'_mem L hLne)
    let γ := {x : α // x ∉ T}
    have hcard_γ : Fintype.card γ = Fintype.card α - ℓ₁ := by
      rw [Fintype.card_of_subtype (univ \ T) (by simp), card_sdiff_of_subset (subset_univ T),
        card_univ, hT_card]
    let φ : Finset α → Finset γ := fun F ↦ F.subtype (· ∉ T)
    have hφ_inj : Set.InjOn φ (ℱ : Set (Finset α)) := by
      intro F₁ hF₁ F₂ hF₂ hEq; ext x
      by_cases hxT : x ∈ T
      · exact iff_of_true (hT_sub hF₁ hxT) (hT_sub hF₂ hxT)
      · rw [← mem_subtype (p := (· ∉ T)) (a := ⟨x, hxT⟩),
          ← mem_subtype (p := (· ∉ T)) (a := ⟨x, hxT⟩)]
        exact Eq.to_iff (congrArg (⟨x, hxT⟩ ∈ ·) hEq)
    let ℱ' : Finset (Finset γ) := ℱ.image φ
    have hanti' : IsAntichain (· ⊆ ·) (ℱ' : Set (Finset γ)) := by
      intro A hA B hB hAB hsub; rw [mem_coe, mem_image] at hA hB
      obtain ⟨F₁, hF₁, rfl⟩ := hA; obtain ⟨F₂, hF₂, rfl⟩ := hB
      refine hanti hF₁ hF₂ (fun hEq ↦ hAB (congrArg φ hEq)) fun x hxF₁ ↦ ?_
      by_cases hxT : x ∈ T
      · exact hT_sub hF₂ hxT
      · exact mem_subtype.mp (hsub ((mem_subtype (p := (· ∉ T)) (a := ⟨x, hxT⟩)).mpr hxF₁))
    let L'' : Finset ℕ := L.image (· - ℓ₁)
    have hL'' : Set.IsIntersectingOf (L'' : Set ℕ) (ℱ' : Set (Finset γ)) := by
      intro A hA B hB hAB; rw [mem_coe, mem_image] at hA hB
      obtain ⟨F₁, hF₁, rfl⟩ := hA; obtain ⟨F₂, hF₂, rfl⟩ := hB
      have hne : F₁ ≠ F₂ := fun hEq ↦ hAB (congrArg φ hEq)
      have hinter_card : #(φ F₁ ∩ φ F₂) + ℓ₁ = #(F₁ ∩ F₂) := by
        have hmap : #(φ F₁ ∩ φ F₂) = #((F₁ ∩ F₂) \ T) := by
          rw [← card_map (Function.Embedding.subtype (· ∉ T))]
          congr 1; ext x; simp [φ, mem_inter, mem_sdiff, and_assoc]
        rw [hmap, ← hT_card, card_sdiff_add_card_eq_card
          (subset_inter (hT_sub hF₁) (hT_sub hF₂))]
      exact mem_coe.mpr (mem_image.mpr ⟨#(F₁ ∩ F₂), mem_coe.mp (hL hF₁ hF₂ hne), by omega⟩)
    have hbd := card_le_sum_choose_pred_of_isAntichain_isIntersectingOf hanti' hL''
    rw [card_image_of_injOn hφ_inj, hcard_γ] at hbd
    exact hbd.trans ((sum_le_sum fun i _ ↦ Nat.choose_le_choose i (by omega)).trans
      (sum_le_sum_of_subset (range_mono (Nat.add_le_add_right card_image_le 1))))
  · right; refine ⟨htriv, ?_⟩
    by_cases h2 : 2 ≤ #ℱ
    · exact (card_le_of_not_isTriviallyTIntersecting_of_two_le_card hLne h2 hM hanti hL
        htriv).trans (le_max_right _ _)
    · exact (by omega : #ℱ ≤ 1).trans (le_max_left _ _)

/-- Rank specialization of
`Papers.«arxiv-2212.07821».isTriviallyTIntersecting_or_card_le_of_pos_isAntichain` under
`ℱ.sup card = M`. -/
theorem isTriviallyTIntersecting_or_card_le_of_sup_card_eq {M : ℕ} {L : Finset ℕ}
    (hLne : L.Nonempty) (hLpos : ∀ l ∈ L, 0 < l) {ℱ : Finset (Finset α)}
    (hsup : ℱ.sup card = M) (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    ((ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne) ∧
        #ℱ ≤ ∑ i ∈ range (#L + 1), (Fintype.card α - 2).choose i) ∨
      (¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne) ∧
        #ℱ ≤ max 1
          (M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i)) :=
  isTriviallyTIntersecting_or_card_le_of_pos_isAntichain hLne hLpos
    (fun _ hF ↦ (Finset.le_sup (f := card) hF).trans_eq hsup) hanti hL

end PositiveRestrictedIntersections

/-- Exact binomial identity comparing the trivial-intersection sum
`∑ i ∈ range (s + 1), (n - 2).choose i` with `n.choose s`: for `1 ≤ s` and `2 ≤ n`,
`∑ i ∈ range (s + 1), (n - 2).choose i + (n - 1).choose (s - 1) =
n.choose s + ∑ i ∈ range (s - 1), (n - 2).choose i`. -/
theorem sum_choose_sub_two_add_choose_pred {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    ∑ i ∈ range (s + 1), (n - 2).choose i + (n - 1).choose (s - 1) =
      n.choose s + ∑ i ∈ range (s - 1), (n - 2).choose i := by
  rcases eq_or_lt_of_le hs with rfl | hs_gt1
  · simp only [Nat.sub_self, range_zero, sum_empty, add_zero, sum_range_succ,
      Nat.choose_zero_right, Nat.choose_one_right]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    have hp1 := Nat.choose_succ_right (n - 1) (k + 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hp1
    have hp2 := Nat.choose_succ_right n (k + 1) (by omega)
    simp only [show k + 2 - 1 = k + 1 by omega]; rw [sum_range_succ, sum_range_succ]; linarith

/-- Polynomial order-`(s - 1)` gap in the trivially `(L.min' hLne)`-intersecting branch: for every
`1 ≤ s`, there exist `c > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`,
`(∑ i ∈ range (s + 1), (n - 2).choose i : ℝ) ≤ (n.choose s : ℝ) - c * (n : ℝ) ^ (s - 1)`. -/
theorem exists_pos_sum_choose_sub_two_le_choose_sub {s : ℕ} (hs : 1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∑ i ∈ range (s + 1), (n - 2).choose i : ℝ) ≤
        (n.choose s : ℝ) - c * (n : ℝ) ^ (s - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_gt1
  · refine ⟨1, zero_lt_one, 2, fun n hn ↦ ?_⟩
    have hid := sum_choose_sub_two_add_choose_pred le_rfl hn
    simp only [Nat.sub_self, range_zero, sum_empty, add_zero, Nat.choose_zero_right] at hid
    have hcast : (∑ i ∈ range 2, (n - 2).choose i : ℝ) + 1 = (n.choose 1 : ℝ) := by
      exact_mod_cast hid
    simp only [Nat.sub_self, pow_zero, mul_one]; linarith
  · let k : ℕ := s - 1
    have hk_pos : 1 ≤ k := by omega
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    let c : ℝ := 1 / (2 * (2 : ℝ) ^ k * (k.factorial : ℝ))
    refine ⟨c, div_pos one_pos (mul_pos (mul_pos zero_lt_two hpow2_pos) hfac_pos),
      2 * s ^ 2 + 4, fun n hn ↦ ?_⟩
    have hk_le_s : k ≤ s := Nat.sub_le s 1
    have hk_sq : 2 * k ^ 2 + 4 ≤ n := by nlinarith
    have hk_lin : 2 * k + 4 ≤ n := by nlinarith
    have hid : (∑ i ∈ range (s + 1), (n - 2).choose i : ℝ) + ((n - 1).choose k : ℝ) =
        (n.choose s : ℝ) + (∑ i ∈ range k, (n - 2).choose i : ℝ) := by
      exact_mod_cast sum_choose_sub_two_add_choose_pred hs (by omega)
    have htail_nat : 2 * ∑ i ∈ range k, (n - 2).choose i ≤ (n - 1).choose k := by
      have hle_each : ∑ i ∈ range k, (n - 2).choose i ≤ k * (n - 2).choose (k - 1) := by
        calc
          ∑ i ∈ range k, (n - 2).choose i ≤ ∑ _i ∈ range k, (n - 2).choose (k - 1) :=
            sum_le_sum fun i hi ↦ choose_le_choose_of_le_half_nat
              (by have := mem_range.mp hi; omega) (by omega)
          _ = k * (n - 2).choose (k - 1) := by rw [sum_const, card_range, smul_eq_mul]
      have habs : (n - 1) * (n - 2).choose (k - 1) = k * (n - 1).choose k := by
        simpa [show n - 1 - 1 = n - 2 by omega] using
          mul_choose_pred_eq (n := n - 1) (k := k) (by omega) hk_pos
      have hmul : (2 * ∑ i ∈ range k, (n - 2).choose i) * k ≤ (n - 1).choose k * k := by
        calc
          (2 * ∑ i ∈ range k, (n - 2).choose i) * k
              ≤ 2 * k * (k * (n - 2).choose (k - 1)) := by
                rw [show (2 * ∑ i ∈ range k, (n - 2).choose i) * k =
                  2 * k * ∑ i ∈ range k, (n - 2).choose i by ring]
                exact Nat.mul_le_mul_left _ hle_each
          _ = (2 * k ^ 2) * (n - 2).choose (k - 1) := by ring
          _ ≤ (n - 1) * (n - 2).choose (k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (n - 1).choose k * k := by linarith
      exact Nat.le_of_mul_le_mul_right hmul hk_pos
    have htail_real : 2 * (∑ i ∈ range k, (n - 2).choose i : ℝ) ≤ ((n - 1).choose k : ℝ) := by
      exact_mod_cast htail_nat
    have hstep := real_pow_le_choose_mul_factorial (n := n) (m := n - 1) (k := k) (by omega)
    have hc_le : c * (n : ℝ) ^ k ≤ ((n - 1).choose k : ℝ) / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos (mul_pos zero_lt_two hpow2_pos)
        hfac_pos) zero_lt_two]; linarith
    linarith

/-- Polynomial `O_{M, s}(n ^ (s - 1))` bound in the nontrivially `(L.min' hLne)`-intersecting
branch: for every rank bound `M : ℕ` and cardinality `s : ℕ`, there exists `C > 0` depending only on
`(M, s)` such that on every finite ground type `α` with `1 ≤ Fintype.card α`, for every nonempty
positive `L : Finset ℕ` with `#L = s` and every `L`-intersecting antichain `ℱ : Finset (Finset α)`
with `∀ F ∈ ℱ, #F ≤ M` that is not trivially `(L.min' hLne)`-intersecting,
`(#ℱ : ℝ) ≤ C * (Fintype.card α : ℝ) ^ (s - 1)`. -/
theorem exists_pos_nontrivial_branch_le_mul_pow (M s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type*) [Fintype α] [DecidableEq α], 1 ≤ Fintype.card α →
      ∀ {L : Finset ℕ} (hLne : L.Nonempty), #L = s → (∀ l ∈ L, 0 < l) →
        ∀ ℱ : Finset (Finset α),
          (∀ F ∈ ℱ, #F ≤ M) → IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) →
          ¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting (L.min' hLne) →
          (#ℱ : ℝ) ≤ C * (Fintype.card α : ℝ) ^ (s - 1) := by
  let C₀ : ℕ := max 1 (2 ^ M * M * s)
  refine ⟨(C₀ : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)),
    fun α _ _ hn {L} hLne hLs hLpos ℱ hM hanti hL hnot ↦ ?_⟩
  subst hLs
  rcases isTriviallyTIntersecting_or_card_le_of_pos_isAntichain hLne hLpos hM hanti hL with
    ⟨htriv, _⟩ | ⟨_, hbd⟩
  · exact absurd htriv hnot
  · have hsum_le :
        ∑ i ∈ range #L, (Fintype.card α - 1).choose i ≤ #L * Fintype.card α ^ (#L - 1) := by
      calc
        ∑ i ∈ range #L, (Fintype.card α - 1).choose i
            ≤ ∑ _i ∈ range #L, Fintype.card α ^ (#L - 1) :=
          sum_le_sum fun i hi ↦ ((Nat.choose_le_pow (Fintype.card α - 1) i).trans
            (Nat.pow_le_pow_left (Nat.sub_le (Fintype.card α) 1) i)).trans
            (Nat.pow_le_pow_right hn (by have := mem_range.mp hi; omega))
        _ = #L * Fintype.card α ^ (#L - 1) := by rw [sum_const, card_range, smul_eq_mul]
    have hone_le : 1 ≤ C₀ * Fintype.card α ^ (#L - 1) :=
      (Nat.one_le_pow (#L - 1) (Fintype.card α) hn).trans
        (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
    have hchoose_le : M.choose (L.min' hLne) * M * #L ≤ C₀ :=
      (Nat.mul_le_mul_right #L (Nat.mul_le_mul_right M
        (Nat.choose_le_two_pow M (L.min' hLne)))).trans (le_max_right _ _)
    have hprod_le :
        M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i ≤
          C₀ * Fintype.card α ^ (#L - 1) := by
      calc
        M.choose (L.min' hLne) * M * ∑ i ∈ range #L, (Fintype.card α - 1).choose i
            ≤ (M.choose (L.min' hLne) * M * #L) * Fintype.card α ^ (#L - 1) := by
              rw [mul_assoc (M.choose _ * M)]; exact Nat.mul_le_mul_left _ hsum_le
        _ ≤ C₀ * Fintype.card α ^ (#L - 1) := Nat.mul_le_mul_right _ hchoose_le
    exact_mod_cast hbd.trans (max_le hone_le hprod_le)

/-! ### 5. Eventual resolution of Snevily's conjecture and `[Nontrivial]` witnesses -/

/-- **Asymptotic Resolution of Snevily's Conjecture**: for all finite sets `L K : Finset ℕ`, there
exists `n₀ : ℕ` such that `Finset.SnevilyConjectureAt n L K` holds unconditionally for all
`n ≥ n₀`. -/
theorem eventually_snevilyConjectureAt (L K : Finset ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, SnevilyConjectureAt n L K := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨0, fun n _ ↦ snevilyConjectureAt_empty_left n K⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun n _ ↦ snevilyConjectureAt_empty_right n L⟩
  by_cases h0 : 0 ∈ L
  · refine ⟨3 * #L ^ 2, fun n hn ↦ ?_⟩
    rw [snevilyConjectureAt_iff]; intro _ hLK ℱ hK hL
    have hanti := isAntichain_of_forall_card_mem_isIntersectingOf hLK hK hL
    simpa [Fintype.card_fin] using card_le_choose_of_zero_mem_isAntichain_isIntersectingOf h0
      (by simpa [Fintype.card_fin] using hn) hanti hL
  · have hLpos : ∀ l ∈ L, 0 < l := fun l hl ↦ Nat.pos_of_ne_zero fun hEq ↦ h0 (hEq ▸ hl)
    have hs_pos : 1 ≤ #L := card_pos.mpr hLne
    let M : ℕ := K.max' hKne
    obtain ⟨c₁, hc₁_pos, n₁, hn₁⟩ := exists_pos_sum_choose_sub_two_le_choose_sub hs_pos
    obtain ⟨C, _, hC⟩ := exists_pos_nontrivial_branch_le_mul_pow M #L
    let D : ℕ := Nat.ceil (C * (2 : ℝ) ^ #L * ((#L).factorial : ℝ)) + 2 * #L + 1
    refine ⟨max n₁ D, fun n hn ↦ ?_⟩
    have hn_ge_n₁ : n₁ ≤ n := (le_max_left n₁ D).trans hn
    have hn_ge_D : D ≤ n := (le_max_right n₁ D).trans hn
    have hn_pos : 1 ≤ n := by dsimp only [D] at hn_ge_D; omega
    rw [snevilyConjectureAt_iff]; intro _ hLK ℱ hK hL
    have hanti := isAntichain_of_forall_card_mem_isIntersectingOf hLK hK hL
    have hM : ∀ F ∈ ℱ, #F ≤ M := fun F hF ↦ le_max' K #F (hK F hF)
    rcases isTriviallyTIntersecting_or_card_le_of_pos_isAntichain hLne hLpos hM hanti hL with
      ⟨_, htriv_bd⟩ | ⟨hnot, _⟩
    · rw [Fintype.card_fin] at htriv_bd
      have hgap := hn₁ n hn_ge_n₁
      have hnonneg : (0 : ℝ) ≤ c₁ * (n : ℝ) ^ (#L - 1) :=
        mul_nonneg hc₁_pos.le (pow_nonneg (Nat.cast_nonneg n) _)
      exact htriv_bd.trans (by exact_mod_cast (by linarith :
        (∑ i ∈ range (#L + 1), (n - 2).choose i : ℝ) ≤ (n.choose #L : ℝ)))
    · have hℱ_real : (#ℱ : ℝ) ≤ C * (n : ℝ) ^ (#L - 1) := by
        simpa [Fintype.card_fin] using
          hC (Fin n) (by simpa [Fintype.card_fin] using hn_pos) hLne rfl hLpos ℱ hM hanti hL hnot
      have hfac_pos : (0 : ℝ) < ((#L).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos #L)
      have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ #L := pow_pos zero_lt_two #L
      have hn_large : C * (2 : ℝ) ^ #L * ((#L).factorial : ℝ) ≤ (n : ℝ) := by
        have hceil_le : Nat.ceil (C * (2 : ℝ) ^ #L * ((#L).factorial : ℝ)) ≤ n := by
          dsimp only [D] at hn_ge_D; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      have h1 := real_pow_le_choose_mul_factorial (n := n) (m := n) (k := #L)
        (by dsimp only [D] at hn_ge_D; omega)
      have hsplit : (n : ℝ) ^ #L = (n : ℝ) * (n : ℝ) ^ (#L - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ, mul_comm]
      have h2 : C * (2 : ℝ) ^ #L * ((#L).factorial : ℝ) * (n : ℝ) ^ (#L - 1) ≤
          (n : ℝ) * (n : ℝ) ^ (#L - 1) :=
        mul_le_mul_of_nonneg_right hn_large (pow_nonneg (Nat.cast_nonneg n) _)
      have h3 : (C * (n : ℝ) ^ (#L - 1)) * (((#L).factorial : ℝ) * (2 : ℝ) ^ #L) ≤
          (n.choose #L : ℝ) * (((#L).factorial : ℝ) * (2 : ℝ) ^ #L) := by linarith
      exact_mod_cast hℱ_real.trans (le_of_mul_le_mul_right h3 (mul_pos hfac_pos hpow2_pos))

/-- Universe-polymorphic form of `Papers.«arxiv-2212.07821».eventually_snevilyConjectureAt`: for
any finite sets `L K : Finset ℕ` with `K` positive and `∀ l ∈ L, ∀ k ∈ K, l < k`, there exists
`n₀ : ℕ` depending only on `(L, K)` such that on every finite ground type `α` with
`n₀ ≤ Fintype.card α`, every `L`-intersecting family `ℱ : Finset (Finset α)` whose member
cardinalities lie in `K` satisfies `#ℱ ≤ (Fintype.card α).choose #L`. -/
theorem exists_card_le_choose_of_forall_card_mem_isIntersectingOf.{u} {L K : Finset ℕ}
    (hKpos : ∀ k ∈ K, 0 < k) (hLK : ∀ l ∈ L, ∀ k ∈ K, l < k) :
    ∃ n₀ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α],
      n₀ ≤ Fintype.card α → ∀ ℱ : Finset (Finset α), (∀ F ∈ ℱ, #F ∈ K) →
        Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) →
        #ℱ ≤ (Fintype.card α).choose #L := by
  obtain ⟨n₀, hn₀⟩ := eventually_snevilyConjectureAt L K
  exact ⟨n₀, fun hn ℱ hK hL ↦ (hn₀ (Fintype.card _) hn).card_le rfl hKpos hLK hK hL⟩

/-- Concrete `[Nontrivial]` witnesses for `Papers.«arxiv-2212.07821».katonaNonShadowForms` on
`Fin 4` and for both equality attainment (`L = {0, 1}`, `ℱ = powersetCard 2 univ`,
`#ℱ = 66 = (12).choose 2`) and strict inequality (`L = {0, 2} ≠ range 2`, singleton family `𝒢` with
`#𝒢 = 12`, and universal strict bound `#ℋ < (12).choose 2` for every `{0, 2}`-intersecting
antichain `ℋ`) at the exact threshold `n = 12 = 3 * 2 ^ 2` on `Fin 12`. -/
theorem exists_nontrivial_restrictedIntersections_witness :
    let 𝒮 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
    let ℱ₁ : Finset (Finset (Fin 12)) := powersetCard 2 univ
    let 𝒢 : Finset (Finset (Fin 12)) := (univ : Finset (Fin 12)).image singleton
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 12) ∧
      LinearIndependent ℚ (katonaNonShadowForms 1 𝒮) ∧ #𝒮 ≤ #(∂ 𝒮) ∧
      IsAntichain (· ⊆ ·) (ℱ₁ : Set (Finset (Fin 12))) ∧
      Set.IsIntersectingOf (({0, 1} : Finset ℕ) : Set ℕ) (ℱ₁ : Set (Finset (Fin 12))) ∧
      #ℱ₁ = (12).choose #({0, 1} : Finset ℕ) ∧
      IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin 12))) ∧
      Set.IsIntersectingOf (({0, 2} : Finset ℕ) : Set ℕ) (𝒢 : Set (Finset (Fin 12))) ∧
      1 < #𝒢 ∧ #𝒢 < (12).choose #({0, 2} : Finset ℕ) ∧
      (∀ ℋ : Finset (Finset (Fin 12)),
        IsAntichain (· ⊆ ·) (ℋ : Set (Finset (Fin 12))) →
        Set.IsIntersectingOf (({0, 2} : Finset ℕ) : Set ℕ) (ℋ : Set (Finset (Fin 12))) →
        #ℋ < (12).choose #({0, 2} : Finset ℕ)) := by
  dsimp only
  have h𝒮_sz : (({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))).Sized 2 := by
    intro F hF; simp only [mem_coe, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl <;> decide
  have h𝒮_int :
      (({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))).Intersecting := by
    intro A hA B hB; simp only [mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
  have hℱ₁_range := sized_and_isIntersectingOf_powersetCard_univ (α := Fin 12) 2
  have h01_eq : ({0, 1} : Finset ℕ) = range 2 := by decide
  have hℱ₁_anti : IsAntichain (· ⊆ ·)
      ((powersetCard 2 (univ : Finset (Fin 12))) : Set (Finset (Fin 12))) :=
    isAntichain_of_forall_card_mem_isIntersectingOf (K := {2}) (by decide)
      (fun F hF ↦ mem_singleton.mpr (mem_powersetCard_univ.mp hF)) (h01_eq ▸ hℱ₁_range.2.2.1)
  have h𝒢 := card_singletons_eq_sum_choose_pred (α := Fin 12)
  have h𝒢_int : Set.IsIntersectingOf (({0, 2} : Finset ℕ) : Set ℕ)
      ((univ : Finset (Fin 12)).image (fun x ↦ ({x} : Finset (Fin 12))) :
        Set (Finset (Fin 12))) := by
    intro A hA B hB hAB
    have h0_eq : #(A ∩ B) = 0 := Set.mem_singleton_iff.mp (h𝒢.2.1 hA hB hAB)
    change #(A ∩ B) ∈ (({0, 2} : Finset ℕ) : Set ℕ); rw [mem_coe, h0_eq]; decide
  have h02_card : #({0, 2} : Finset ℕ) = 2 := by decide
  have h12_choose : (12).choose #({0, 2} : Finset ℕ) = 66 := by
    rw [h02_card, Nat.choose_two_right]
  refine ⟨inferInstance, inferInstance, linearIndependent_katonaNonShadowForms h𝒮_sz h𝒮_int,
    card_le_card_shadow_of_sized_intersecting h𝒮_sz h𝒮_int, hℱ₁_anti, h01_eq ▸ hℱ₁_range.2.2.1,
    by rw [h01_eq, card_powersetCard, card_univ, Fintype.card_fin, card_range], h𝒢.1, h𝒢_int,
    by rw [h𝒢.2.2.1, Fintype.card_fin]; omega,
    by rw [h𝒢.2.2.1, Fintype.card_fin, h12_choose]; omega, fun ℋ hℋ_anti hℋ_int ↦ ?_⟩
  have h0_mem : (0 : ℕ) ∈ ({0, 2} : Finset ℕ) := by decide
  have hn_12 : 3 * #({0, 2} : Finset ℕ) ^ 2 ≤ Fintype.card (Fin 12) := by
    rw [Fintype.card_fin, h02_card]; omega
  have hle := card_le_choose_of_zero_mem_isAntichain_isIntersectingOf h0_mem hn_12 hℋ_anti hℋ_int
  rw [Fintype.card_fin] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hiff := (card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf h0_mem hn_12 hℋ_anti
    hℋ_int).mp (by rwa [Fintype.card_fin])
  exact (by decide : ({0, 2} : Finset ℕ) ≠ range #({0, 2} : Finset ℕ)) hiff.1

end Papers.arxiv_2212_07821
