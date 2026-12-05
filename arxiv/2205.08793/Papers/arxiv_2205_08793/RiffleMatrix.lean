module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Combinatorics.Permutation.RiffleShuffle.Biased

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Riffle Shuffle Matrices, Optimal Guessing, and Bisection Generating Functions

Formalizes the algebraic, probabilistic, and generating-function theory of $k$-time
Gilbert-Shannon-Reeds (GSR) riffle shuffles and no-feedback card guessing from
Tipaluck Krityakierne and Thotsaporn Aek Thanatipanonda, *"No Feedback? No Worries! The art of
guessing the right card"* (`arXiv:2205.08793v1`, Sections 1–2, pages 4–12).

An $n$-card deck is indexed by `Fin n`, where 0-based `i : Fin n` represents 1-based position or
card label `i.val + 1`, and `Fin.rev i` represents `n + 1 - i_tex`. Permutations `σ : Equiv.Perm
(Fin n)` act by `σ i = j`, recording that card `j` occupies position `i` after shuffling.

## Main declarations

* `Papers.arxiv_2205_08793.rifflePMF`, `Papers.arxiv_2205_08793.iteratedRifflePMF`,
  `Papers.arxiv_2205_08793.rifflePMF_one_toReal`,
  `Papers.arxiv_2205_08793.rifflePMF_ne_one_toReal_eq_or`:
  canonical 1-step and $k$-step unbiased GSR riffle shuffle laws on `Equiv.Perm (Fin n)` and
  single-shuffle permutation multiplicities ($(n + 1)/2^n$ at the identity and $1/2^n$ or $0$
  elsewhere).
* `Papers.arxiv_2205_08793.oneRiffleProb`, `Papers.arxiv_2205_08793.riffleProbMatrix`,
  `Papers.arxiv_2205_08793.cardAtPos_rifflePMF_toReal`,
  `Papers.arxiv_2205_08793.cardAtPos_iteratedRifflePMF_toReal`,
  `Papers.arxiv_2205_08793.sum_oneRiffleProb_right`,
  `Papers.arxiv_2205_08793.sum_oneRiffleProb_left`,
  `Papers.arxiv_2205_08793.oneRiffleProb_rev`,
  `Papers.arxiv_2205_08793.riffleProbMatrix_pow_rev`:
  1-riffle and $k$-riffle transition matrices $P^{(1)}$ and $P^{(k)} = (P^{(1)})^k$, double
  stochasticity, centrosymmetry, and the $n = 4$ frequency matrix check.
* `Papers.arxiv_2205_08793.NoFeedbackStrategy`,
  `Papers.arxiv_2205_08793.RandNoFeedbackStrategy`,
  `Papers.arxiv_2205_08793.noFeedbackCorrectCount`,
  `Papers.arxiv_2205_08793.noFeedbackExpectedCorrect`,
  `Papers.arxiv_2205_08793.randNoFeedbackExpectedCorrect`,
  `Papers.arxiv_2205_08793.optimalNoFeedbackExpected`,
  `Papers.arxiv_2205_08793.IsRowMaxStrategy`,
  `Papers.arxiv_2205_08793.IsOptimalNoFeedbackStrategy`,
  `Papers.arxiv_2205_08793.isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy`:
  deterministic and randomized no-feedback guessing strategies, expected score identities, and
  characterization of optimal strategies as row-wise maximizers of $(P^{(1)})^k$.
* `Papers.arxiv_2205_08793.riffleBranchEntry`,
  `Papers.arxiv_2205_08793.riffleBranchMatrix`, `Papers.arxiv_2205_08793.branchPathMatrix`,
  `Papers.arxiv_2205_08793.branchComponentProb`, `Papers.arxiv_2205_08793.bisectionWord`,
  `Papers.arxiv_2205_08793.branchGenPoly`, `Papers.arxiv_2205_08793.bisectionPoly`,
  `Papers.arxiv_2205_08793.sum_lower_bisectionPoly`,
  `Papers.arxiv_2205_08793.sum_upper_bisectionPoly`,
  `Papers.arxiv_2205_08793.branchGenPoly_bisectionWord`:
  $2^k$-component mixture decomposition of $(P^{(1)})^k$, bisection tree words, probability
  generating polynomials $F_L(x)$, recursive binomial operators $T_1, T_2$, and the closed-form
  generating function formula $F_{L_t}(x) = g((t - 1)/2^k, t/2^k)$.

## Source correspondence

* Single-shuffle multiplicities (`card2.tex`, line 261): `rifflePMF_one_toReal`,
  `rifflePMF_ne_one_toReal_eq_or`.
* Example $n = 4$ frequency matrix $M$ (`card2.tex`, lines 273–278):
  `sixteen_smul_riffleProbMatrix_four`.
* `\label{eq:a1}` and double stochasticity (`card2.tex`, lines 284–301): `oneRiffleProb`,
  `riffleProbMatrix`, `cardAtPos_rifflePMF_toReal`, `sum_filter_rifflePMF_eq_oneRiffleProb`,
  `sum_oneRiffleProb_right`, `sum_oneRiffleProb_left`.
* `\label{eq:sym}` (`card2.tex`, lines 304–307): `oneRiffleProb_rev`, `riffleProbMatrix_pow_rev`.
* `\label{eq:a_k}` (`card2.tex`, lines 387–391): `cardAtPos_iteratedRifflePMF_toReal`,
  `sum_filter_iteratedRifflePMF_eq_pow`, `riffleProbMatrix_pow_apply_eq_sum_tuples`.
* `\label{eq: EX}` and optimal no-feedback strategy (`card2.tex`, lines 319–400):
  `noFeedbackExpectedCorrect_eq_sum`, `noFeedbackExpectedCorrect_le_optimal`,
  `randNoFeedbackExpectedCorrect_le_optimal`, `exists_isRowMaxStrategy`,
  `IsRowMaxStrategy.noFeedbackExpectedCorrect_eq`,
  `isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy`.
* `\label{eq:a1decomp}`, `\label{eq:pL_def}` (`card2.tex`, lines
  471–495): `riffleBranchEntry`, `riffleBranchMatrix`, `riffleProbMatrix_eq_avg_branch`,
  `branchPathMatrix`, `branchComponentProb`, `bisectionWord`,
  `riffleProbMatrix_pow_apply_eq_avg_bisection`, `riffleProbMatrix_pow_apply_eq_avg_words`.
* `\label{eq:fL}`, Remark 1, Lemma 3, `\label{thm:generating functions}`
  (`card2.tex`, lines 524–646): `branchGenPoly`, `eval_one_branchGenPoly`,
  `coeff_branchGenPoly_succ`, `bisectionPoly`, `sum_lower_bisectionPoly`,
  `sum_upper_bisectionPoly`, `branchGenPoly_bisectionWord`, `eval_branchGenPoly_bisectionWord`.

## Formalization Notes

None in Sections 1–2 (note that `\label{thm:generating functions}` states $k \ge 1$, while its
proof base case on line 640 also verifies $k = 0$ via $F_{[\,]}(x) = x^i = g(0, 1)$;
`branchGenPoly_bisectionWord` holds unconditionally for all $k : \mathbb{N}$).
-/

@[expose] public section

open Finset ProbabilityTheory PaperLib.RiffleShuffle
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2205_08793

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h := congrArg ENNReal.toReal μ.tsum_coe
  rwa [tsum_fintype, ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a, ENNReal.toReal_one] at h
private lemma pmf_map_toReal_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq β] (μ : PMF α)
    (f : α → β) (b : β) :
    ((μ.map f) b).toReal = ∑ a ∈ univ.filter (fun a ↦ f a = b), (μ a).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top], sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 (Ne.symm h2)
  · exact absurd h2 (Ne.symm h1)
  · simp
private lemma card_filter_lt_fin {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (univ.filter fun x : Fin n ↦ x.val < k).card = k :=
  (Finset.card_bij (fun x _ ↦ x.val) (fun _ hx ↦ Finset.mem_range.mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans (Finset.card_range k)
private lemma sum_filter_le_fin_nat {α : Type*} [AddCommMonoid α] {n : ℕ} (i : Fin n) (g : ℕ → α) :
    (∑ s ∈ univ.filter (· ≤ i), g s.val) = ∑ m ∈ Finset.range (i.val + 1), g m :=
  Finset.sum_bij (fun s _ ↦ s.val)
    (fun _ hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (mem_filter.mp hs).2)))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le (Finset.mem_range.mp hm)
      i.isLt⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ
        (Finset.mem_range.mp hm))⟩, rfl⟩) (fun _ _ ↦ rfl)
private lemma sum_filter_ge_fin_nat {α : Type*} [AddCommMonoid α] {n : ℕ} (i : Fin n) (g : ℕ → α) :
    (∑ s ∈ univ.filter (i ≤ ·), g s.val) = ∑ m ∈ Finset.range (n - 1 - i.val + 1), g (i.val + m) :=
  Finset.sum_bij (fun s _ ↦ s.val - i.val)
    (fun s hs ↦ Finset.mem_range.mpr (by
      have hi := Fin.le_def.mp (mem_filter.mp hs).2; have hs' := s.isLt; omega))
    (fun a ha b hb h ↦ Fin.ext (by
      have ha' := Fin.le_def.mp (mem_filter.mp ha).2
      have hb' := Fin.le_def.mp (mem_filter.mp hb).2; omega))
    (fun m hm ↦ ⟨⟨i.val + m, by have hm' := Finset.mem_range.mp hm; have hi := i.isLt; omega⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.le_add_right _ _)⟩,
      Nat.add_sub_cancel_left _ _⟩)
    (fun s hs ↦ by rw [Nat.add_sub_of_le (Fin.le_def.mp (mem_filter.mp hs).2)])
private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, Polynomial.eval_add, ih, sum_insert ha]
private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, Polynomial.coeff_add, ih, sum_insert ha]

/-! ### 1. Canonical GSR riffle shuffle laws and single-shuffle multiplicities -/

/-- Canonical single-step unbiased GSR riffle shuffle law on `Equiv.Perm (Fin n)`. -/
noncomputable def rifflePMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  biasedRifflePMF (unifVec (α := Fin 2))
    (isProbDist_unifVec (α := Fin 2)).nonneg (isProbDist_unifVec (α := Fin 2)).sum_eq_one n
lemma rifflePMF_def (n : ℕ) : rifflePMF n = biasedRifflePMF (unifVec (α := Fin 2))
    (isProbDist_unifVec (α := Fin 2)).nonneg (isProbDist_unifVec (α := Fin 2)).sum_eq_one n := rfl
/-- Canonical $k$-step unbiased GSR riffle shuffle law on `Equiv.Perm (Fin n)`. -/
noncomputable def iteratedRifflePMF (k n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  iteratedBiasedRifflePMF (unifVec (α := Fin 2))
    (isProbDist_unifVec (α := Fin 2)).nonneg (isProbDist_unifVec (α := Fin 2)).sum_eq_one k n
lemma iteratedRifflePMF_def (k n : ℕ) : iteratedRifflePMF k n = iteratedBiasedRifflePMF
    (unifVec (α := Fin 2)) (isProbDist_unifVec (α := Fin 2)).nonneg
    (isProbDist_unifVec (α := Fin 2)).sum_eq_one k n := rfl
@[simp, grind =] theorem iteratedRifflePMF_zero (n : ℕ) : iteratedRifflePMF 0 n = PMF.pure 1 := by
  rw [iteratedRifflePMF_def, iteratedBiasedRifflePMF_zero]
@[simp, grind =] theorem iteratedRifflePMF_one (n : ℕ) : iteratedRifflePMF 1 n = rifflePMF n := by
  rw [iteratedRifflePMF_def, rifflePMF_def, iteratedBiasedRifflePMF_one]
/-- Convolution semigroup law for iterated unbiased GSR riffle shuffles. -/
theorem iteratedRifflePMF_add (k₁ k₂ n : ℕ) : iteratedRifflePMF (k₁ + k₂) n =
    (iteratedRifflePMF k₁ n).bind fun σ₁ ↦ (iteratedRifflePMF k₂ n).map fun σ₂ ↦ σ₁ * σ₂ := by
  simp only [iteratedRifflePMF_def]; exact iteratedBiasedRifflePMF_add _ _ _ k₁ k₂ n
private lemma wordPMF_unif_finTwo_toReal (n : ℕ) (w : Fin n → Fin 2) :
    (wordPMF (unifVec (α := Fin 2)) (isProbDist_unifVec (α := Fin 2)).nonneg
      (isProbDist_unifVec (α := Fin 2)).sum_eq_one n w).toReal = 1 / 2 ^ n := by
  rw [wordPMF_def]; simp [one_div]
private lemma rifflePMF_eq_map_wordPMF (n : ℕ) :
    rifflePMF n = (wordPMF (unifVec (α := Fin 2)) (isProbDist_unifVec (α := Fin 2)).nonneg
      (isProbDist_unifVec (α := Fin 2)).sum_eq_one n).map (fun w ↦ (Tuple.sort w)⁻¹) := by
  rw [rifflePMF_def, biasedRifflePMF_def, invBiasedRifflePMF_def, PMF.map_comp]; rfl
/-- Real probability assigned to $\sigma \in \mathfrak{S}_n$ by a single unbiased GSR riffle
shuffle, expressed as $2^{-n}$ times the number of binary words sorting to $\sigma^{-1}$. -/
theorem rifflePMF_apply_toReal (n : ℕ) (σ : Equiv.Perm (Fin n)) : (rifflePMF n σ).toReal =
    ((univ.filter fun w : Fin n → Fin 2 ↦ (Tuple.sort w)⁻¹ = σ).card : ℝ) / 2 ^ n := by
  classical
  rw [rifflePMF_eq_map_wordPMF, pmf_map_toReal_eq_sum_filter]
  simp_rw [wordPMF_unif_finTwo_toReal]; rw [sum_const, nsmul_eq_mul]; ring
private lemma downward_finset_eq_filter_lt {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ S → x ∈ S) :
    S = univ.filter (fun x : Fin n ↦ x.val < S.card) := by
  have hsub : S ⊆ univ.filter (fun x : Fin n ↦ x.val < S.card) := fun x hx ↦ by
    rw [mem_filter]; refine ⟨mem_univ x, ?_⟩
    have hle := card_le_card (show univ.filter (fun z : Fin n ↦ z.val < x.val + 1) ⊆ S from
      fun z hz ↦ hdown (Fin.le_def.mpr (Nat.le_of_lt_succ (mem_filter.mp hz).2)) hx)
    rwa [card_filter_lt_fin (x.val + 1) x.isLt] at hle
  exact eq_of_subset_of_card_le hsub
    (card_filter_lt_fin S.card ((card_le_univ S).trans_eq (Fintype.card_fin n))).le
private def monotoneWordEquiv (n : ℕ) : {w : Fin n → Fin 2 // Monotone w} ≃ Fin (n + 1) where
  toFun w := ⟨(univ.filter fun x : Fin n ↦ w.1 x = 0).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  invFun c := ⟨fun x ↦ if x.val < c.val then 0 else 1, fun x y hxy ↦ by
    dsimp only; split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (Nat.lt_of_le_of_lt (Fin.le_def.mp hxy) hy) hx
    · exact le_rfl⟩
  left_inv w := Subtype.ext <| funext fun x ↦ by
    dsimp only; let S := univ.filter fun z : Fin n ↦ w.1 z = 0
    have hS := downward_finset_eq_filter_lt S fun a b hab hb ↦ by
      rw [mem_filter] at hb ⊢; exact ⟨mem_univ a, le_antisymm (hb.2 ▸ w.2 hab) (Fin.zero_le _)⟩
    have hx0 : w.1 x = 0 ↔ x.val < S.card := by
      simpa only [S, mem_filter, mem_univ, true_and] using Finset.ext_iff.mp hS x
    split_ifs with hlt
    · exact (hx0.mpr hlt).symm
    · have hne : w.1 x ≠ 0 := fun h0 ↦ hlt (hx0.mp h0)
      have hlt2 := (w.1 x).isLt; exact (Fin.ext (by change (w.1 x).val = 1; omega)).symm
  right_inv c := Fin.ext <| by
    dsimp only
    have hfilt : (univ.filter fun x : Fin n ↦ (if x.val < c.val then (0 : Fin 2) else 1) = 0) =
        univ.filter (fun x : Fin n ↦ x.val < c.val) := by ext x; simp
    rw [hfilt, card_filter_lt_fin c.val (Nat.le_of_lt_succ c.isLt)]
/-- Under a single unbiased GSR riffle shuffle on $n$ cards, the identity permutation occurs with
probability $(n + 1) / 2^n$. -/
theorem rifflePMF_one_toReal (n : ℕ) : (rifflePMF n 1).toReal = ((n : ℝ) + 1) / 2 ^ n := by
  classical
  rw [rifflePMF_apply_toReal]
  have hiff (w : Fin n → Fin 2) : (Tuple.sort w)⁻¹ = 1 ↔ Monotone w :=
    inv_eq_one.trans Tuple.sort_eq_refl_iff_monotone
  have hcard : (univ.filter fun w : Fin n → Fin 2 ↦ (Tuple.sort w)⁻¹ = 1).card = n + 1 := by
    simp_rw [hiff]
    rw [← Fintype.card_of_subtype (p := Monotone)
        (univ.filter fun w : Fin n → Fin 2 ↦ Monotone w) (by simp),
      Fintype.card_congr (monotoneWordEquiv n), Fintype.card_fin]
  rw [hcard]; push_cast; rfl
private lemma exists_adj_descent_of_ne_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ ≠ 1) :
    ∃ (m : ℕ) (hm : m + 1 < n), τ ⟨m + 1, hm⟩ < τ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  by_contra! hmono
  have hm : Monotone τ := fun a b hab ↦ by
    obtain ⟨d, hd⟩ : ∃ d, b.val - a.val = d := ⟨_, rfl⟩
    induction d generalizing a with
    | zero => obtain rfl : a = b := Fin.ext (by omega); exact le_rfl
    | succ d ih =>
      have ha1 : a.val + 1 < n := by omega
      let a' : Fin n := ⟨a.val + 1, ha1⟩; have ha' : a'.val = a.val + 1 := rfl
      exact (hmono a.val ha1).trans (ih a' (Fin.le_def.mpr (by omega)) (by omega))
  have h1 := Tuple.unique_monotone (f := (id : Fin n → Fin n)) (σ := τ) (τ := 1) hm monotone_id
  exact hτ (Equiv.ext fun x ↦ congrFun h1 x)
/-- Under a single unbiased GSR riffle shuffle on $n$ cards, every non-identity permutation
$\sigma \ne 1$ has probability either $1 / 2^n$ or $0$. -/
theorem rifflePMF_ne_one_toReal_eq_or {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    (rifflePMF n σ).toReal = 1 / 2 ^ n ∨ (rifflePMF n σ).toReal = 0 := by
  classical
  rw [rifflePMF_apply_toReal]
  let F := univ.filter fun w : Fin n → Fin 2 ↦ (Tuple.sort w)⁻¹ = σ
  have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    have h₁ : Tuple.sort w₁ = σ⁻¹ := inv_eq_iff_eq_inv.mp (mem_filter.mp hw₁).2
    have h₂ : Tuple.sort w₂ = σ⁻¹ := inv_eq_iff_eq_inv.mp (mem_filter.mp hw₂).2
    obtain ⟨m, hm, hdesc⟩ := exists_adj_descent_of_ne_one (inv_ne_one.mpr hσ)
    let r₀ : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩; let r₁ : Fin n := ⟨m + 1, hm⟩
    have hr01 : r₀ < r₁ := Fin.lt_def.mpr (Nat.lt_succ_self m)
    have hpin (w : Fin n → Fin 2) (hw : Tuple.sort w = σ⁻¹) (r : Fin n) :
        w (σ⁻¹ r) = if r ≤ r₀ then 0 else 1 := by
      have hmon := Tuple.monotone_sort w; have hstab := @Tuple.isStable_sort n (Fin 2) _ w
      have hlt01 : w (σ⁻¹ r₀) < w (σ⁻¹ r₁) :=
        lt_of_le_of_ne (by simpa [Function.comp_apply, hw] using hmon hr01.le) fun heq ↦
          not_lt_of_ge (hw ▸ hstab hr01.le (by simpa [Function.comp_apply, hw] using heq)) hdesc
      have hw0 : w (σ⁻¹ r₀) = 0 := Fin.ext <| by
        have h0 := (w (σ⁻¹ r₀)).isLt; have h1 := (w (σ⁻¹ r₁)).isLt
        rw [Fin.lt_def] at hlt01; change (w (σ⁻¹ r₀)).val = 0; omega
      have hw1 : w (σ⁻¹ r₁) = 1 := Fin.ext <| by
        have h0 := (w (σ⁻¹ r₀)).isLt; have h1 := (w (σ⁻¹ r₁)).isLt
        rw [Fin.lt_def] at hlt01; change (w (σ⁻¹ r₁)).val = 1; omega
      split_ifs with hr
      · have hle' : w (σ⁻¹ r) ≤ w (σ⁻¹ r₀) := by simpa [Function.comp_apply, hw] using hmon hr
        exact le_antisymm (hw0 ▸ hle') (Fin.zero_le _)
      · have hr1 : r₁ ≤ r := by
          rw [Fin.le_def] at hr ⊢; change ¬ r.val ≤ m at hr; change m + 1 ≤ r.val; omega
        have hge' : w (σ⁻¹ r₁) ≤ w (σ⁻¹ r) := by simpa [Function.comp_apply, hw] using hmon hr1
        rw [hw1] at hge'; have h2 := (w (σ⁻¹ r)).isLt
        exact Fin.ext (by rw [Fin.le_def] at hge'; change (w (σ⁻¹ r)).val = 1; omega)
    exact funext fun c ↦ by simpa using (hpin w₁ h₁ (σ c)).trans (hpin w₂ h₂ (σ c)).symm
  rcases (show F.card = 0 ∨ F.card = 1 by omega) with h0 | h1
  · right; simp [F, h0]
  · left; simp [F, h1]

/-! ### 2. Single-riffle and $k$-riffle transition matrices -/

/-- Closed-form probability $a(i, j, n)$ that position $i$ holds card $j$ after one unbiased GSR
riffle shuffle of an ordered $n$-card deck. -/
noncomputable def oneRiffleProb (n : ℕ) (i j : Fin n) : ℝ :=
  (1 / 2 ^ (i.val + 1)) * (i.val.choose j.val : ℝ) +
    if i ≤ j then (1 / 2 ^ (n - i.val)) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ) else 0
lemma oneRiffleProb_def (n : ℕ) (i j : Fin n) : oneRiffleProb n i j =
    (1 / 2 ^ (i.val + 1)) * (i.val.choose j.val : ℝ) +
      if i ≤ j then (1 / 2 ^ (n - i.val)) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ)
      else 0 := rfl
/-- Single-riffle transition matrix $P^{(1)}$ on `Fin n` with entries `oneRiffleProb n i j`. -/
noncomputable def riffleProbMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (oneRiffleProb n)
lemma riffleProbMatrix_def (n : ℕ) : riffleProbMatrix n = Matrix.of (oneRiffleProb n) := rfl
@[simp, grind =] lemma riffleProbMatrix_apply (n : ℕ) (i j : Fin n) :
    riffleProbMatrix n i j = oneRiffleProb n i j := rfl
private lemma tuple_sort_eq_iff_card {n : ℕ} (w : Fin n → Fin 2) (i j : Fin n) :
    Tuple.sort w j = i ↔
      (univ.filter fun x : Fin n ↦ w x < w i ∨ (w x = w i ∧ x < i)).card = j.val := by
  let τ := Tuple.sort w
  have hiff (r : Fin n) : r < τ⁻¹ i ↔ w (τ r) < w i ∨ (w (τ r) = w i ∧ τ r < i) := by
    refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
    · have hne : τ r ≠ i := fun heq ↦ hr.ne (by simpa [τ] using congrArg (⇑τ⁻¹) heq)
      rcases (show w (τ r) ≤ w i by
          simpa [τ, Function.comp_apply] using Tuple.monotone_sort w hr.le).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, lt_of_le_of_ne ?_ hne⟩
        simpa [τ] using @Tuple.isStable_sort n (Fin 2) _ w r (τ⁻¹ i) hr.le
          (by simpa [τ, Function.comp_apply] using heq)
    · by_contra! hge
      have hle : w i ≤ w (τ r) := by simpa [τ, Function.comp_apply] using Tuple.monotone_sort w hge
      rcases h with hlt | ⟨heq, hlt⟩
      · exact not_lt_of_ge hle hlt
      · exact not_lt_of_ge (by
          simpa [τ] using @Tuple.isStable_sort n (Fin 2) _ w (τ⁻¹ i) r hge
            (by simpa [τ, Function.comp_apply] using heq.symm)) hlt
  have hcard : (univ.filter fun x : Fin n ↦ w x < w i ∨ (w x = w i ∧ x < i)).card =
      (univ.filter fun r : Fin n ↦ r.val < (τ⁻¹ i).val).card :=
    Finset.card_bij (fun x _ ↦ τ⁻¹ x)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,
        Fin.lt_def.mp ((hiff (τ⁻¹ x)).mpr (by simpa using (mem_filter.mp hx).2))⟩)
      (fun a _ b _ h ↦ τ⁻¹.injective h)
      fun r hr ↦ ⟨τ r, mem_filter.mpr ⟨mem_univ _,
        (hiff r).mp (Fin.lt_def.mpr (mem_filter.mp hr).2)⟩, τ.symm_apply_apply r⟩
  rw [hcard, card_filter_lt_fin (τ⁻¹ i).val (τ⁻¹ i).isLt.le]
  exact ⟨fun h ↦ by rw [← h]; simp [τ],
    fun h ↦ by simpa [τ] using congrArg (⇑τ) (Fin.ext h : τ⁻¹ i = j).symm⟩
private lemma card_words_fixed_and_zeros_on {n : ℕ} (i : Fin n) (b : Fin 2) (S : Finset (Fin n))
    (hiS : i ∉ S) (m : ℕ) :
    (univ.filter fun w : Fin n → Fin 2 ↦ w i = b ∧ (S.filter fun x ↦ w x = 0).card = m).card =
      S.card.choose m * 2 ^ (n - 1 - S.card) := by
  let T : Finset (Fin n) := (univ.erase i) \ S
  have hsub : S ⊆ univ.erase i := fun x hx ↦ mem_erase.mpr ⟨fun hxi ↦ hiS (hxi ▸ hx), mem_univ x⟩
  have hTcard : T.card = n - 1 - S.card := by
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  let wOf (A : {A : Finset (Fin n) // A ∈ S.powersetCard m}) (u : {x : Fin n // x ∈ T} → Fin 2)
      (x : Fin n) : Fin 2 :=
    if hxi : x = i then b else if hxS : x ∈ S then (if x ∈ A.1 then 0 else 1)
    else u ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxi, mem_univ x⟩, hxS⟩⟩
  have hA (A : {A : Finset (Fin n) // A ∈ S.powersetCard m}) (u : {x : Fin n // x ∈ T} → Fin 2) :
      (S.filter fun x ↦ wOf A u x = 0) = A.1 := by
    ext x; simp only [mem_filter, wOf]
    refine ⟨fun ⟨hxS, h0⟩ ↦ ?_, fun hxA ↦ ?_⟩
    · have hxi : x ≠ i := fun h ↦ hiS (h ▸ hxS)
      simpa only [hxi, ↓reduceDIte, hxS, ite_eq_left_iff, one_ne_zero, imp_false, not_not] using h0
    · have hxS : x ∈ S := (mem_powersetCard.mp A.2).1 hxA
      simp [hxS, show x ≠ i from fun h ↦ hiS (h ▸ hxS), hxA]
  let e : {w : Fin n → Fin 2 // w i = b ∧ (S.filter fun x ↦ w x = 0).card = m} ≃
      {A : Finset (Fin n) // A ∈ S.powersetCard m} × ({x : Fin n // x ∈ T} → Fin 2) :=
    { toFun := fun w ↦ (⟨S.filter fun x ↦ w.1 x = 0,
        mem_powersetCard.mpr ⟨filter_subset _ _, w.2.2⟩⟩, fun x ↦ w.1 x.1)
      invFun := fun ⟨A, u⟩ ↦ ⟨wOf A u, by simp [wOf], by rw [hA A u, (mem_powersetCard.mp A.2).2]⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun x ↦ by
        dsimp only [wOf]; split_ifs with hxi hxS hxA
        · exact hxi ▸ w.2.1.symm
        · exact (mem_filter.mp hxA).2.symm
        · have hne : w.1 x ≠ 0 := fun h0 ↦ hxA (mem_filter.mpr ⟨hxS, h0⟩)
          have hlt := (w.1 x).isLt; exact Fin.ext (by change 1 = (w.1 x).val; omega)
        · rfl
      right_inv := fun ⟨A, u⟩ ↦ Prod.ext (Subtype.ext (hA A u)) <| funext fun ⟨x, hxT⟩ ↦ by
        have hxi : x ≠ i := (mem_erase.mp (mem_sdiff.mp hxT).1).1
        have hxS : x ∉ S := (mem_sdiff.mp hxT).2
        simp [wOf, hxi, hxS] }
  rw [← Fintype.card_of_subtype
      (p := fun w : Fin n → Fin 2 ↦ w i = b ∧ (S.filter fun x ↦ w x = 0).card = m)
      (univ.filter fun w : Fin n → Fin 2 ↦ w i = b ∧ (S.filter fun x ↦ w x = 0).card = m)
      (by simp),
    Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hTcard]
/-- Marginal probability that card $j$ occupies position $i$ after one unbiased GSR riffle shuffle
equals `oneRiffleProb n i j`. -/
theorem cardAtPos_rifflePMF_toReal (n : ℕ) (i j : Fin n) :
    ((rifflePMF n).map (fun σ ↦ σ i) j).toReal = oneRiffleProb n i j := by
  classical
  rw [rifflePMF_eq_map_wordPMF, PMF.map_comp, pmf_map_toReal_eq_sum_filter]
  have hinv (w : Fin n → Fin 2) : (Tuple.sort w)⁻¹ i = j ↔ Tuple.sort w j = i :=
    ⟨fun h ↦ by simpa using congrArg (⇑(Tuple.sort w)) h.symm,
     fun h ↦ by simpa using congrArg (⇑(Tuple.sort w)⁻¹) h.symm⟩
  simp_rw [Function.comp_apply, hinv, wordPMF_unif_finTwo_toReal, sum_const, nsmul_eq_mul]
  let S₀ : Finset (Fin n) := univ.filter (fun x : Fin n ↦ x.val < i.val)
  let S₁ : Finset (Fin n) := univ.filter (fun x : Fin n ↦ i < x)
  have hS0_card : S₀.card = i.val := card_filter_lt_fin i.val i.isLt.le
  have hS1_eq : S₁ = (univ.erase i) \ S₀ := by
    ext x; simp only [S₀, S₁, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase, ← Fin.lt_def]
    exact ⟨fun h ↦ ⟨⟨ne_of_gt h, trivial⟩, not_lt_of_gt h⟩,
      fun ⟨⟨hne, _⟩, hnl⟩ ↦ lt_of_le_of_ne (not_lt.mp hnl) (Ne.symm hne)⟩
  have hS1_card : S₁.card = n - 1 - i.val := by
    have hsub0 : S₀ ⊆ univ.erase i := fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ (h ▸ (mem_filter.mp hx).2).false, mem_univ x⟩
    rw [hS1_eq, card_sdiff_of_subset hsub0, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, hS0_card]
  let W := univ.filter fun w : Fin n → Fin 2 ↦ Tuple.sort w j = i
  let W₀ := univ.filter fun w : Fin n → Fin 2 ↦ w i = 0 ∧ Tuple.sort w j = i
  let W₁ := univ.filter fun w : Fin n → Fin 2 ↦ w i = 1 ∧ Tuple.sort w j = i
  have hdisj : Disjoint W₀ W₁ := disjoint_filter.mpr fun w _ h0 h1 ↦ by
    have h01 := h0.1.symm.trans h1.1; revert h01; decide
  have hunion : W = W₀ ∪ W₁ := by
    ext w; simp only [W, W₀, W₁, mem_filter, mem_univ, true_and, mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    by_cases h0 : w i = 0
    · exact Or.inl ⟨h0, h⟩
    · have hw := (w i).isLt; have hne : (w i).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      exact Or.inr ⟨Fin.ext (by change (w i).val = 1; omega), h⟩
  have hcard0 : W₀.card = i.val.choose j.val * 2 ^ (n - 1 - i.val) := by
    have hW0 : W₀ = univ.filter (fun w : Fin n → Fin 2 ↦
        w i = 0 ∧ (S₀.filter fun x ↦ w x = 0).card = j.val) := by
      ext w; simp only [W₀, mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro hw0; rw [tuple_sort_eq_iff_card]
      have heq_s : (univ.filter fun x : Fin n ↦ w x < w i ∨ w x = w i ∧ x < i) =
          S₀.filter (fun x ↦ w x = 0) := by ext x; simp [S₀, hw0, and_comm]
      rw [heq_s]
    rw [hW0, card_words_fixed_and_zeros_on i 0 S₀ (by simp [S₀]), hS0_card]
  have hcard1 : W₁.card =
      if i ≤ j then 2 ^ i.val * (n - 1 - i.val).choose (j.val - i.val) else 0 := by
    have hcnt1 (w : Fin n → Fin 2) (hw1 : w i = 1) :
        (univ.filter fun x : Fin n ↦ w x < w i ∨ (w x = w i ∧ x < i)).card =
          i.val + (S₁.filter fun x ↦ w x = 0).card := by
      have hd : Disjoint S₀ (S₁.filter fun x ↦ w x = 0) := disjoint_iff_ne.mpr fun a ha b hb h ↦ by
        subst h; exact not_lt_of_gt (Fin.lt_def.mpr (mem_filter.mp ha).2)
          (mem_filter.mp (mem_filter.mp hb).1).2
      have hu : (univ.filter fun x : Fin n ↦ w x < w i ∨ (w x = w i ∧ x < i)) =
          S₀ ∪ S₁.filter (fun x ↦ w x = 0) := by
        ext x; rw [hw1]
        simp only [S₀, S₁, mem_filter, mem_univ, true_and, mem_union, ← Fin.lt_def]
        rcases lt_trichotomy x i with hlt | rfl | hgt
        · simp only [hlt, and_true, true_or, iff_true]
          by_cases hx0 : w x = 0
          · left; rw [hx0]; decide
          · right; have hwx := (w x).isLt; have hne : (w x).val ≠ 0 := fun hv ↦ hx0 (Fin.ext hv)
            exact Fin.ext (by change (w x).val = 1; omega)
        · simp [hw1]
        · simp only [not_lt_of_gt hgt, and_false, or_false, false_or, hgt, true_and]
          exact ⟨fun h ↦ Fin.ext (by
              have hwx := (w x).isLt; rw [Fin.lt_def] at h; change (w x).val = 0; omega),
            fun h ↦ by rw [h]; decide⟩
      rw [hu, card_union_of_disjoint hd, hS0_card]
    split_ifs with hij
    · have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
      have hW1 : W₁ = univ.filter (fun w : Fin n → Fin 2 ↦
          w i = 1 ∧ (S₁.filter fun x ↦ w x = 0).card = j.val - i.val) := by
        ext w; simp only [W₁, mem_filter, mem_univ, true_and, and_congr_right_iff]
        intro hw1; rw [tuple_sort_eq_iff_card, hcnt1 w hw1]; omega
      have hi_lt : i.val < n := i.isLt
      rw [hW1, card_words_fixed_and_zeros_on i 1 S₁ (by simp [S₁]), hS1_card,
        show n - 1 - (n - 1 - i.val) = i.val by omega, mul_comm]
    · rw [card_eq_zero, filter_eq_empty_iff]; intro w _ ⟨hw1, hsort⟩
      have hcnt := (tuple_sort_eq_iff_card w i j).mp hsort
      rw [hcnt1 w hw1] at hcnt
      have hlt : j.val < i.val := not_le.mp (mt Fin.le_def.mpr hij); omega
  change (W.card : ℝ) * (1 / 2 ^ n) = oneRiffleProb n i j
  rw [hunion, card_union_of_disjoint hdisj, hcard0, hcard1, oneRiffleProb_def]
  have hi_lt : i.val < n := i.isLt
  have hpow0 : (2 : ℝ) ^ (n - 1 - i.val) * (1 / 2 ^ n) = 1 / 2 ^ (i.val + 1) := by
    rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (n - 1 - i.val) by
      rw [← pow_add]; congr 1; omega]; field_simp
  have hpow1 : (2 : ℝ) ^ i.val * (1 / 2 ^ n) = 1 / 2 ^ (n - i.val) := by
    rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ i.val * (2 : ℝ) ^ (n - i.val) by
      rw [← pow_add]; congr 1; omega]; field_simp
  split_ifs with hij <;> push_cast
  · linarith [congrArg ((i.val.choose j.val : ℝ) * ·) hpow0,
      congrArg (((n - 1 - i.val).choose (j.val - i.val) : ℝ) * ·) hpow1]
  · linarith [congrArg ((i.val.choose j.val : ℝ) * ·) hpow0]
/-- Filter-sum form of the 1-riffle position-to-card transition probability. -/
theorem sum_filter_rifflePMF_eq_oneRiffleProb (n : ℕ) (i j : Fin n) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), (rifflePMF n σ).toReal) =
      oneRiffleProb n i j := by
  rw [← pmf_map_toReal_eq_sum_filter, cardAtPos_rifflePMF_toReal]
/-- Concrete $n = 4$ frequency matrix $M = 16 P^{(1)}$ (`card2.tex`, lines 273–278). -/
theorem sixteen_smul_riffleProbMatrix_four : (16 : ℝ) • riffleProbMatrix 4 =
    Matrix.of ![![9, 3, 3, 1], ![4, 6, 4, 2], ![2, 4, 6, 4], ![1, 3, 3, 9]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [riffleProbMatrix_apply, oneRiffleProb_def, Nat.choose] <;> norm_num
/-- Nonnegativity of 1-riffle transition probabilities. -/
theorem oneRiffleProb_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ oneRiffleProb n i j := by
  rw [← cardAtPos_rifflePMF_toReal]; exact ENNReal.toReal_nonneg
/-- Row-sum normalization $\sum_{j=1}^n a(i, j, n) = 1$ of $P^{(1)}$. -/
theorem sum_oneRiffleProb_right (n : ℕ) (i : Fin n) : ∑ j : Fin n, oneRiffleProb n i j = 1 := by
  simp_rw [← cardAtPos_rifflePMF_toReal]; exact pmf_sum_toReal_eq_one _
/-- Column-sum normalization $\sum_{i=1}^n a(i, j, n) = 1$ of $P^{(1)}$ (double stochasticity). -/
theorem sum_oneRiffleProb_left (n : ℕ) (j : Fin n) : ∑ i : Fin n, oneRiffleProb n i j = 1 := by
  simp_rw [← sum_filter_rifflePMF_eq_oneRiffleProb, sum_filter]; rw [sum_comm]
  have hinner (σ : Equiv.Perm (Fin n)) :
      (∑ i : Fin n, if σ i = j then (rifflePMF n σ).toReal else 0) = (rifflePMF n σ).toReal := by
    have heq (i : Fin n) : (σ i = j) ↔ (i = σ⁻¹ j) :=
      ⟨fun h ↦ by simpa using congrArg (⇑σ⁻¹) h, fun h ↦ by subst h; simp⟩
    simp_rw [heq, sum_ite_eq', mem_univ, ite_true]
  simp_rw [hinner]; exact pmf_sum_toReal_eq_one (rifflePMF n)
private lemma choose_rev_lower {n : ℕ} (i j : Fin n) :
    (Fin.rev i).val.choose (Fin.rev j).val =
      if i ≤ j then (n - 1 - i.val).choose (j.val - i.val) else 0 := by
  rw [Fin.val_rev, Fin.val_rev]
  have hi : i.val < n := i.isLt; have hj : j.val < n := j.isLt
  rw [show n - (i.val + 1) = n - 1 - i.val by omega,
    show n - (j.val + 1) = n - 1 - j.val by omega]
  split_ifs with hij
  · have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
    rw [show n - 1 - j.val = (n - 1 - i.val) - (j.val - i.val) by omega,
      Nat.choose_symm (by omega)]
  · have hlt : j.val < i.val := not_le.mp (mt Fin.le_def.mpr hij)
    exact Nat.choose_eq_zero_of_lt (by omega)
/-- Centrosymmetry $a(n + 1 - i, n + 1 - j, n) = a(i, j, n)$ of $P^{(1)}$. -/
theorem oneRiffleProb_rev (n : ℕ) (i j : Fin n) :
    oneRiffleProb n (Fin.rev i) (Fin.rev j) = oneRiffleProb n i j := by
  have h1 := choose_rev_lower i j; have h2 := choose_rev_lower (Fin.rev i) (Fin.rev j)
  rw [Fin.rev_rev, Fin.rev_rev] at h2; rw [oneRiffleProb_def, h1]
  have hi : i.val < n := i.isLt
  have hrev_i : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  rw [show (Fin.rev i).val + 1 = n - i.val by omega, show n - (Fin.rev i).val = i.val + 1 by omega]
  simp_rw [Fin.rev_le_rev]
  have hterm2 : (if j ≤ i then (1 / 2 ^ (i.val + 1) : ℝ) *
      ((n - 1 - (Fin.rev i).val).choose ((Fin.rev j).val - (Fin.rev i).val) : ℝ) else 0) =
      (1 / 2 ^ (i.val + 1)) * (i.val.choose j.val : ℝ) := by
    rw [h2]; simp_rw [Fin.rev_le_rev]; split_ifs <;> simp
  rw [hterm2, oneRiffleProb_def, add_comm]; congr 1; split_ifs <;> simp
/-- Marginal probability that card $j$ occupies position $i$ after $k$ unbiased GSR riffle shuffles
equals the $(i, j)$ entry of $(P^{(1)})^k$. -/
theorem cardAtPos_iteratedRifflePMF_toReal (k n : ℕ) (i j : Fin n) :
    ((iteratedRifflePMF k n).map (fun σ ↦ σ i) j).toReal = (riffleProbMatrix n ^ k) i j := by
  induction k generalizing i with
  | zero =>
    rw [iteratedRifflePMF_zero, PMF.pure_map, pow_zero, Matrix.one_apply, PMF.pure_apply]
    by_cases h : j = i <;> simp [h, eq_comm]
  | succ k ih =>
    have hmap : (iteratedRifflePMF (k + 1) n).map (fun σ ↦ σ i) =
        ((rifflePMF n).map (fun σ₂ ↦ σ₂ i)).bind fun s ↦
          (iteratedRifflePMF k n).map (fun σ₁ ↦ σ₁ s) := by
      rw [iteratedRifflePMF_add k 1 n, iteratedRifflePMF_one, PMF.map_bind, PMF.bind_map]
      simp_rw [PMF.map_comp]
      exact PMF.bind_comm (iteratedRifflePMF k n) (rifflePMF n) fun σ₁ σ₂ ↦ PMF.pure (σ₁ (σ₂ i))
    rw [hmap, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ j)]
    simp_rw [ENNReal.toReal_mul, cardAtPos_rifflePMF_toReal, ih]
    rw [pow_succ', Matrix.mul_apply]; rfl
/-- Filter-sum form of the $k$-riffle position-to-card transition probability. -/
theorem sum_filter_iteratedRifflePMF_eq_pow (k n : ℕ) (i j : Fin n) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
      (iteratedRifflePMF k n σ).toReal) = (riffleProbMatrix n ^ k) i j := by
  rw [← pmf_map_toReal_eq_sum_filter, cardAtPos_iteratedRifflePMF_toReal]
private lemma list_ofFn_succ_matrix_prod_apply {m n : ℕ}
    (Ms : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (List.ofFn Ms).prod i j = ∑ s : Fin m → Fin n, ∏ r : Fin (m + 1),
      Ms r (if hr0 : 0 < r.val then s ⟨r.val - 1, Nat.sub_lt_right_of_lt_add hr0 r.isLt⟩ else i)
        (if hrm : r.val < m then s ⟨r.val, hrm⟩ else j) := by
  induction m generalizing i with
  | zero =>
    have hprod : (List.ofFn Ms).prod = Ms 0 := by
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [hprod, Fintype.sum_unique, Fin.prod_univ_one]; rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_congr rfl fun s₀ _ ↦ by rw [ih]]
    simp_rw [mul_sum]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin n), Fintype.sum_prod_type]
    refine sum_congr rfl fun s₀ _ ↦ sum_congr rfl fun tail _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ, Fin.consEquiv_apply]
    have hc0 : Fin.cons (α := fun _ : Fin (m + 1) ↦ Fin n) s₀ tail ⟨0, Nat.zero_lt_succ m⟩ = s₀ :=
      rfl
    rw [hc0]; congr 1; refine prod_congr rfl fun r _ ↦ ?_
    simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    have hleft : Fin.cons (α := fun _ : Fin (m + 1) ↦ Fin n) s₀ tail ⟨r.val, r.isLt⟩ =
        if hr0 : 0 < r.val then tail ⟨r.val - 1, Nat.sub_lt_right_of_lt_add hr0 r.isLt⟩
        else s₀ := by rcases r with ⟨_ | r', hr'⟩ <;> rfl
    have hright : (if hrm : r.val + 1 < m + 1 then
        Fin.cons (α := fun _ : Fin (m + 1) ↦ Fin n) s₀ tail ⟨r.val + 1, hrm⟩ else j) =
        (if hrm : r.val < m then tail ⟨r.val, hrm⟩ else j) := by
      by_cases hrm : r.val < m
      · simp only [hrm, Nat.succ_lt_succ hrm, ↓reduceDIte]; rfl
      · simp [hrm, show ¬ (r.val + 1 < m + 1) from fun h ↦ hrm (Nat.lt_of_succ_lt_succ h)]
    rw [hleft, hright]
/-- Explicit $(k - 1)$-tuple sum expansion of $(P^{(1)})^k_{i, j}$ for $k \ge 1$. -/
theorem riffleProbMatrix_pow_apply_eq_sum_tuples {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (i j : Fin n) :
    (riffleProbMatrix n ^ k) i j = ∑ s : Fin (k - 1) → Fin n, ∏ r : Fin k,
      oneRiffleProb n
        (if hr0 : 0 < r.val then s ⟨r.val - 1,
          Nat.sub_lt_right_of_lt_add hr0 (r.isLt.trans_eq (Nat.sub_add_cancel hk).symm)⟩ else i)
        (if hrm : r.val < k - 1 then s ⟨r.val, hrm⟩ else j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hpow : riffleProbMatrix n ^ (m + 1) =
      (List.ofFn fun _ : Fin (m + 1) ↦ riffleProbMatrix n).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hpow, list_ofFn_succ_matrix_prod_apply]; rfl
/-- Nonnegativity of $k$-riffle transition probabilities. -/
theorem riffleProbMatrix_pow_nonneg (k n : ℕ) (i j : Fin n) : 0 ≤ (riffleProbMatrix n ^ k) i j := by
  rw [← cardAtPos_iteratedRifflePMF_toReal]; exact ENNReal.toReal_nonneg
/-- Row-sum normalization $\sum_{j=1}^n a^{(k)}_{i, j} = 1$ of $(P^{(1)})^k$. -/
theorem sum_riffleProbMatrix_pow_right (k n : ℕ) (i : Fin n) :
    ∑ j : Fin n, (riffleProbMatrix n ^ k) i j = 1 := by
  simp_rw [← cardAtPos_iteratedRifflePMF_toReal]; exact pmf_sum_toReal_eq_one _
/-- Column-sum normalization $\sum_{i=1}^n a^{(k)}_{i, j} = 1$ of $(P^{(1)})^k$ (double
stochasticity). -/
theorem sum_riffleProbMatrix_pow_left (k n : ℕ) (j : Fin n) :
    ∑ i : Fin n, (riffleProbMatrix n ^ k) i j = 1 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ', Matrix.mul_apply]; rw [sum_comm]
    simp_rw [← sum_mul, riffleProbMatrix_apply, sum_oneRiffleProb_left, one_mul]; exact ih j
/-- Centrosymmetry $(P^{(1)})^k_{n + 1 - i, n + 1 - j} = (P^{(1)})^k_{i, j}$ for all $k \ge 0$. -/
theorem riffleProbMatrix_pow_rev (k n : ℕ) (i j : Fin n) :
    (riffleProbMatrix n ^ k) (Fin.rev i) (Fin.rev j) = (riffleProbMatrix n ^ k) i j := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.rev_inj]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun s _ ↦ by
      simp only [Fin.revPerm_apply, ih, riffleProbMatrix_apply, oneRiffleProb_rev]

/-! ### 3. No-feedback card guessing strategies and row-maximum optimality -/

/-- Deterministic no-feedback guessing strategy on an $n$-card deck (`Fin n → Fin n`). -/
abbrev NoFeedbackStrategy (n : ℕ) : Type := Fin n → Fin n
/-- Randomized no-feedback guessing strategy on an $n$-card deck (`Fin n → PMF (Fin n)`). -/
abbrev RandNoFeedbackStrategy (n : ℕ) : Type := Fin n → PMF (Fin n)
/-- Number of positions guessed correctly by deterministic strategy `g` on shuffled deck `σ`. -/
def noFeedbackCorrectCount {n : ℕ} (g : NoFeedbackStrategy n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n ↦ σ i = g i).card
lemma noFeedbackCorrectCount_def {n : ℕ} (g : NoFeedbackStrategy n) (σ : Equiv.Perm (Fin n)) :
    noFeedbackCorrectCount g σ = (univ.filter fun i : Fin n ↦ σ i = g i).card := rfl
/-- Expected number of correct guesses $E[X^{\mathcal{G}}]$ for deterministic strategy `g` after `k`
riffle shuffles. -/
noncomputable def noFeedbackExpectedCorrect (k n : ℕ) (g : NoFeedbackStrategy n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (iteratedRifflePMF k n σ).toReal * (noFeedbackCorrectCount g σ : ℝ)
lemma noFeedbackExpectedCorrect_def (k n : ℕ) (g : NoFeedbackStrategy n) :
    noFeedbackExpectedCorrect k n g = ∑ σ : Equiv.Perm (Fin n),
      (iteratedRifflePMF k n σ).toReal * (noFeedbackCorrectCount g σ : ℝ) := rfl
/-- Expected number of correct guesses for randomized strategy `G` after `k` riffle shuffles. -/
noncomputable def randNoFeedbackExpectedCorrect (k n : ℕ) (G : RandNoFeedbackStrategy n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (G i j).toReal * (riffleProbMatrix n ^ k) i j
lemma randNoFeedbackExpectedCorrect_def (k n : ℕ) (G : RandNoFeedbackStrategy n) :
    randNoFeedbackExpectedCorrect k n G =
      ∑ i : Fin n, ∑ j : Fin n, (G i j).toReal * (riffleProbMatrix n ^ k) i j := rfl
/-- Optimal expected number of correct guesses $\sum_{i=1}^n \max_j a^{(k)}_{i, j}$. -/
noncomputable def optimalNoFeedbackExpected (k n : ℕ) : ℝ :=
  ∑ i : Fin n, (univ : Finset (Fin n)).sup' ⟨i, mem_univ i⟩ (fun j ↦ (riffleProbMatrix n ^ k) i j)
lemma optimalNoFeedbackExpected_def (k n : ℕ) : optimalNoFeedbackExpected k n =
    ∑ i : Fin n, (univ : Finset (Fin n)).sup' ⟨i, mem_univ i⟩
      (fun j ↦ (riffleProbMatrix n ^ k) i j) := rfl
/-- Predicate that strategy `g` selects a row-wise maximum of $(P^{(1)})^k$ at every position. -/
def IsRowMaxStrategy (k n : ℕ) (g : NoFeedbackStrategy n) : Prop :=
  ∀ i j : Fin n, (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i (g i)
lemma isRowMaxStrategy_iff {k n : ℕ} {g : NoFeedbackStrategy n} : IsRowMaxStrategy k n g ↔
    ∀ i j : Fin n, (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i (g i) := Iff.rfl
/-- Predicate that deterministic no-feedback strategy `g` maximizes expected correct guesses. -/
def IsOptimalNoFeedbackStrategy (k n : ℕ) (g : NoFeedbackStrategy n) : Prop :=
  ∀ g' : NoFeedbackStrategy n, noFeedbackExpectedCorrect k n g' ≤ noFeedbackExpectedCorrect k n g
lemma isOptimalNoFeedbackStrategy_iff {k n : ℕ} {g : NoFeedbackStrategy n} :
    IsOptimalNoFeedbackStrategy k n g ↔ ∀ g' : NoFeedbackStrategy n,
      noFeedbackExpectedCorrect k n g' ≤ noFeedbackExpectedCorrect k n g := Iff.rfl
/-- Linearity-of-expectation formula $E[X^{\mathcal{G}}] = \sum_{i=1}^n a^{(k)}_{i, g(i)}$
(`card2.tex`, line 336). -/
theorem noFeedbackExpectedCorrect_eq_sum (k n : ℕ) (g : NoFeedbackStrategy n) :
    noFeedbackExpectedCorrect k n g = ∑ i : Fin n, (riffleProbMatrix n ^ k) i (g i) := by
  rw [noFeedbackExpectedCorrect_def]
  have hcnt (σ : Equiv.Perm (Fin n)) :
      (noFeedbackCorrectCount g σ : ℝ) = ∑ i : Fin n, if σ i = g i then (1 : ℝ) else 0 := by
    rw [noFeedbackCorrectCount_def, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ by by_cases h : σ i = g i <;> simp [h]
  simp_rw [hcnt, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter_iteratedRifflePMF_eq_pow, sum_filter]
  exact sum_congr rfl fun σ _ ↦ by by_cases h : σ i = g i <;> simp [h]
@[simp] theorem randNoFeedbackExpectedCorrect_pure (k n : ℕ) (g : NoFeedbackStrategy n) :
    randNoFeedbackExpectedCorrect k n (fun i ↦ PMF.pure (g i)) =
      noFeedbackExpectedCorrect k n g := by
  rw [randNoFeedbackExpectedCorrect_def, noFeedbackExpectedCorrect_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_; rw [sum_eq_single (g i)]
  · simp [PMF.pure_apply]
  · intro j _ hne; simp [PMF.pure_apply, hne]
  · intro h; exact absurd (mem_univ (g i)) h
/-- Every deterministic no-feedback strategy achieves at most `optimalNoFeedbackExpected k n`. -/
theorem noFeedbackExpectedCorrect_le_optimal (k n : ℕ) (g : NoFeedbackStrategy n) :
    noFeedbackExpectedCorrect k n g ≤ optimalNoFeedbackExpected k n := by
  rw [noFeedbackExpectedCorrect_eq_sum, optimalNoFeedbackExpected_def]
  exact sum_le_sum fun i _ ↦ le_sup' (fun j ↦ (riffleProbMatrix n ^ k) i j) (mem_univ (g i))
/-- Every randomized no-feedback strategy achieves at most `optimalNoFeedbackExpected k n`. -/
theorem randNoFeedbackExpectedCorrect_le_optimal (k n : ℕ) (G : RandNoFeedbackStrategy n) :
    randNoFeedbackExpectedCorrect k n G ≤ optimalNoFeedbackExpected k n := by
  rw [randNoFeedbackExpectedCorrect_def, optimalNoFeedbackExpected_def]
  refine sum_le_sum fun i _ ↦ ?_
  let m := (univ : Finset (Fin n)).sup' ⟨i, mem_univ i⟩ (fun j ↦ (riffleProbMatrix n ^ k) i j)
  calc
    ∑ j : Fin n, (G i j).toReal * (riffleProbMatrix n ^ k) i j
      ≤ ∑ j : Fin n, (G i j).toReal * m := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (le_sup' (fun j' ↦ (riffleProbMatrix n ^ k) i j') (mem_univ j)) ENNReal.toReal_nonneg
    _ = (∑ j : Fin n, (G i j).toReal) * m := (sum_mul _ _ _).symm
    _ = m := by rw [pmf_sum_toReal_eq_one (G i), one_mul]
/-- Existence of a deterministic row-maximum strategy for every $(k, n)$. -/
theorem exists_isRowMaxStrategy (k n : ℕ) : ∃ g : NoFeedbackStrategy n, IsRowMaxStrategy k n g := by
  have hex (i : Fin n) : ∃ j ∈ (univ : Finset (Fin n)),
      (univ : Finset (Fin n)).sup' ⟨i, mem_univ i⟩ (fun j' ↦ (riffleProbMatrix n ^ k) i j') =
        (riffleProbMatrix n ^ k) i j :=
    exists_mem_eq_sup' ⟨i, mem_univ i⟩ (fun j' ↦ (riffleProbMatrix n ^ k) i j')
  refine ⟨fun i ↦ Classical.choose (hex i), fun i j ↦ ?_⟩
  rw [← (Classical.choose_spec (hex i)).2]
  exact le_sup' (fun j' ↦ (riffleProbMatrix n ^ k) i j') (mem_univ j)
/-- Any row-maximum strategy achieves `optimalNoFeedbackExpected k n`. -/
theorem IsRowMaxStrategy.noFeedbackExpectedCorrect_eq {k n : ℕ} {g : NoFeedbackStrategy n}
    (hg : IsRowMaxStrategy k n g) :
    noFeedbackExpectedCorrect k n g = optimalNoFeedbackExpected k n := by
  rw [noFeedbackExpectedCorrect_eq_sum, optimalNoFeedbackExpected_def]
  exact sum_congr rfl fun i _ ↦ le_antisymm
    (le_sup' (fun j ↦ (riffleProbMatrix n ^ k) i j) (mem_univ (g i)))
    (sup'_le _ _ fun j _ ↦ hg i j)
/-- A deterministic no-feedback strategy is optimal iff it selects a row maximum at every `i`. -/
theorem isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy (k n : ℕ) (g : NoFeedbackStrategy n) :
    IsOptimalNoFeedbackStrategy k n g ↔ IsRowMaxStrategy k n g := by
  refine ⟨fun hopt i j ↦ ?_, fun hg g' ↦ hg.noFeedbackExpectedCorrect_eq ▸
    noFeedbackExpectedCorrect_le_optimal k n g'⟩
  classical
  let g' : NoFeedbackStrategy n := Function.update g i j
  have hle := hopt g'
  rw [noFeedbackExpectedCorrect_eq_sum, noFeedbackExpectedCorrect_eq_sum,
    ← add_sum_erase univ (fun r ↦ (riffleProbMatrix n ^ k) r (g' r)) (mem_univ i),
    ← add_sum_erase univ (fun r ↦ (riffleProbMatrix n ^ k) r (g r)) (mem_univ i)] at hle
  have herase : (∑ r ∈ univ.erase i, (riffleProbMatrix n ^ k) r (g' r)) =
      ∑ r ∈ univ.erase i, (riffleProbMatrix n ^ k) r (g r) :=
    sum_congr rfl fun r hr ↦ by simp [g', Function.update_of_ne (ne_of_mem_erase hr)]
  simp only [g', Function.update_self] at hle; linarith

/-! ### 4. Mixture decomposition, bisection tree words, and generating functions -/

/-- Entry $b^{(1)}_{i, j}$ (`b = false`) and $b^{(2)}_{i, j}$ (`b = true`) decomposing
`oneRiffleProb`. -/
noncomputable def riffleBranchEntry (b : Bool) (n : ℕ) (i j : Fin n) : ℝ :=
  match b with
  | false => (1 / 2 ^ i.val) * (i.val.choose j.val : ℝ)
  | true =>
    if i ≤ j then (1 / 2 ^ (n - 1 - i.val)) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ) else 0
lemma riffleBranchEntry_def (b : Bool) (n : ℕ) (i j : Fin n) : riffleBranchEntry b n i j =
    match b with
    | false => (1 / 2 ^ i.val) * (i.val.choose j.val : ℝ)
    | true =>
      if i ≤ j then (1 / 2 ^ (n - 1 - i.val)) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ)
      else 0 := rfl
@[simp, grind =] lemma riffleBranchEntry_false (n : ℕ) (i j : Fin n) :
    riffleBranchEntry false n i j = (1 / 2 ^ i.val) * (i.val.choose j.val : ℝ) := rfl
@[simp, grind =] lemma riffleBranchEntry_true (n : ℕ) (i j : Fin n) :
    riffleBranchEntry true n i j =
      if i ≤ j then (1 / 2 ^ (n - 1 - i.val)) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ)
      else 0 := rfl
/-- Branch transition matrix $B^{(1)}$ (`b = false`) or $B^{(2)}$ (`b = true`) on `Fin n`. -/
noncomputable def riffleBranchMatrix (b : Bool) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (riffleBranchEntry b n)
lemma riffleBranchMatrix_def (b : Bool) (n : ℕ) :
    riffleBranchMatrix b n = Matrix.of (riffleBranchEntry b n) := rfl
@[simp, grind =] lemma riffleBranchMatrix_apply (b : Bool) (n : ℕ) (i j : Fin n) :
    riffleBranchMatrix b n i j = riffleBranchEntry b n i j := rfl
/-- Entrywise decomposition $a_{i, j} = \frac{1}{2} (b^{(1)}_{i, j} + b^{(2)}_{i, j})$. -/
theorem oneRiffleProb_eq_avg_branch (n : ℕ) (i j : Fin n) : oneRiffleProb n i j =
    (1 / 2 : ℝ) * (riffleBranchEntry false n i j + riffleBranchEntry true n i j) := by
  rw [oneRiffleProb_def, riffleBranchEntry_false, riffleBranchEntry_true]
  have hi : i.val < n := i.isLt
  rw [show n - i.val = (n - 1 - i.val) + 1 by omega, pow_succ', pow_succ']; split_ifs <;> ring
/-- Matrix decomposition $P^{(1)} = \frac{1}{2} (B^{(1)} + B^{(2)})$. -/
theorem riffleProbMatrix_eq_avg_branch (n : ℕ) : riffleProbMatrix n =
    (1 / 2 : ℝ) • (riffleBranchMatrix false n + riffleBranchMatrix true n) := by
  ext i j; simp [riffleProbMatrix_apply, riffleBranchMatrix_apply, oneRiffleProb_eq_avg_branch]
private lemma riffleBranchEntry_nonneg (b : Bool) (n : ℕ) (i j : Fin n) :
    0 ≤ riffleBranchEntry b n i j := by
  cases b
  · rw [riffleBranchEntry_false]; positivity
  · rw [riffleBranchEntry_true]; split_ifs <;> positivity
private lemma sum_riffleBranchEntry_eq_one (b : Bool) (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, riffleBranchEntry b n i j = 1 := by
  cases b
  · simp_rw [riffleBranchEntry_false, ← mul_sum]
    have hsub : (∑ j ∈ univ.filter (· ≤ i), (i.val.choose j.val : ℝ)) =
        ∑ j : Fin n, (i.val.choose j.val : ℝ) :=
      sum_subset (subset_univ _) fun j _ hj ↦ by
        simp [Nat.choose_eq_zero_of_lt
          (not_le.mp (mt Fin.le_def.mpr (fun h ↦ hj (mem_filter.mpr ⟨mem_univ j, h⟩))))]
    rw [← hsub, sum_filter_le_fin_nat i (fun m ↦ (i.val.choose m : ℝ)), ← Nat.cast_sum,
      Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  · simp_rw [riffleBranchEntry_true, ← sum_filter, ← mul_sum]
    rw [sum_filter_ge_fin_nat i (fun m ↦ ((n - 1 - i.val).choose (m - i.val) : ℝ))]
    simp_rw [Nat.add_sub_cancel_left]
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; field_simp
private lemma riffleBranchEntry_rev (b : Bool) (n : ℕ) (i j : Fin n) :
    riffleBranchEntry b n (Fin.rev i) (Fin.rev j) = riffleBranchEntry (!b) n i j := by
  have hi : i.val < n := i.isLt
  have hrev_i : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  cases b
  · rw [riffleBranchEntry_false, Bool.not_false, riffleBranchEntry_true, choose_rev_lower, hrev_i]
    split_ifs <;> simp
  · have h2 := choose_rev_lower (Fin.rev i) (Fin.rev j); rw [Fin.rev_rev, Fin.rev_rev] at h2
    rw [riffleBranchEntry_true, Bool.not_true, riffleBranchEntry_false, h2,
      show n - 1 - (Fin.rev i).val = i.val by omega]; split_ifs <;> simp
/-- Product matrix $B^{(L[1])} \cdots B^{(L[k])}$ along a branch path `L : List Bool`. -/
noncomputable def branchPathMatrix (n : ℕ) (L : List Bool) : Matrix (Fin n) (Fin n) ℝ :=
  (L.map fun b ↦ riffleBranchMatrix b n).prod
lemma branchPathMatrix_def (n : ℕ) (L : List Bool) :
    branchPathMatrix n L = (L.map fun b ↦ riffleBranchMatrix b n).prod := rfl
@[simp, grind =] lemma branchPathMatrix_nil (n : ℕ) : branchPathMatrix n [] = 1 := rfl
@[simp, grind =] lemma branchPathMatrix_cons (n : ℕ) (b : Bool) (L : List Bool) :
    branchPathMatrix n (b :: L) = riffleBranchMatrix b n * branchPathMatrix n L := by
  rw [branchPathMatrix_def, List.map_cons, List.prod_cons, ← branchPathMatrix_def]
/-- Mixture component probability $p_L(j)$ at row $i$ and card $j$ along branch word `L`. -/
noncomputable def branchComponentProb (n : ℕ) (i : Fin n) (L : List Bool) (j : Fin n) : ℝ :=
  branchPathMatrix n L i j
lemma branchComponentProb_def (n : ℕ) (i : Fin n) (L : List Bool) (j : Fin n) :
    branchComponentProb n i L j = branchPathMatrix n L i j := rfl
@[simp, grind =] theorem branchComponentProb_nil (n : ℕ) (i j : Fin n) :
    branchComponentProb n i [] j = if i = j then 1 else 0 := by
  rw [branchComponentProb_def, branchPathMatrix_nil, Matrix.one_apply]
/-- Recursive one-step expansion of `branchComponentProb` along `b :: L`. -/
theorem branchComponentProb_cons (n : ℕ) (i : Fin n) (b : Bool) (L : List Bool) (j : Fin n) :
    branchComponentProb n i (b :: L) j =
      ∑ s : Fin n, riffleBranchEntry b n i s * branchComponentProb n s L j := by
  rw [branchComponentProb_def, branchPathMatrix_cons, Matrix.mul_apply]; rfl
/-- Explicit $(|L| - 1)$-tuple sum expansion of $p_L(j)$ for nonempty `L`. -/
theorem branchComponentProb_eq_sum_tuples {L : List Bool} (hL : L ≠ []) (n : ℕ) (i j : Fin n) :
    branchComponentProb n i L j = ∑ s : Fin (L.length - 1) → Fin n, ∏ r : Fin L.length,
      riffleBranchEntry (L[r.val]'r.isLt) n
        (if hr0 : 0 < r.val then s ⟨r.val - 1, Nat.sub_lt_right_of_lt_add hr0
          (r.isLt.trans_eq (Nat.sub_add_cancel (List.length_pos_iff.mpr hL)).symm)⟩ else i)
        (if hrm : r.val < L.length - 1 then s ⟨r.val, hrm⟩ else j) := by
  have hmap : (L.map fun x ↦ riffleBranchMatrix x n) =
      List.ofFn (fun r : Fin L.length ↦ riffleBranchMatrix (L[r.val]'r.isLt) n) :=
    List.ext_getElem (by simp) fun m hm1 hm2 ↦ by simp
  rw [branchComponentProb_def, branchPathMatrix_def, hmap]
  rcases L with _ | ⟨b, L'⟩
  · exact absurd rfl hL
  · rw [list_ofFn_succ_matrix_prod_apply]; rfl
/-- Nonnegativity of every mixture component $p_L(j)$. -/
theorem branchComponentProb_nonneg (n : ℕ) (i : Fin n) (L : List Bool) (j : Fin n) :
    0 ≤ branchComponentProb n i L j := by
  induction L generalizing i with
  | nil => rw [branchComponentProb_nil]; split_ifs <;> norm_num
  | cons b L ih =>
    rw [branchComponentProb_cons]
    exact sum_nonneg fun s _ ↦ mul_nonneg (riffleBranchEntry_nonneg b n i s) (ih s)
/-- Row-sum normalization $\sum_{j=1}^n p_L(j) = 1$ of every mixture component (`Remark 1`). -/
theorem sum_branchComponentProb_eq_one (n : ℕ) (i : Fin n) (L : List Bool) :
    ∑ j : Fin n, branchComponentProb n i L j = 1 := by
  induction L generalizing i with
  | nil => simp [branchComponentProb_nil]
  | cons b L ih =>
    simp_rw [branchComponentProb_cons]; rw [sum_comm]
    simp_rw [← mul_sum, ih, mul_one, sum_riffleBranchEntry_eq_one]
/-- Centrosymmetry of mixture components under deck reversal and branch complementation. -/
theorem branchComponentProb_rev (n : ℕ) (i : Fin n) (L : List Bool) (j : Fin n) :
    branchComponentProb n (Fin.rev i) (L.map (!·)) (Fin.rev j) = branchComponentProb n i L j := by
  induction L generalizing i with
  | nil => simp [branchComponentProb_nil, Fin.rev_inj]
  | cons b L ih =>
    rw [List.map_cons, branchComponentProb_cons, branchComponentProb_cons,
      ← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun s _ ↦ by
      simp only [Fin.revPerm_apply, riffleBranchEntry_rev, Bool.not_not, ih]
/-- Depth-$k$ bisection tree word $L_t \in \{\mathrm{false}, \mathrm{true}\}^k$ indexed by
`t : Fin (2 ^ k)` in reverse-dictionary (least-significant-bit-first) order. -/
def bisectionWord : (k : ℕ) → Fin (2 ^ k) → List Bool
  | 0, _ => []
  | k + 1, t => (t.val % 2 == 1) :: bisectionWord k
      ⟨t.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact t.isLt)⟩
@[simp, grind =] lemma bisectionWord_zero_len (t : Fin (2 ^ 0)) : bisectionWord 0 t = [] := rfl
lemma bisectionWord_succ (k : ℕ) (t : Fin (2 ^ (k + 1))) : bisectionWord (k + 1) t =
    (t.val % 2 == 1) :: bisectionWord k
      ⟨t.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact t.isLt)⟩ := rfl
@[simp, grind =] theorem length_bisectionWord (k : ℕ) (t : Fin (2 ^ k)) :
    (bisectionWord k t).length = k := by
  induction k with | zero => rfl | succ k ih => simp [bisectionWord_succ, ih]
/-- Distinct indices `t₁ ≠ t₂` in `Fin (2 ^ k)` produce distinct bisection words. -/
theorem bisectionWord_injective (k : ℕ) : Function.Injective (bisectionWord k) := by
  induction k with
  | zero => intro t₁ t₂ _; exact Fin.ext (by have h1 := t₁.isLt; have h2 := t₂.isLt; omega)
  | succ k ih =>
    intro t₁ t₂ h; rw [bisectionWord_succ, bisectionWord_succ, List.cons.injEq] at h
    have hdiv : t₁.val / 2 = t₂.val / 2 := congrArg Fin.val (ih h.2)
    have hb : ((t₁.val % 2 == 1) = true) ↔ ((t₂.val % 2 == 1) = true) := by rw [h.1]
    rw [beq_iff_eq, beq_iff_eq] at hb; exact Fin.ext (by omega)
/-- The first bisection word ($t = 0$, i.e. $t_{\mathrm{tex}} = 1$) is `[false, ..., false]`. -/
@[simp, grind =] theorem bisectionWord_zero (k : ℕ) :
    bisectionWord k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : (⟨(0 : Fin (2 ^ (k + 1))).val / 2,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact Nat.two_pow_pos (k + 1))⟩ :
          Fin (2 ^ k)) = 0 := Fin.ext (by dsimp)
    rw [bisectionWord_succ, List.replicate_succ, h0, ih]; simp
/-- Bitwise negation of `bisectionWord k t` reverses the leaf index `t` to `Fin.rev t`. -/
theorem map_not_bisectionWord (k : ℕ) (t : Fin (2 ^ k)) :
    (bisectionWord k t).map (!·) = bisectionWord k (Fin.rev t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bisectionWord_succ, List.map_cons, bisectionWord_succ]
    have ht : t.val < 2 * 2 ^ k := t.isLt.trans_eq (by ring)
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hrev : (Fin.rev t).val = 2 * 2 ^ k - 1 - t.val := by have hv := Fin.val_rev t; omega
    congr 1
    · rw [hrev]; by_cases hm : t.val % 2 = 1
      · simp [hm, show (2 * 2 ^ k - 1 - t.val) % 2 = 0 by omega]
      · simp [show t.val % 2 = 0 by omega, show (2 * 2 ^ k - 1 - t.val) % 2 = 1 by omega]
    · let t' : Fin (2 ^ k) :=
        ⟨t.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact t.isLt)⟩
      have hsub : (⟨(Fin.rev t).val / 2,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact (Fin.rev t).isLt)⟩ :
            Fin (2 ^ k)) = Fin.rev t' := Fin.ext <| by
        change (Fin.rev t).val / 2 = (Fin.rev t').val; rw [hrev, Fin.val_rev]
        change (2 * 2 ^ k - 1 - t.val) / 2 = 2 ^ k - (t.val / 2 + 1); omega
      rw [ih, hsub]
/-- The last bisection word ($t = 2^k - 1$) is `[true, ..., true]` ($[2, \dots, 2]$). -/
@[simp, grind =] theorem bisectionWord_last (k : ℕ) :
    bisectionWord k ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ =
      List.replicate k true := by
  have hrev : (⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ : Fin (2 ^ k)) =
      Fin.rev 0 := Fin.ext (by simp [Fin.val_rev])
  rw [hrev, ← map_not_bisectionWord, bisectionWord_zero, List.map_replicate, Bool.not_false]
private def bisectionSplitEquiv (k : ℕ) : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun p := ⟨2 * p.2.val + p.1.toNat, by
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 := p.2.isLt; cases p.1 <;> (dsimp; omega)⟩
  invFun t := (t.val % 2 == 1,
    ⟨t.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact t.isLt)⟩)
  left_inv p := by
    rcases p with ⟨b, t⟩; cases b
    · refine Prod.ext ?_ (Fin.ext (by dsimp; omega)); dsimp; simp [show 2 * t.val % 2 = 0 by omega]
    · refine Prod.ext ?_ (Fin.ext (by dsimp; omega))
      dsimp; simp [show (2 * t.val + 1) % 2 = 1 by omega]
  right_inv t := Fin.ext <| by
    dsimp only; by_cases hm : t.val % 2 = 1
    · simp [hm]; omega
    · simp [show t.val % 2 = 0 by omega]; omega
/-- Matrix mixture decomposition $(P^{(1)})^k = 2^{-k} \sum_{t=1}^{2^k} B^{(L_t)}$. -/
theorem riffleProbMatrix_pow_eq_avg_bisection (k n : ℕ) : riffleProbMatrix n ^ k =
    (1 / 2 ^ k : ℝ) • ∑ t : Fin (2 ^ k), branchPathMatrix n (bisectionWord k t) := by
  induction k with
  | zero =>
    have hu : (univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.one_pos⟩} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]
      exact Fin.ext (by have hx := x.isLt; omega)
    rw [pow_zero, hu, sum_singleton]; simp
  | succ k ih =>
    rw [pow_succ', ih, riffleProbMatrix_eq_avg_branch, smul_mul_smul_comm, Matrix.add_mul,
      Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib,
      show (1 / 2 : ℝ) * (1 / 2 ^ k : ℝ) = 1 / 2 ^ (k + 1) by rw [pow_succ']; ring]
    congr 1; rw [← Equiv.sum_comp (bisectionSplitEquiv k), Fintype.sum_prod_type, Fintype.sum_bool,
      ← sum_add_distrib]
    refine sum_congr rfl fun t' _ ↦ ?_
    have hfalse : bisectionWord (k + 1) (bisectionSplitEquiv k (false, t')) =
        false :: bisectionWord k t' := by
      rw [bisectionWord_succ]; dsimp [bisectionSplitEquiv]
      exact congrArg₂ List.cons (by simp [show 2 * t'.val % 2 = 0 by omega])
        (congrArg (bisectionWord k) (Fin.ext (by dsimp; omega)))
    have htrue : bisectionWord (k + 1) (bisectionSplitEquiv k (true, t')) =
        true :: bisectionWord k t' := by
      rw [bisectionWord_succ]; dsimp [bisectionSplitEquiv]
      exact congrArg₂ List.cons (by simp [show (2 * t'.val + 1) % 2 = 1 by omega])
        (congrArg (bisectionWord k) (Fin.ext (by dsimp; omega)))
    rw [hfalse, htrue, branchPathMatrix_cons, branchPathMatrix_cons, add_comm]
/-- Entrywise $2^k$-component mixture formula $a^{(k)}_{i, j} = 2^{-k} \sum_{t=1}^{2^k} p_{L_t}(j)$
indexed by bisection words. -/
theorem riffleProbMatrix_pow_apply_eq_avg_bisection (k n : ℕ) (i j : Fin n) :
    (riffleProbMatrix n ^ k) i j =
      (1 / 2 ^ k : ℝ) * ∑ t : Fin (2 ^ k), branchComponentProb n i (bisectionWord k t) j := by
  rw [riffleProbMatrix_pow_eq_avg_bisection, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
private noncomputable def bisectionWordToFnEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective
    (fun t r ↦ (bisectionWord k t)[r.val]'(by rw [length_bisectionWord]; exact r.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ h ↦
      bisectionWord_injective k (List.ext_getElem (by simp) fun m hm1 _ ↦
        congrFun h ⟨m, by simpa using hm1⟩), by simp⟩)
/-- Entrywise $2^k$-component mixture formula indexed over all boolean tuples `w : Fin k → Bool`. -/
theorem riffleProbMatrix_pow_apply_eq_avg_words (k n : ℕ) (i j : Fin n) :
    (riffleProbMatrix n ^ k) i j =
      (1 / 2 ^ k : ℝ) * ∑ w : Fin k → Bool, branchComponentProb n i (List.ofFn w) j := by
  rw [riffleProbMatrix_pow_apply_eq_avg_bisection, ← Equiv.sum_comp (bisectionWordToFnEquiv k)]
  congr 1; refine sum_congr rfl fun t _ ↦ ?_
  have hofFn : List.ofFn (bisectionWordToFnEquiv k t) = bisectionWord k t :=
    List.ext_getElem (by simp) fun m hm1 hm2 ↦ by simp [bisectionWordToFnEquiv]
  rw [hofFn]
/-- Probability generating polynomial $F_L(x) = \sum_{j=1}^n p_L(j) x^j \in \mathbb{R}[X]$ of
mixture component `L` at row `i`. -/
noncomputable def branchGenPoly (n : ℕ) (i : Fin n) (L : List Bool) : Polynomial ℝ :=
  ∑ j : Fin n, Polynomial.C (branchComponentProb n i L j) * Polynomial.X ^ (j.val + 1)
lemma branchGenPoly_def (n : ℕ) (i : Fin n) (L : List Bool) : branchGenPoly n i L =
    ∑ j : Fin n, Polynomial.C (branchComponentProb n i L j) * Polynomial.X ^ (j.val + 1) := rfl
/-- Normalization $F_L(1) = 1$ confirming $F_L$ is a probability generating function
(`Remark 1`, `card2.tex`, line 530). -/
@[simp, grind =] theorem eval_one_branchGenPoly (n : ℕ) (i : Fin n) (L : List Bool) :
    (branchGenPoly n i L).eval 1 = 1 := by
  rw [branchGenPoly_def, poly_eval_sum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  exact sum_branchComponentProb_eq_one n i L
/-- Coefficient recovery $(F_L)_{[x^{j+1}]} = p_L(j)$ (`card2.tex`, line 427). -/
@[simp, grind =] theorem coeff_branchGenPoly_succ (n : ℕ) (i j : Fin n) (L : List Bool) :
    (branchGenPoly n i L).coeff (j.val + 1) = branchComponentProb n i L j := by
  rw [branchGenPoly_def, poly_coeff_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have heq (s : Fin n) : (j.val + 1 = s.val + 1) ↔ (s = j) :=
    ⟨fun h ↦ Fin.ext (Nat.succ.inj h).symm, fun h ↦ by subst h; rfl⟩
  simp_rw [heq, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
@[simp, grind =] theorem coeff_branchGenPoly_zero (n : ℕ) (i : Fin n) (L : List Bool) :
    (branchGenPoly n i L).coeff 0 = 0 := by
  rw [branchGenPoly_def, poly_coeff_sum]; simp [Polynomial.coeff_X_pow]
@[simp, grind =] theorem branchGenPoly_nil (n : ℕ) (i : Fin n) :
    branchGenPoly n i [] = Polynomial.X ^ (i.val + 1) := by
  rw [branchGenPoly_def, sum_eq_single i]
  · simp [branchComponentProb_nil]
  · intro j _ hne; simp [branchComponentProb_nil, Ne.symm hne]
  · intro h; exact absurd (mem_univ i) h
/-- One-step recursion $F_{b :: L}(x) = \sum_{s=1}^n b^{(b)}_{i, s} F_L^{(s)}(x)$ (`card2.tex`,
line 521). -/
theorem branchGenPoly_cons (n : ℕ) (i : Fin n) (b : Bool) (L : List Bool) :
    branchGenPoly n i (b :: L) =
      ∑ s : Fin n, Polynomial.C (riffleBranchEntry b n i s) * branchGenPoly n s L := by
  simp_rw [branchGenPoly_def, branchComponentProb_cons, map_sum, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
/-- Bisection polynomial $g(a, b) = (a X + (1 - a))^{n - i} (b X + (1 - b))^{i - 1} X$
in 0-based position `i : Fin n` (`\label{eq:g}`, `card2.tex`, line 558). -/
noncomputable def bisectionPoly (n : ℕ) (i : Fin n) (a b : ℝ) : Polynomial ℝ :=
  (Polynomial.C a * Polynomial.X + Polynomial.C (1 - a)) ^ (n - 1 - i.val) *
    (Polynomial.C b * Polynomial.X + Polynomial.C (1 - b)) ^ i.val * Polynomial.X
lemma bisectionPoly_def (n : ℕ) (i : Fin n) (a b : ℝ) : bisectionPoly n i a b =
    (Polynomial.C a * Polynomial.X + Polynomial.C (1 - a)) ^ (n - 1 - i.val) *
      (Polynomial.C b * Polynomial.X + Polynomial.C (1 - b)) ^ i.val * Polynomial.X := rfl
@[simp, grind =] theorem eval_bisectionPoly (n : ℕ) (i : Fin n) (a b x : ℝ) :
    (bisectionPoly n i a b).eval x =
      (a * x + (1 - a)) ^ (n - 1 - i.val) * (b * x + (1 - b)) ^ i.val * x := by
  rw [bisectionPoly_def]; simp
private lemma bisection_linear_avg (a b : ℝ) :
    Polynomial.C ((a + b) / 2) * Polynomial.X + Polynomial.C (1 - (a + b) / 2) =
      Polynomial.C (1 / 2 : ℝ) * ((Polynomial.C b * Polynomial.X + Polynomial.C (1 - b)) +
        (Polynomial.C a * Polynomial.X + Polynomial.C (1 - a))) := by
  have ha : (a + b) / 2 = (1 / 2 : ℝ) * (b + a) := by ring
  have hb : 1 - (1 / 2 : ℝ) * (b + a) = (1 / 2 : ℝ) * ((1 - b) + (1 - a)) := by ring
  rw [ha, hb]; simp only [map_mul, map_add, map_sub, map_one]; ring
/-- Lower binomial operator $T_1(g(a, b)) = g(a, (a + b)/2)$ (`Lemma 3`, `card2.tex`, line 609). -/
theorem sum_lower_bisectionPoly (n : ℕ) (i : Fin n) (a b : ℝ) :
    (∑ s ∈ univ.filter (· ≤ i),
      Polynomial.C ((1 / 2 ^ i.val : ℝ) * (i.val.choose s.val : ℝ)) * bisectionPoly n s a b) =
      bisectionPoly n i a ((a + b) / 2) := by
  let A : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C (1 - a)
  let B : Polynomial ℝ := Polynomial.C b * Polynomial.X + Polynomial.C (1 - b)
  simp_rw [bisectionPoly_def]
  rw [sum_filter_le_fin_nat i (fun m ↦ Polynomial.C ((1 / 2 ^ i.val : ℝ) * (i.val.choose m : ℝ)) *
    (A ^ (n - 1 - m) * B ^ m * Polynomial.X))]
  have hterm : ∀ m ∈ Finset.range (i.val + 1),
      Polynomial.C ((1 / 2 ^ i.val : ℝ) * (i.val.choose m : ℝ)) *
        (A ^ (n - 1 - m) * B ^ m * Polynomial.X) =
      A ^ (n - 1 - i.val) * Polynomial.C (1 / 2 : ℝ) ^ i.val *
        (B ^ m * A ^ (i.val - m) * (i.val.choose m : Polynomial ℝ)) * Polynomial.X := fun m hm ↦ by
    have hm_le : m ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hi_lt : i.val < n := i.isLt
    rw [show n - 1 - m = (n - 1 - i.val) + (i.val - m) by omega, pow_add, map_mul,
      show (1 / 2 ^ i.val : ℝ) = (1 / 2 : ℝ) ^ i.val by simp, map_pow, Polynomial.C_eq_natCast]
    ring
  rw [sum_congr rfl hterm, ← sum_mul, ← mul_sum, ← add_pow, bisection_linear_avg, mul_pow]; ring
/-- Upper binomial operator $T_2(g(a, b)) = g((a + b)/2, b)$ (`Lemma 3`, `card2.tex`, line 611). -/
theorem sum_upper_bisectionPoly (n : ℕ) (i : Fin n) (a b : ℝ) :
    (∑ s ∈ univ.filter (i ≤ ·),
      Polynomial.C
        ((1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (s.val - i.val) : ℝ)) *
        bisectionPoly n s a b) =
      bisectionPoly n i ((a + b) / 2) b := by
  let A : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C (1 - a)
  let B : Polynomial ℝ := Polynomial.C b * Polynomial.X + Polynomial.C (1 - b)
  simp_rw [bisectionPoly_def]
  rw [sum_filter_ge_fin_nat i (fun m ↦
    Polynomial.C ((1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (m - i.val) : ℝ)) *
      (A ^ (n - 1 - m) * B ^ m * Polynomial.X))]
  have hterm : ∀ m ∈ Finset.range (n - 1 - i.val + 1),
      Polynomial.C ((1 / 2 ^ (n - 1 - i.val) : ℝ) *
          ((n - 1 - i.val).choose ((i.val + m) - i.val) : ℝ)) *
        (A ^ (n - 1 - (i.val + m)) * B ^ (i.val + m) * Polynomial.X) =
      Polynomial.C (1 / 2 : ℝ) ^ (n - 1 - i.val) *
        (B ^ m * A ^ (n - 1 - i.val - m) * ((n - 1 - i.val).choose m : Polynomial ℝ)) *
        B ^ i.val * Polynomial.X := fun m hm ↦ by
    have hm_le : m ≤ n - 1 - i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [Nat.add_sub_cancel_left, show n - 1 - (i.val + m) = n - 1 - i.val - m by omega,
      pow_add B i.val m, map_mul,
      show (1 / 2 ^ (n - 1 - i.val) : ℝ) = (1 / 2 : ℝ) ^ (n - 1 - i.val) by simp, map_pow,
      Polynomial.C_eq_natCast]
    ring
  rw [sum_congr rfl hterm, ← sum_mul, ← sum_mul, ← mul_sum, ← add_pow, bisection_linear_avg,
    mul_pow]
/-- Pointwise real evaluation form of `sum_lower_bisectionPoly`. -/
theorem sum_lower_eval_bisectionPoly (n : ℕ) (i : Fin n) (a b x : ℝ) :
    (∑ s ∈ univ.filter (· ≤ i),
      (1 / 2 ^ i.val : ℝ) * (i.val.choose s.val : ℝ) * (bisectionPoly n s a b).eval x) =
      (bisectionPoly n i a ((a + b) / 2)).eval x := by
  rw [← sum_lower_bisectionPoly, poly_eval_sum]
  exact sum_congr rfl fun s _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
/-- Pointwise real evaluation form of `sum_upper_bisectionPoly`. -/
theorem sum_upper_eval_bisectionPoly (n : ℕ) (i : Fin n) (a b x : ℝ) :
    (∑ s ∈ univ.filter (i ≤ ·),
      (1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (s.val - i.val) : ℝ) *
        (bisectionPoly n s a b).eval x) =
      (bisectionPoly n i ((a + b) / 2) b).eval x := by
  rw [← sum_upper_bisectionPoly, poly_eval_sum]
  exact sum_congr rfl fun s _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
/-- Closed-form probability generating polynomial of every depth-$k$ bisection component:
$F_{L_t}(x) = g((t - 1)/2^k, t/2^k)$ (`\label{thm:generating functions}`, `card2.tex`,
lines 598–604, where 0-based `t : Fin (2 ^ k)` corresponds to $t_{\mathrm{tex}} = t + 1$). -/
theorem branchGenPoly_bisectionWord (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) :
    branchGenPoly n i (bisectionWord k t) =
      bisectionPoly n i ((t.val : ℝ) / 2 ^ k) (((t.val : ℝ) + 1) / 2 ^ k) := by
  induction k generalizing i with
  | zero =>
    have ht : t.val = 0 := by have h := t.isLt; omega
    rw [bisectionWord_zero_len, branchGenPoly_nil, bisectionPoly_def, ht, pow_succ]; simp
  | succ k ih =>
    let t' : Fin (2 ^ k) :=
      ⟨t.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact t.isLt)⟩
    rw [bisectionWord_succ, branchGenPoly_cons, sum_congr rfl fun s _ ↦ by rw [ih]]
    let a : ℝ := (t'.val : ℝ) / 2 ^ k; let b : ℝ := ((t'.val : ℝ) + 1) / 2 ^ k
    by_cases hm : t.val % 2 = 1
    · simp only [hm, beq_self_eq_true, riffleBranchEntry_true]
      have hfilt : (∑ s : Fin n,
          Polynomial.C (if i ≤ s then
            (1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (s.val - i.val) : ℝ) else 0) *
            bisectionPoly n s a b) =
          ∑ s ∈ univ.filter (i ≤ ·),
            Polynomial.C ((1 / 2 ^ (n - 1 - i.val) : ℝ) *
              ((n - 1 - i.val).choose (s.val - i.val) : ℝ)) * bisectionPoly n s a b := by
        rw [sum_filter]; exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
      rw [hfilt, sum_upper_bisectionPoly]
      have hval : t.val = 2 * t'.val + 1 := by dsimp [t']; omega
      rw [show (a + b) / 2 = (t.val : ℝ) / 2 ^ (k + 1) by
          dsimp [a, b]; rw [hval, pow_succ']; push_cast; ring,
        show b = ((t.val : ℝ) + 1) / 2 ^ (k + 1) by
          dsimp [b]; rw [hval, pow_succ']; push_cast; ring]
    · have hm0 : t.val % 2 = 0 := by omega
      simp only [show (t.val % 2 == 1) = false by simp [hm0], riffleBranchEntry_false]
      have hfilt : (∑ s : Fin n,
          Polynomial.C ((1 / 2 ^ i.val : ℝ) * (i.val.choose s.val : ℝ)) * bisectionPoly n s a b) =
          ∑ s ∈ univ.filter (· ≤ i),
            Polynomial.C ((1 / 2 ^ i.val : ℝ) * (i.val.choose s.val : ℝ)) *
              bisectionPoly n s a b := by
        symm; refine sum_subset (subset_univ _) fun s _ hs ↦ ?_
        simp [Nat.choose_eq_zero_of_lt
          (not_le.mp (mt Fin.le_def.mpr (fun h ↦ hs (mem_filter.mpr ⟨mem_univ s, h⟩))))]
      rw [hfilt, sum_lower_bisectionPoly]
      have hval : t.val = 2 * t'.val := by dsimp [t']; omega
      rw [show (a + b) / 2 = ((t.val : ℝ) + 1) / 2 ^ (k + 1) by
          dsimp [a, b]; rw [hval, pow_succ']; push_cast; ring,
        show a = (t.val : ℝ) / 2 ^ (k + 1) by
          dsimp [a]; rw [hval, pow_succ']; push_cast; ring]
/-- Real evaluation form of `branchGenPoly_bisectionWord`. -/
theorem eval_branchGenPoly_bisectionWord (k n : ℕ) (i : Fin n) (t : Fin (2 ^ k)) (x : ℝ) :
    (branchGenPoly n i (bisectionWord k t)).eval x =
      (((t.val : ℝ) / 2 ^ k) * x + (1 - (t.val : ℝ) / 2 ^ k)) ^ (n - 1 - i.val) *
        ((((t.val : ℝ) + 1) / 2 ^ k) * x + (1 - ((t.val : ℝ) + 1) / 2 ^ k)) ^ i.val * x := by
  rw [branchGenPoly_bisectionWord, eval_bisectionPoly]
/-- Exact recovery of `branchComponentProb` at `bisectionWord k t` as the $(j + 1)$-st polynomial
coefficient of `bisectionPoly`. -/
theorem branchComponentProb_bisectionWord_eq_coeff (k n : ℕ) (i j : Fin n) (t : Fin (2 ^ k)) :
    branchComponentProb n i (bisectionWord k t) j =
      (bisectionPoly n i ((t.val : ℝ) / 2 ^ k) (((t.val : ℝ) + 1) / 2 ^ k)).coeff (j.val + 1) := by
  rw [← branchGenPoly_bisectionWord, coeff_branchGenPoly_succ]
/-- Depth $k = 0$ generating function identity $F_{[\,]}(x) = g(0, 1)$ (`card2.tex`, line 565). -/
theorem branchGenPoly_nil_eq_bisectionPoly (n : ℕ) (i : Fin n) :
    branchGenPoly n i [] = bisectionPoly n i 0 1 := by
  simpa using branchGenPoly_bisectionWord 0 n i ⟨0, Nat.one_pos⟩
/-- Depth $k = 1$ left-branch generating function $F_{[1]}(x) = g(0, 1/2)$ (`card2.tex`,
line 568). -/
theorem branchGenPoly_singleton_false (n : ℕ) (i : Fin n) :
    branchGenPoly n i [false] = bisectionPoly n i 0 (1 / 2) := by
  simpa [bisectionWord] using branchGenPoly_bisectionWord 1 n i ⟨0, by decide⟩
/-- Depth $k = 1$ right-branch generating function $F_{[2]}(x) = g(1/2, 1)$ (`card2.tex`,
line 568). -/
theorem branchGenPoly_singleton_true (n : ℕ) (i : Fin n) :
    branchGenPoly n i [true] = bisectionPoly n i (1 / 2) 1 := by
  have h := branchGenPoly_bisectionWord 1 n i ⟨1, by decide⟩
  norm_num [bisectionWord] at h ⊢; exact h
/-- Depth $k = 2$ generating functions $F_{[1,1]}, F_{[2,1]}, F_{[1,2]}, F_{[2,2]}$ (`card2.tex`,
lines 548–550). -/
theorem branchGenPoly_pair_examples (n : ℕ) (i : Fin n) :
    branchGenPoly n i [false, false] = bisectionPoly n i 0 (1 / 4) ∧
      branchGenPoly n i [true, false] = bisectionPoly n i (1 / 4) (1 / 2) ∧
      branchGenPoly n i [false, true] = bisectionPoly n i (1 / 2) (3 / 4) ∧
      branchGenPoly n i [true, true] = bisectionPoly n i (3 / 4) 1 := by
  have h0 := branchGenPoly_bisectionWord 2 n i ⟨0, by decide⟩
  have h1 := branchGenPoly_bisectionWord 2 n i ⟨1, by decide⟩
  have h2 := branchGenPoly_bisectionWord 2 n i ⟨2, by decide⟩
  have h3 := branchGenPoly_bisectionWord 2 n i ⟨3, by decide⟩
  norm_num [bisectionWord] at h0 h1 h2 h3; exact ⟨h0, h1, h2, h3⟩
/-- Closed-form shifted-Binomial probability mass of the leftmost boundary component
$p_{[1,\dots,1]}(j) = \binom{i - 1}{j - 1} (1/2^k)^{j - 1} (1 - 1/2^k)^{i - j}$
(`card2.tex`, line 789). -/
theorem branchComponentProb_replicate_false (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k false) j =
      (i.val.choose j.val : ℝ) * (1 / 2 ^ k : ℝ) ^ j.val *
        (1 - 1 / 2 ^ k : ℝ) ^ (i.val - j.val) := by
  rw [← bisectionWord_zero, branchComponentProb_bisectionWord_eq_coeff, bisectionPoly_def,
    show (0 : Fin (2 ^ k)).val = 0 from Nat.zero_mod _]
  simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, map_zero, map_one, zero_add, one_pow,
    one_mul]
  let p : ℝ := 1 / 2 ^ k
  change ((Polynomial.C p * Polynomial.X + Polynomial.C (1 - p)) ^ i.val * Polynomial.X).coeff
    (j.val + 1) = _
  rw [Polynomial.coeff_mul_X, add_pow, poly_coeff_sum]
  have hterm (m : ℕ) :
      ((Polynomial.C p * Polynomial.X) ^ m * Polynomial.C (1 - p) ^ (i.val - m) *
          (i.val.choose m : Polynomial ℝ)).coeff j.val =
        if m = j.val then (i.val.choose m : ℝ) * p ^ m * (1 - p) ^ (i.val - m) else 0 := by
    have hp_eq : (Polynomial.C p * Polynomial.X) ^ m * Polynomial.C (1 - p) ^ (i.val - m) *
        (i.val.choose m : Polynomial ℝ) =
        Polynomial.C ((i.val.choose m : ℝ) * p ^ m * (1 - p) ^ (i.val - m)) *
          Polynomial.X ^ m := by simp only [map_mul, map_pow, Polynomial.C_eq_natCast]; ring
    rw [hp_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmj : j.val = m
    · subst hmj; simp
    · simp [hmj, Ne.symm hmj]
  simp_rw [hterm]
  by_cases hji : j.val ≤ i.val
  · rw [sum_ite_eq' (Finset.range (i.val + 1)) j.val]
    simp [p, Finset.mem_range.mpr (Nat.lt_succ_of_le hji)]
  · rw [sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by have hm' := Finset.mem_range.mp hm; omega)]
    simp [Nat.choose_eq_zero_of_lt (not_le.mp hji)]
/-- Closed-form shifted-Binomial probability mass of the rightmost boundary component
$p_{[2,\dots,2]}(j) = \binom{n - i}{j - i} (1 - 1/2^k)^{j - i} (1/2^k)^{n - j}$ for $i \le j$
(`card2.tex`, line 789). -/
theorem branchComponentProb_replicate_true (k n : ℕ) (i j : Fin n) :
    branchComponentProb n i (List.replicate k true) j =
      if i ≤ j then
        ((n - 1 - i.val).choose (j.val - i.val) : ℝ) * (1 - 1 / 2 ^ k : ℝ) ^ (j.val - i.val) *
          (1 / 2 ^ k : ℝ) ^ (n - 1 - j.val)
      else 0 := by
  have hrev := branchComponentProb_rev n (Fin.rev i) (List.replicate k false) (Fin.rev j)
  rw [Fin.rev_rev, Fin.rev_rev, List.map_replicate, Bool.not_false] at hrev
  rw [hrev, branchComponentProb_replicate_false, choose_rev_lower]
  have hi : i.val < n := i.isLt; have hj : j.val < n := j.isLt
  rw [show (Fin.rev i).val = n - 1 - i.val by rw [Fin.val_rev]; omega,
    show (Fin.rev j).val = n - 1 - j.val by rw [Fin.val_rev]; omega]
  split_ifs with hij
  · have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
    rw [show n - 1 - i.val - (n - 1 - j.val) = j.val - i.val by omega]; ring
  · simp

end Papers.arxiv_2205_08793
